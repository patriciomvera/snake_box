import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x3205c0a813)) (.fork (leaf 0x19a27446885) (leaf 0x158880))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf5de4258)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x121812)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x13b8c6)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x11a884)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xdfdb824c)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x144858)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x16a2944a885)) (leaf 0x3283505a09c13025442014)) (.fork (.fork (leaf 0xce15c24847) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x124898)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x133e6027c)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xbe57523a)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc216424819) (leaf 0x11762726c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xeb5cf252)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1626bd296)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(low h 74 [76, 78, 66, 90, 106, 10] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 4 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x19231c24847)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x12e8ac)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd259d338)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12d653278)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xb956b2d4)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x110e1a268)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe55c3250)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x1478de)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1c2374688cd)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x105e04262)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdb5af35c)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13b66f280)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc4581300)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11f637270)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xf0dda3b2)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0x15226444885) (leaf 0x1776e72a2)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 9 6 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 2 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 15 2 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 12 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 39 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 18 4 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 56 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a626c4a893) (leaf 0x2bd))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf7de83ce)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x122814)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xd219431845) (leaf 0x12a64d276)) (leaf 0x1da394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xb6d662ca)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x10d613424)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe1dbc24e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x104a07) (leaf 0x14ce9228a)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e4588a9)) (leaf 0x16e25c49887)) (.fork (.fork (leaf 0x19214424809) (leaf 0x102dfe260)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xd95ab248)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x108a0f) (leaf 0x136e6627e)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11e88c)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11b62f26e)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xee5d5254)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x14e8ec)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 1 7 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 14 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 44 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,(up h 75 [73, 67, 91] (by decide))⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 38 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1ce38c33863)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x18a12422805) (leaf 0xfc5f125c)) (leaf 0x3a06c0d019231862088))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xd4da2246)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x104169) (leaf 0x1306594b0)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xbbd702de)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x11462126a)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xe7dc838e)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x157ea8290)) (leaf 0x2023fc788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xb0559232)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x108e0a412)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xdd5b3364)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x141e7c284)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x120810)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13a844)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf3de0258)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x181efc2a8)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 21 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 36 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 0 1 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 25 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 41 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 19 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x13a2540e815)) (.fork (leaf 0x12223c46889) (leaf 0x2b5))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf6de625a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xcdd94242)) (leaf 0x1d22e454829)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12964b276)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb4d622c2)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10c611420)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe0dba24c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x149e8c288)) (leaf 0x1181f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1c23745089d)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xd85a9248)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x134e6227c)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xc057923a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x13783e)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xecdd2254)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x14d86a)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 20 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 1 3 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 26 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 43 7 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 37 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 4 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1aa34c2a853)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x9a12422805) (leaf 0xfb5ef25c)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x123896)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13d84a)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x11c888)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1358ba)) (leaf 0x3b03e06c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe6dc6250)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1546a1540)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x2023fc708df)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x132834)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13ee764ea)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xc6d8630a)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x121e3c272)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xf1ddc3b6)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x153876)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 21 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 46 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 40 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 18 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x15229c14827)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x18210418821) (leaf 0xf8dea3d2)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd159b244)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c651278)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xb7d68236)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xea15429815) (leaf 0x10e615428)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe3dc024e)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0x14fe9828c)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1fe3dc5f8b7)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1318b2)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x12581a)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x140850)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc357f2fc)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1388c0)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xefdd8256)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x1706d929e)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 20 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 2 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(inc h 45 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 54 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15229444885)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x12f8ae)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xd5da4246)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13165b4b4)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xbd5732e4)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11562326a)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x14a8e4)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xb255d2b8)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x109e0c416)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xdedb624c)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1438d6)) (leaf 0x10e1f5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xca58d240)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x125e44274)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf4de2258)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x13a23445885) (leaf 0x1568fc)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 36 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 42 1 (by decide))⟩,(bitC h 57 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 33 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 19 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x420740c815)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12d82a)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xccd92242)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x128e4a276)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xb4561234)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1338b6)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe05b924c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x148e8a288)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d232454889)) (leaf 0x115195)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1005f925e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xd7da8248)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13466127c)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xbf57723a)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11862926c)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x12a8a4)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x18a29446885) (leaf 0x14c8e8)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 8 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 66 [70, 82, 98] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x19a32c2684b)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xfadee25c)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd2d9e33a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12de54278)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xba56d2d8)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x111e1c268)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xe5dc4386)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x153ea028e)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x2023c4708d1)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x106e06262)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdbdb035e)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13be704de)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc5d84306)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x139842)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xf15db3b4)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x1528f4)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 21 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 2 7 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 15 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 46 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 39 7 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 6 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 18 5 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x1c628c31823)) (.fork (leaf 0x1a62cc4a893) (leaf 0x63e))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xf85e93d0)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xd0599244)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13c848)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x11b886)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x10de14426)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x10817b) (leaf 0x14685c)) (leaf 0x3f43f87e0fb1e43685d07a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1722dc5a8b3)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x103e00260)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xd9dac248)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x137e6827e)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc257d23c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11c63126e)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12b826)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x14f86e)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(finish h)⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 20 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 9 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(pinD h 45 0 (by decide))⟩,(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 38 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 5 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xf21d434865)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x18a13422805) (leaf 0xfcdf225c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd55a3246)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x130e5a4b2)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xbc5712e0)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x114e2226a)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1298a2)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x15b6af55c)) (leaf 0x2023c4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xb155b2b4)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10960b414)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x12689c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x142e7e284)) (leaf 0x3e83f07c0f51e43505a074)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc958b240)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x124e42274)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xf45e1258)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x1558fa)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 36 6 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(prev h 48 7 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 7 (by decide))⟩,(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 7 2 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 33 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x16e25c1b817)) (.fork (leaf 0x340580a012223044010) (leaf 0x2b9))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf75e73cc)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xced96242)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x129e4c276)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xb5d642c6)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x10ce12422)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x12781e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x10117b) (leaf 0x1458da)) (leaf 0x1fe3ec7587b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1722d4548a5)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x19212422809) (leaf 0x101dfc260)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd8daa248)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x13f84e)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xc157b2f4)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11a62d26e)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xed5d3254)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x1696cb29a)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 8 6 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 1 5 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(bitC h 60 0 0 (by decide)),(pinD h 44 1 (by decide))⟩,(up h 125 [127, 117, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 36 [34, 4, 100] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1b634c2d853)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0xaa12422805) (leaf 0xfbdf025c)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xd45a1246)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12fe5827a)) (leaf 0x1e23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xbb56f238)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x113e2026a)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x1660dc19813) (leaf 0xe75c738c)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1576a7290)) (leaf 0x4007f8fa1ec3b86f0be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x119802)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xba13425845) (leaf 0x108609264)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xdcdb2362)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x142854)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xc7d8830e)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x122e3e272)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x12c828)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x17e6f52a6)) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(inc h 3 2 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 89] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 47 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 25 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x16a2cc1a833)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xf95eb3d4)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xd1d9c336)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12ce52278)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xb85692d0)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10fe18268)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x128820)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x150e9a28c)) (leaf 0x1fe3dc778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1c2364688c9)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x105603262)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xdadae24a)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13a66d280)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xc3d802fe)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11e635270)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf05d93b0)) (leaf 0x10d1bf)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x173ee02a0)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 20 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 2 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 45 7 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 12 2 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 39 4 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 18 3 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(inc h 55 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x13a25446885)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x103145) (leaf 0xfe5f525e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd65a5246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13e8cc)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x11d80a)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13683c)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x12621441803) (leaf 0x14b866)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb355f2bc)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xc214426849) (leaf 0x10a60d418)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xdf5b724c)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x145e84286)) (leaf 0x1161f5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xcb58f240)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x126e46274)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf55e3258)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x13a24446885) (leaf 0x15787e)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 10 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 42 6 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 33 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1a624c29813)) (.fork (leaf 0x13a2344280d) (leaf 0x158900))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf5de43c6)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x121892)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x128649276)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xb3d60234)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc214426811) (leaf 0x133836)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xdfdb836e)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1448d8)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722a44c889)) (leaf 0x3283505a09c13025449014)) (.fork (.fork (leaf 0xae12423807) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd75a7248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x133e604be)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0xbed7623a)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x117e2826c)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12a824)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x14c868)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 19 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 1 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,(low h 74 [73, 76, 78, 90, 106, 10] (by decide))⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 11 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(inc h 4 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0xf21a42c849)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xfa5ed25c)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xd2d9e244)) (leaf 0x1171ab)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12d6534a4)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xb9d6c2d6)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11161b268)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe5dc4250)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x15369f28e)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e23b4688cd)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x106605262)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xdbdb024a)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13be70280)) (leaf 0x1e23b4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc4d82302)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11fe38270)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf15db256)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x19226444885) (leaf 0x152874)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 21 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 9 7 (by decide))⟩,(bitC h 20 1 5 (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 35 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 2 6 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 46 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 39 7 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1422741081d)) (.fork (leaf 0x1a625449883) (leaf 0x2bf))) (.fork (.fork (leaf 0x10613f) (leaf 0xf85e925a)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x122894)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12a64d498)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11b806)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x10de14266)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xe25bd24e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x10617b) (leaf 0x14d69328a)) (leaf 0x1f63ac6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23a4588a9)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1035ff260)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xd95ab354)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13766727e)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc1d7c23c)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11be3026e)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x16ced229c)) (leaf 0x7e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 20 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 34 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(bitC h 60 0 2 (by decide)),(inc h 44 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(prev h 11 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 38 5 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 5 1 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1d638c35863)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xaa13422805) (leaf 0xfc5f13e0)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd4da2342)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x10a169) (leaf 0x130e5a27a)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xbc571238)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x114621440)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x129822)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x157ea854e)) (leaf 0x2023fc708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xb0d5a2b2)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10960b264)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x12681c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x14267d284)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x120890)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13a8c4)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf3de03be)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x15587a)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 10 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(bitC h 51 0 4 (by decide)),(inc h 36 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 3 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(prev h 47 7 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 41 6 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 19 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x13225c0c817)) (.fork (leaf 0x1422444788d) (leaf 0x2b7))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf75e725a)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xce595242)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12964b494)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xb55632c4)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ce12266)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x14585a)) (leaf 0x1fe3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x202384608a1)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0xd212422809) (leaf 0x1015fb260)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xd85a9350)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x134e624c2)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc0d7a2f2)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x1378be)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xecdd23a2)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x14d8ea)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 8 5 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 34 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 1 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 23 2 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 11 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1ae34c2b853)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0x18a13424845) (leaf 0xfb5ef3dc)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xd3da0246)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13d8ca)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xbad6e238)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11361f26a)) (leaf 0x10e1d9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe75c7250)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x148860)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023fc788ef)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0x1328b4)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xdcdb224a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13f6774ec)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xc758730c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12263d272)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xf25dd3b8)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x1538f6)) (leaf 0x5a09406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 10 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 3 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 28 3 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 40 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 18 7 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1822c420831)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x18220420831) (leaf 0xf95eb25a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd1d9c244)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12c6514a0)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xb8569236)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x134838)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe45c124e)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x15069928c)) (leaf 0x1fe3ec778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1a2334648c5)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x104e02262)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x12589a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1408d0)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xc3d8023c)) (leaf 0x1ca2a452825)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11de34270)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf05d9256)) (leaf 0x37c3005f8ba16c2b84f03e)) (.fork (.fork (leaf 0x15222443885) (leaf 0x150870)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [24, 32, 88, 96] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 35 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 2 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 45 6 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 24 2 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [84, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 18 3 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x19231444885)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0x102145) (leaf 0xfddf425e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd5da4346)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13e84c)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xbdd742e6)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xb215424819) (leaf 0x115623444)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x15eeb6294)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xb2d5e2ba)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10a60d264)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xdedb636a)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145683286)) (leaf 0x1141f5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xcad8e240)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0x10aa13) (leaf 0x126645274)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf4de23c2)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x188f0a2ac)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 22 2 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 13 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 33 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 19 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1322540c815)) (.fork (leaf 0x11718d) (leaf 0x2b3))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12d8aa)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xcd593242)) (leaf 0x1722a444829)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x128e4a492)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xb45612c0)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x107151) (leaf 0x10c611266)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x14968b288)) (leaf 0x3ec3e07b8f21cc3585b076))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3344e88d)) (leaf 0x117195)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x130830)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xd7da834e)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1346614c0)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xbfd7823a)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x118e2a26c)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xec5d1254)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x165ec4298)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [92, 68, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 34 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 1 2 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩,(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(bitC h 9 1 5 (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 11 3 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 4 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xfa1b42e84d)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfadee3da)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x123816)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12de544a6)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x11c808)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13583a)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe65c5250)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1546a128e)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c237c6e8db)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x107607262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdc5b124a)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13e6754e8)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xc6585308)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12163b272)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xf1ddc256)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x15222442809) (leaf 0x17aeee2a4)) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 35 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 40 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 6 3 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x620b414825)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x1821041f831) (leaf 0xf8dea25a)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd0d9a244)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xda19431825) (leaf 0x13c8c8)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb7567236)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xba15429815) (leaf 0x10e615266)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xe35bf24e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x1468dc)) (leaf 0x10d1fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1822fc5c8b7)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x131832)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xd9dac356)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13866927e)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc2d7e23c)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x138840)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12b8a6)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x14f8ee)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 2 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 45 1 (by decide))⟩,(bitC h 60 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(prev h 11 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 38 7 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1021f43c875)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x12f82e)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xd55a3344)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13165b27a)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xbcd722e2)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x114e22442)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xe8dca252)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x14a864)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb1d5c2b6)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x109e0c264)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xde5b524c)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x143856)) (leaf 0x3e83f07c0f51e43906a074)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc9d8c240)) (leaf 0x1722c4548a7)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x125643274)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf45e13c0)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1962ac4788b) (leaf 0x1857032aa)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 36 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 16 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 13 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [83, 88, 92] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 33 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 19 4 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 69 [71, 85, 101] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x14226410819)) (.fork (leaf 0x1a625c4a893) (leaf 0x2bb))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf7de825a)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xcf597242)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x129e4c496)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xb65652c8)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10d613266)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12789e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x102a03) (leaf 0x14c69128a)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1722dc548a7)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0xd214424809) (leaf 0x1025fd260)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xd8daa352)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13f8ce)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x11e80c)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11ae2e26e)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xeddd4254)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x14e86c)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 8 7 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 34 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 1 6 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 44 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(prev h 11 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ca38c32863)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xca12422805) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd45a1340)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x13065927a)) (leaf 0x1e23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xbbd70238)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x113e2043e)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xe7dc8250)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1576a754c)) (leaf 0x2023fc788e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x119882)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x108e0a264)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xdd5b324a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x1428d4)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc8589310)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12363f272)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf35df258)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x1548f8)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 10 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 3 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 47 6 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 19 2 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xa213424845)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x12e82c)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xd259d244)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12ce524a2)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb8d6a2d2)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x110619268)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1288a0)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x14785e)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1e23a4688c9)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105603404)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xdb5af24a)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x13ae6e280)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc458123c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11ee36270)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf0dda256)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x15224444885) (leaf 0x151872)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 9 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 35 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 2 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 24 3 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 39 5 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 5 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 18 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x19a31446885)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xfedf625e)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xd65a5348)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13365f27c)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x11d88a)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x116e2626c)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xeadce252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x14621441803) (leaf 0x14b8e6)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x11a804)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xa213424811) (leaf 0x10ae0e264)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xdf5b736c)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x146685286)) (leaf 0x1181f5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xcbd90240)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x13b846)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf55e33c4)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x18c7112ae)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 7 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 19 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x204c4ba4da19b1a364460e8d8b133e26744b5896d12b2256c4a689371b3e235c47488f912122464488891301c211f43dc4d9f92b625644cf899d119e2344071847f0f71366e6cb8d9b1335365e4c68d67131d366e6cd8d951b3226244c5897312ea365c48d893b183625ac6cec9591022256a60dcc1b12a1365e4ba8973122220244894d999b2a36644904d959b2a362c4854d959b2a307447d4d959b2236544754d9b9b1a366a6c8cd8d1b2223626c6cd8d1b1e23126c6cd8d1ac2362445788b1114e22a444c888510fe1fa44404d9b9b3636446ca8d991b1630744b88c1b12a225bc4ad895911b223ac47d890b124224ec48d891d1222244c48488f911d2235c46788d101ca120c3dc4c1b9b3236346c78d911b2a30746c58c9f1836364c48f88af127223144a988d9126a23ac48d88fb121536666cc8d8b121936666cc8c1d11f936666ca8d9911d936566c88d9511b936466c88d8f118d36466c68d91116936366b08d8d113535864498d611129364e6c989409b37366c6c58c1d1b3236546c78d9112aa255c4a08c9f1272306c48f890d11fa23b446e88c71166364e45387f31151306e4a08911100e244a64fc941124e202c4944d9b9b3636546cc8d8b183a363c6c6893d127e249c4948c9f118e237447688fd121a247c4908911121623ec47588d9118a306c44d88af0156229a60dc8931836225264fcd911b1a22cc45a88a91136327c44a4d9b9b36362c60e8d991b2a363c6c88d8d1b12248c4928911121a23f447688db11ba233c46388b3116a229c44e801710fe22126cacd8f1b2a23226c7c8bd1ac622fa6cdcd8b1b36243a6c5c9011ada240a6cdcc1d1b3623fa60ec8f11aca23ca6cdcd991b3623ba6cccd991b2a237c47088cf119222f460e88be9b37366c6cc88e29b37366c6c588cc9b37366c6c788ba9b37366c6c988a49b37366c6cb88909b37304c608887c9b33362c6ca88ca9b17363c6c588b89b1f364c6c788a29b27365c6c9888e9b2f3044607887a9b2b362c6c888b69b17363c6c588a09b1f364c6c7888c9b27303c60688789b23362c6c6889e9b17363c6c5888a9b1f303460588769b1b362c6c488889b17302c60488749b13302460388729b0f2f843e68bde9afb35f45774d859afa2bb26c1cd7d15d536066be8ae89aff2b9c6bec7c515c935ee0048833001535e60048831001535de004882f001535d6002882d000d35ce002882b000d35c60028829000d35be0048815001535b60028803000d35ae00087ff000535a600087fd0005359e00087fb0005359600087f90005358e00087f50005358600087ef0005357e3e787c70fc135763e687c50fbd356e3e387cf0fb935663e287cd0fb5355e3a0800a9aab1cfc0054d538e7a002a6a8c73b0015353e39c800a9a9b1cdc0054d4b8e6a002a6a4c7330015351e398800a9a8b1c840054d438e3e002a6a0c71d001534fe38d800a9a7b1c5c0054d3b8e2a002a69cc713001534de388800a9a6b1c3c0054d3380161c340044d3180161c2c0044d2f80161c240044d2d80161c1c0044d2b80161c140044d2980161c0c0044d278d76001a692c6b9000d348e35b80069a431ad40034d1f8d66001a68ec6b1000d346e35780069a331ab40034d178d26001a68ac691000d344e34780069a231a340034d0f8d16001a686c689000d342e34380069a131a140034d078d06001a682c67f000d340e33e80069a0319ec0034cff8cf2001a67ec677000d33ee33a800699f319cc0034cf78ce2001a67ac0070cde0012679c0070cda0012678c0070cd60012677c0070cd20012676c0070cce0012675c0070cca0012674c64f0005339e326800299cb192c0014ce38a56000a670c5290005337e293800299bb14940014cdb8996002a66cc4c90015335e263800a99ab13140054cd38986002a668c4c10015333e25f800a999b129c0014ccb894a000a664c4a30005331e2508002998b107c0034cc3883a001a660c41b000d32fe20c8006997b105c0034cbb882a001a65cc413000d32de2088006996b103c0034cb38816000a658c409000532be1fb8002995b0fd40014cab87e6000a654c3f10005329e1f78002994b0f640014ca387ae000a650c3d50005327e1e98002993b0f440014c9b867a002264cc33b0011325e19c8008992b0cdc0044c93866a0022648c3230011323e1908008991b0c7c0044c8b863a0022644c31b0011321e18b8008990b0c540044c8386260022640c311001131fe187800898fb0c340044c7b80120c2c0054c7980120c240054c7785b2001263ac2d7000931ce16a800498e30b4c0024c6f85a20012636c2cf000931ae166800498d30a9c0024c67854a0012632c2a30009318e150800498c30a7c0024c5f853a001262ec2990009316e14b800498b30a540024c57800a0a4c0034c55800a0a440034c53800a0a3c0034c51800a0a340034c4f800a0a2c0034c4d800a0a240034c4b84f20002624c18d0001311e08d8008988b04640044c43822e0022620c115001130fe0898008987b04440044c3b821e002261cc0fd000130de07d8000986b01ac0024c3380d20012618c067000930be0328004985b018c0024c2b80c20012614c05f0009309e02e8004984b016c0024c238002015c0014c21800201540014c1f8086000260ec0410001306e0138000983300940004c178046) (q (ReplayFast.packedGroup 6 0x398c1a987d298871edc6218c471d1e309400d4f1f86d21f4278ec7b7184e30c400d4f0f8f7a064c2cf856909a61edc26a84d70ade334440d821704363c3c78a87d50f621d9c3b688630f9601341a78efb1e323c4c3df80931e213c6e07b87b89e33218c3e5804d069e31ac78c8d5898d71f2c78b865d0f9208a41378c6b04e93c663ea88630f963c5c1a7804d0b3e19743e4822904de1f4c3d882f10f7212d42fd85c71e12027c3df4efb90c61f2c78b87b71df60bac3e94f158e563c143e482c50fa13c067808c2d00353c4e3de859f0ad2134c2b78eff1e263c542864f178cbe0a043e44f158f6e309c618802f1b853c4e2bc85fb0fa60ea417884b50f713c463df8f0b0a8a06ac3e04f0f9da21f52786c0c70fca032a785c1db0f7d3c262e385c30f7e1f040d581da9e0f0df441a83789e0b1cbc781c3790fa13c063df8c29184a076a77fc7bd0b2615bc29c853f1dfb07ec3e04e519ca21f4a6d8c7bb025236c277dc7cb046609ba77cc2f505d20bc437a8ef78cb21f2a77ac131026a1edc779c3e10a153bc62e387a89ddf0ba41d24eed86b21f42775c7cb04fa3ba6114826e9dcf1a6c34a8d5a9dcb1ee424d883d09313b8e3dd81830316310c64a8d5c9dc303bc3dc4edf80fe01bc6ac4edd8f7e14e42e7858c9db71ebc3b34ed984a61f2276bc7b90936211c24f4ed587660872769c34b07513b463a487471abd3b3e37a86f70d8e1b4c6ad4ecd86ae0d642b44ecb83b21efa764c7510ea6357a763c7c10f7211bc24c8ca90b6d3b16232846f0fb13b0e3dc8e911ab611ac24d4e4189be3902760c7d306ae0eaa75fc4b9096a088275ec6f510d21bf275dcdab010615ca75cc7d306ae0eb275bc7b7080218041e34eb5875a209c1d54eb3824e04a409687b71d6310dc2b44e438f7e390c2c64eaf886e134c2b94ead85921f22755c7b90d9212d424a4ea39d462dea754cea316f93a9e7518b7e9d433a845e04ea58f721b0423984989d472ddc6b98b789d432ef46bc8bbe9d3f1f4c1c383aa9d3b3a446ad853d0ae539ae7358b8e9d3739ac5c84e999cd62e4a74bc1b90f7932de3dc84950932341465b8d5a9d2b35dc18c4e938b761f02748c429087a356a747c1df0f7d3a3636687d305e61f2a745cd7106aa0a6a744c7bd06ae06e2743c6630cba3a1612c87c89d070dac0d84e8188ea037c3e04e7f874a1f4a73ec47908f6356a73dc2570f9139e615d82b11ab139de15b82ad1ab139d62e385f89ce70eac3e94e71874e1f4a6e6c7c10f7e15346e64e6f89da05243df4e6d82ce0d140c24e6b971635d45c64e6987c2399e26785149ccb12ec2d185f09c4f14747134e6386520c62730c7c302160872649c7bb192632640c44e5f8332070a72ec7670eca35046a38d5e9cb71edc04181310031396636186cb1ab5395e3d387d49cab03bc729c0490f6d316e3e98c5b1ca30d541d24e4b9aee1d147254e4f8faa1e8c68f87a89c9b00bc1f387b69c97183438c4e49996a356a689cd131ab5391e3678d5a9c8b356c29e84490b15390e7118e4189d6357a71fc201041e371271ec6cf0d821bea71dc2f505e21bd471cc6550f9538de03e81b89c6b1cb432e87649c670fac2854e3185e60e92717c7bb0272060a716c7bb031238ae0b081671ab938a66d5807d0ad9389e28f81631abe35e46ae4e25837a1ef2711c7bf09be14ec2c64e198cba198c3e482af04823862710c34d0f75387e3de84d3086615a270ec7c3020617c270dc5f10f85386612d87c89c2f301460a4d6b9ad62d5a70acd6b16a9384e6b58b529c2335ac5a84c1b98362912707cc1b1485383660d8a409c17306c51f4e09983628f2703cc1b1475366e6cd89d29b3f367c4df4e059b3e26f2701cd9f137538066cf89b89bff367c4db4d979b2e26626fecd97132d37ee6cb89949bf3365c4c94df79b2e26426cccd99130d37d66cc89849b2b36544b44df39b2a259a6c8cd91126537c66c889309b5b36b448b4def9b5a24526c5cd8b120d37b66c58904983b307447b4deb983a23d26c6cd8d11cd369e6d388d49bd3369c4694d8f9b1e230a6f3cd8f118135866b088989bcb358444b4d899b12221a6f1cd891109378660388709bbf1f3c3ca4ddd8f9e1e1a6edc7cf0eed37663e787749baf1f1c30a4dd58f8e184a6e9c7cd071537463e282389b9f1f1411b4dcd8f9a06ba6e5cd010d7e356a6e4c6f50dee34044338d5a9b8f07043de4dc58bf21f0a6e1c0210f6d370629c85451b7f07743df4dbd840207726ddc2210f8536e604f807d0566032a6dbc4e309e2357a6dac7c90cb2198c3e5822904a536ce0938db18326060a6d7c7bd00fa06f26b5cb4d1ad62d3a60dca371ad228e26cccd9512da366460d4da98142028c3df8d5908aa35c46ad4d959b2236546d44d999b2a366449d4d919b5a364448c4d959b22365448e4dad9222244c6d5c0810f7210ec04387b69b5324dc4a6894f193e24c26c8cd911b1624226c8cd91183a23e26c8cd8d1b2223a26c6cda71b1a235a6d3c8cf11a236866d087b908061edc02787ba9b43014c3dd4d9b9b3e366c4e04d9f936635bc4da4d9b9b3636646ca89af133a36946cf8951127224ec493891b015224426cfcd971b3636346c88c1d1b2a362c4d78da5136226646d1898512d6367c46b88e91b4223e4484891c9b4b267c4ce880f1281368e4cf899d12e6) (ReplayFast.packedGroup 6 0x8827e8c7bd1b5610b47e881b8a0330f843db50179c82357c267850ea02b36840288494a027350c6af5011811235626decdbd0f7d403e0c387baa01b0d8c1c0500b8df2402624a84991a423a42803c2010445401640e8574a007334c6af5001870a35727ffc4d309ae1edc3dd804903093ff63de85731d5e38bc3db4ffb8f7a3b447ea853b0ae53fe66a88d5e9fef14ec2b64ff58eca3fce3948ed09fe31f546fa8f7c9c97136c7254fef997a32fc7494fed8f7e152c224859d0b153fae0808fe980fa031261fce89187e38927f3c59d1de53f9629c85729e3f1f5478f8df50f4d36960398da49fc730b46ac4fe18cb23bec7efc2290f953f7623584731ab53f6e26c8e4a9fb3048c0c28c4700393f5e3e5804d1dd53f5626a84cd1da13f4e2e687be9f9b06847e64fd182621eda7e7c5370a62088a7e6c1211e9d3f2e1e587b69beb08342ec87be9b331f4419683769bc7097413187d69b13041c25c87b89b4b04840d281c29b2f04c40e14d8f896a12e410e4da781b235626d1ce410b19364e6c989489b37366c6cfcd9f1b4636446d68d8b183a36346d38d8f1ac222b44538d97135626746f880af124d368e6d18d951b2e26ac6d289489b47365c4d68dfd1356368c4c04d939b26327c6f8894a9b27364c6b088ad1b1e369c6c68c1d1b1636b464f892c9ac335846c48de110de21b46f1887f0fc622026cbcd971b3237cc4ad89591bea25cc40889749f8f1eec5238f6314913f267e487c11f8e1f0c565820715913f263ea8acb0baa2b227e3cacb1e762b227e2cb6d1ae22dba7e1c7d31f861ee45ca82f5172d3f0e5cb8e8d17293f065db8d7717713efe5e2872f17853ef65e48d7b17953eee5fa8f1317e53e567ca87d29f732fa45f58fb79e3e1f527dac19903793ece0d081ba9f633bb41d24faf87ca134c2854fad826604846ae4fab95e2180c5794fa995fe2c04311861d0fb13e9e7a88f0a9f4b04c40c24fa38b161efa7d0c7c108f2150c7494f9f87ca1eda7cec07b0f6d3e6e6ba8d5a9f3314fc0d587be9f2f15cc3de4eb3824e3acc3de4f9597c63bb45f24f9383fa1f027c8cc331ab13e3e09f81451ab93e363b48f8b90a61dba7c4c3491ab9371e3de81b91b8e0d840ce8d589f0f0edc3e84f8593aa13b44eb4f8389d21f627a9c7bb1ea606227c0c72f0ed93dfe1e387b69efb1f5478f8f749ef70afc3e84f799b1e369a7bbc7d105860df27b3c7b900923d9a7bac7a90fa93dce1f083c69ee31ef40938f4e9edf2bc43078af29edb2bfc580823f04921f5a7b5c6010f6d3da6224844d1ab53d9e0458ee09ecb1eac3ea4f63832e14cc3e14f618faa1e9442c87aa9ebf190c3e54f398f4a1f5279dcf3b1e713d763e982dd07493d6e1ab87d29eb31ed47abc65d0de93d563e582730fda09da7a9c7bb0fd6061a7a8c5c30b8e1f040cc87be9e9f06fc3de4eb189a63ac27a6c10b1e6a39dc7a5cc6b013e031a7a4c6d70df13d1e3de80731c493d1606880d51ab13d0e0a0813d1ab93d061d487d298d73c34062880118d53cfe0cc81ab0ae53cf63de8199037d3cee10785c50f813ce62e487be9e6f01440774f35812601c40664f338d321a846ad4f3181b63a046ac4f2f8df2341c37a4f2d8856150c2b54f2b8f7203c440280f29e3f3c7c3c287be9e030d2c3dd4f198f7e06ac0ee4efb8cb2198c78bc26f0f953c563b6885f0ed13c8e16187d09e1f1ef440d82170436167c2b7856919a2135c26984d50f6e3c3c7918f150faa1ec4768876d0ece218c3e5804d069e3c5c77d8f190fa63c04114865d0f913c063e587b704de0bc43dc84b50bf6171c7808f089e5305346ae4f27893e1ee2792c04905d203ba77fc7d1013e024c6ac8355057a0df2778ce2106963bdc3b24eab9b4201240268eab0f953c8e79187b10fa93c8e79187bf1e261f543c28ed11de1310e0388c6b810a3562789cf130fa93c8e3e887b706ce3c7c1b287d51da23c8c3b3876d18d6218c0d687cb009a0d3c0c28c9918863c4e3c887d307121f02621c8630f960d3c3ea8ed10fa21ea42e3865d0f92310c3e94f238faa3b44392872f0e56357c3e48d7b0f1a3c8c3d487c10b8e06ac3e98f131dfe1f2c1a58c429dff1d0c32c876898871edc0268229030a310c6ae83531cc53c4e1c38d590572326e1aa83769e1f1ef42cf856909a61edc26a84d70ade334440d82171e1e326c78987d11dfe0d9c78f83650faa3b4463587250e56357c3e48d7b1e461f040d581fd02ea05846ae822f1cc60d4c3e94c6b9da21edc3b3876d10c61f2c026834f18d63bec6ac4eff8f7a167c2b787bf0a721f0410b853f03fa059c0ba81611dfe3c3c64d8f1304363c941d687d29e4b1f4c1d4835306aa31bc6ae83631ab13c8613887ca99371ec43ea4f139e1e1ef42cf856909aa134c26b856f19a2085c78987250e56357c3e487d119361efc0d68f1f06ca1f547688f230f8207f40ba8f209e471f542e1878b0f513c866bd87b702c235741178e6306a61f4a64dc7bd0b3e15a426987b709ae15bc10b8eff0a7214fc6138c310f8207f40b98f1d9e3a1f9c6e14f139e1e1ef40c9859f0ad213542b78cd11036085c10d8f131da21f52789c7bd0b3e15a426987b709aa135c2b787670eda218c3e5804d069e061478987bf035a1f443df836510c61f2c78b834f0f6e013432e87c9045209d464d8c431aba))) (q (q (ReplayFast.packedGroup 6 0x287460d4d9b9b36280a6fecd9b140137ce6f98dfc9b2b36547e04f799ef225126c6cd8d12893efe6c68fbe9bd32ff45ff4de590fe379260ec8811bc9361e43f8d869bdb22046c35043a0862ea26c5d04317493f167e28ba29b1b36344964d919b1a36427bccd8d1ef13eee5f88fba9f732f747dc4fbd97663ef26f7cbb11f7941065b290409b5b2d8c8204d6b969635aa703cb491ad538565a38e14a0cb2d1470a4e139686384a831cb411c25384659f8e109afb2b8c6be4d8595c236126c1cadf1b05360656e8d809aff2b6c6bf50499576412282bcab92091412e55b904aa0ab2ad4825504d9566413281dcab12099416e557905a9f932ab482d505d95564172827ca99209d416654b904ea0a32a54828504795264142829ca9120a541165479052a0bf2a3482f50619516417a6f5cdeb20c140e654390609bd72a246f58a6c9d4729c46f5cdeb14b53aa66f58a5e983728d460d4e0f9466383a753ca311c1d38365178e0c9cd728b47064e0b9456382a704ca291c153a6e74d8e089f8f28947044deb9bd63f1a74dca271bd737ac5044e99941a37ae6f589ee9f8727cc6f5cdeb13b140fe4ee8deb9bd6271a700cdeb139538164d48e049c07269c701503da07a38026ffc9a31c0137ae6f58dfea07b37ac4d24dfd930637f27e0c9811bf937ee4bf8dfa9bf325f46fd4ea19d4237e26fbc9791bf137ae6f58df69d4325ec6f5cdeb12b9364e6f589609b2336446c94df19be2364a6f5cdeb12853efe4a38deb9bd624aa7bccdeb125d35866b08f789c2f300470b4f959806385a6f2c86d1bc9361e4378de49f733ee46c38f949f7b3ef47df8ea1176a3f02820d0412079410e821903e9f8b3f147e15041a0823a62821d0431d353f167e28e6aa08341045c45043a0862e1a7e2cfc5170941068208ea6a087410c7544fc59f8a3a8a820cb6b2081410e5b490429f8b2d9c7e25049a09240e2825d04b208941368269046a0b7416c82c505da0ba3f2260dcc1b2075383e70790549c1b383482b4e0b9c16418a704ce0920c93f1e7e38a231c0d37fe4d08dfe9bef25dc6fb4d8d9b1a36b26f5cdeb1bdd36366c68d8a9bd737ac6f64d8d9b1a30726f5cdeb11ca37a44558de69bcb37946f08882a2431a943e4511f87d60fb46d580c49d9f3bb43e9500ba0161ee274ece9d0f79399e01b8e669c7b38f47674e3b85d238ea841d0830f7541ce1f590729c971ca47254fd1885e3f42816c42f205940861f590209e5b3cb43de4eef9dde1f4a77ac1271de9447602487ba9d633ac43de4f099e763c22757ceaf0f793b5676a87c29cc735dc7314e659cca1f0a736ce6d0f75446e6d084049b6b19746da51199b56110a88bc72f065d44566d58440a2270ddc3e84f079e0e1f42888c5f90f85443e6b6806ca21b35ec19f510b83fe1f02884c1f90f81441e6b7811ca20b16fc3e051038bee1f0a6b4cd690a5944062fa87c2a1ff17cc3e14d679ace12a287ec5b90f8143ee13a87caa1f306143dd50f784aa1f2287ac3770fa143ce3d187d4a1e31e843ea50ef89361ee2876c01b0f6d43ae2c387bea1d316f43e050e78ada1ef2872c5850f7d438e2c787bea1c316343df50df8b121efa86ec5710f79436e2b787bca1b3125c3dc50d78c8e1f2a86acd750d79434e6b684209b5302546d450d18c521f22867cd73055143360fb87c0a19719143e550c98c921f2a863c62f0f9143166bb8718a1870f243db4d659aca0162860c1890f7542fe10f87c2a17b062c3dd50bb83061eea85cc2230f8542de1bd87d0a16b0dfc3e850b3843a1f0a858c2210f8542be1d687d2a15b12643dc50ab892a1ee2854c49d0f71429e1e787b6a14b0f343db50a381e61ee2850c56b0f79427e2b487bca13b03d43dc509b84e61f2a84ccd710535425e13b87ca9bbb3edc6ee5095803e1eda849c0190f6d42466b2840ca11f18b43e4508d8c4e1f22845c62b0f91422631287c8a00735448014e2782de389a843c19f0a9a1efa842c7c119a633542de50838262060a840c7bb201e060c0b3816120ff320c6ae507d8f720bc4795507b8c821f2a83cc08320ef00b406250758fa20ecc766901c993b32746528510a0e739341f28f350f6d41c6049809f1ab13fce3d787651fe61da2837cd710d0141b63a5874d0fb141ae32e872b0ec9400e6a19002a0d316547208512a0cf35a40c74d619ac222b27e3cfc7149541967e38a4ca0c73f1c527506195362a7282fca9b153d417655e8abea0b72af45604fc99f922b3282ccfc9159d3f167e28b709f873f0c5cc50579f8e294282acfc714a5414e54d8aa0a0a32a6c551504f95362a92826cabd1585412e55e8ac4a0932af456350479f922b42822cfc915a5410e7e28b72a0833f145ba503f9f862e6a81ecfc317393f067e08bba9f7f3efc5e34fbd9f7a2f3281dcfc714a940e67e48ad49f773eec5fb4d9f9b3e27427cacf9517cd3ee67dc8bec9b37366c4f54e338b4238ca81bcc6918be032a733c02d0072399c3db503587760ee43ec50338f7601441a58182a0631ee417180d501e940be352872f203940b66d58437018a00ac3db502b89a61edc3dd80491c5d40a626987b69a0f1f546838d0b0f4d409e1be87d0a04b13742688d5ea0471ef46d7807d038a032a810c3e507da1edc03d80c4a03f1434667850aa03b0ddc3e8501b8a62142a787c2251e1e) (ReplayFast.packedGroup 6 0x496e3ea8d5f1da21e047ba525982ca01148074d879b0e0ef46f252578f7a04bc74b525595e2181c5795253a1ee207c73d52519dce41bc927ce471dce1bfa926cb2b165209a413087d6a4970c9c6ae52498f7a049c74b520b806e482a923c8552141491679c8d411cad490e2ca90691f2e14ec91e524186ce3c2a91fc611218948f639287291abd48ee4eb8db713a948e63e087491da2468c2a090e8a46f0d9c78852359602091457f52338cc619748ec87c8a46348247a290a2a45f16548348e41245b211428a522b8e5e487a914cfc916be36048318af716622c1458c4da988a636a2913cd87077e3792811ce9724460404062901d204639343979225a43e1efa911d1a10f7548862498ee0a43f1444427850aa43b3b8440880f8a4373c6c3fb909ca433133c26c8d5f1da21c943b652178a2a142c3948e40a42b1454429850e9acf1b646b35213858a1f22908ce4d2402142c3e48fd5241f19743b3520d87ca39343e4920b858a0312904c2e105da3562903d0852025481626a84cd1abd480e6af84cd20d1359613f8d64a38b00d48e252019c9a00b4814850aa3ff2cac1338b28a3fb41c406551fb924e114c49451f9826635728f9c47723e547763e5865523b93d1e0ce8f46a3ef1eec0249082a3eb36dc6bd8f28a2ab35fc58f8b3520ca417c58d8b3122a947ce798846d23e335cc6ad51ef88aa356a8f6c0371cf203128f5c045008e1f5a8f4cb9f0db62e828f3c0a31ab147967238e569beb37d43ea4f9b88aa3e6c6ac51e380fa3b828f0c607211146d621384391ab5334e2678cd30a36145c8da8510a3bf1f2c6f191d9103e3c8265ecd2119794776300907a9893312462282111b9a3a0c10951db9dca42b43db8da11b6147663e5909b1e2e089c6f151d7833e0664749509187fa42428eac4e10a21474e83685d11ee9378e04c80971bc641c28e8c3df07b641b28e7c7b91ab63f742138f26a39b01ec814909ea397032c3f880cca393330c87751c788ee11b46ad51c580521f5a72ac42b1ca9470e28988390a1947063db802d0452013472d51bf82c23e4a8dec7b70f7246f41fc83fd0fb146f63db87b9084e42a466090a6997f43ac65f90e0a3771ee421383f9215146e67dc8fbaa36f119c23887d8a36b0f6c3ec51b395e208ac57951b1940e05a450251af8a6a19843b251ad8452013484951ab81061eda7c1c4e51f0546a68318bad16be362a78ccf630f7537066e08f190f81469e3dc8f45213946962e18f510f82083c6df51a38a3e14746af51a189ae04d43de519f844e426269ec50b203e34f2689ce471a25467621690aaa337194c37a51999c8e1bea8cbc7b907f642a423484711ab53c2678487d4a32b30948c9cc691ab1464605c8e969ca710bc2198e530f71463e52b8f9914b146365958b29230218d43ec518b93ae050c4ea51898f6e36840288f7f0c1e1f2a723c6d31c8d461e05380a51ab13ca67378f28a30b133c26c8ed09dd31f2c0268ee8a307256c06b8958a3032cac31c8b28a2ff2c041238afea2fb02cc7858c911d1d344e37d88610ded3ba677487ca9a7b34f47684ccf99a2333c8705165a2ca1db265eccbd1a2545ee3db8fcb107e429a8bcce410a1945de6d090baa2eb1f241f18601211145ce0cd8f4ea2e31dc4768516f9da21dba8b6c72b1c6534fe3ea87430e8a357c76887671a7e3dd28b5c3651e0545a63a18d5ea2bb2e7c8ae8ba09d932f5c7648bd4a2cf368402880491efe18043e54d699b423dfa8aec6df22b940d65eb874f17a9336666b83bb19b20ee481a906d1ad145964318766a2c7195c3e551618f623b443b4515f9da23ce28aec6dd1ab5456e3e08e2721d1456659586371651455e5878b0b22522c8458e8b33165e41948aad06316c22d7c8968d8b175a37ba8a9c3671e0545462e387d4a29f368487c4d19870a33de3ea85c30f81432e83d90cb19ee34646ad514d8faa3b447ba514b998a356a8a4c075011a35626c6c367204d3a8616387d0a07b0ffc3ec505f95ea2c0a6bfcaf5160d417682e8d7e9d473a8c82f503f94de417a81cca6f20713f1e7e38a5c9f873f0c5054e9993e2282a74dc9f114213aa64e489da9bff27244f04df79bee37fa6f5cdeb1d473a8c7548e9b1d323f0e7e18e019c0240fa805cf2f20153806700903d1b263a82803d0070f8535866b08d8ca08735848214d919ac23642897cd61225d37ae6b08dea9d4735847514ea99ac23aa274dcd611d353a666b08e989f8735847e1503f9ac240fa700cd611c0140f66b0903c9d4335847504f799ac23de27dfcd611f7d364e6b08d92a26335848984df19ac237c28a3c5df0f1145162ef877ea287177c30c51418dc2111289fc7550c2d44f617d803ea2770d44143513986a200f289bc391047944d63cc8796a2671e642ee4d95871e0e326c8cd911b2944be6c88962a26336448984df19be244ba821cdf120853de67bc895e9f7f3efc4af4d8d9b1a257a898cf7912c944be7df8964a08736344b24d939b1a364a7ddcfbb17f53ee65ec8fb89f7b3ef45e94def9bde2f4a820d041208544b68208ba69b5b36b45d34d6b967235aa895cb371ad5381e59c8e06a2532cdc703512796262c92892cb11164941265898b269afb35f457e504fa09e412282cd0592091415e8279056a247416482b4de194ce29fa6f3ca671501306e50d8c1a9f83)) (q (ReplayFast.packedGroup 6 0x4a047de4ea999fa3aa26f7d2811bdd36b69638dac9b174b1c6c54fc5a58e3f127e1d25519fa3f0a977ccfd13994bb667e89ce9b3f367c4f45131a2621ef2975cc95188a3572957c4d3255d4ba61af8fb71eed3abe3de85950a723aba973c7cb08024772972c1310f754b8e1af87d0a5c336ac21b8e96a5bf1f542e385c30f7e38fc3e04dbd8b46167c2cc90270f7e01f46d781cb019536de7208db71b794b767768f131ce54b6e7238d5b0f1e395a953c7c90c024a9a96cce4d0056143296bcdf51dba438c7498d171fb94b56217859721b54b4e3dc8fdd21dd4b463dd804d1b6140ce81987d2a59f012c1788ee0a59b41c406452cb880242aa8f0c7c907ca4782964d1990fa945d63de83571e9d34fe21b84d30ae932e66d090ba9be708c430187c8a1af347486b4d9d823e04ac6ae4d9b8bfa41ba843c1a3210e1f026fecd9f1bfa27b46cd89d51032275a6c8d2551b2225d44b98d9d1be5499659d926516794b1e5c092c70f923a845c152c797021a945c1528197a238845e74d9f9b3e33f64e192231389495645492550f920fb44535255915200e44534d9b93ce366a6f9d12f1be546ce8d992550f9134066808cfd1efd48866d09220a0670d5c73f5271a36249c43e050c1a182388481987d305ea39fc1ab87d0a1831f4c1d987d0a047408c3b34dbb87ca3dfa811c79d0ded3d6e2e185faa06740cc7ad90230e5e1cac87a87d1058a1f22811cf5b20461eec0c98f631b761efc71090330fa243042ce87d3257a3bd43e5874310c61d1472091c30a261edc04592811d1143063df8e2100fa430474b92bd0f961d0c4318745250241a2860d22302624ae490f4f5b8fa60d5c3e84dbb9b7638848198f5b258938ee41190b49eb71f441ab87d2a0271d0c80991649b7701f46dd90331eb61f4471d872f0eae1cac3b190f5216a1f247db82bf058e3dd486092ba9c7738ec3e88f5b20461eec0c98f631b764b1c71090331dea3a5c0e1819d0fa64af417182ef0f9635648b28367204e0abc3e4916d1faa1f5271dcf5b1c4240cc73f4f5b9eb61f426ddc07d258e40cc81187bb03263d8c6dd8e3b1c9a1f446dc8f5b256a142c91181c3033a32e43e94e3b818a033462c907105c61f4a6ddd0331c421f447ad8e7ea58f388481990230f76064c7b192c70b46210c2d08dbb1bea38ec91c87d31cfe4af417182ef0f96218c69f91751b56022c96084cf0f6d4b069608510a2eb1f447128e97033a071c0988d59216a409c3db82b5104645d291cc72f0eae3df485a4e3b8fa20d5c3e95187924e461c49452c7a0461eec7b18e21206601f496387d31cfe4af417182ef0f9641c43a291cb01961f24352872b1c764aa48b285ed0c0236ec3db8df50402012409887d51d2e48e487c52c78fa60d5c3e852c59e2642ba734ce411cd14b0e578823115e54b0666b917aa56f1cbc95b52bf858a43d295ec7d305e239fa95dcdf51b754ae690687b6a56f484c87a52b1818a03346308c2f1ab137462fe9088a4171974927513181163a5a6f8cdf1193e44c2649c229212540ce3e983b30fa132e617182ef1ab142968528cb91efd408e81190331c42324c3e987d106ae47dc85950c189761bd28fbc7d31cfe12ec77c4e219c421f4a649c7d1216608943e983571cfe42bc35386a305e243d481387c90f961cbc194832525661d143ea875b1da21eec2d18ef51ade324c6ae50338fa60ecc3e84cc59982331474951e58faa32fc8f252ad96b6196c5ac5023a04608946fa87d31c424ab403e87bb206647dc09387cb0f6e43043a287d124160d5c7448eb90f92070c73f8f1319260794300881d188a0b8c17790e924961f047138e951ba208ec6ca8dd2a0471f4c1d987d0a0671eec0939032a55b1f44956807d0f761f4c1d98357069a08948fb87b7241a408c29892b10a164ad6395921324dd4ace7898ff0a563488c8158e96a0471f441ab83b300fa17b42f5859f20460b2c16282c31eb21f22957d2231d2d4ab685987d107661f4a955c1e5201d4aa68e580cd0f92393432e9088a54f0f9484452a584561f22951c2e305de41c279bc2f11e6d4a862a190daa53f0b146cc524b8656492a94ec6f90f363e32759c7bd025a491c759529b8df2217437d522da45a144a94cd0a1109a436a94bc1231ab94a563dd804d21054a4e0d08f4e9fb31edc7ec87baa52316bc850528f8f7e1734721c5950a72390a8b5c32522d545ce0909172a37f1f040d391bea25b2c3c5908e0723d22eac585926d163a2cac5948b3504ce41946ae8b6122fe44b2946c6f90f361dba943c7b908024a1a945c0911ab14a26397901ca4db2eac9365287a36a42aa942d17f1eda09ac6ae528382ce3e4a731c22f1cc54a063b38fd50fa949fe580882115fd42462599090a4fb2bc411a8af2a4f7020c0988e96a35739341f291ab018949e610090b0a487490c3de51a9899a3e5a896cb05225a2c646f78b31235149de4ad847512b149d65308a72a4e7275c8fa89d4a4e3281c7138a04a4df1cbc80e4e6da1f239b40b08d5c98930784624522b9d2e43d4911922aa4db47a48ab526b924e028449450e588a24392934c5ff20f5499e84083451aba058409190bc9acb00d46b252659656209459452638db212ac37c5261865235728f7d0eb197e47ba7edc7291fb53e2e69987471f163fca92fce470df149763db804d2175) (ReplayFast.packedGroup 6 0x16842ca90f5204e1efc39781d11e961f5498887af25594a5e9a087c3076a10f436591a10ee64a5c76a817d1ec6064c73f82ff0b42165487a90270f7e1cbc3ea81d10f5e4c4478692ada582392a94bc3b5097204141808303266639fc87a90270f6e0d0c1a48c89252d4cfe3e987cb0d961f0c99f87731a061f441d98659255a04a440b8d8f0f6e42cc200933320f603ac1a68e7ea55b4cfc956855f14d2154c3e587c30fa61f4432c83b31a0633ec3b986cb1ae216842ca87bf0faa3af46c484ab0966363c75f817d1ec637d410090af258a39fc6fe90e91d261ebc95a8c6d195a1bfc725916520e21b5c669906d0f6e328c1628f0ca55b1f2c3e187d3267e1f4432c83b319f64ab436587c3102e363c8d952ad8f961f0c3e9933f0fa219641d98cfb0ee610f436587d50f86468475e8d890962363c7b192ad256a06d409892b90a154ab63e186590f5e3af46c492b521663d8c725851319aa3e5a99fc7d30f864cfc1d987d0a5f333b46778ee71b3545a63a291689bfb28843e08aa90b2a25048c791b11bfa37848f48e1717561f0c97c8d9125da367c3e592ad17f21b2c6b88ad916761efc542926b230e080489190b921623afc0c881951ec6064c07f810117b627b44b986590f5e40d44fe8df91d7a392c5f78a171c0633e434d8d2d1a6635bc75392ef15e61f2458b923b14ca27944ef8d7d14f627e44fa90471426283c82a8e6b1c1236145318a6115f629dc5399127208a418481d8fc91b06360457c8af7161e2c2c5908b1d1c0e2cd48328de91f763ee4936904116562ca45af906316622c645828d7f246a3db48bf905d261609ac60f8d5d19fa04dc6f2533f887a1f2c36587c323424d0c99f906f0c1617f43db87c90262428442a85a10f7e1f44162802d0faa3c3c25c8101215618f475e533f8f961f0c9a18bf9087a35c48d08cf90d361a7c34e87d10f922c5c4a0933f14d2428442a87bf218604dc0948123005a27b478784b901fe04040848ed712e6288491b87d50f5e1f0c97c8d7110aa1efc8c38df91c064bbc9358a8517de2bcc8c787d517b6385c3e192f90f964ab459d91e9206a392c8aa8fb9264148de3df87c30a9215043e08201217205c488580df1e6241c491b515595b236449768d9f13fa27944fc8a191d4e299453d8fc11bc2411c8278d7d17561f0c27b8fcf13ae082410089df0f822a9c4fa92770b56415450a8d61140e36147358df7141e2bec5318ea91c12449c53b8e9914c241147e38a73207640e48308d8320ba416c57c8d81161e2bdc5908b0b24da381c8aa8b2b250a2ca2725c6591fe61d143a18ed1247a4592787c7c31e1e42cc06381d104023d8c3ea86591e0a1f043d791650eca15043a28ed0a18746843db840121863dfc66d87d50f5e141427f8e4b1da2459299fc69d0d3e33e421e8d71234206dc0da8131267e1edc0be8595080242bc73f87bf1efe31b41f392cca68710f436591a1213e06d409887b70802182c7bf906f07c20f9c34f8feb018a12e499953418f860ed408590b09ee7182c7b9533f8d9633b467587c30262363c3db90b302024a1a82fcb191636417c58b533d85ba0b94838533b8f8614c43d89110a45344bc6fc8e0325de1efc542926b208a358481d8df71b0637fc68b8af9141e2c247048b1d14c22cd4539906520c248a482053398fa20edc98e508ba11634248444e439c861efa99bc7b7086e0f9475b53358f8614c42cf8e1aa66710dc20090aaa66304a43db4faba4fa3eac3e5532f896a1b2437a4d399a7234dc7bf4ee39dc6321485d532d9c8e1c02995c7b9096242aa994cd4d1abd4c9e2cd85faa64b0afc3e44e4994ae421c52c4c61818a318406650e1a1c23924871505f962a49fc82f50d1a1a2216c846532380a21eea990cfbb1bd1384e0698da69c2b38548208b5f20c6384c9328b2ca63f35b46ac531d8fa20b0c87a531b9856356268bc9f513ee27b48c58ea8a1c3438468b90e2a6333a341808f2e9947422465190c6a62f064c8595315a0e239e406353138f723b8478d82ef1e893f7e3e486631d0a19647ef53119c9a031a987d0f518be42d2986cc2d2129461e89790431d02461a985c95b12b249dc79887c09d03256c7408958a613249c04a8928a60f380c97750ad8202043485653059c9a0312981d08923c24c0611a87b6a5ff2aa42d88aa6a5f747fc92681471ab941065b090411b164bea8d9cebd0fa9375e3e487cb0456375a93ed27d23661eda97ec0791ab14bee5d68deea17f12d485f4d11997a3f7468890eaa31f295c52c918f0a8a1f0297cc99f1b12267297bc54121b9437e3df90e310b2437a6cacd9504754bd61b290b49ff349147fc8f38a5e70d2c73f52f19e5227528b1c34b22c5459e02487b709a6459a702c2e7069640ca60dc46b08e63cca911cdab2446158c74b4deb8b861f5292ac5c30fa93e261a18f88a25b396485651cf9d4a1ee48da91cf0d8e42aa86bd0d70dfd4a060169071019d3d2e0168f4aa5d742f497590baa2631ef40989130a58f4b1c940912ca2ab4a049639154a4db4b1c940926ca2af4a04963915699fb33f492a8dea9c0333f492a8e009bfb37f460d4fc19bfa3f026b0d2551ac1410e92a90429ef349547bc4fbfa4aa3efa6c9d2551b2537c692a8df09bff33f46ff4d919b223812897d255225d3a8e67e92551d45410696390409f7b)))) (q (q (ReplayFast.packedGroup 6 0x1eda868d0d10f914d5615b9098a3731f441968f02a06b1f546f49035237140f61fd903ca2c738848b15353a62e1f0a9a8cc5718a2393498d4e059c0a1f4a6c4c7d51cae21ac8784ecd9d9a1f4a746ce8d1b121ee29a7d08f108a431a9a6c1a103854d2e08090b2a21f36848874cd7809a1f2a887ce8d01da42aa971ce2b21794ade95b84b525c548e67c98c77221546962e387bf0fa20d9485b8c8d2349478e58b927f16294d2639587c8a5c74b8c3e887c307661f4a95bd2b70fa61ee43e5928700fa3cdc3dd52e3a5c64adc3e593490f721eec02887b9250e1f4c95e882723c54c8e9918ee09c671bac3b35349a50e4d2478c84b521653aae75587d298bf317c3e94f6b9c424b129a4d2b70f9615942af92e3096a4d22755c34b18bf0b9c73f4d978fa64b7441392c4a6934a1c3e887d30f760d2c9908e7f05be0bac2589349256a0acc162850b1ab21f241f28e4d00e6365a8c4d2870bce31666fa90b0a50b31bc977928518b20312619c7d1055636327b3c2c5216d4b7e30787b6a56f4a1c3e885670aca157c3e992b707661f0c3ea84bb109612d43dc807d25be1eec7708f67213a1edc2988c33057a3a2c906918898671f0c6e285c30f82454461987bea5bf1f541d987c307320bbc29887c31b8a4b7c2e385c31ea21efc3e08efd186736e47a252b78ace159497192b71cfe30cc971855f0ab215942b392b7258a42bc73f8c5f18da1f449439349057a0acc1628d590f9201cc32a86a51d5642cc78c8f6b0f753aae971855f0ab215942b387d30fa24adc9628e7f215e31b462f9349058a1f2435282bd05661eec3e486551ab201cc9438eab1ed71cac28592a71c9a365e3db92b11b2d3aae25a87b9250e178c7558f6b0f6e48348b35349a50e43d48138c690e5e4d1a62fcc6d0fa64a1c25d87c3216642c478c8df51866317c9a487ba98bf4a1c25d90b31e321f4462f90b50e5e208c71987c898bf12c43dc82ef09761f0c94390b11bea31b47db8c5f1ab201dc7b580e924720f8422b87b71f4607440e3910f002a070a91cc7d50f8642c46fa90b31e32142c28a87bb0cb201248bd923919ae3fca634ce4d262231a461280c4a6934a1c3e890f5204e1cbc7db8ef5268e0f8422b87b71f46071c1b381c325fb023c97e53478a164d1678c8531216531a67269311018a31a480852b79c424b8c3dd8659256e1f0c0868e210fa6196495b87d11daa3c6495a8ef10f5e1f5295bc7d1109614c483592b70ec94a16977931a9ed73c6c3dc93131ab2034c7494c338fa61eec0939321097612d461987b91b424a1c03e82e305de3dac95881c2a6431f0c086931698671f4c3e884bb096a1ee4943807d05c60bbc78d81c31866356481bd0370566409a7b5c0371ed61f22755cf191d55455665e8e56a5cb4b943df4e77a46e022403990711cee031a67bc38719ed48de06280cd012639da7b5ce4d00563dac7bf52e588aa3e8a755ceab25ca42ea861cc752135467e15d808905d6467a787c48b1dc13bbe3e983b51ddd458e8b18764983f0d2c3e5531b819a318498d4e79a59e1f2a79acf351cf14bbe0158e4d0a15380e3dc8e8d25a548ce32c92329b3f367c4ff52ed9b3e27f26c8cd9125d9461e493892924d636a43df52b98da21b543ec5193835606648504d8985ea1f4a943c1030f7212dc08687c2a4731d8491c5267809a499a96dd2db0fa9404e3a29012a46348c43dc4e6d9cda1eea7f5c3b30fa53ace0938eb2a34b171c8d24dbb9fca1ef2999d3330f7138de71b87bca63312e498c52cfa59e1ee296ad2d50f7946ae1f591aaa2e745cc3de5201806e480292cd2590f753f367e687bca41b0f84906529fa53e1f428c4c0492311486e90d87b8a29f46848a75177a34245da913d2270f6d4d0e3db842d26854cfe99f87d09ee731b4857533f8fa61f2c3658d7119da33ac3e191a1267e1ef409887b7080246d43058f7f1ee636ec1f387c9058a3fac32c907b250e36248c9528799da33ac9435193869a0d5c3e183b3018e031461290331d7231b48c94cd387060eba8c9d193204d32b664c90ae9ddb3e647c94f638c124312956c3671ab136ee6768ceb0f6e10048da8dba9feb21ac7fa52f990d61daa7b9c7b708023dca9a1c3e120eb1edc2008f7ea6831dac4358764a67f1f4c3e587c3267e4d0483a8cfb268541d63e587d3267e1f0c365843d26821f441da91a120ea4be43b992ad02164cdc1618e61204e4a240be8f631eba142c71983ed18d631a478652ad902e398283ac7cb0fa64cfc3e186cb087a4d043e88659076a35c48d087c9057e41d43db84010c1641ec7bf906f069a34d43b98e7f1eba0c041f083e72162409c06387d51f6e41c43d792aca0eb1f2c3e186cb0fa610f499f93410fa21f2415f83b5234204c409b8129024641d41928d5d1af60d0c77687c126863e5c76687710a8242bc73f8d5f060242c481387d50e9236de3d792b29ddb0d0c6bd872f0f860ed41c28f41215e0c04776836d1daa41bc8738f630c123e646db8512a0eb1f2c8d087d3267e4d0421e87d120ea1f22956cdf51c46392c76888530ede4acc1a690aea0eb0afc83a87c2a52f0e1485753418fa24d043e183b5087a1b2c8d0929725f21f2495683571cc23d8c2ca87bf04021f543e087af1c9637f62a090a0a55b1f0c08582bf0f864d041da91a11daa05f47b181931eba) (q (ReplayFast.packedGroup 6 0x4f1c6c08fc920c23a8c9358a82992700b4649540b856647f2a04c6972331501e3518f56a80b1f2c59e924d2081500e3918766a11b37e496150c7a18e20ec8464dfba08637ea8a2d145088d50062449100a7ff1f4c3e883b30f6a1f0a9fed061141e4f2c5394f9b924e24a40518f9aa5070e1494153fba50e040488152e39b3a4b8a9fcc75f1e714fde77082ed05c23c6c9f591fca7eb472c04991eca7572cd49d553f381960dbc78553f189124fc2847cf3b0b863c2c0d487c0a1af180486b908f1a1e356a64dc7d127d6326c7a253f1885210f424893ef9c8e4a6a991c2f126454fb67a88f9921b94fae15982bd1e894d6e9ad802b057a4c6a6e4cdc90ded3e6e493892923f64c247cd53e79bee4f9a9f4ce211cfd30b66169362a12f425c82e53e7a0ba3aa484bd097207137ee6fc8dfb12ea4ee693b8d60a0c7418c9dc53e59bee3aa26e5c0311b6947c623d91f11c253a2e1198e8a9ddb3bb43e053dfa7be1eec3e98dcb0f9636ac21781011e6d4f8e86e850b0a2a335491e53e19ce220dc7a053df8f8612ec3e187b526694f7625d8f5aa09b41349e653d7a78e2c2c9eb4f5b8f663d6a9edd109188a3bf29eccd81278e2c2c9e953d796464f4a9eac7b71bda3074006800f0fad4f4e6bf8b1f20be385659a8e14a7474e8c3db4e159ad638529e2cd771ab9384670893c4a7a3283c74d8a07140a3aa428f923aa79f40ec9e6cd83277949f650391a314093ea63e48b151f522c7493e53cb9c124f22914d03b1f92360c6c093bd24514bde26692f69bc336049e3538982764e22914d3c720814e869d08958a12f3a647e353079c8243829b1d3630f6d49d67db8f049ca734747af4dcb9b96394c3dd4fab9f5649d282fcfab20bd4b0e9619306a31f463c9618fab212e48a2963d097258d49b684b926c99fb463c9618cfc9c034b0c7004df7a58637da6bfcfab1afd3a8e8c792c31d4536b684b8dac9f874b0c7e14d7d9f5635f27e3d18f1f8d3f067e0918f1bc1379e8c78fc11bcd4f268c78a60a78f3eac57b53c5a12e2d726cfcd9f142d36466c889e4a787367c50c53c1a31e298a9dfd18f14c94ef67d58af8a7773eac57d53b9a12e2d7a9dbd09716c14ec66c889e29b97372c9d8842f1b561f4c1748ee1020a1f0c3d887d4a76b3b3c1ab90dc9b97372c72987ba9e3b2f6c81a4dcba76236ac21787d305d23b840828dab085e3b849439334a7634ec472987baa5db2c745828b3525d94ec69d887af0fa94ec66d5842f27623b849438435084a372c3ea53b385724eca80fc765203e404c28653b1a7621ebc3ea4e3b9c76409a9d8ce8d0cb210d421293b10fa94e864ad918327413a561a98329045e0d2409b8e949bb73b3c6ed4c318f6e30c478e53b3845a3a2a6e5c65924be372c34b8d129a3f1be47978d1f1ab5495692a8e2b0f814ec6723925f08b61bfa9bece73190a3d0292fc7af24bd4e9e9d38dc2a2af1f542e687831b1140460399010a083425c5878b0b16462ccc8328d6b2082455c5af91e326f94ebe64792529c9f393c6ad53ad833236ba7d3c3671b72027c94390ff1e763e9a9d5cbab23d238527b7c927101a24a2978d2f113ad49f658292ed9632385684b8e149c9312d43da85fa9c2b2cc470a4da39b461efa6d3cd931ac237944ad8959261630c46d387b8a4a7494c3e44fc19b3e28847e04d9f9b22367c4f18e490f7e4bb48c589ec9c9336446cf8f8513c5463e8c78e490f793eae7d587c924fa3dbc3e54dc98da637229d4c27b05061f5a6c8cd912587267c943899ca4eb425c3de918f14d2283c7068a6314ee411481d8d8315f2455c57b8d811f923a648308e0b24e93dbe7b792c30f6d4e9e6188d58a5ab1ef429c92d4a35b46b43db4d4d9c82400c6a6876a9e4b1ee403d8f24a66f1edc2699336a74b1f0429c8fdd1d254e8e60e80131bd94e8623d87c0a73f39ac706939d943e46c4507527f961e2c845918b1524fe2c229c9c4f327254e6e78c8766a73315fc2bc8d88a287450c20352f3a5e61f4a8f5c34b25794c0630393009ee31ef40cc8f7098973d5c3e4509796b6198c5ac4c398a2633547cb4c739f6e3c0a62ecc5d20e2031a9c2c7d3076a4e143de86ed0de6042c3dd86590f960b9c1a58eab1e823b3c32e86630f923ba43db8c7309a63ac484f87b91b563cda639c3b50f960b9c08582c1060e31cc2cf90b098e731cc78987cb06963c7c61c8f030b3e16542d090b30f7e064477f80c70052092c78b9097189647aa9cbd3790f6d4e561969380a72715f487353918caa1f229c7d37303854e368f5909aa7170d046ae5389824a35729c3ce2125894e169c287d10cb21f2c70287baa70b0ed43e953838a6216642fd4c1f8802307c3dd53818cba1f229bfcfb70e5e42d272ac7b91b5639528d0d1a10f754d963dc90ab26ca3b5a8cfc361233d495e3de808324ad4df65829063163e2cba6a2c6570ed642346a29168a6f71cbc87a53798f7201ec7705279a4f21f0a756c6a51d5946560629195018d4dde3e882c523714dd60e880caa6e70d5c3e85371870e3d029b7c2df1e814db632c86f4a6d73c643b253698686353e1c28f409aa335446a790e89b3739646cd4d559aaa44129b3c2c120f14d963658fdca6c7370c3f390eca6c34a1c0858e1aa6bf17ec8818f1904494d7678c90bca6b700ac0625359820238729abc4370056) (ReplayFast.packedGroup 6 0x499478c92090f963e9c25d87c3256a39927d3cf19250e1ef43e987d106ae499403e8e971c4a05ec81b8f91096a1f0c95a8e649f233b8478d82e305de3e4281bd0370fa148263dd92bb8fa60d2c93287bd0fa20d5c17883af1e260144943807d1c4a3cdc90e80f9210e12d40f78e9325761f0a6dcd287097642ca8f3ce8d1cfd4036157900c9f6b3ed43de5309924e24a498491e69ecf3e0c2894e658cb243043b2505f9d1a0bc47af4c7798ee3d026bfcd7f20bd4f064f68a0f1d364bb497893e4a58f1f549638f1c9f7b064c7de4e0f8e5e43d27dec101044945e691e9178a2431f247db8e3a9d433a8489051118f7a04cc1ad8e969f671ef40908fb29bf30af41ae90269927324c3db53b79d5a4e4437592a6a4cb499429893b70f7e37e49ff85992222171c3ea4dad9b5a3ef26f7cdad1bdd367e6cf8e0ea7874f0c7074ea79b3e3a9a9dfd3c31d4d36466c889fa9bff36444fc53b1a76227e26fbcdf71bfd383e70793be9d4f3a9c9df4e0d9c1a4f02735ce6b278138de3dc8e1321394b5e96b87c09a8b35143e4535fa6be42c2933d2670f75423e84787bea72715dc9c94d9b99d6366a7f2cfe50f794e461619390a5ef4bdc3de4daf86861eea766cecd0f7939562148e54a6d34da43e94c318cc60a12881d1030f854f869f087d29c7738ec3e84c27984e30c29a8cc2726a14dee767937aa69f4d3c3e44d979d9e365a7a3cf470f793cde79b87b89f633a347d84f6b9d9e3daa9dbcdf924ca4ffc9db87d30fa220dc3ea84b51b5e440a9dbd2650a621ef403e8df90f764ffc65a87d10fa620dc74487d5276e36bc71b91a10f6e440c94384bd095a39949068f669ccb1eec02887bd1cca01f46dc8ee105c20bb490491fd06e23d1a976ca0702de281291ac7c9162e48d497653f794e627d49fb53f38d2e1a746ad4e65a4ca14c473253ed8e5213642854e659bf24ffc7324cd999b245ea6fcc7d307661f42932c7c30fa20ecc3e953158a0214243b253f5964249fc58b4f678f96392c8bd83b907764b0466c906d0e5e1cac36b90f30f923edc7b353bb8cb24f5c7c6515f9c8e457a6d7c7bd1ea236ba71bce370f794ede3de813101163a5a655d0c9195641ea832d065276d36166c293ba9f7f42ec1a492ea9c2b2c6470a4d879b0e1eda78ad1ff20813f962cb8fe49bbb377478a4c9fa7ca3a627bccf79193e3efa99dd33b2775490604f9240a3db47b401b93f500de4c526b5c07f20e1381e7038d6b24ca2cca71fcda11e2d47b66278c5100fe47b2991d1fb1ab6249c22a89289bbb19743938764a28f451c6ee53f7941e4f2a78aced11e294f5e3cf86f89ceb1f0c2c98e749b032c3c6c0904927ad4eb68ac9186a8071974a015401a7d63c6a87fc6bf0d8a356a65accb50fa20ecc3e94ff9a1d242147fc4cb58f8614c465a93df0f7a1f0c3ea85a30fa236ac87f8e25106e1f4a910ce8d244143fe9ff87c31ea212ec87f533ba0aa36129fed3fd1f9138de0938e36a03304c480c4cb58fa232d41d987d2a7cf35849f34cb58f8632d43df85990faa171c99d4cb5996a1f443de93ff28024eb441b87d2a20744044289102996b4ffc65a9287266932d63ea93ff196a1efc3e185c70b3e14c46e2540b989a502a65acdab0fa232d43ea93ff28021eec9fb87cb0fa61f0c2988e4b099a35bc81888370b3e4c8c6e28e3f1bf2171c9f685c314d24fcc7d381c320e24c4c0bb8133057a3e4c8d29000a6471f0c3ea93ff280236ac767932319761ef49d68e250f7e3d442cc93fa99774c8c94393ff26694c8e76787c30faa4ffca008dab2646122465a87bd275a38943df8f510b32440a65ac48927fe4cd26ecc15521754516397815b20354fde02893f6a647341476787c30fa21f549ff94011b561f4c29893230f7a45146ec93ad19ea32d465d877b0efa389491187bf227e45047a88599222a43847d1920d09be3edc72587cb05e24b3c90d8ee103de4fac6d093e1216e42947108e351a76375a991c7d31b5615742b38a69264637e656b8fc10f861f549ff87d10fa614c46e285c31552171c54291231afa50048c1912f12ea37e49618d9112821efc9358d611bee37fc4fd93c31a2e285470793bf273e4f0453e904720aa36149dd8a77208a40ec6c193bd161e41241d891e917f22fbc7ca8bdb206a2eac6d587cb1c961eec6968d33236248ec5078ea91c164f2453990611f9236049e38b0b16464f4c82e903914423f1a754c975230625046b08df71d5246c474c8fc313da489c015804918c24c4a8a2cd05228a37626fdcd071ab54e4675682c527221bfaa00c7d328021f0c1d987d0a8031f4ca0083b30fa150062988bdb0f821f542e187bb0fa62fe47ca8aa7128236ac56b94011b8a44044ba85990b3e4a1c3e88bef0f7e2a143de8a6b1d123cdc1d8926b1f82049c09881330f9640d45d58dfb224627b472591e9258635f46968d33244e364491d92711b2627e44ef8d9f1bee284c4fa8ea927a2383c74c8e0d277e382c9e08a7b279229dc8238a73208a4154830903b1b0a3f246c193bb1b024ef49e38b0f1616412459193d320ba40e45108fc6a28b451488c540d9c961f2a751c72b07ca487a704cd9f1d4e4efc9d8912f1bf24b0c4ef89fb142639ac9e08a7d12823de46fb8ea913ee283c70493c914f2414482a8d8527763a647e38a7520a640ec6c193bd2082))) (q (q (ReplayFast.packedGroup 6 0x33cc21192d29edf3dbc6b05401a202215c70d53f5961e4fd273ace2b009a43e29e8c2dd1d3d4036192900ca2f3133426a91789a5f14c42cc9216a57f1f4419692be9a531f546948d2f1a621ebc92d4c9b8f6a326c9e8872f0fa614c477887ba99371ed489887d519361efc2988e7499371f443e993d119361f543dd834b0f9619641d08837072e0ec4a0091311b8a1f4c1a587cb06860d243e88f3b0b8646fc6ae8365216e3a849f5932f221205e47954c9ba262326c3df8dc50b8e1f5264dd4010fa21f4c8a98c9b27a244c42cf8dc51e7640c48898ecf26e60e8c1cd8c8527b6442477e8c951f3235749da90db06ca210478187b70f763a8416282c300920d2c3e48f2b0f96197499751138fa2444c16287c90a624f44710906aa8031ed43e09131206237128d3c0bd1e0537162cf85311b8940c62e187d4a2a71f441599152a7a31ed49e8518389764002869c54321a54f469e885312262167c6e2508f8f7e0dbc15982bd20e2423c6ac53d18a624f442e387d4a7a344c42cf87b527a21eec3e087d323061efc3e883551d9e4d6470d84bb096a1f4c8e69031281647f48d38e8d2801460e898859f15ae4f445548a8514421eec3e091b11d4e460c89787b51c3612d44ba908d0f7e49ac25d89411ac237dc6c88a131cd629f482390551b0a12f425693591bce448c6be8f3b17de1f445fc87d322623ffc8c593e513ee283c9e58a79208a40ec9e68b0f2092446465a83b117561f5478e91e90b9639e49ad8cbb1e7e1edc95b924114d23e5c8a08a730f962cec8308e4b1f92336c6f0917b20820f6c8c65119897612d43da87d10fa639fc95e8e8d05c60bbc3e5911926b64edc3db4fff8f761efc9e887c10f6a4d6470d84bb096a2b5c5548a85144246c47539183225e25d4846926b128235846fb8d91142639ac53e904720aa361425e84ad1bce448c6be8f3b17de1f445fc87d3226227b44fa8a0f279629e4822903b279a2c3c8248fff196a0ec45d587d51e3a47a42e58e791e7e49048a087cb1676392c6968d3324764f9474c8fc714ea41847e48de1161649fc8208b2327a60b148c6905d09c240e47338fe914d139e63e9913109a613343db8e4b00f639e27ffc7d10fa639fc85782e325460bbc7ff9119228a484a88cc7d1204e0d9c9115145a262451439587b725de01ec0664fffa262134c8158fff0f6e05cc0f9807b1e354f462e187d49e533ca46e04d6b818a35ac0634fc39f6e3622787cda11e1d4f1e3cf8766a7930f8401987b6a81b0d2ca064ff7899a3fda727c7d50a7614f47688e4e9c174adc2ba4ea99d9e4dcc84f53bda6e6436a680cb091bde2c746804d83941e4f944fb525586ca49529cfc08d27654c9e25d9151264d345e3959162a58706a477e4dd79c8e3b9c37b50a5a342134c649514180a245026fec57b150548c66d5807d213d435e1c38edea0ef0b1483b5401a2623a8416182c528021f246d0804900a2459c3db87cb087e435a8e6d1311b5601f48e6534d824a4d3286bd3910caa483421590d6a2cf44c40248f9f22cd327e32886f8a07f418481f8a851f8e3e1464f51a98a8246a2a01c749280545068a09230a04b40946fe521b8cb21be288acd791c55450603f82ed1dc148c69188f4500de3c6a89fc123026e35728afc7d50a82150c8af4c39899a30e2911cedf23f94fee27e8fd50ed9452e6f78d01965e2eb48318d8a9cef393473b50a7a14e34048a54cbba262427c2ba807d024e421c0e15241a4821efa800d4070f914d6e88e807b1e363b84637935a9c8b39143df4e65805a36d27d3c4e907b64852863d0c70f9145162cf84d307ca48228f3c7c90e56014402487cb23ce1eda942cf1b250a3b826dccf990f81387629c90da9cd3167473491789de7168c77952098e56406a8c0d0f51912409a845c7c90f9618041f292a72116432a6abcd5721d149fe3e4927f1c0e2c545859041163a460459a8fa8a3cf195c95353258e564c947074e37890a38da70bcea30f6d4b1e9638e169e3b3c7470b5035a06a385a7cad0351c2d37a66f48e16a02f1d1c3a49016a78b4f148d14e179c2e4ffc7ca53c394264f0a888c9df1b214aee1629078a6973a0c1c95131a2621ebc3ea5265986a4d8a898c7bd00fa44c478c853124ca4d2c3e152ad833a4ab2898c7bb22621f4c95d911122621ef43e987d106ae4aec397926510461f248b18e7ea2231f4488887bd06ae30fc9329027191235741a18e7ea2631ef43e987d106ae3a5c8d08e2522621edc95d872f23ce48249328e8d05e20b8c17482ef0f9638747f387bf033a19646ac86f51b723a848134e1d8fa249943de8e1d1ab2067461787bf243e0f9472687c9058a032270ec7d1056640dc813810106ce1f0c70e85990f7d36f61f5872b243d4aee3de87bb00fa4aea669c34319a54aee93292bb1e3214c485981010f854aee3de87d30fa20d5c74b91a1222230fc71291310f6e482493290f51d423be498790b523ce3a841ab82c5057a1f24751865d0e561efc953819d06ca1f2c95d8d58a3cf1ef403e87bd0fa61f441ab92490f754aee6ae834119a536e63e8930f06ce1cbc7f387bea41349943de87d30fa20d5c3dd92091b724aec3e5807d1d2e4a1c81b90b3096a38947c8818123ce44c43db920d23424edc87a8dbd228a3fa29dbc2c526924eda904c7bb250e1ef43e987d106ae) (ReplayFast.packedGroup 6 0x1f243038dce98e30b6c6384e6382e2398a881c049220533166778cc4a7f713ec9fd5313a6261ee28bcd179242d38de6d58e369f233e443dc4fbf9f7e1eea7bbcf770fa1325664a87d2a8071ebca0151a9a3521ef27fbcff70f794fc69f891309b3733bc6cd518d9d421aa2714ce29226147c623c91f09e1f4a1c787540b9d9e4b12629cc53281540ae8159130a08340ac8984c9b99361f0a9d0ccf1274145ee3dd8c6f09a61eda721c7d1058a40726a0c4d5240a35047214cdb9bea170c85c53c582de4f128a0c2c3204132ee0148099018d321e3de91c30a261edc8d08c86a7434e849c687b8996b134c65a4e639c5605d473153df885e4f7a851c325065238aa9efd3df0f713d163e887bb07663a541a5916b1cd9360e8229053150a29cc7c28d83279539e673c8ebc98433a9c6f38df71b22284c7358a7d20ae35f44fa8a0f279629e482890551b0a449c9fb8a731f92414c6f0903b279a2c2ca0293ff18423db470a5149a6e6439a989d313011a45247a282e321454d6e03d90769cf31a7492f4d8195521f048d88ea714f644bc8468dff142639ac53b905120aa36144a08de720ae35f43df8a8524d64bc48228d6120764fdc9f293cd1f92425c6c04c9f8dae327a65ac59d07c248529fbcdf727ee40fa7a4c6531e914fa63e48b17258d321e0418e969dfb1edc734c3e10b3a4fb473452618fa243d47e69260a0bb4ffc58b91b11d4e379c53d90571afa449c3e4905d1c2a4f947b68d6112b603744ac4c6f8f960d2c7744fa59f4a1f2a739c5111086144a8b5d16b0fa14d0e3db84d90c1a4d0a6c3c7bd085e46a29e2c163278941769ff93d31c2a417481c8fc71d32281c502816d02be3db26aacd551d25440e6d0804d225a1f2a63ec4370f7937f66fe8a849c7f3c9c76b8e3e9b5f36bc4ad502da05a427a7d6ce8d1cfd469681887bca11f1f4c9b992f2983f307c6d090ba9e773e144f69234a2031d2c7c152eda5da1eea78ac7cb167a3c529dcd37314d14e364ad91c712b131c617b8c7105f24e327b8cf710b3e1ef274dd043211a277c4fa8a0f1d3646c49f293b90f8138565868b0516423852a00c2332133021484c53ff963e2c748f18b04a1a71ef43dc929b0d9e391c3698e9123924282738cf2f25a54f6e36393da987f1ee487786c727b14bd63c78e92a4971f4492592f51ab93dc642887d120623dc474687d30f7630fc3dc86c90f960d2c73890d30faa4ffc25a8ead280244043df8f3b0b863d4468c8cf724821f0484790111cbe46947d64f71a1a64ffc61f87b9096a3ab44288f712202170c3ea4f718fa6168c2cf87bb0f821f4481885990f7e066471280891e7a04c40998f7113da49ac542894114d6434c9ff8c7d187e1ee425a8bef1d5a2b5c3ea910318f64bc46c38bf91e39361e5548a210f761f048d88973208642346ff8a131cd629dc822903b279a277c4fa8a0f279629cc8308fc91bc22c2c8f48ea714f6411c82a8d851bce448c6be8b0f20924fd45d587b9246a4f4c94d8f57212e1b3c77393e51b0e364a881c7d121a63ab42cc87bb0f82167c81887bf187e066479e81331f9a4ffc3dc84b51aba4a0c79d9102a7b71a6c7ab50d38b321efc3ea859f0f6a1f448188d8d187e1ee425a8ead0fa6434c79d85e10b863d449ed901119ee39cc6378efca1a71ed461f87b9096a3ab48814e3585be0eba61fcc9b1d5b17bc2f585ed0b3e1ef42cc87d118fa1ef43e8903122621ee47568e8d0d921f4c3e583b325e61eea756c7bd0fa240c43df91310f721f4c1d98d8d1d5a3a5c6d58083202242ac3db87bb08021f2c16f92f29d5b1efc3de87d120621f4c1d98d8d1d5a0d943ea8c3f20221eec71a8fac987f1ef43e890310fa60ecc6c68f4722623ed461f87c121a6356471a8d5d190e3dce7b990329c6b1f4c1c190af06861eea869c7d30f7235c4869846b1c8e497c94d86590f92467c3e550d39dca1edc09887ba9b1b1f441598d8c9d5b1f4485a90271c763ab43e44fef9d1a3c4c739538b868e4e2a662c7c1198a3fbc8694ead85863ab41b983751eae38d474693e8a23310a4816843d0216497a869cfdd21a54cc69988cb8a29700ac094815c9f733ee4595914aa46f36ac21792369fff41cc6ac533188024cc43dd4f9990d61f529ecc7b91ab61b0496950978f822aa48d89096a0b7417482d93d8a65f196499753e78f9609f49f34c9585ce3b4a896d12d0f714a0e94187c0a7cf1f2c1738ee8a46b410c8468dff142639ac53b904520764f344ef89f5141e4f2c53990611f9237845858ea714f6411c82a8d851f82415c6be8b0f20924fd4703923527a64c2c9f3512d9fba44b2889d2fd1d2d36be8f9895899cf1cbc7c08ce70ec94c766238dc29eef0edc87a4c7d858631f48188f770b4616642cf87bf0faa4c7481383b10fa53dde3e98f7720620ec416e90110b3230cc3df4f779eee0ec43e9531d9c4a3d440e580cb250e042c8814f77a0623ddc3dd8121263a1f4c6d78e7ea63b40c47bb931d1aba444c2cc87bea7b744047a88e24a63b320c98e4c7d8f621f527bbcf770f75334e8188f5103853dde3e98f770b321efa7bbc59f20623a247a7917301120ec488990311eee4c7495682dd19a6357463e8e7ea22740c41b28f76a0630d5c3e952e5a5ca032a85bc3b7021608927d2c7bb009a3e928cec7b9080246726e2c7b919de)) (q (ReplayFast.packedGroup 6 0x3d6c8198c6d1d713c967ea87d4a02f1f4c80b87b92262134c3db8f2500f6012477087b51d1a4a8c17782e31e1a4a0425d9000a02f1ed475684b526be170c3ea4f3d8fa602b499e90712766394468b87c8a2c31f0475687bf281e170472487b89eb71ef48088e88a3eb47d474751a5a7be46947e8527f8e5619743b252d98326468410d821704323ab478c87d30fa21f543d892d924fe42bc73f8f5b22c21ef47448f3d0f7e020c95a87b70ece20e426c90169eb70e1c8d08ead0cba3bdc3e487b91eb6218c3e582eb1c92171c3df8f3d09a61edc74a804d21f239b40f59255201a3c2c6ac8c2518593d6e77b87b90f62468475686590f9639242e387bf1e7a134c7ea87b71f023a5402690b524aa43e293fcf190432086c3e887d525b21ec43e991a1042e3ab481887bd09a613348b0865d0f92392c33187b706a60d543d887cb1dd20134114839d05be43e4736927f21464d7c7ad8e190b8e35643df8c272585458626987b71faa133426a87b123423ab48b087670e561c943e491690f96013493f935f0b8e1efc1628f44a5b31f4c710834b0f964b6481887bd0cb213542669160a5b31f4c3d892b51de1499661492649a8f351c3b24d519c9a05649a3531380924c4a8a4cecf2291394e3e590ff1ab6394c37c540fa81e040464d540fa2621efc2ca940f0f7541de83b87b6a73f0bbc9cf540f8f7e1f04a0791311aa24f7c64d92d90fa231648478ecf0a72382c95a9353268e11641f591211f4538a66d08fbe9aa31efc3e0940f25b2423c6a88ecf0fa2326c89885391c5240dc3e98c5923d61f2c32c92b51aaa48846828da31aa636847878f1b05de0b8c6ac935118564d1c8e58fe90f6a1f24298906a9b471efc3e08c9b25b21f4c62c908f1d9e47ac3e591310a7238843a187451ed639fc6d18e9305de3edc70990271c763c6c75091e6a4431f4476792b51c521f2c32c91311d1a3ec47f792211caa3b8484e8e211d26012470987b7057a35346cc908a9a0b4b643e9908f1d9e47ac3e887cb0cb21efc3e08c9b18b235546829037281e44c429c8eef1aa636847708f1b05d20bbc1718e131ab23a4c6b693511a3e4d1c3da8fe89ddf1efc3e08c9b25b231648478ecf23d61f2c32c91310a7238843a187451ed63bbc7208da31d26438c7db8cbd204e3a8437e4d539a0a1efc83d8f5f1a76354c72090e11a4634947494d539aa6355a6aacd050fa644c43df87c10a72123c24884851aaa3a4c96e8f6b20be41ec6918d3b260d354676787d1193644c429c8e29206e382c6a893830f6e44c429c8e2920ee1f2462c91eb0f96196495a9353268e40848a08ea10d9246ca6a8d1310a723e5c71487d327061edc02481311aa14e0e89885391c1638a462c92b51a9a4d4e9a987b5270538a66d5807d1f2d423ea0791310f7e1f0429c908f21b94a166a687b700924a12847c7bf0f82503c96c908f0fa61f44898853926e638a490e9037193615d462c8c2f1d823c4c74984851c6e42746b88df9057a39f47db92e4985f1f043e98c5922624dcc3e586590a723a3417782e31ab230bc7c88437091e12143db8e93026241dc9c381c30f9241ec61a860321d93e463e9913126e61f0429c8f1b1f22034c9a881c31aaa3a4c09392c51a5e05f48a24c2f9b4201243db8c2f0386049c95a8d4c985f1f2c61792b12396032c72687c91d42477430090c10ec2422290ed131281e1efc3e0853922f535467c881c2a11f44c429c908f21b935369069346a3d747ac3e9508f8fa60bc48474e0b9c163e5a96ccc9b0fa60ecc3e84c619e3241aa76ed3810dfd45ee2cb93df0ae93f969ef8fe4a28b1f0c08090b2a81f503c3e98c9b07661f4291dcd2d1a6648ea9ffcb0b27fd503e89884d30f6e503c03d8c9b02021eec02491450e56135442687d322f61f043df91a118b23b7417182ef18c239349a2802b0f8214e496c91791a9a3542630cdc318c23f8c0664edd8f7e1f043dd8c9b281e040462c91451dba3c4c89884d30f6e01ec024872b09aa45ec29c91a1243a4df47a08d55220a38846a08e2726ba1daa76ed13109a61edc03d810100921cac3e9917b0f821efc29c8edd26f24b3c78d82ef0f9631647498fa108f647c47098ee70bfa3184909ce4d005a422276ed13109a61edc03d81010e5621343e9917b0f821efc29c8edd1d1a0ba417182f10f963164749846b08e6120477386fd2426344487185fd1b524aa276ec7b700f6040402487c1226214e490e8c591d25503e64d8101228a0fac89887bb0e5621348bd87c10f7e503c76e8fbd0a1a31649094edd820244c439584d5099a21348bd87c10f7e37d49098edd0a1a39740c987b52165503e64d81011e3214c48595213a2621cac26a87c10a7239042798d4d1aa343a46a88d490ed5451664d87d322f61f043e487d1076645143df91310a720404162884d09a6133426a87b7005a01ec9ad80cf089e316487184f3242531662e08c58a427438c7d184f51cb945163d787d49fd3064c76a4e2f89a61edc3b3876f1e323884717517ba2f61f4a77bc2f11ded399e32e87c8a2f7198c898865d0cb21f243e582f122f531c663887ca998b10a46624df99bf21f429eecf7127b94e8667693a0a4ff12d43dc807b250e4b3c3e9530588ba3a846d59304a76f1f0c6fa85daa42f393401d4ddf9e26377a6eac7cb0f6e08d46ea4dcf8f6e) (ReplayFast.packedGroup 6 0x4e7c786935b03a21f24782865d26263fd471092f8a73f1eec9cf8e21069647f432c87caa3fb44c49ef83b30faa04049a285a126823aa495a539f8f763c6c3db804900f634c4a078101076644c463b8db1268a45b43e4939f250148c67678355246247f278dc3b31e3631dc698940f0f76040489890d72626197432c8ef70f921f2c7288e7f00a241c477d93f11d5216849118d6b0496454a86bcd31281e04041d991310e5e4ad48a9835506ae488c70fc5a11c3d4c4e1d98101268a34c4a0787c10faa44c49898e7f2546039c06580cf27ba16846a890b2a6274c4c1d98101268a31dc698940f0f761f54898835306aa41c49f88ea91d5a16848599317032a1d943b3874921ad31de1718c76a1af503c838922323fa35ac786931122a60d9c07380e521ae3d047898d95049e433c89c83951ba631ec64b91171e420cc489b8dcea27344e489d9217184630c26cad09b1e2e325c1258dd31b2a373a867c2fd049e433c6458c19227b445c90b913d06654fc66d593df01954c4e3d787d4a1af4b048b44f1b8faa1ebc1d981010f760d2c3e586591a62503c3ea8ff59c424d1468b8f8d0f923fd48b593eb9ade3e22698c3b302024d14698502da46240b484e4d318f760ecc3ea81011a623a8416282b327d61f243d791e71a2e3c6c3e582f101f2435c7a04f1b9a620b143e4872b07663a643ea82c30f5e399c1598ea102021eec10087bf1e364a9c3db931319fa4fc46c78c6122ca43043a28ffa9a6334c43dd87d5281a1eec1d98e9904021efc0808f1b1e0e1f2c17891eb00a23d0476781e9239a03e2783cd31250a1f52698d1311a6234cc902913107663a6410087bf0f763c6c6fa9275032635bc3dd8e231f6e31cc783832702ae3e2471652759a6634b43df906924ea388a78dc5952261447603d911d1e3543fe32c90fe9c3f3b3c70f4dc9889643aa7d6c1671ea5327e36487bf193e1be49318f831c8e14f486f51158f7638848b491151ea53d6632c87af099a3f547258f8d1e32388482050ffa1fe39e29f3c7cb06964f9a942c7af1c95458e0b7900e9c1b275c0a589d4a73b39ac9ce8e0c98a7314c8fe8d591d42399c1618d6d1c8e1bfa7aacde31ea941de1f085a10a1545862d091609e6f1cac9084e63876a398262dca211cd54a8695087bca7a34f443e951c584ca097c8e252098fa20c9472153bb8f8214e42e68e929fc727dc7c293e4a12b1f4c1d98ea1057a0acc74c87b90faa1f4c1d99305250e1ef43d78ebd1c7a3a347d88d6d08523d046ac83870f82315e2a1929899fb19543648ebca073182482dc77120dd3f1e97987caa81b1ebca064e9982024c1294cd2990f794cbe3da932e9c033a9c897908d1ac237dc6c88a131cd629f470089f7141e4f2c53c905120aa36146f390571afa3a647e38a7520a640ec9e68b0f20924fd49fb905b1c023a647e3903919fa3e145424c5198a2315c03991fca593407475092c8a60b4c141124e879d0e42546338fe2a6c31f0c0c990b8a6b34a1c9ac93610f721b249dd4e45840239129dececf27794c9699287d09c17382c877527fa16e399c37a50b7876e42dc0859305a1624b663da92d8a03736ac9ef8d51018933a63298ce90ecd4b663e987bb03264b6410d82191d5a3c643e8901b260a49fc90487c918b63b3c8188e630f7247343e887b926b61edc9068f369cc740c47678e631d6236ac83b4c5b9e32086410d92d90f76064c3e8901b260a49fc75692b51aa2316a904c7d11d5a482488f8e4d1cc6316a93fc7d30f763ab41618e67058a1f24395927f22c64a143dc84b51eb23a347d690331cc61ef42148dc90fa94a16756920907ca1edc3e987bb0e56458c860807b250a4cbc25a87cb1eb24af42488ecca60b1f443dd819325b23ab498282c50f920fac90453059e32086410b821b25b21eec0c9901b0fa21f4c7569305234a1ee489893df1b72452495a84bb23ee3bcc77c817f272d46963e887d31d5a46942578e63256a3bcc3db935f0f7a04c40418e88a6bf3ab46dc935f1f2e3d443ea53058fa21eec0c992d90436086475693050f72469464493471c1e398e8188ecc99134c143dc84af0f761f448d28f190432085c10d92d90326406c3e98ead07d60f843e487b71d2a3aa49af92b521ea409c6f5851319121f049418d5d1cc644fc73792391f26441c9938d190faa00443df92411d1e3e5c6ac80ad1e7a35c49d98e8d23914c1678c821904364b643dd819320361f443e98ead22624f7c75492b51de247da80dc7d31d5a3a8480d845f08c24d1c7548e0ea0371eec80d8ea10fa63ab498293472412383c9bd87c91ee600b43db8eb11e6e1ee26dcc5451b713cde756934726f63cdc69993e29e6f3ab48e68f370f96392c3ea514d9e2645327b9c0c51b563aa2982c7bb1d421f4c7568e4d260a3aa462dc7d10fa64ad48138ef1018a39fc8578c5b18da465280dcea10fa21f4c7569031256a409c80d846118d23bc47b94e75a27e39d28e4c7b9096a47248cc4f298b023bfc794838326dd3ca679487be9a3345443df836506ce1f5468c8cf725fa4e246694ce999d21be2792d161213e36ac6a880c4a02f4ad49a351618f7a4f7c84f502da05a1ef275aceb50fa54b6696c87ba9ccf0b1473352d98436085c10c8f1925b21f443e091a10fa6458480b82c505661f24395865d0f6a3bc43b38f250f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b663df832706963a347a08e511e260e1c96c8d6d1ab20acc1b18f02a5b31f546ad8e470f0636229acc6c920813ac678d90aaa0670d2c96850958cb23af290dcc7f217141f683e9040a0133c6c8049040a39b37cc9094deb9b424952998d331208140c61d987d0a65f0b941b08e7e98ff14c463f4e499d423b3c7db9026a20741043e084370f6e10f42148e911fba440c3c790bb21fa05bc89f4ead9e3642ac8bb909e98ff410463f8ead1c9131fe2f485e518fe1f428a8c3b502164c1263fcc7f0bce45443df932f0f7a40c41d98df5230237ac3e081992506473263fc7d11bea42dc6f58c7f0bce486c99787bf076642543e590331bea3ac49ac872f1d5a4b6471890270faa419c3e4865d278e4a6a833d0410f820ecc98287cb0e5e428c83384371dd24704789940b1dda4372833d041202a403a774d0411f6e1f543e58dab27be10a421e84371c8e497c3db810924023d94331804d045203243a78ee921f6075483382eb1bc531fe90d87bf076642543e590331bea3ac49ac872f1d5a31fc1b693b51b823c240a98f290a25486e2e387d4a12b4d6475890330bce1cbc8b2909520820ed43ea879f0d92486a84ad0410bce37d43978ead25b242544238cb907f60ffc0ab85130a16328493f916519c633a432c87d9199a1be284ac5e71bea49fc92ad0411e364952819ceb126b21cbc96c91a109a6133426a87b7217601343e591651da21f5292ac6c90cb2402a758d3590e5e14c43da8ef0a6b34d643e851319cca1be29acd04126b23ab42988e49076644c496c8f0321ea3b3c81883531d621edc3ea85c70f7e49547a95359a0820ecc75685311c9237d498287b51c420d2c3e593590fa944c63da9130a4ff042c9825131a2621f44997d0411d5a14c42fd8df51d420ecc161932f0f960d2c93f8e8d2066399c84a527f9d5a14c42fd8ea11bea49fa898c4b5208147e664a87caa39b47348fc9174a39b47343de540f8bfe1d1486251cda0623f3274cd04119e633d474e507d8f5e38f27f4cfe90f8540b678d8972a0833c6c3dc4d31a50635728f3d16922dd406640581c508c640640e14cd5899a335264dc02d01913c6e3e987d11e36326a77bc7d1058a45aa689c2012609335666a8512a1ff1ebc87f8ceb1a25416e72386e30c22416a9f5d3eb28193fd63df8d2d1a66388c9bf90689bbb1ebc6ee4f1b876604043dd8f1b1fea3bdc7a091e702021eec6988fe907663ab40c98ff51dee39fc76790331e3641048164d3187663fd477b8f1b1a621f043ea810120fa3a6407c8dab23993a6674c907d02021eec78d8ff51dee0ecc7a091e7268a39fc1a98d31281e1f5489880490f6e134c84e8ea922ce168494291310f6e134c6b792c11c9a35741c18d6aa13b36ac21b909ca2cf459c8b587c89d3341f408087bb1e363fd477b83b31e82479c698940f0f823a643ea91311e0a07449f891cda68a39fc767903322624a643d785411c9541f608087bb1e363fd477b83b31e82479c73f8ecf20663a64698940f04121f043ea8df522621f2c028907d01f236ac94c91cd0a823ab4859819523fa47843948f051da236da8fec7bb02020ecc7fa8ef71cfe3b3c78d87cb00a203e48988d31239a3ab485981950b4201ec7a091e71e260d4c8fe8e99281e0824331909b246631d40638edf1b2a454a8f0d0331b5639fc76791310f824a648e6854f0b42150c29c85411b7201ec3db87bb0f9601449a28f411e260d4c8fe940f0faa4d048f087c923be45ac98887af212214443b387490e8e1d347688d371a723f2c1fc84930916121c65290fd20da4f1429086d91ace148c6c487011a1a451a8f0d1e123be031c128824d1e2d478603d87b723c241c476f8d6b06ce454c7658c8d182e44f28f0cf411aea31d477391e0a3cf44c475082c50566399c8f387c901f23cac395807b1dbe1edc99b8c7523c347847904ef787663fd48fe8d31281e1f540808e8d05d20bc41718ef70f961ebc8158ea1058a0acc9c887c91ab21b3c3958d6d20e63744927502b8766040481593450faa1ebc17887cb1a62503c9518ef722624fc47ac90d70b4245b475487c9256a480480f80cf07c23e7286bc2f10f9644c41d987d5205604047ac87af268a392c698940f25464fc41718f0d26221edc86b92c0a0570ecc74c87d505d21ebc17887cb1a62503c77b82e31d1a3fd48fe8f1b0f821eec6fa81011fd2064c7569345205639249ee911d23da1edc3e4872b254e3a8491881011b1a36648c192229feb0ecc08087bb06961f2c32c8e211a62503c3ea934526821cac3e482c50f5e3fd278dc7bb0faa44c478d8c7706963d643e54c779e3631dc96c904098ef0ecc8fe8c771e364684698940f0f761f54080913121664c5c2698f190f6e213403d80491c260b149d387c926361ebc79b51fd85de3942709c07b22623f5494087c90cba1cac3d78e2ea74f0af415980c3274d3c6e3dd83b30faa04048988f1b1d420b1473387c90f5e384c8fe91f721664c5c78c916ca3ef44c49ef8ead1d5247da8fece2123f9384e1d98e990faa3c6c3d782b3057a384c16287c91cce3a84698940f0f821eec6fa810122624d148f3872b1de231dc8388d591dbe4aa49a880cd1bb24d1c75690b318c21d9c69b8ed10a82400a6ecc7bb03263762801c5112006441278dcd31281e1eec1d98e990faa040478d87b7268a) (q (ReplayFast.packedGroup 6 0x3c6c71f4d83a05a360a610d02d18414176816905c9b0340b46c051c7a38e4102869cf1b21a5371678d8dc4a33b3c6c8ce53dba7b6410261fcf1b187d33166629040a25b3c6c8964e719e3639c291bd23720813a6e820902d1d354f6678d93d8a46b41048169234a71b4e34820503fa05a40fa9e0d02d27814f9681693e49bef40b46fb508da05a4232704d02d1c114cde99b9040a5ab4b5482053a5a74a41026cdcd9b208140f681e9040a6af4d5c82053659e364d92995cf1b26554cfe99f9040a0eb41d48204e039e36380a999cf1b2665363e6c790409d033a048205319a6324102985d30b2081473e78d91ce9b83363c82052e1a5c24102757ceaf20814b4e78d92d2a5cf4b9c82050ab9e3642aa69fcd3f2081498e9319040a4ef49dc82051f3a3e641028dbd1b7208146ee78d91baa3b73c6c8ed51979e36465a8dad1b5208146f678d91bca0173c6c8054fd19fa241027fecffd20813f767ee9040a02b40548204ee99b1e4102798cf3120813b9678d8ee49c7b38f48204ebf9d7e410276bcf1b1dad3b0e78d8ec29d8b3b148204ec79e363b1a75bceb720813a9678d8ea49d3b3a748204cb79e3632da748ce9120814f1e1fc9040a5b30ff482052d787fe41029dac3fb208143863659040a1df3c6c8774f8f88ce410272cce592081436678d90d89e8712cc82051a78d8e410263cc6c120814d663649040a5c71004820528d891a41028c7c431208140be21e9040a25712ac82053cd9092410281dc4b120813b8e25a90409d6712bc8204db5885241029cac423208144662139040a59710dc820524988da41026fdc46f2081429e2329040a14311fc8204ecd89064102796c46920813fa6239904098f711ac8204f279e363c9a84acf1b215542a678d90a8a5274a4c3de510fa21e1f4a63ed0410252049c63e87b6a7c30f0c1e29088a04b1ef43a490251da142fe8209287217d443e8208c7f07664d848878e8d0d921f2c1a593e11e26425432e88650dc61f2478f9376a12b1f54820910f0d921f2c819904118fe0ecc9b0910f1d1a064c73086c90f960d2c9f0909518f60d5c3de8fe9250e37d476786c70d823cb478987b7183e134c8208f1b0f7a1edc21b87af0d823b3c76690a11e4e141c66190a71a0e41f2796d0411e2646840948d9d0f6e0e143ea87c10f5e3cb46fd8e3ca21f31ec1a98193212a443c09492491c5a3c6c8208c7f1fd24a1c0c992490faa0ecc730910f25963af4750936104021efc84a8c7b06a638ac09483570f7a38841a587af2232419c854907b19f2497c661859527f64522924d10f005649249ca8db4a493410463d83570f7a1f0463f83b3032639847f49287249210a421e925f0fa9492678d8c7b06ae1ef48878129249200ac7678c7f032642547f492872156368475987cb2662419c7c48fbf1dc6311c94c914b1b8614e41b680a91d953ace819910fa0823c6c8168c7b27723f041ab87bd1d9e31fc1d981931cc22eac7f48109212a4d8461b928715b21edc21b8a212492468408f8d9d1f124bb47538a7b221e1f0455392771e5a42ac82b912f26663acc6d08d7d211a1f2c59e87bf150a403c8ff918b0412411c0b587d5222241548f48a131b0a1ebc7358a77208a40ec9e693f5161e2ccc824912b20ca40bc7388ebd1cf21a6c4a08bef0f922c5c7b68bdb231e2fe47ca502f8faa47a43e591ff167a19743e48b1717b63db45fc8b09163a2cbc8318d8b175a36b45f79034a21f41043db8c7f1fd24a1c63d83570f7a10dc76783b303264d841008eb30f7d49268208f1b18fe3fa49438c7b06ae1ef421b8193183e42aa63dd0411e3631fc1d981931fd24a1c7e38c7b0f7a492492b81271b561edc60f90aa98f731ec1d98c7f03263f1c84a8fe9250e443c81987b6a59700ac9ca8db4a21f410478d8eb525e60d2c21b910f1b3a307c855510fa0823264887900e98f70ecc63f8fc71fd24a1c3e58c7b1e36410492492571b564b2c3db4c7b876631ec3e4832d1c8531ee78d904118f63a8463f83b3032639843e586591f8e42549b08df51fd24a1c817869b0d2a43d419587d52232497c946933121554a3682087af0f9638841a18f89251a1dbc6b78ed10bfe41ec6d092e3198931ee63f83b3032639843e586591f8e3fa49438ebd0fa94c766d0931d20cd42d675090269f8f3f1c8205095a0820ecc84a8fc70766425419390b518fe0ecc0c98e61212a0c9c7f49287191e1f5463d8ea121e931ee3d78ebd1eae198c73387c9006e43da7e3ce8d0d923f1a84ad04118fe0ecc0c98fe9250e3b3c84a87b706ae1ef421b8c7b0f824d649b082010f7e3ace78d904121563acc60f4c7ba0820d5c3de90950f6e10dc767832718f631e463f83b31fd2064c8d391a11d6642843df8db91e860d9476580b11e05469e820835718f631e48d38f431d5e1efa8d3d04106ae0c9c0ae8eaf0f7e0d948d3509586ae1ef41938c7b18f2064c84a87c11f1e43843df8f432295306e60d9040a1c3165429c93bc9f1f41041ab87bd212a1f04094832718f631e46bc8c7f07664d846fa8193087a4d5c0ae8f8f1e861efc2ca853921c24ed496b8793240936d67338db4a12b40cc0c987d526b20c9c3e590951922452a84acc7f1fd24a1c1d98f031d420b0c84a50679b4242f29acd04107664d643e58c7f26c208046fa90670d8e4b62833c6c12081) (ReplayFast.packedGroup 6 0x33d472c87af19da391c37f8ea1250e2eac3e187bb22ba35d48c493211a26370475f89ed0f822a9c78c93490f1e415494292451b0a34b491d922724fa412470452a58fa64a9489687c0a54b36ac3de8fb506ae1f42896cdab0f7a1f4c77187c31fd244b43ea878f0fa20ecc1ab918923ae3892896cdab0fa61ef43dd912d25c61edc0988e890fa144b667a8ced19e244b26eaccf119ea3964676865924bd4fde4f693f6a28727d44fb89ed23164f929bac3b30fa14aee1ab87d0a55b197483e4eb3a50e3acc8594c7f98fe1eea9b9ca6b266a29a2702c5af21dd3dde7bb87baa5ff4bfc7e44dc98f7e3e0c6e487d89eef1f4c7bb87d0a5fb27d450a4f778faa3ddc26692fd076a381494287ca9eef4bf48878f7723c64dcc77183b5266a042c73192ad0b2a487c95d901b0aea1f046dc902726ea41dc77a87b701064e3a9bac10b27a231a2956c7d50f7e4bf48f19373076a409c8c08c3325594d2609880831e1a07149c752fd9dc63c6473152ad8fa64dcc956910f23c63ddc97e87b7269241dc085915120224dd283bc4d320ed4d263e993eb1eb94bf63e9813103864bf49f58f5ca55b1f4c0cd8f89265e3d7495652bb8a7234fc3db917b0aea4aec9a4901a9eef1cbc8f193731eed346e68d8f26a3c70b0c3e8512785861f428d6cdab27be031274dce8b0586042c7865053a08a414c5418a7324d63a6c9e553c987c20fac3db87c902624f248d65049a092449c8f18b0ca1b743bc2d790daa237446c8a18dd4a6474c8c93587bea6034c04952529586964a526f9cdf325bd43c654281cd1505317662e80c49f733a348774ec992b6256493b80dd0f81352e16180ca9a6734cc6a58ec91f713dd63ea8f7510d243c2939cf8524e5424e9438d12a2f714e499a917a9fcb3f943de4c819902424a945c09b25153dc67b88161217945768ae87d4a75b249c04e89289c13250459d87cb1c124eb48164e3fa1de3a3471f4c7d9b564b2c63e91ac9b8f4bf46e34e5ba02a3ac2939d2730f7d3aee54285811505405697187caa5cf1f2c9ac92e69d17027c8388c43057a0bac7454e5185d6394264dc2c51935386e96587b69ee344fc7c490ba9dc714c477187bb0fa631fc7b887b51c354ade30d86211d893ade1f28eb69c031f241ee861f21a1382e3e08fdd198a30fa97ac7c11fd24bd29a6c385269a3572665c3b30fa133263ea874b20da33246658e569897409c71d8ea118954cd63e987bb266a382c3e58e010abe4adc2b385590aca3b3c63f9015212a4ccc6d087b702623aec0e18e5b2032398c7df8f571d4240c48c050199cb61eec95b8e0b0f96405499987b702624cd4767855f0ab2159475d81c31c023c640c9901922da1cac6748d1725de042c7ae932f2561396e2af85590aca4adc70587cb202a4ccc3db8ebb0f7604c42b3909525ae4ed46d0933518fe3b5c7008ecf0f9200b472d8df324ca398c8418e210cb2432437a8f2f0df2347467d8cbd1d861f0472f8c9f0fa949963e492b71c161f2c80a93330f6e159c84a8da10f7600b472d822d02624cd4767855f0ab2159475d81c324ca380478c819320324d9c674915102160b0499282dd1bea033c2899165250235646a1927518ce45a47ef876499d34adc7008e0b0f964cd480a93330f6e406478c87bb02623b3c2af85590aca3aec0e18567212a4b5c9da8da11dae196437a8f2f0df23a8467d92d3199649bc3e08ce91de23d9a80cc3b30fa14d9e78c93670cb21bd47508e7f24de3bc29b3c1931e3200b48a8810b05824c946fa9367019e1964285851308c240643b292752025405670593590f954cd695b8e012669382e3e987bb1c024adc7058c7f2669382e3e187bb069638042af92b70ace15642b28ecf1c1640547d890b926c23c6c84a8f190fa24dec67092b5194e33a4285851319623284664537b9d9e3aaa670c7d11f624254653940b1d9e33849bd92b50a1632c466e537b9d9e144c9bd937f1d421bd43ae8f7499bb13e46508ce919b9338666586fb1c92395a66ec7d91f0633742738ce10f7e43a40cc8f7d1b7d33266648cdf0fb140563e183b30fa13d9e3dd81b3033242ec3df8f1903263d9a705ce0b07661f42705ce0b1bea1eec1a592b70ace3ec4a059015217643e478c82150326159c2ac855f0aca3c6c95b9095194e38043ea8ff51a261f04874851f214e147428c923d0a16144c6588ca120da3b1479c8ce50ecd3fd62b385590abe159478d8e01256e3b3c3e88ff522e23edc72490271c76312e1618c4aa2e31f54700855f0ab23dd48b891549c1737d43dd834b1c02157c95b85670ab2159409381310f6e382c10087d50f7e3e9c8ad8fb128163c6c84a93c725b2399c7d18f75198e41b2733c7d11c024adc7678fb71c92409c73392e90de945568aa8fa2a2b70ecc3e84e0b8f760d2c7678e0b258a0ecc3e84e0b8f7604c43db8127036a37d42af85651d9e382c8ad82150fa2483480b515ba56e1eec2b3834b1f6240542ac90e9024204cc8ad91631ab9382e1d987d0a2b71f043dd81330696380495b85670ab23b3c7d89015201e456c3b88eab1ce21f4473391809c031ebc3ea5247a48e427aa04d03b19e65022816d02d1c013c6e78d8e0a99fb33f48204f3ba08240b479d4fe3a05a3f8a64fcc9f20814fde81693f6983f307c8204daf9b5e41026c3cd8720814d0e9a190409c7f))) (q (q (ReplayFast.packedGroup 6 0x4aaa6c7cda10f964b8c3db8d8f0fa53dc66d087cb25c61edc3e98d8f9dc648549ac8ecf0fa20ecc76a86591b1e3dc48c08fad0f82042c654cf2f0dea1be467d86cf1d853dc675082c30de93eb67d6913f1ee14aae1a592ab1d69479e32c91e6a4bb4684269925ca74b1f042e693a49acb48540848047032a3592659cee315b1485677187c2a7fb1f0455491b127f940a67268037005a40a490a51efa3de1efa9c0cfdd1dad361677392aca52f4a5c3e94cc599e633129a4d3490f7d412e8258d84a5fb37fc9df8a7b208e41445428a771f0a39ac4ef92fc9ccb39949c050d9a6b21f2a83ac60b20e9430e8d3906e9c6b1f2c71a82df2185314e27784e70fb14456942916f1e32445287ecfcf0ebe37d496287ac988b1ef43dd81211e9e311487c4e8784523a1a97acda121554d2673b8d5a9fd74f349274e1ba70a1d9a762c7bb1f1232b473f8da11d1a3ac2656c7bb1f12357465690f8a3a7429c6fd87d523a63b1263fc3b518fe064c7304d1ba7be4caa7cdd26b1f361efa70ece1d0f79398e7718e630f8545d69ac936c9cef39dc3e587bb22ea346c70d84d30f6e01347f587c90e5619747178fd50fa9386e8ba8e1b1fd61f243e887bb1a361f4c77187c3221e0ecc6ba8ced26924a1c8c48ed51e321f5497a872b22da31e487e8dab0aa2314c15e901aa1fb31e48ba87d10f76346c3e98ee30f86443c9a492871daa3c647f587c922da386c3e083b323121f5497a8fe90f1e43f43958e770f960d2c6ba8ced19ea43646598ca922563184723865d22be3ce469b906d1ca2328c64e83dd20e23a847868fcaa69345d470d87c11fd23fac3e487d11a361f4c77187c31cee1f2c6ba8ced19e231e49a48ee50f6e3a6c9f787d49c373fac3e487d11a361f4c77187c30766080493c928722a24fbc3ea4e759cea1eea7f5c7d1058a3fac3dd8d1b0fa639dc3e5834b22ea33b46788cf518f2386c96491a109a6429487c87b71b564f9c9ec90ef0f8234848519130a59345d4964802d0f6e4b2c7c752c99fd61f4477187c322ea35d46768cf119ea4b2485b810b040248dc9ec87c0a5931f4416292c91f1e1f443e991751cee1f2c6ba8dab2596032474587b69f1f3e3c63c8feb0fa21f4c77187c307661eec8ba8ced19e233d49ec90ef1d521f048e38e4304023cfc851910aa5933e3c63c8feb0fa21f4c68d8ee30f860ecc3dd917519da33c467a93df269243bc75487c1238e080479f910b21464b227c7c7d10fa63b8c3e183b3058a1eec8ba916b1fd639dc3e5834b19da33c467a8e1b1f1e42e472c900f1bea1f043ea910327b13e3e73b87cb22ea1eec7f58e1b0fa21f4c77187c307660b148b5884d0b4231e41a58d751f1e1edc1148e95005a3cd47458fd91aba032410a9321250636ac62187c123263b3c6c64f8f8fa2346c3e98ee30f8645d42ca85a118f23fac1d98d7519da33c467a92cb1dca4f646938f8f1a421f0410091510df64a6c8c686ab22664edc7db8eff1c914ede3ea8e571eca1d349db4e498fa61f4477187c3040245d42ca884d07663edc72491931e153fae3e887bb1a361f4c77187c3221e0ecc8ba8d7519da33d494391891daa49e478c87d518f23fac81d912b1e861f047238fb71e6a3fa43c78f39058a1edc74993bb21aa43f43a5874d1faa3c146dc8caf0fb2474428884ef1dfe3b2a9a4d3df20764b4a990cced19e203240638dab250e4b4a8aec09701fe031a68dc7af0fa9386e6d0804d1c36346a66cc5a11f2d4fbe6768cf518f24fbaa00c2eb2801346e68d9094a2eb1eec77187c322ea1f441d987d2983f307c7584f4b993a34ec7e551d59da247448ea906ca2eb45d43e84feb99da33c467a918921264b6c3e050ad983e36ac75851758f7a45d41ab87d2a2eb39dc3e58d750fa60d2c7288f471b1a356272ccc7f040242e26a5c7d11b22352a952c1d1204d39de5f78e7717f23c727d6c7bb06863eb273bc7d50f5e39dc95282011dc61f0a952d2a51dc61f0a952c7c10faa1e3c7f492a519e233d472c917521b218ec36790d4a2eb1f047f487d50f1e4a946788cf51cb245d431d86cf21a945d667887c122ea3fa467a8e59215a3fac3dd4f35805a3cd47a54feba7be36ac3ea87d3254a33c467a8e591aea33b41a587d11fd6394462951759cee1f543c78df50fa63fa46788cf51cb21ef48eb917521b236ac71283570fa145d63de92e30f761edc09891750fa139de3e98e771dc61f0a73bce7722a23afc6ea87d49cef1f4c73b83b30fa139de77187c2a60b4c143e152a5a54a1f52744cced19e24b4a952c7d31dc61f0c3e883b3254a344c943810b1ba94a9677187c30fa21f4c95287c11d121f441d98cf119ea39646ba8ced1baa4b4c8f1810b22a24fc46c8c1d11dfd3a2694387c307663b548c490931e324bd43e0854125094a9695287d49b8f371c3de52a58fa61ef43dd92a50262020c74487d0a54b1ef43e992a51b223b8c3e1810b076a398478c91511bea344c3e08fe90f1e33c467a8e590f6e4b8c73b8eb09eff1edc971860d09b23dfa73bc7b719e233d472c8d7519da391c942903b1e8644ac86a84cf1cee18cc66c4d918fa63b8c3e18d9107661f42960c7b7250a133c9604d918fa61ef47718ad914d628849d0912f211a1f546ea903b24d625046b08df71b224efc53d8fc1228628547358a7720a2413c6be865919e2) (ReplayFast.packedGroup 6 0x419c86690a9211a47ca7d9cf891ade0d24715834b0f960d0c7108fb30faa48cc7e685a126b21964942903b0f5e214c8b784d5268644fc83390a920f63d7c69d86091a4a15d466193f3265948ce3ea8d6f1e3250327d9cdab27be3eca790c72f0e56390c3e44de3a5761ef46da8d850f923f9496587b7005a3a2c3d7908d26ea39dc77b8e9127d6378c3e593590cb23cba6f1d071009a08a46f182df1e4248cc9ac8f2ea3df4dd46be8e511c854b360168c4325993e3e5fc8f1ca6af42f479180c49ca73c648d59289243d485632c93410e5e390a87ed0fd242931fe63f92149b6736cc90a4ee3a42a3b8c10e50b39dc642ca982cee3260945768ae92149997332c90a4e599cb2485293ccee324f140b677192789eef3ddc90a5093a126485285ccee32171486e90d9214a06740cc90a5151a2a24852659ccb320593cee6598f3aa6c33b8c9b050cb82164852689cd13242930866598c20a0bb32cc82e53e997de4fa2730cee31cc136066598d8098b3316490a4cdb99b648527e7cfcf2429425e6599096a46b32cc91a52c797de4b1a686cee324f137866598de09e3b2fbc78e5385a70a485281acbef20693eae6598faa9f2b2fbc7ca5339a67248528c4d189242937066e09214a5a34b4490a52b3a56648526facdf52429476e8ed92149f772fbc7dd50079dc6401a7d6cfcf24293fc67f892149e3f3c7c90a4ee99dd248526d8cdb124293afe75f9214a1d73b8c7304c91840648526e5c195242932fe0c89214a5cf042490a4d9981fe4852934c10b242942f608592149947082490a51e784024852650c20524294da61059214a67f085490a4f7f9dc642e280ecee321653a6e0c99214a1633b8c8585293876a485275bceb70f6d46e67738cfc9baf3a847f28cfd0f91353e72190f50f923a8467e538ba716353c6ae531fa602430a88cc7d5242a44647918fe50f924b248dd8ea126ea1eec0c98ee919fa1f2c1a5865d1b0a3af46b68e8d26e2356274fc7af0cba3a348d393cd1d3e4c7c6eb5119a42a44640c987baa233485477193751cb2428c85987bf0faa4a1c88c91b925263a6c80e8f031d9e423495d8d7d0b2a38747fb87bb22961edc26991491b7214f46c287c9006e057408f8f7f267e323c6328e2b1b3a403c1c293691b423284866533f9dc6361492990f70f964cfc331935924bd3dfe7c4940d069635e442985030f963dfc8f34e9b9dc6485494993751cb2446485187d521664a1c3df92ab0f92361429e8e9b1d9e4aec94c4e9ba6ea4aac3e4865d1d36328c39787d50f5e055c3dd8e2d1f8e38ac7108f89069642f46b787cb1b4249a48b75293a42a4dd472c91190f7a4aec80e918119464a4c09387baa5273b8c3de92bb26ea42cc94392931d8946e67719375217246e43de92bb1b32407492b87c9029e1edc7a781e3215e3ad471092e6a3733b8c90a93751cb2446485992870faa1efc85191b90f6e32fc6c287c9257e3b3c95d84d3248d32fe771921526ea396485c8df5197d46e6771921526ea396485c8df5237232fe3df859509da054c6398cbea3733b8c90a93751cb2428c3ea87af217237d485992870f7e36143e491b9257e4aac6e58fb7192235f483e859509da054487587bb1f5a38b468690331b4238848658cf91ca54466771921526ea428c3ea87af217237d485992870f7e44646da902f26ae4b2c7c78d851c8e3a2c3db87c923724aac6e58fb70df231e42ca84ed23dd44669ba87bd2576366492b87c90f6e44646c24f8f9dc6428c3ea90b3250e36d49658d850f6e1f24955914b0f75391690a8df51c8944c63d7903b1c7a39e463c93f29c37386c90a50a39dc63982690c7bd1c4a3a5c0d2907ea49f33ac679865d0f5e493a9ecc3670fa14b2615987d09d370c9c3e84ca386561f42728c3290fa144ae19287d0a5570cb43e84f879f0e4852846c3550fa135f61a987d0a6eb4dd490a51bb857a1f427f2c2c50fa136567898d94995b32b43e951e78f5e479a82dd2cb20b530e661c87bca63b4b8c98e4dd7a7de375a7d6cfad0f7549ee93d87bca65f4cbc3e94e1f9c3e1ef276aced50fa131f69ab8c7ca2f745ec7f24e9999de3a628b0d1610f7940e681790389ba73c4c6e94f2d9e5a46ea827ccb3209e35f282bccb320ae35f282cccb320b235f2891ccb3224635f2821d043211937c66f8908ca25f44bc846504b9966412a99dccb326754136659904ca79f32cc9e74ed59dc63b52650ce8d1e6242a26c2cd850f5e4fba745cdab27be03229d2cea123c61bf2738c65d27b639c27ffcfff0a2133c66788ced1cee4e943df53f1950a074c541533da42a042c99e93f0a45332cc9144e578bae395a629c9d718a6275264dd2150fa20ecc1948e429dd71f2c1738eea9e9b3f0c71d4c3f8b62150c61f53bba42a0ed49c282e704fa0b0438086db060d491e92387bc9fd740bc6da8feb1bad4ad63d7916ea21f48547e38f190fa21f048878c4b1b564f7c8178db525963b3472387b7256a3bc490892c51cfe42bc9dd8c6d0f7e3d3473b8d850df21f2432c8c9b1d161f2a625cf1918961f2c72584cd2352150499a8574989748547e387d1221e312c7db90ef18f63a246d08f1906963aac9628f491b0a4ad43e492112412390c1948cb12342134c65687b704523f62658c5130a1632c465091d29b1f48543e887d307663b3c6c7921b1b42)) (q (ReplayFast.packedGroup 6 0x45843dd8fc721de346c2d092f725323ab42d887d51aeb1ebc887517ba6ea458497b8e7f215e31b48b08db325ee45ec80893750f763f1c81d8dc51fa23a249f990ab1b4239fc7908d750f6e04c40e193c90f9643fc3ea53c98f6e04c480882eb279235648e087c90cba30d498190ec9aeb3ecc83b517ba6ea45843dd8fc7207637149ba91610f763f1c81d8fd1215636848bd8d7521fe1f528bdc7bb26ea45847e3903b1fa242ac6d991130f6e45ec6ac8fb3218e4dd48b08db30f76444c3db8d211e8e1efa690ce691c8640449048d7b1a41431e1f0903b0f921a8c32e872b0dfa431c84493e11a1e18146de9348a2f74dd48b087bb1f8e40ec7e890ab25c61f2c97b82eb1cfd444e0989112a2033edc9ec87d51eea44043df4d75a5ee1f2c718903b1aea4fcc8d9ce350cc646ca6d9d03b26ea458497b87bb1fa23a6c7e38eb3215636848bb90bb201e36cc095811f02de1ef4925917b0f7d458695d8ecf22c24b543df8e7726ea3b3c3dd87bd09aa4f7c2d092a11c3e1edc3ea92f727e6361c86d8eea9b0f40ec3de85a11b0e1eec9ef9359250a3c648b94eeb8f5e3f5497b87cb24ba013478c8eeb0f921cac9074eeba5ee3bac7f09130a1b71f543d7903b1d9e1eec3de85a11b0e4f7c95092991c3e4bdc746839d21de436c8558ead1bf6169c8af8f1921864a143e58c9522623614330911aa64b1eec99291a925763b3c94c926919a23ecc94287d4a64b49a47598fb326ea4bdc73f8e8d0f763a6c99291a10e861d14431903b233a1edc83e87bf0b3a390428683eb0f9238ec7db87d50f7e4a142e68ccea0fb46a49ba92f71cfe3a34995903b215e31b483e902727b21f546e387af0b42312a934ceb30f763a6c43191a926ea3ecc97b9269258a3dec9da92d7264a39cc83e90271f6e1f5481d92850f5e3b5c2708cc922c941f69ba92f71cfe3a84746903b05fe371483e87d4a64b1d849928e0f1d4240ec8ba4f7ba6ea4bdc3dd92691cfe3a348d4932aa4d33b3c95d9160993735f464d87c89d674bdc9ba8eb30f7646a493487bd1ef64a447bf8df5203a3f1c8558da1201e079c874908701723892934cf7b0f764dd47e38fb31ef64dd480e8eb30f7646a43ea92690f92306c97b87bb23524dd475990ab22ee43bc71d8fb70b421f5494890e10f5e3c84329929f1961306e9ba90eaa4d34dd49348c1b1f724e52934c7bb24d23f1c6d64f7ba5ee1eec9ba8eb323521f549488f7f1bea3b3c95d8f7b22de43fc3e587bd24ba45828b7d37521d53ece78c87bb26ea3dfc7598df523523ecc8b787c90d464fe43ea8dad1f8e3dec6c24dad8cba3af28acd3750f764aec7e3865d1d794fe63dd92f7252145be3dd91a91e324dd475992f722de4a469ba940b258a432c95d8e8d215645dc94890eea2df3ecc3ea8f1926ea3dfc6fa916f0f5e4fe4870516f8f7646a478c93751efe37d475992f70faa1ebc870875f0dc63df48558e3b22ee3b3c95d9160a1c31eec8d493751efe37d4759913118f63dec7e390ee9ef74dd476792bb25aa1ef43df8e59198945ce2d08eaca72b4bdc73f51a9a7be3f4495d87bca02b39fc7558e8d20293ece9ba8f1921d5432e7898f40a02b405485552f7a6ea4bdc3e5834b0f754bde97b90cb0f7a16847d993df23524a143ea52f79f664bdc3dd834b0f964e5481d8fc71b8a43fc3ea5395a17a4d12865d0cb0f75332e3d787d4a1971f5486587bf06961f2c6658fb325ee388432c93951eee32148b9830323023e229cac34b0f96332c97b8fc70f5e196481d8fd121fe3cbc6779380a1970d2c3e58ccb1f664bdc710859d0b9a40ec32c87af1f8e432c7c68e791e92498c79786f919de4e54224854b0f3a42ac8cb859125ae3e0a865cccb25ee38848658c85a64a4d149a04fb38f764dd43e092f706961f2c7d987d5207619647e391811d42478c75e4e459d1a168481d8659250a1ebc9a2830126323af46ea869d1c8943363df8a831f0a433297bd2bb0f7a16849ef908d0f760d2c59d87cb0686288497b8bf927723f041cd8c851d9e38843ea8f1d1ef63e1496a8ff70f822aa48709119236236bc54189ed225e448c9d892fd13be284c99d89f51cd641249fe8a771bc241149e793f527fe381c59a906523d21f042d093df1d9e40ec94293590cb21ebc78c885322de13548a4940f0a7a1f2458b8e470e024fcc8ac8b2f20c6362c6d68baf1f8a38445968b19160a45fc71593429ef71eec3ea92bb0f7a16849ef834b0f960e7c76787bf21c2361c95090ff217a4d14a0650ff8cb244c2870d2bb0f7a16849ef87bb06961f2c1cd839f1d9e1f048f38e591f5a05d477690e7099a4a1297bd2f721c21cbc1cf8ecf0e5643fc3e48f7b0f760d2c3e5918f0d3a430c6f990b3060a02fc76c50ff8d3a40ec67787bb06961f2c87f87d4a5ef463c1cd8ecf1e324aec3de85a10f7605d497b906f1dda439c266940d0fa943369f29096a0df1f041a587cb25763c6476791e70faa1efc7fb9284a5ef4aec76787bb06961f2c3de85a11e324bdc94287d4a1c31a7487087cb06961eea870c39f1c421f54870901d1e3219649a050e19d9e463c870906f0faa4a1c855863d217a3af266ad11925761ef47678ff7099a1efc8a491e71f5a335295ac659256946fe8f391bea6874f7c2d08ecf26b21964942903b0f5e214c8b784d526863d8c8a4913f1b72) (ReplayFast.packedGroup 6 0x446496492bb0f7a16849ef8ecf1afa36f481d93751bd214f47dd87c91fca32d42bf857d0af21f54898866328121a74861903508c64c0472683e11db244ac93387b6a8131f543d7853d0b4240eca0491991c9e11846959178996b1f247f292c925764bd43e091190f7a16849ef8ecf1fee33543dd8d7d26ea4bdc65a90290f6e44ac0268e751cda35ec8d0923d1ce540d696492f50f82446495d87bb17b636f43de93df0b4233547dd87c91fca14f46be903b26ea4bdc2bf857d08c639341f087b7009a08a45fc8fd9225638ac6ae90350faa44c4331938b1b7a4bd43e092bb0f7a1f548f48ecf22321eec3db804d197e372c55493b9144246c44f68f852762284c7358a77208a4f3c7e08ea714f6415c828933b209216849ef8ff717564dd497b839d1dda32847228f151bc243ec9fe825f13ea4f546f889dea2571f2489593af1e053eee81d83eb0e561a8c286857d08c537a696492bb0f7a16849ef93bc9ed34bd455492c927723f0476787c122324aec51087bb23623a9c53d905713da3e149d88a131cd629dc828933b20922a0c82293cf27ea381c66a87bd0b424f7c6be908d1b7a2eac9ba92f71d1a4d648d38c791e822fe43e58b3d1b5e3da478987d51bd23eec89791e90f5e277c4fa93fd1bc24ffc5858b3520ca2f6c78e93d3219a3de49f4857521be13547ea84f509d6480c699876ca7d31f5481d853d1b0a391c9f49399196a4e8a66ad2c925ea1f0495d87bb0f7a16849ef903b26ea4bdc78c8fad1cb21efc66a8e8d26b2469c63c8f410f963da40f2925d1ea645243db853d07c24fca66acdbd25ea1f0478c87d50f5e4dd472c87bf268a02fc0608fad1bea4b2495d87bd27be16844298cd50a6a14bc81d94071e921f247168d7922563c0c6398c8f24a639ec87b87cb1be6198c8b48cab24c63722716d2f50f82446429a852f1e323b3c95d87bb0f7a16849ef8d7d20764bdc7168e2b23423d4c80791490f6e368429e83e1196a3e9c8549393236e4fce9f98462a5934dd497a87c125ee4b2487a91811c463c643dd908123523f1c6d0932a9c474dd4964918125ea1f0488c8f211b7a40ec97b8e230f7a3a7c3df859d190e137c8c890b11bea1f543d792850f9638c4a0387c91f46020c3db8e690f7635ec9304fa3a5ea1f0488c8e9f0f7e16743de9375204e3edc712922b210e11647d151919c463a7c3df859d0f7a4dd479091911dea1eea74fd37525ea1f047da80b924f1388e71192c99b7a40ec9ba92f50f823a8496491bb1fca1f2432e87d51d3e3af2711d37521ea460471187bb26ea4bd43e090b1017e02e47bf91191e4241dc2d093df20764bdc7e387b70f8242546d08f9702e232047154f979b42453c87c8131227e3e5c6dc92829c4736f497a87c10faa1ebc2d091e726ea409c7db8df51c463c8481d92f7250a1f2c718940719364bd43e0911920ee1edc97a87c126ea460497b92971ce936f69ba92f50f82446497b915121d63c8c6fa91e71e321efc3ea859d1b7a409c7078c5f1f6e1f2c94293ed8f7e388c26f8c869b7b4bd43e087bb235244648a891e70f7e16743ea937521d63c646fa8ecf25761ef47fb8dbd07c2134c65a93ed1cd2439c2bf8ed1270a3dd46a48ff29b7b3b3c97a87c122a2479c3df859d0f7646a495d8ff726ea43ac3ea8f190f6e4a143dd92f50f82479c3df937522324bdc3e593e7192a01343e481e521f246846de52f5a0764bd49ba916125ee1eec7e88c291f661ef409890150f6d3ece61491a11f6645843dd8fd125ea4dd497b8f771cfe317c74687cb21de4c942d58cd8985330a43dd8c5925ee42ec74d91611fa24bd47bb8f1926ea45ec87a872f0b4230e487c8fb31cfe317c74687cb21563a246e290ef25ae1d1499291690a32389c72887c91e660fac95b90d09853316497b90f926ea458497a87bd188a3a5c7a781ed185242bc7ae932f1932374c6ac839318663a0c6e6517ba3c64bd27d9cfb322f541fe87a918120fd45ee3ea91610f763f4462c92f526ea4bdc80a87b7215e3d748bd8f770262444c62290f91e9e31546198c9903ea37349a58dd2a2f745843dd8fd126ea4bdc73f8e8d2156316497a917b0f9640543db8db1258a1ef43d785a123c63b5c87a90270e5e3e046738fb71faa32c28bdd1610f764bd49ba8eaa98b336849ba91610f7640ec7e38fd121554bd69ba916120761eec7e38fd125ea31648bd8db320764dd48b092f7261e1cbc66591a1187a403c78c8ead20ee3f9c63287be9d5b1eec3db81311d5930f697b916126ea36cc8bd8c59199630f46414ccba61e1cbc3dd8fd11f8e40ec85d8e971e323a2483b8dc527e6332c6494c83a6ea45ec8b0930f0f7605c46418eb302de3574964918098b33ecc8bd937522c21eec7e38db325ee3162632c7bd26ea4f6471d90270f923a848ac87d498b340ec6c692c9017602e43df87d5204e316496287af1f6e31947f68f7d280e39e43a38fdf1df945ee8bd8ead9d5a1ef49ba91610f763f1c68d8da125ee40ec9ef90ef0b423ff42d58eb29d5b4dd48b092f70f7a3ab43dd90af1f8e40ec9ef8d1b0b4245b47cb914f03ea35d43ea5363a6ea48248f79363188e32b2649d03b22ea501c3e58c930f9145b678c91610f764bdc9ba92c51b6640ec9ef8fc721de346c2d085570b62169c8b687c91e9a1f54434910e9d5b40ec3de93df26ea)))) (q (q (q (ReplayFast.packedGroup 6 0x1cac32e8ea31f5e14443df85551a1a43a43ea8e93210a4d04a0190a11a724ca2738c7d324ae39c475a8e7124ae42bc3e580830f7604c40e18f771cc6197492b93611c421f543d78c611b82375c80591811c514c3698680c89ce31eec92b9361026239c467892e19e324b82678c0830262070c84393351ce234fc2ca87bf03321f047898e6319e21f52738c0830262070c8438f131eee4cd4731925726c21cac32e8e711e323f3c29785351b824a546fa81e31d8e1f2c6628e930f82307c7f48da11d9a419c7738d9b26c61bf47058e01257139c67bb8e630cba020c09881c324ae4d8473887c103c607ac3ea8ebf0f5e402c68b8da121f139c673180830262070c8438f1303e21f54678cf770cba4cd492b93610f5e33c47f58d171ce246246e090e9198a3184a018ee72416494469b91a31b363e92731ce630fa94b866e092e09cc7398c92b87c91c861cbc71d8fb724123f9460e87bb0fa6396c982934520f237d49f587b7258a42bc73f8f751b1231b436786d318d246d496087cb233e461490f87bf1b1a31446ac4e5b8f921f4c3dd8e5b1756398c92b87af23d228847218e5124122c5c8789361128230744f69287242a1f2c59e834b233e4e1c6798ceb1ae646647cd930b1cfe34248218d6105be2c046ff8df71ab24efc4fa8da51bce28546ae8e6b25da47fc53e8a0f208e4f2c8278a79224a4114894904b161a2c84599906517f24a5c5538f1d279e34029c3c7c9270e1eec90a87cb23821f4c1a592571c861cbc3d793d7235e396c9b092871e9238ec7db8c1d1c6a39dc36790fd0f7e1db43a3874d2432487c1ed91b71dc938d63e487bb242a1f2c8e087d30696495c72192871ca248249b091b51d62368471a8e6d0f823b1492b87bb0f5e4d8494392150f9647048da8eb11b424acc9eb8e430e5e1db43a392190fa60d2c6b78c451da24cd491f8ec29c6b398c92b87c90f761ebc721872f27ae4d8494392150f9647048da8eb11b424acc3b6874f12824e1c33187d3069638d48c39043278e46bc9738d991cb62eac8f48a211fca2c5c60e89ed2342048483f92ed1bd632fc0b8910d070a325c3e08aa721f649dc9808bf91ac23c746109373218a3b9485391d4a21b1f24731919f06963f9492b83af221a097c132826d238a1f5c742928b0486385c0644deba01e326485752b3a70e1f4c3dd92150f960d2c92b87af1c763f3c3af92b3215d4e1e3dd92150f9647043e9834b27ae4a1c72d92570f5e390c3978fe526c24d0479786f91e321b3c97091b5024241fc7588da1201e32648575215a7ae4a1c3dd8e5b24ae1ebc7218e5124124d8490a86591baa3c6479793870f6e04c493d8083038637ac97553d7a50e1f4c3dd8e5b1cc6495c3d78e431ca238ec7db92091fca4d8471093d70cb21d0c3a28dd51e5e42bc9c387b7026249ec041802d269a070c06487c103964a3a9c3d2e3236a3ac29ebd2870f964f5c3dd91c124ae1f4c9c38e211c8639443978e3b1f6e48249b08c1d1eea36243ad86cf0da61b648da8eb11b424f1c96c91d120da363488087bf238614442ca91a1188a3b12836d2570f7647049b08eb1278e474496c906d0eb63ad49798c6d0fa6467c7218e510e5e482460e90111ab24abc6d291d5193a3b1469b81311f954f5e3e987cb233e1eec8e08e211cb6495c3d79361250e3d247218e510e5e30746fa93d71f5a1d9c33090050d9e1b4c36c86e5236a3ad49798eb118da36849e392f50f8217342e887bf0fb2363483883db202235649578d6d1e8e0674288905b23e94bd63dd92571c8639449048fe51cda4a5c97a5005a4ae4e1c3d78e3b1f6e3d929ebc75927ad396e3e992571c7642f49828df51eee49ec3db9385190a1ebc7db9361270e362436786d30dd21bbc8da93bb1cb5352e73190bd24ae36348088d4aa1e31f4c3ea8a83150a495c73192bb1b1a3c8487887c91fca482471d81d7039a4fc48588fad250e1eec9f58e17019238942ca92009c2f4aec92b93611b56020c8088eb10f6e4b8c3e582df1cfd43c695d90f11c2e1eea878c7d515062a1492b93611e324d147e790eb250e074c85a87af1ead385e95d8a83150a495c60e8e1701061edc75191a109a63d3c0e490f1216202dc8134e17a4ae4aec79087d5150639dc5429361183a385c7bb93350b2a493c7d7865d0f5e3a443db876702623f54802938e9c2f2a1474b927b2342385a81fd12f1f0a277c4fa8a0f279629cc830903f1ede2a0a92bd3750fa54d869b093750fa54d863e987bb25763f1a731d2c90fa5307660e92bb0fa5307660e87bb024e1f4c9ba8e6326c240746e08fc71bea30dc92b92e10f6e40cc041802b0f96070c60f8da12662419c98e8dc306860d2461a924b1891307e92a87af0fa94b869708c1ea4af049c92b8e97215a1eda60ece9b0f7537b66f683c11839335696487d2a5eb048483f53bda4523c729b8c2dd26e14f7e9ba8e58a5934b2495d87bd27be16849de92c925ea1f0495d87bb26ea33543df92790166479c3de93df1afa423481d92f71b723c448be92831d1e4f647158d5d187643e48858da11e623c9a66accd525ea1f0488c92c925761ef42d093df1ed243fc2c08fbb1b7a32d43e550ffa5924aec3de85a127be4ef27b4d2c925761ef42d093df1ed21f2c9de8dbda5924aec3de8dbd0a7a43fc3ea4f699ed22a0c66a92f50f82) (ReplayFast.packedGroup 6 0x1f549478781240a48bc78c8ed50fa53f4e7e993750fa53f4e3ea87af0f76428c7e98e390f964cdc9ac865d0fa642348dd92890faa4b246278c4d21320b9465492871d7e3ba46358f0d1e3248446c88e9b0f7d42663e98fd31c721f2c99b93590cba42348dd87d5213239fc6f98e2120f631847b84e398fa6423417592f30f753f4e3ea87d3211a46ec8138fb71ae2315c7e98e3926b24f343e593550cba38f271ccd710faa1f4c84691bb204e3edc62b8fd31c8e4a2471c93370f96197437f93559d561eea71cd4011c724d527e9c7d51dce1a5473b8fd325b54d56a0087cb010a423496486ff05ca4d548e69356a287318476a505999e633d47614dbb9d3636ea6a3cd470ecd3fae32e87af1fd53e1e7c390bd26093d067108e8d1e81352e6a590589f5f352c7d7503f9a9640fa6bacd75228543366a590cca67b4cf48a14f719ee2450a7f5cfeb2285497692e91429b1f363c8a14cc5998a450a97ecd4b25f93a2e7459142995332a48a14c3f987e450a731ce63248d480e9019142a51f4a3c8a153fd9a964ff27e0cfc120ad448e7e09122a0a7352c82953f79a964fda8d6d1ad228538767318e1ca04b398c8125255a4aa450a82dd05b2285402680491429d33398c74c4f259cc63c9293ad2752285406e80d91429967352c6595039a072450a94cce6325313cee6a58f3a9c5f38bc8a14d839a96360a610cd4b184141766a5905c9b03352c6c050d39cc6434a84bcd4b212d48d66a592349fef398c7fb5205a40a450a852d0a52285457e8af91429ddb3bb48a15337a66e450a7d5ce631f554cce99991429b77398c6dd4eaf9cc63aba900d201228548be9179142a42348448a152439cc6490a834d06922853f567ea91429d873b0c8a14e9d9cc63a72748ce91228536e66dc91429b5b14e48a153778a82450a7e1c4cd22854a462699142a5a313548a14ebd8ab6450a9b2c7712285439e73190e6a1bb398c86e502fa05e450a6dacdb522854b2e9659142a23315848a1501d9a9629ca61bcd4b14ed31fe6a58a7aa527151c8a14f7f8a7a450a74dc5952285427e731909e9dbb3a847f28edca1471f4c85187bb1d363dfc3ea929318fe30dc80e92871bea44649b28ebd255a1f2275ed1430f763a6c8518f7f0faa31fc80e92871bea44643e093651d7a469c723834b25a21edc96592911f864dda75ed14318fe1eec1a592d10f6e4b2c8518e9b1efe1f549498c37203a4a1c6fa911926ca3af46d686630f924afc95580371fca1ebc76c931f233130de63f87bb21463a6c80e92871efe37d488c87c126ca1f4c1a58c371dce31e47f491da986f3f048a18e631a961eec74d90a3203a1f4c96492e725262eac4a08c7f06962fe475091190f8249dc89792871efe37d45538c370f922c5c95f92ab26ee31f401b93f122564a6489185390f7e49ac8c58ca3039e35844ef91110faa05748a58fe323d21ebc9488d9d0f6e285468392ed23fe473c6cf8c5b141e36849988a21201e29ec53b93cb167a05ac823904514e63db499d9061224a4ef29b2d14319e633bc3e08db5198a380c7898ed39da61f4a88cd1190fa5428e9ba87d298af450c7318db518ad500684691bb28014afe76792be98ff1eec63f8e9b250e3b543e95293a526428a63fc7d30f964d6474d865918fe4d946798ceb24be1f529b2d1190f821f2c9ac93652662388475292d30faa450c7318ebd0f5e33ec98a93fb213d3a968a187cb1d2237543ea5365a2864d947528e909f833f046a5ce6314d1450e73187bc9fc73f8c8a187be9caf1f5436c8e569eab0b7c7aa52bb8dd61e6c3b350599f82448c82c8faf1551398e73192bb0fa5398e3ea8e631a96495c60e87bf1ce24d847a38f191b82401c3dd8d850f8249ec63d8ee50f6d3d1e3d78e630cba1cac7388c1d0f7e3d1c92b8d8d249e46ec6ac8c6d210f38843b2524f9a961ebc60e87bf1cee398c9b0924f0cba1cac7388f4724ae363481390871ca640446ac8e251f6a35c40e387c11fba3afc962929b0ece1e7c8eb4e539cc61cac32e87af24ae31b4843ce210ec931b68578c6d1cfd352e731872b183a1efc3e99257217a45446a593450cba1f5416e93411c4239fa60ece711cc6495c60e9087217a3c8c8758e53251246ac78c922b01061edc3ea91850f5e386a843ce711cc6495c60e90871efe3b6c74b91a10f763c6493d8ea30f6d3b6e92b90871efe3c648588e63183a020c05b87b725120f9490f865d0faa461476d50878fa639c4731925726c230748438e251e9e36ac04191a10f6e3adc3e587bb02420d2c7ab9287267e02dc758907f1b42403c64c90ae9eaf407478c8ea2a10f1f540e490871bea39c47ab87b724f61eea7abc7bb0f5e398c32e872b0fa639c492b936124f63d5c8d0918525c21d9a7abce6307ca4d843d7865d24c6495c60e8ea31e3214d42978dc11eae36147a490b51e5a46f47c18fb721c93ebe93b912f14424bf2729ce6324ae307485e8f231ca643aa738c7d30f76398c73893370f96495c1a592c526c239c43db8e631f5e3b9499a92d90b2a34fc6618f771b0a1f5296cce631ce21efc3ea87b726c24b2c7d78eb125b23b9465384d307ca3ddc92b8c1d22b23dfc78c872b0cba1ebc6c293410ece498c66091d51a6e3f2a8acce771eee37d48f38cc51dce45627d7c7b709a64b2c1f29257183a4a1c8c48dc11e32)) (q (ReplayFast.packedGroup 6 0x4b243dd8f190f5e4a649bb8e4b167a1f2c93b8941264635846ad91570f7e288469a87c9204a3edc71d8cdb22be3f948b593eb1b9632fc79c8b17150a44bc4f68dff1bee3f8c50a8c5b186e41148f793c127964074830904d1a2a2c045848b1d1a16352c7d7904b209247a45d59023250e424c75f8cbb154e4da492692291f1d408e5d587d50f5e4a649bb8e4b0f963f548f48d35162e408c331875917f2431478e93011c2a38fc97f8de099b71f543e993750f5e37d466d9189260a3e1c7d68cbf1b9636645d58de31cc940963ea914318ae391c3e9937525921eec5108d350f923f946ad91570f7e45ac93b8941264635843d78d891eca37d466d9189260a3e1c7d68cbf1b9636645d593eb204a1edc0168e651bc63a2c7e38f2f0cc6196473f87cb05d63d52732c7d523d234d458b87c9214627b493b912f25324ddc2d485a51c963992812c7d50e8e47a469a8b170f92428c4f69277225e4b2c81292991fb616a42d28e65954e281c6108f8e9c3742f49a28e1aa287450c6768ceb0faa1f4c7328ecf19fe33ec3d79075250e42f465b936d1b421f2c3dd834b236634d43e491431cca3b3c71d8fb719fe40bc83a928721de42f467d87d50f5e466c6778e3d0cc2474c9b687cb19da33ac65b8da117562fe478e87d323de4d9493992091a0649c41a590a51c86468475e925d1cda35d2721cd711a6a1f2466a93090faa47a48a18e430e5e3f944a0902f214627b46dd87bf150a36348388d59019201c43db83db14423f2c91a8c9d154e3c6472c50a58faa34d43e491431cca3b3c71d87af19f633fc83a9287217a4db43e58fb7205e43bc8cd8cef1c7a19848e98ced19d632dc6d08e430e5e340c9b290a31c9a02d401690a50f6e3f2c1dc8c9d1da23fc47d650758faa3b3c69a87c919aa3f948a18e3b23d22fe478e90a30fa647bc9b29273241225046b889ed20ea1f2c9179309232a00b43db8eaf0f7e2a148168aa70f7628849388eab277548be7678d350f92450c9048fe51c7641d43e587d305be4bcc3dd50758fa6450c66a8d710faa41d43dd919518da4d149f550759a6a1f248178e4d005a1edc94890749ccb2fe43e98f1d0f761f543d78d350f9233548f78fe5214649dc89789ed1bfe250481792991b5a1efc9358d611bee3f8c50a8a8518b630dc6a58faf208a412c824937722862c5c9e08e650e5e48bc7ea8ed11b7228849e5901d20c2413484a928721263ba475f8cbb268a2a9c65f8dcb26d2392c7f98fc90f962cf469b8de1249a430c378926ca12b1f54817929926ee288439787af1a6a1f2466a91ef1fca469c6d687bf228642546d08c3f217a39849a28cbf1b96503472587cb04fa0b9c8ec8f170496031a61fd02f2532469c87785ab140e33ac61f8aa70faa1ebc6778e3d19f21be26dcd0a3205e4a649bb87d51da21d2c7ea8d350f9233547f291431b5a1efc8b591ef234e47a493b912f13da37fc4a0926b1ac237dc7f18a15150a316c61b8d4b1f5e411482590491b7235c46758b170cc6198432c93850eb21f2c59e8bab218a359498086110f6e00b4637915d1d0a0b7c8388f3501924a1c6218c3f21de4f641218aa7214e37ec2d58ecb18a6281c97d93e51f5548be39787d50f5e450c917928723124d147198f38a45f1cbc3ea87af234e47a469a8cd5214640bc94c8dad0f7e49ac5429143128235c467589ed187e42548778aa71b42429c6fd85ab0b4e281c79c86d7245e427c510905b0ece3c6427b90eb13ae4eea82dc7d523d234d466a87bf24d62a144a08d71214627b4330938518a64eea917c7d523d234d466a87bf24d62a144a08d71214627b49688e2f24e628849c293bb975648d2732cd350f923f948d3902f25324ddc8a187d51e063edc81c90ef1cca169c7ea8f74a073450c81787d5250e46249a28d891eea1bac3738ed11fe634dc8614e659a6a1f2481792991fca450c7818fb70faa1ebc8f791a726ee33ac6778c3f21de2a9c2d585a7140e36247ba87471da248f45108e6519f238f481c90bd27761f2a67cd2771a6a33544a090a3205e4a646d687bf24d6358489793f71f92378454289ed1bfe37dc7f18a1518b630dc82293cf0faa47a46a58faf209641246b886e919f22eac86292350e8a48ba732c6e51cca416c3db5143a6ea1f4a69ac7d50f5e34d485e928727b634d494390bd22861f4c9ba8f011f621f549f7929b0da63b0a780c7d30faa3c043e58dd50faa4d648dc8cef20b1450e69a90bd250e1f5462b8d849eab1f2c7aa9070a45f3c549784d358f7634d43e993750fa63b5478c87d50e5648bc73b914323c619749a08e21260a37d462b87af28063b9c6a392051bba503c69b87cb192a0b9c78992132186356c7238d891a2a4d3c3188fd71f3d484e96591ad24261eda6eed0a3240a478c62b8ddd245e1f546af9377253240bc88f933d1c8e14448658ff8a2871cac76a8f1918ae1f546c287af0cba450ca018feb279a351c92892991a6e4ddc6af4d359bba48bc3ea8ecf0fa64dd46c687af228634d43e99375260a37d4851872b1daa3c647678fd30faa1ebc32e91432806345c6a387671ed6481463692071ffd377691791e7260a4dd43e9522f8f7e3a6c6d687d5245e34b496890dd1a6a1f4c76a8f191bb948be917928e9c7319746a3522f8fa63b5478c872b245e19746a3522f8f5e1f52947d0a30f7e) (ReplayFast.packedGroup 6 0x3b3c97987d325924dd48518f21224e2eac4a08bf926ca35c4676902d21621f5478e87bf150637d48f487af1de231b496291871a523cec71c9202a24f46b497987d32592428c9ba8cfb1ae23b3c89393d121d6454485e9339204e3c646fa91e7232a1cbc7db87d50f7e393474d8d3d0a1a4fb49008d450f763aac3e552f3a5e640ec9ba87d2a07746b462b9143250e40ec3dd8a2123623a9c63f8fc1214627b44a08ecf21264c1479093450f7e2a0c7c290470faa4ec499d87af142641247358c37208a4f3c9fa8e070fa62fe47788f1d281642bc63681e912b240fc7e48de127fe47ec6b090cd1afe4eac89386ef1b2d47ee3ea8ecf23f64c2472391bb1b2f3c7c81352f3a5e63b3c3e993751b2e3dac3e58659223242f464287d4a23346b48a191190fa64bcc9ba940b1b2e1f2c3dd86591d1a3dac7898ecf1f321f249048f89237e1efc74d8e9924be1f527ccc7d31d9e4dd47908f9926661efa88cd1431d9e1f4c9ba92f31e42365c3e58f6b1d1a4b447e191191bb64ad487787791a4e44d46ef53339d363a646c287d49f3346b49ba91e71cb23eb46308f990ed54bce8d68c5725e61f2c3e987bb23624b2451090a313da25049ba8bf91d1a4ccc32c8ecf0faa47a43d78dd7204e3df48a88fad1756375492f8f2f1c963c749918ded271a32ca6ebd1271bad3df68d691e70f7e3a6c6fa87d50f5e3edc7be8e571b1247943a6874b0da64024274903ca5e71f547468ecf0f5e1eec97987d30cb24ccc9ba834b0f6e3aac8d687bb009a3b3c7908dd724aa353c8c0863f26d64202979d1ad0f7628848f48ecf0fa62fe496493750696250475592f318da0bac6d78f9b225e358478e8d13a28646b462b90a323624fdc7e48de11bee27b46ff8a131fc64e7461b8d83279e2c2c97e933b27ea3a9c63f8fc120922eac9ba8ecf27a643346c68d131cb235646cc92e7197e35b46c287c9162e3082746cecf1d1a4d643e587d326ea4bcc3dd4c57a2862aa28d6c7c12287450c8d68c571d9e3fbc3ea91431e923c349bb90bd18ae46b4943905924be19646cb87ca9e931f548a18f0d26ee42f462b87af17f23c7494391ad205e33fc67d90ef1e9232a48ba90a71bf616d42d987cb154e281c70e8a2120b5315e8a18f0d26ee4a1c62b902f234e381494c4c578f761f548a1878f18ae356c6b98d350f96196498c4d35a2861f4c9648f0d235a3c4c69a87c91da63a3416f82eb1ab23b943db802d04520134621930c9dcb3c349bb928722864b2c77285af25314c663ea91431e1a4ddc85e87af0f1e356c94391ad2632497c92190d89e1b34d47f287c8a6ef1eec9bb91ad1e1a1edc69a87c91d5e1efc8b587d522861f4c9a293eb28154dde8d68f0d0f6e4b2c94c87d5228646b43dd934526ee3c4c3d792771756392c8fc52778faa1ebc8f491430b5a281c9bb8bf91e3a46b43e992c921463abc3df902d154e49dc4a0926b1ac234d458b87c913da44bc76a9305268a372c65f93691c96288461051ada6ea1f4a786cd350f921f4c964802d1e1a46b469687cb1c3a3cd43df4e1da2863a6c6cb8e1c9e6b34d43e487d325923c3401691ad1a5a1f2c79a82df0f76490e8a18f131da534b63ea91430f16428c98293450f5e392c6968fc326ee490c94c87bf1d9e4a928abc7b7005a46b28a1d14322ae4a1c62d8d891bea4c149ba87d298b7316c7678d350f923edc71d93750fa5455e8a18c5b1d9e1f543d78d350f92455c7b28fb71c764dd43e95157a2ae4dd43e95157a286455c3df8c5b1d9e1f543d78d350f9233549048f4d1b1a3f946fa8e770f763e1c65486590ebe1f4c3e593eb1cfe0b7c17592cd0faa316c69a87c91cee1ebc8518ecf22863d346fa8f8719521d7c33085d31c763edc790874b1faa1edc9658ee51bf6474c8ea91d11e9539de7678e8d26b21f2c97987baa287455c3df8c5b1d9e450c3ea8e470fa64dd473b879f198a40b494387bb1f8e416273bcd350f92316c76787d326ea38ec3ea86d31cee450c7908e910f5e3df46fa939b1c064e043e592f30f754e6e375939b217d455e73b8c5b1d9e1f543d791431a6a1f2474d85cd22ae1b4c74e8fd51efa38ec9ba87d2a2af3a6c73b87d50f5e450c7b091571faa3a7273bcc5b1d9e1f5469a87c91cee1b3c3df85cd1b123edc71d93750fa5316e3ea87af2286315c7238c5b1cee1efc6d68e9b1ec23f5486e4c5b9a6a1f243ea87d31fca4dd48a18c571c8e1ebc6ad91570f7e316c394926f1e0a214c7db8d891eca37d476887bb26ee4c147c3921b253246249738cbf1bc5316e8519277225e27b46ff87d50fa64b244a09143264635846fb8fe3142a315c7238d5b22ae2a1462d8c371a963ebc822904b20921efc69a87c923de4dd48f48b170f764f0451093cb203a418482690251a2a2c045848b1d19b639647308aa717563f245fc8de11c2a3c7266dc7d50fa64dd469a87c9259240947db8e3b0f76450c62b8e471ab6455c3df8fe51e3232fc6e58cdb1b564b2c3db802d018a4d5c9438de299b71f543e98d350f924b247f293752286315c7238d5b22ae1efc8b587bb1e324fac65f87af24ee25049918d61144240947db8e3b19b63ce47ea908d1e0647bc94c937722be392c3e58d0b217a4e149f382e704fa40b465d83071fe631c469b907118ba32549888d691b29342e3ea91432146315c72387d326ea))) (q (q (ReplayFast.packedGroup 6 0x44bc6b091971bfe4bf46fb8fe327ee284c99d939d1f92412461b8de11b064f3c9fa8b0b27fe381c59a91430a6a14bc7d4928ca287450c8f490a313da4a14a018d4724762fe490193e51e3a2a1484b93d29beb37d48585151a6ea454485e8df59bea3f92679d1ad26ea428c6799287231240b49a28e9b1f864a147714fe5a35a428c81693451f864a1274dd1ad25e6428c9ba8cf3250e40b43df8e9b268a478c7f287c90f5e4f3432e8cd70e563dfc76e8767245a4aec723879d09be40e2771d1ad26ea33cc943902d21464d148c48fc31dc61cbc91e8c730e8e3dd43d78d491f1a1bac8794ee3a35a4bcc3e5937519e64a1c81687bf1d363b8c93a91a11e4949d68d692f326ea33cc943902d0f7e3a6c7718cd71e493f0e3df8e9b1f8649d2679d1ad18ae450c67987c921d62eac58b91e925924dd465f8ca11282428c4f691b11b421f2c59e8d6525a21efc542926b1dee448c8218a211bfe4bf4509933b1cd6412461b9045279e4fd47038bf91e3a30846b08ec91eda2c2458e8b351c2a41946f08def27fa2eb44fa8d8b13be418c4ea8e0d25f62cba968d2d117f23c72968cda10f962cf467992d10f9243ac5d58fe5162e1ebc8f4937525961edc016912b14422fe462b91ad228646c485189ed1f0a4ec49e18c7f1f82284c7358c3720a24cec82492c91282414c9e78e2b0f6e08a4a00804d005a3a6c1a58bab26ea3f6473a92c7070a47fc6f092291d0240fc541930b1b5e479c6c6902f1dda4522965d2f318ae46b48d890a313da3e149d893c318fe3f045098e9b25921f243e58d65162e4dd465f8ca112824b2c8738ff7144239ac61b905120a64cec9e7904927ea3eb475d8e811bc22c2ca0293ad20b93aee8a191ad21463a6c9ba8a831d7637f48f38ef70b06144c7158729229a3bb265fd1ad197e324485c4e81a35a450c62b90a31f0a25044f691b11d013eb68d6914318ae46c485189ed1f0a4ec49e18c7f1f82284c5108e6b186e414499d90492592250482993cf1aca0d2c9ba8ca11e323eb49ef925919222a0c7b68b09163a38546f08e81a7fa3f244fa903f13be3a049d091872085368667987c921d636843d79254a5a346b43d792d125223f0c3db91a10f9619647258853222946868d687c925221edc01691a11fca4dd41a5804d225639b2875d37521d63c649c292911f861edc94293e6a70b46b497990a322a2479c3df8e9b1bea4dd48758f190f5e4e1485e8fe524ea4a147f987cb27ce3254173827d0f6e3c4c18392cb0db6439c7b093990eae144a679d1ad25e61ebc96493751942428c32e872b19e643ac8a88f23217a386c78c8cbf210e479c66b87470e961efc7ab8e9b20d2487c3db901b1aa2439c9169371281e0fa4988857f18d61f2c04d8c63192a0b9c1838f132752395c6b18f8299e736843d791e91b0a4f6c679938d1b6a335e8d692910f6e3f547e192d10e5619743d7911519ae38ba6dad1ad228636d45d592c926ea428c4f6925f0f7e479c72c8c6114424a346c0838502ce44247a0924921514a365fc8f1c9b4346b49648da1251a398c6c28e2119663c649ef917724be1efa659c7af27b63614679938d27de4c8c5d5872b0cba1d9c7ea8a2124be32cc5fc8f1c996746b48a18c571282410c8d88d6121464fdc7e48de113da37fc5098df71fc64e7461b8d83279e4f0c63f8fc120a24cec82491e91b0232cc78a92e31bda392a7bfd1ad205a4d143df87671d363f547bf4e63a5e646b439587af26ea454470d91e71faa398c3df528da35a428c395865d0f5e4dd46da902f251a361472393a521d6454485e8e1b223e3c648f38fd5244936863e48fe51b4242f4a0692cb22ad50368d692f3214645448f387bf1d364dd48758f190f5e42f43e48fe51fee5034942914f0f96439c64a82e704fa3c4c18386db27323c7c78285129b4346b462b8b170f921ebc8f492c926ea32844a090a313da46c45d58da119de33cc67a8db5271a4c8c8978d611c42453c84f8e9b0f7e479c72c8a211f5a32fc6e5929318422fe478e5293a5e636d47259293253138868a18cef19e64e345d58bdb0f5e47a496490a313da38841a583430f9619645108f8d1faa2fe47ca8d8124bf3a6c7bf4da1a35a315c5d58bdb0f5e47a49648941214627b48d88da11c420d2c1a187cb26b21964510925f1f163e3437c929d1ae23f543cf8bf91f2a496c3df8a8524d64bc491a525ba5e640bc74d8ff724b648f47b14da18f923f946d090f91b564b2c817928d0f6e497c01686591fc23a2c3e582eb05be3a1a87cd2f3235a450c9ba914f17561f245ed8da11942427c74d87bf23ce396477b8a211f5a32fc6e58e2b21f22fe47ca8d5d23264a0a6aed1ad18ae4b244a0926b20862c5c3e491e9214627b48d88d5d227e35bc6c992851841364e8d692f32286479c964926b1282364c6f28c41232634c28a7d1ad0f923f949488fc3229e45dc3db8e2b1e3200b4942912b0f95427e979909e994346b46508d9926093dfe9798db51efe439a979d1ad25e61f4c9ba8cff19da33ac9628f191dd21eec3ea87af1b1e32da962c7bb0faa46b462b8a21258a4a1c8d88ecf25e61f4c964937521463c848938bab13da25045fc8cfb26ca35c46768cef23d21ebc9568ef122ea1f2494b8c6d0f9647bc9048f1d230e49cc73a9043246a344c5418d8d1b4d4b168d68c572362) (ReplayFast.packedGroup 2 0x351c7ea92030f7e424c9ed90d298af46b467991ef0f924dd48518d7d1e4235dc32b8c571d42478c67e928721261ebc9a287bf2806351c9014c57a35a315c8d88a211d4e31fc7e08cf321464b248f787c90cae4dd46be8f211aee25044f69151175647a43d7935924c637d494393db27de3cbc9c693231fd6)) (q (ReplayFast.packedGroup 1 0x1f4c62b87cb19e647bc3e483491afa35dc9ba8c5f235a4dd47e392f31e324f7c774925d0f7e497c6c252f3a35a4bcc32e87af26ea428c79094030ece) (ReplayFast.packedGroup 0 0x7bb0faa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1102000200000000100012000000000040010000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1102000200000000100012000000000040010000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1102000200000000100012000000000040010000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 126, 169, 172, 188, 225, 241, 248, 252] 0x1102000200000000100012000000000040010000000000001100000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 63 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j6.mp hpred)

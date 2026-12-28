import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da374668c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1141d9)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a899) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ca38c62865)) (.fork (leaf 0x11518f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca334648c5) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1942a845)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e61dc39863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x139842))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb6565234)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0x10b139) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc214426811) (leaf 0x4207c0e81b)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b235462855)) (.fork (leaf 0x1021c434831) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c718c7)) (.fork (leaf 0x10e195) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1d239c728e3)) (.fork (leaf 0x1ce35c648c7) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233464851)) (.fork (leaf 0xda1ac3284d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d6394718c3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5b036)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbf57723a)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda1341680d)) (.fork (leaf 0x1101b9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3382f) (leaf 0x128820))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ca31452865)) (.fork (leaf 0x13625449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x10915f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x10f1c5) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61ac2582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846e8d9)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd219c32863)) (.fork (leaf 0x10d1bf) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x85)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xba56d236)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(bitC h 33 1 1 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 30 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1622a452889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de39c71867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb255d2b8)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822c456891) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0x102159) (leaf 0x1da394568a5)) (.fork (leaf 0x19a324628c3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1822e45b899) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xc357f23c)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3746684d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e43a869) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45a899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x107147) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1762d4598a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ca33462845) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62b45588b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61ec39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ee2e45b897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xb8569236)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15229c52889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x2022043c841) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x15a29416825)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba35462855)) (.fork (leaf 0xee1d439853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ee3cc738e3)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e234466851)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1c631c61883) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x6a054)) (.fork (leaf 0x1722dc5a899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xc157b2f4)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a433849) (leaf 0x121812))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x104a07) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x420740c815)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c436869) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa25449815) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ae324638c3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e234467891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e638c69873)) (.fork (leaf 0x1da2c45688d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1d239434865)) (.fork (leaf 0x2023045f8b9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x4f01e)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbd5732e4)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 99 [100, 97, 107] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1101ef)) (.fork (leaf 0x1d22c454889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18628c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5683d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10ea1b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb4561234)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e22c456831) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e63ac71863)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ca334628c3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b899) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c629451883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc4d82302)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3346284d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12222408809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2d459893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1da3a472865)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1da394668c5)) (.fork (leaf 0x1ca354668c5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61b43582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba15422815) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61dc39853) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722dc53897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11b806)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10e1ed)) (.fork (leaf 0x1111a7) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c1081f)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ea3cc728e3)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234466851)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d639471863)) (.fork (leaf 0x10e18d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c631461883) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d439865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x6604c)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc05792f0)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2b452825) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2f45d89b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1151c5) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12581a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1622b45288d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846e8a1)) (.fork (leaf 0x19626c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x1141bf) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x87)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xbc5712e0)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(bitC h 33 1 4 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 30 1 3 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61bc3686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1d22a452889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x10c14b) (leaf 0x2023e4748b9)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb355f2bc)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e22c456891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x108159) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ca324628c3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d432855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c48821) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xc3d802fe)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3344684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x120890))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e434839) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da39452865)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3883906a0cc19031442044) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd219422825) (leaf 0xb956b236)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 98 [100, 102, 106, 114, 66, 34] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 2 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1141dd)) (.fork (leaf 0x20220430841) (leaf 0x131832))) (.fork (.fork (leaf 0x107151) (leaf 0xde19c17827)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61d439853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb155b2b4)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1c634c61883) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1c23646b899)) (.fork (leaf 0xea1cc32855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x72064)) (.fork (leaf 0x1722dc5a839) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d638c5586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13c848))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x11e88c)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d21c434867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43d83d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762cc5589b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c436831) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62dc59893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1ae33c648c7) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e634c59873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x2023045e8b9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x5702e)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11d80a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1161ef)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15224444809) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba15426845)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61dc39833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f47a8ed)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x110197) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb5563234)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10e1b1) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da39471865)) (.fork (leaf 0x11018f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ca31461845) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b839) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1c629c51883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11f88e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3346288d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a839) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ca354648c5) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61b43584b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4778b1)) (.fork (leaf 0x1762b45588b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215422815) (leaf 0xde19c27847)) (.fork (leaf 0x1822fc5d89f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c69897)) (.fork (leaf 0xee1cc29833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2e45b837) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb6d66234)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c428831) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722d4598a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1ae33c638c3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d6394718a3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1da3345688d)) (.fork (leaf 0x19631461883) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5d03a)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbfd782ee)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219c32849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3986b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e62d459893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x115623444))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1131c5) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023846e8d1)) (.fork (leaf 0x15626c45883) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1101bf) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda19422825) (leaf 0xbbd702de)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(bitC h 33 1 3 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 30 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 3 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1722a452889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc31833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10714b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb2d5e2ba)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822c456831) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e639c718a3)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x104159) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1aa324628c3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45b839) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4c821) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xc357f2fc)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120810))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e434859) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x19222424809)) (.fork (leaf 0x1722d44c839) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10f1f5)) (.fork (leaf 0x1762d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1da39462865)) (.fork (leaf 0x16224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1ca35462845) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61bc3582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d62ec558a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19623445883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61cc29833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc7c881)) (.fork (leaf 0x17e2dc53897) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xb8d6a236)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21a432829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10213d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622a453889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x10e1dd)) (.fork (leaf 0x20220438841) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x7e0dc17827)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x112a23)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xb0d5a2b2)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233448851)) (.fork (leaf 0x1da1b43584d) (leaf 0x12689c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c632c61883) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d439855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6d05a)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d638c6586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11e80c)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a433829) (leaf 0x121892))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da394668ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43d86d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba1540e815)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c436851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ce324638c3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e638c59873)) (.fork (leaf 0x1da2b45282d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x2023045f8b1) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5602c)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbdd742e6)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x114a27)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x20230440841)) (.fork (leaf 0x1822f45a8ad) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61dc39853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x110a1f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c53867)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb4d62234)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b635469853)) (.fork (leaf 0x1da1b42682d) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d2394718c5)) (.fork (leaf 0x10d18f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ca354628c3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc4c839) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15629c51883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x11f80e)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3746688d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021e43b859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1722d454839) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d239462865)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1aa33462845) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61bc35863) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762b45582b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6785f)) (.fork (leaf 0x11e23445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61dc39833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb7d68236)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a433829) (leaf 0x122814))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1161ed)) (.fork (leaf 0x1131a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xda19416825)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba35462895)) (.fork (leaf 0xf61dc3a873) (leaf 0x129822))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1378be))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1de3ac738e3)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6394718c3)) (.fork (leaf 0x10f18d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x19631c61883) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x6704e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17e27c4781f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xc0d7a2f2)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a433865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2d452825) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x102a03) (leaf 0x130830))) (.fork (.fork (leaf 0xe214427811) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2ec5589b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x108a0f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762dc59893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1de3ac678cb)) (.fork (leaf 0x19e324638c3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d639c728e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc35863)) (.fork (leaf 0x1161bf) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x4e01c)) (.fork (leaf 0x16e29c4b837) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a472869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xbcd722e2)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10d1ef)) (.fork (leaf 0x1722c454889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0xb215429815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61d439853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11a804)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622b448831) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10c159) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1aa334628c3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xf21dc39867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc54839) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844f821) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc4581300)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21a433865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e636c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762d459833) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea39462865)) (.fork (leaf 0x1a22c448889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10815f) (leaf 0x1a233c668cb)) (.fork (leaf 0x388390660c818a30842044) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x116a2b)) (.fork (leaf 0x15623c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x20238440861)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1e61ec39833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5)) (.fork (leaf 0x17e2dc53837) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c64869)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xb9d6c236)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 98 [97, 100, 102, 114, 66, 34] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d22a453889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1151dd)) (.fork (leaf 0x12622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10c151) (leaf 0xee19c1b827)) (.fork (leaf 0x1822f45d8ad) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea35462855)) (.fork (leaf 0xf61d439833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d239c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb1d5c2b6)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622b454831) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17a2d4568a5)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x79072)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xc2d7e23c)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021f43683d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13e25c0f817)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021c434851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ce33c648c7) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x2023045c8b1) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5a034)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239454869)) (.fork (leaf 0x14227c4d897) (leaf 0x13b846))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11d88a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4778e9)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xda19426845)) (.fork (leaf 0x17a2d45683d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e2e45b897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb5d64234)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1101b1) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea394718c5)) (.fork (leaf 0x11218f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1aa334648c5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xee1cc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xc658523e)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fc56c437191762ba21b7c6090bfd0da67a581e31e990d860808ad881f72b6458e80fa813302642db8ad8869f3964736434d9d9a076c767433d9eda0cf21a5c78515d90d1e3718ae086872b9c24482fa865f0cbc7bb433d865e3dd219dc9c313822bea19cc78915d90cde56e848905c90cd647a8afa865f3dc40f38f7286571a8434f818885df222c19541f582a607d4177432d8c8a27e2195c889031106f60de8adc85df0bbc57043258f0a29bc4ca432195c619143934319911e062217fcae705fe2d0c17d42ff85fe2b9a04cc0990b722b82177c69905dd0c3e26d8aee81372b842dc809a85470a8c14f8182860702442ce8ae885e72b740a88485043d0b6615382d8811b022c0468a7315d1056e469815b11b10bbe5708a9d0db10bb60a8840085d729cc53042e98342181c32085fe85cb06dc56e42e392e225cc0c442e1876e13fc26b42df926224e457d42dd8a062aa457042d9854a060a046c08d0d610b5e57084ff012e0802163c103020a0632162c86f10e60622161c097153a2b82160cad706fa022c06a42bf86660cc40c142bd860a0c2c0c642bb9f263e8a11fc23f1b990ae611f8dca856b08fc6e442af847e371a14ec23f1b8907be0f78cde853307bc66e429783de336a14ac1ef19b10a4e0f78cd683ef07dc668429183ee333a147c1f719990a360fb8cca851707dc66441f983f232ca144c1f9196109fe0fc8cae84e707e4656427183f232aa137c23918a109ae11c8c4e84d308e462642678472312a131c20b185d08861108c1e84c3088460e422b84563042120c22b181d07f6600824103fa2fca12cc24117dd095656a87b0849f2b442cf424d95a21582125cacf04e504de567813681372b4c04d4249923e2baa123c78b15d909160ce859710f2164a121c0fb15b108fe6e081ad1b8508c637286e70dd21bac0c9886310ce2bea10fc1b315b9085602d8ae683ff022c04341fb92ea25dc0c4402d95ca0b2c01682d283f3329c0d08ca883ef3314663815382a62b720f9ccb5165232da0f7ccd3039a3352071cc7b01c631f2075c0eb191a31ec63e81f301d608cc11c8c8d03de31046288c6301d6323c6358c7483e731545918c5683df31f463d8c37163e30e2075c24301d608e46298233188a08c461a8221184a07e40fb81fb03fe08540f981ef1f423e7c5da41ef83de2f0a0f9c1f317a1085610a8bda83ff07fc5f441fb83f62fe20fbc1f7181107e610f8c1681d708e4119820b044208ac6338c6918aa315c6288c41188630dc61c8c31183e304407581fd03f22fc45f98bed17c2049c5ef40eb98022fec5fe80eb047d090e6358c78848309045ee819717bd09060fc8be0847f178c56c4239988e072c6244233841608c4619420b846608e410581fd03f2300c6028bfd17e22fcc5f68be1023e2f7a11cc22b182508ce1108c20846308c4115821f182908c61108c228457302c0d88c0c844330640ce8c1a843f07dc1058c0683ef07ec0fb8bf683f707fc0fd8be683ff08540ff8bd8842b085410f8f9f1f3a2eca10fc1ef178108560f98bce841707dc0fe8bf483ef07ec0fb8be483f707fc0fd8bd683ff07fc1058f9d1f362ec2105c1ef177d07fe0f98bcc83fb07dc0fc8be283ef07ec0fb8bd483f707ec0fe8f9b1f322eba0fec1ef177907ee0f98bca83f307dc5e981f903f63e5c7ca8baa83f707bc5dc41f983e62f1a0fbc1f703f23e647cb8bac83f307bc5dd41f7979207ce5698bc483df2b3c5db41eb80122d8400541e980122d7c00541e780122d7400541e380122d6c00541db80122d3c00541d980122cec00541d1800a2c2c00341cd800a2c2400341cb800a2c1c00341b1800a2c1400341ad80022c0c00141a180022c04001419d80022bfc001419780022bf4001419395aa2b4457b418d95a62b3c57a418995a22b545794183959e2b4c57841819492002a0bfca43001505f651f800a82d3255400541678f92001a0b2c7c7000d058e3e2800682c31f0c003415f8f7a001a0adc7bb000d05663ae800a82af18ec00341558c72001a0a4c62f000d04fe3158006827b171400341318b86001a097c58d000d04b62c580068253152c00141278a92000a08fc5470005046e00385430009046600185390001045600185370001044600185330001043e001852f00010436004852d001503d6004852b001503ce0048529001503c6285800881df128400440ed893e0022074c39d001103961cb800881bf0a7400240cf85320012066c2970009032e14a800481930a4c00240c785220012062c28f0009030e1468004816f0a2c00240b5849a0002058c24b000102be12380088157090400440a982ce0012052c1650009028e0b18004813f0584002409d82be0012041c15b000902060ac800480ff055c002407b82aa001203cc11f000101de08d800080eb04640004071816e0012037c0b5000901ae058800480d302bc002406781560012032c0a9000901860528004809b0204000404b80f60002024c0770001011e03a8000807301c4002402f80de0012016c06b000900a60348004804f019c002402580ca0012011c061000900860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x162e1fd8df28b030fd4700423f847e160423e8db08b030ff46df42b98572160423e8dae8b030ff46de42b5856a160423e8dac8b030ff46dd42af855e160423e8daa8b030ff46dc4295851a0a5c215828f997a0a3a146c3e519d109ce2c08295051a09cc65d458187ca339a207c267036e0fa4130824104b2103a2bfc61715bd09267588eaf04923abc1bf8eb084930924574438b92962b641c58ae6820316d456c80990b5a0402091c1a102ee052c0914087833a02ec04b80868aef06841b7457595322a7454f82ed15c115ce1508ae685c30b8457742458bb21a2c122456195d624345b689128abf2b7c35c8b670d6d03ee07d80fe8173072c05c45578dc22b822aac6dd15c1154e3598ade8aa31b7c570454b8db62b820ecc1d90ec115263338ada86a30d445744547835a1dba2a1c99715d9036606c8ad68a7f1c9457145398e422b8a29bc1cb0b9514ce0d6825a8a5f2064572452d902e2b92295c90d15d514a64878aea8a4b0684091435386a62ba21aac35515d10d661ac8ae886af0d5c5744523839a18f228fc19d010d034e0698ad681bb037456b451d81aa2b5a28dc0d715ad036e06d8ad685970b2c5724511832e00c20dcc1b915b912961648ae483c7078c25241b5836a2b720d3c1a715b501ce0d880728347068c56d41a983522b6a0d5c1ab15b5143e0d085fe840b08145704207840e2b82104c20915c114364858aea85f30be4573450b85a62b92168c2d115c90b361668ae48a132664576450793362bb2281c66515b513d632f8ada89e7267457644f190222b92277c1e9158513b640a8ae486030c0457342f785ee2b9a274ca6515dd13960f58ac889bb297c57744db8e4e2b8a26ac6b115bd134e4c98aec89a3298c57744c794c22bba07cc0f915b103de07b8ad8898b17bc56c44c3833a164a260c5eb15b112f62f88ad8897717b456c442f8e522b8a20fc72315c5106638f8ae2808b106420f8af8808701140218ae50abe2b6a215c27f085e326c64e8c93192231ac56b810b15b231ec6408c6f085612e662a8c570947175c575442f885e31ec2518ad718d631bc21584b798aa02fc62b44b59d0a0e1474341a5834a2b6a256c2ab055a060a255cadd02ee052c10f44a995d6242c5c8839e864b0c9457640fd81fa2b62207c40f17fd10be2178c8487670ecc7b344a787663d92251c42f190d0fa61f48c2a836f06dc61d44a195ca00fc01c82cc893f2ba43c289271165126e56f859b093512764098ae489372b7c37486b4861b38d41868e36893335a43768d6a892b3a144748e86891b025c245c93b15b1121e57282cb01920b32240c7ef121911fe0e8818c88fb369c11e8da488ef35dc6bc8d691ad6357459c8d54859f0b3c572447595ae035459080d288e7175438f44718e621c82237c151081111b6572846b85a62c3c167446580ee01d410f41bb83762b72231c23d0e8a2b7456c848f00b6087a230c14d15b9117e47288e115f5117656b80dd161e036222dc48902de1162220c55b102108f65718441047a2b72220c74b15b10d962da85ea85fb0d944748ae884d70bf457342638c9619340c44239832e155a119cadf0d722dcc35a420b95be29c430586b083f321e443a818881d738d418d8e3681c72bac4878b9b12150386220844303de07dc21480c1998607e4135826301d6082c1198239194632446528c5518d6038462a8c91184e030456b40e1985e310c0718c5718aa324c6488c37187203842ef8ad881c7314461f8c4f18ca31d40718c8884c7098c62f842c84d731ac1358c75191603ac652444387ca33b2220cd0119fe11040f9ccef03e633c2220c429087732fc148829908670f946754429851210cc2178c8b085210de1358c76886732842178431990a31ec63e8c9f19262c94648442f885210b66358c728857105462d4429882a105e1318c60882b09a42088413044208ac20781fc88270fa46164411836e30f2207cae715ba2ff402f8bfa87fb36cc0ec8db487f737b40e88dee87eb2bac6fd87ef1bf90fce5758ec1127a3afa1f8c3f115da3ce450e8f3687e32b941f88aed1e6e287c79c43f195b63cdc23d8f3887672bb47b183b31ec10fbe7c181e91f0909be7c581eb1f1909ae1318c6504de06dc1198c4084c709ac1f783e904c50fbe0db8c3e87d3309c56f8c2906062b5a1f2cce115c6193c67143e395ce37841408dde8403080457043e195be29c41efc6130d610f7656e81c5009e0b920dbcc37013230e20d9cadd036601fc0db43db8796293427043d98d6e2b7a1ebc94f0f690f560a980990dae08021e9cf15083a3c5a1e8caed13322e1c4cd43cf8d5e2b7a1e6cae508f600b21e5c3b315d90f2626e8aee85ff2b9c15e818d00a20bfa1e3c96112c606221dec66115b50ed63238ae287672a1456f43b188ba119457c43af8e621cd456b8adb0082035a1d6c3c7078a060a1d5cae705fa0c0458a894b15b10ea6430886b03250e9e15e82cc874b22cc57443a3932a2bb21cfc91115d50e7678a89c91e2d0e6e4898aea8733102c5968404820304040c981d1058d0e5e56e8ae70686122419b82f70366030c03f818c8633224418c4395953a0bcc57043918faa06221c7caeb111e1f54486438d95c61d1434c8724870b23e4479819286f72cac0dc403380662b5a1bbc96f12da062217dc2fb15cd0dd668e8d3281ff) (ReplayFast.packedGroup 6 0x214648d852a8ab315a42ac8238908b0c347148e091c2520a671f8e41061a38243684827865e18ac19e8816903f0e2c17b48138e622b7a31ecaed14de1dec1d140e18f4e18f440f8d031032204c070481f8856038240cc7c719dd1ec676d83c31db91e9e65a8aed0afe32da3c7c78f15b90aee15d8ad68f231e443d88ae484932b5c12487a715c9205e7c0863890270a54214481189061002406c9df13ba064a404cc9302163242403caed15ca1e04297816509a520163bc83a28f6b2b9448d87b480af015c01a416792be29a201ac0350a21057e0af816690032b7c373861107b11ffe50e8aec8ff309f4299452d8a5a14ba188c31103191fde68b81d51a311fd668285ee882b31ac20a43ef94e22b7a15dc2bb00860fba3f8ce3f1c2638a23e4cf1513be3c5a3e3cd17039234623e2c405168610223e1cadb0c1a19bc28147bd9a7e351a3ddc10515b11ee63bb85468f6f124456e47b5848e04ba05cc09501711ece02781b48f63373c19c8dd08f4f3abc3818eb08f2b1b943ca452d96c614b23b5cae10dce1daa3cfc59703111e6e6498c910226045e08b818c8f2f143c0c447958dd62bea3c9c0890a3d1e466e7826d1ba104b627a812d0a050bf617e818c8f1f3d042488f428f1b1ba40c9449d893a2e0c276416782ce236a3c5c59b11791e260ab81490aad1e1e5728a070ee71e14097c4f1025e14ba098c4d502620f6224fcae91506127a3b8c7310eca1caa136c24704da2ba23b6cae508d201041654207840a2cac103476b8c3a155a3b4cadb090e1c740d3476788322ddc29f47658c8618fc0c443c392f20f0c5774763829a14923b0cae90b2e2a0c37a43cd805a0f343afca1f15b51d7631f85768deb2ba43c286f48eaf141c0b083a28e9b2464490833a849f2ba4048824e8e97256c4ae81888e771de42a347398e621914395442f82de2b6c39883b5085d1cde4e289c7032502460488ad68e5f08f429f437b95ba0dec17247298c8a28244fe472783be07740c14725847a1062391c2270a7d1c861e083bf0305068e0d18b3103491c760e081c503191c66402880907451c565778a6f12be131a389c03702f21442386c5cd09851c0e1c1892715d11bf64b3896903110dfe37e891f06fe2ba237ec92315c91be648f891b15ca2b5c234804105991bd6574891b07491bce56b80dd1636146a378cef11e151bbe7788f048b733b8475a85b88dc73a2c74f46e19cc239ea36ece611ce91b6e71d8e508daf0f8c71246d19c1e389235bce0f1c5511f61fe847c8d6735bc6c246a79ade362a30bc6a91ab118066a18d588bff350c6af45f98d4e34ca2f8ccf51a1d17262e48d088bdf33d468445bd8b7a17bc30b8ee28b7b16f477945ef8bde16e43008eb68bdf17b42ff8ea08bdb17ac2fc8e8c8bd7179c2f88e768bcf179c2f78e628bcf17942f68e528bcb16342f58e3c8b1b0f8c2f38e2687c70f8c2f2858d0d5f0a746eb43e387c638422f2c6ad055f0abc2f28d9c8d5b1aac2f1c5e31b0d1aae35585df8bbe35c2355c6a90baf175c6ad46a98d52174e2e98d448d531a9c2e5c5cb1a691a9e35183e587ca347a351c5c905270a4c68541ff833a004415f81fe8b93103c138c27119ed0a8e571816f02f611c456d4031801e00340cb8057054600c20fac099047a07d22d0c73d03d224945108a811585125e55d8a3887272ae42d040a18726028209dc49702750ace24b82b286e714641b94415882a09ce64082730b923262207c41505170a2c2078c828c5f171431746258c4a18ba34ecf131e4d1a6e7898f248d2f3c4479246919dd23bfa33acee91df919c675585ba8cdb3a0c74c46679d063a5a332ce811d2d198e72c8e6e8cc338c4723465f9c66392232dc5b71c3508fe6c8823e8c9f364c11f46499ace35ea323cd651af519066b38d7c81c30384695463d81c234a220ac63b082a317231dcc5918e118e67bd826e8c673dec7bf44298852344a215c4291a21038621480e11a290a5614a8cf8885318cc2198299052210ac2148cc08c670a5467e4631852a33ea137cf7d04dd0cbe7b7832e8c5f3d741d9462b9eb2129a2e2cf350b89189679985c48b873cc42e146239e5e170a2dec6171dbd16ee75e85bc87e73aec2dd434d9d720d341f98ec6869b0d3476a46178c02185c75983f31d85185e1a68ed08c033a742ffce890bf339cc2f8ce5f0bdf393c2f6ce390bd7388c2f3c3e31c1916de6ee85b68b3f376c2cf45959bb2165223ecdd50b190f8e14e83f507f6374c1f18de287f70fec6f843f587ea37fa11fcda3047d0ae66d082b8856b367c15a43fd9b360aba14ec5e5053a0ff46cc847d1b510ff61fe8db68bcb360c2f1cd6d0bbf355c2ebcd410ba734c42e5cd1b07cb341c149c27119e50a2e64b827284e317241f28293051632e464a827087cb0f9467245c998fe103e62c8c6c87df2fb420742bb97d6103a137c2bb04de0fbc7c4426f84de3e4215dc2bb0b920fbc7c345c984de3e3a2e2c5c51e920fc479f45c586d23d4a2e1c5c31e8e0fc479e45c386d23d422dec5bd07e63b2a2dec34d1db116ee2dd83f31d9116ee1a68ed68b7316e41f98ec48b730d3476945b78b4616941f18dea8b4b0fec6fc45a387ea381a2cfc5990b3a0f8c6f4459d87f637da2ccc3f51c0916562c8859307c6379a2c9c3fb1be916461fa8e028b1b16042c583e31bc9))) (q (ReplayFast.packedGroup 6 0x8c495c48515b923e63d4854690c7120c573414194e229a2011c8630122144c28a84c9097e133c0118451028122862ee80a112950506450802315be03fc03a8ae30d1a2bac4418adb0fde2b744be809b95c62b6c398868d15d6220c0a087ef034217742ea85db0bb22b5c56c818911f20634163892d1296026c572892b0f622bb24bec7670a1a2b9c11e893b12e6087a4bcc967129d1eae3d487aa840b2b841048b1d040925ce02d8ad891f3031447c8aed080229c4177492f95ba06e458981ba82832b8c0a08525110624ba450c02315d61fbc4b98adf15d603fc571868d00ea0644450896d92da1d9a4b9caeb0fde2b8c4b88adf114203fa4b8caeb11061fbc571852b0a1a0dfc49d8ad915ae2b7c34680ff01da00ec480873508e925b611e81ba91eb1774050888a91431a342ed81a10bb206242ee888300ea03b457680a114e21bf44a582ef15ca100414087b0804724f41588adf15c61a345758adb02e61f6444181a1045e25c401185dd0baa176c2ec80a115ae2b640c481fb111622841bf8223073623d4078892b129e2bb2158c93d15b625ac49e8adb02e62b94576895f04da2cf4575888315c623fc56f88e108c2059c2928a990afe03b42048543036200fc250896d1019008e00c8adb02e62b8c29f890105622b9c11e8023066d25c600c8aeb0e6a2b5c01d88fb12460ac24b6c8fb026125ae56b894395ca0df43b6493d95c623fc4098adf15c62bac49e85db0bb2250c4aac17715b9250e57181a115d6220c0fd84610a4a24bc30a8aed141229c41778401081203140c685070362250a494c9290599253e3ea873a92972b5c01e837d01b51eae3d58400928704c4406493d95c6249e3228adf0d1a11c247ac38b15ce014417d80e9062e2be2158c03900520ac4166833f059d218e04884b1099212fc26784cd087a10d423089270efb2b6c47a81a10a4a2b7c5718aeb0bb2176c0c48ad70c2a2bb450f86fd14e2218c1d188050efa24f247acaeb11062b6c47a8aec927b2b941be835091eb2b8c47f87670a4a24bc56f873114e214e43dd864312b223d2497c09f15be2bb4204868d14e20392496c029004606e2202cae3047a08dc434876685632bac44184a9071624ec57382fb05622b64028840492571ea43d5840a925300f40c6480595da062437e880485c7062417187a90faa151a0a0c14115b9249e575892508c214940c78add0372014c573492595c603fc076cadf0d1a03b2491c5dd01420372048c43f0121247e02882f691fb1774050890891eb068417747bb95ba08f4230887f037610040128405818a06321d5c8f515bd0ace11b821e85632bac573826b06020eac58a84a901a3175456c409181222b8c26484bf099e23fc1598ae301a2204c56d817315be2b5c01d81ab91f61012068cae311fe0244158817311fa2bb41f081ab0f76034456b47bb835210160e28adc85632b8c47f809115b60ac2159c2b315c623fc575822f15bd0ace56d881305630f84576422f82e603b407fc52508c103be54e891e81db049403a818d15da031406f8a7111061014072c95901572a6453440a18baa1eec56b409b81e22b5c56c810515d61fbc00a800f00221bcc04d80ab0452039411680ed0141039657587ef002a003c1148af9045a03a405040ab815606ea050c2b300e60144158409b81e2009407780af15f208a4072822f01f603fc050809a923f227c57048fd95be04ac47e490995ae1cc439a8adb0076146a482c0250375240656d853f15ba08f40e281a900ea06ea47fc68d15bd23f626a88e091f71cc439a81a691f3031406f8aed12b2102a47ac68d07c123ce2bf8aec912b225443583548947176c18c40bf817e128c56c42ef95320bbc53448e58a5e04bc0b1819291c329c4576475f88d21d7a465cae504ca142a45fc10702122be220acadb0c26282427a405f80be2b9a140c28115cd103e20a840f117b202463d48bb95ca12945a382d09173175428648b786fe22d61c5839a916702bc05582e491632b740a381c103711ec637e873a852b1e9c6828add15b633c43e382950ce334346904249849219c22dcc7b1049216e22dec7a70f62092415d87910b7a3c2a1a6c249069918c63d3863088fb1e4423e43e38f4e1e4415d83e31c5516563c885948b3f1e442cf465b8f22196a215c7a7085522be3d3829488531e9c21445e785761e443d385e71ce916363d387910576163236bc2bb0f4e1e4436b46178f4e0aec30b45eb85761e443d385ea8bcb0aec3d387910bca39422e4c2bb0f4e1722356c7a705761ab2355c2bb0f4e1aac6c245f98f4e0aec2fc46a38f4e0aec351440f8f4e0aec20744158f4e0aec20a46a98f4e0aec3548d5e91571e3c312462f8f1e18ba2e1c78f0b8522a63c786228d231ec434846758f6219d21f9c24907e516ee1248ead0b7522963d88ee491471ec477348a195ae041401d80dc913f053c29241ab834a00a40d5489982a2082244bc4771a7a351a446c70b0e0e064a445c0db161a036243fc485029a087a1decadb0a922dc41de487d836a2ccc0de487b95ca0c2c01e82d090d70c0c56f44dd95de1a6454e84dc90d31a6457048678b5a235a432cadf0b361c241e7471f95c61a64571838d0e8a2ddc38f48638dfa18f40c448619e423c8c1ce8f011e1121764eb89db05bd0c26183830915f1214e15e827b0601) (q (ReplayFast.packedGroup 6 0x35723d5caeb110624ec254471995d60e2c44184a88ae72bac43b8850871f108c57c43739ad222346b5434b95ca0b3c59e82cc827b02ec05e818280472bb4575888312be133425f84c909622b8c011857315ae217409e897d015626341a5857f00ea26340d08aeb0bb617644c9818915ce1eac2a389e507450d2e2bf807515d62b9c15087c5013e109415e818d007a0d2c19c887b06fe26121a5c2a115d60e8c21f89e506e60b32055cba1131a2bac4418ae315be1a3405541ab91463be209ec85d15ae008c57184b1099a23fc4ee813d12fa26345758ae300ee0d2c2bf8719071e0e8c56f8adb0fe611ec09280410a5621dc574899906fa099444a818d09aa06aa42ecad70ae6008c5758ae30962132425f84cd15ca23fc09e885d07df01dc03a834b15da15fc1c78adb024a2b7c53883a30ffe220c56f8a7115c60fbc5388a69084a2b7454c89ac87df06340d8803b15ba1c7447d813107dd217657289dd0b4f132457188ff099e261c57188130a720ed407f43ef901a1cdc4d6438f8afe286c1d183ee82b31ccc50b84ee827b12fc2648aeb15c615cc47f89dd071e296452a815903421f6c0c4897d15ce01d457689590f8a120c04f84250802063414081b1101a169c46b813d098505664ee8aeb15c629642548a4f099a12fc26484b1004623fc2b9852b124226f4435897d00ea2bb42bf89590aa613540ac8aeb10ba1f14573438f93ba133425f84c909622bac0118ad7111e1f541c7891b13320ce44d189ce93bb008c0d08aeb15c612c426484bf099a128c2ed85d9132606243ea89a313a32bac57185d90342176c0c489cf92ce2bb24d1c54715ce268a4e6cb3d06a9272e2428400935b1214204457395ae15cc01184b1099212fc26784cd135a26264c480f09383176c2ec818881f303dc59080f88ec705dc3b149bd86fe246c1aa49b595c6176c1e6498994b629645278aeb15c626ac03a807715ca2bac5718add137a0dfc48d835906aa0ce44358adf15da26c44ac857f14361ffc4c484d515b6121420480cd031a1c744da49bd95d626ee3ec852a936b00ec47d49b195da15fc269434b867226641a549ad8ae6241652d8aeb099212fc4be8ae3120a26ae2ed85d9134f1bf4576490592022564576490195ba01d403b8ae3090a1024200809f018e063401e89010ece08f44828464920301dc5718adb0e3a11a456f88fb120115ce26684bf15d6008c57181a10ae6128c2ed85d903121324258899315ce268c4d2c7eb0a8d268e23087aa93431a644ceca9d14d11eae24187aa93272bac2ed81a10bb2062456b833913321dec576457395ae26342b9861592fa0ce430a8adb05fd25f626484cf01e10ce6136833915c9185609585428ae7132426780f1099a12c40118999131a0684575897d063215cc26684b1004626644c6899b131a25f4011836d896213344aa8adf06da185457187310d1a06845758319132614324cdcae515da1e1417f457395b604ac57685430f0a2b94234857293332ba41ac8b1b06a50db6571868d0c2a1cc40d08aeb06320db426a859703121fac29588a7119e151a4c9c4d50b2e26463f581889313050c4c08143131125f64be898d87de2bb24bec02315d62b8c25884c9099e133456f868d079a2b6c0b98ad701de04ac57685430a0e2e14572846904da255443b857392fa0dfc2b9876c81df03bc575497d95d614ac3f7898d15cd2556574837d06b10f36088810f079a2b8a077c88301dd0d0e02d834286e70dfc29542ff92fa2bb2011cae311fe133c264802301e303fc4aa403995ce2b74029848905f600e419b407980a203ea011c0f100f2008c5748aeb099212fc26782ff06fe246c1b98ad715d22bb4537807715d621dc5718767047a263c4c98995031a26441d3c24712fa25641d3437395b62b5c0928ae508d201040a78ae685ff2bb45748a6f00ea2bac43b80e515ce0e7c1c58aeb0a561fbc57483730f8a1e1406f809f05fe2b924cac07515c602744c0820912b224b24c9cae50ae611aa4c8cae50ae600b24c7cae30ece2bb42bf807500ee287c283895913020e9a4c6cae5024a010415e82ce81e32bac01180f11317296c5278aed14aa2ba443b816681e301e4575802315d221dc07887ef0a56246c2b98ae481e31184078486b90d62b5a4c3cadb02e603fa3ddcadb08d21eea4bfc80d03620632431c1db15f103c607880230ebf2a645758ae910ee2b8c1b68ade879b1cc43b2853886db1a345398a6881e32bb40118ae9099212fc26780e9048e1e1457288630a4a10f4225840108120314213818d15ce0af44c38ad681d32ba45378aeb10ee26241b9898115d223a45748aeb12362b5c1bf8a6f002a25fc572857f01be03c40c683a3007a1d7c1e682cd049603a41b68274931314944aa4987807a0b3a431cae500f22bac0118ae910ee132425f80771302218c20080c5031a2614013cae506fe2b5c01e88bb004e00e40dc4985873e0e2c17fc2ff0915260604f897f881224aa1b9cae911d20dc21b6c37306d925f62a18b7109e524b634c8a9b14d11eee02081a4874f2b7424287ba829f2b9415083a680f3218c5758023099212fc2678ae30bb606842ec818915d221dc57686fd14de24b403a8079029e2b8434c80ef81de29a2496cae90ef621dc47487ab125a241c2a3492d95d21dec537837088d7032c067846a8047) (ReplayFast.packedGroup 6 0x33c456d8add1a0a1f1c5a94b6d9c522d6a5b3c3c713f526ee575891b13752d8e6c682b896c33c542128f1696bf34845824b5d93ea2e8c4f848cb860a232a5adce3f16112d660e685f296a717bc58a4b518fde2baa5a7c61d138e1844373852296932c546a44b47962a1802414c829161116566c485948fe31fc458446ad8d5a11f2111c223034d2d0e30f8a329683015405e846e967f08d41214031806e00c259dcb2b0db92ce60c486d78b621c322f2c6d70bca2c5c597c30d1c112cae3688b1681f303e456c43df95be2a0c1ef4b299ad22bc46b54b27847a0822433c8e710cd2c965718b238c8a14e2590c9570e512c7e34785388fe338845738ae51c160c343f84b1d8d2e06ac52945c38b8618ba58dcaf103192a464388a90905338845738e151c5220a24a4c94909c9294e7868ef51e423c24529862e8de318ac58545ed95ea1bc215dcaf315662b3453685b90f220aec3d385ed1d3d284657a8a108b7b2bcc5668ab314da16f258bcaf30db50f8e5668ab314da0f8a331caf30cc50d3e579834e8bcf2bcc5598acd14da179a2c6cab3159a163236bcab3159a1b5a30bcab3159a185a2f5caf3159a2acc53685ea8b932acc2e446ad95662b3435646ab95662b3435545f995662b342fc4b15959a0dd2354cacd15661aa2070cacd01c22c3e69d8d50961b2bd41974b0b95ea0cf2584caf31ca92c1e5668d38960b2b3469b4b0395e6395a413c26313f91e36373878c8bcb2b345798ab31c421792317caf50c5e209a4d8c8f30a862e8c4d84b01941219144f94aff8d4e165257ecb4509492bde054818c939f1d1439cc6810e7100be037802f139d2bd67b485051ed52bce7258aeb110e393223bcd6308ed0d0e1a18ae695e31bb410d8ae0959b34b43478d2e912f2b846aa8d61112d2b263818ae4958f00fc185834a958b1acc23e4ac39ad2085c6b54ac195ae023c1be89de8d472acc56c8c7d10121a8a55ec8d7173a235255ac18910ba151a207c40f1567315405f8c56952b35246ae8a948d1f1a3c5714ab18e7e38b23eec7d70fba0622556c6890d160622555c8f30f752876574891b06e1240e4818a1c8a1f192c2874aa98b2a1ffe6b98d8886b3028c0c6406b86a201ac1ac459594da165223eca6d08f90ae653682b88c9f29b4327423f94da08fa2c6ca6d0b191b5e53686d68bcb29b42f2447b8ffe11ec5724aa389ce13ac52e499d91062672025c04b009a0802206c15108190bae577887705d52a7e4b18a328f7b35dc23b84990f7910962128427031919de68b86771a312a566ba8d3d0c0125fe213897e82ab04b40aa850281d738d471b80eb06212a4653780e48a9315245b185028d272b7c2cb869309a92a361bf891b0ed925fe212897e95172044241808308152a2619580e4950f05444e54a85812a03f2180cae706022c5413543a99c6a0ea471b4a8195ce123c53dc05b05ed29de247817488f711ec5768a0915b529d6375855494db365c1138d94885310a4535cd051a191e5e37e879694cf2bb430987850beb134c5d083a28be717cc2fa819294cb02dc062835694c7037c066835685db246c1bf89bd01960d420bac4ff05d9015e0ba805694c32b5c1be804108e9003609e800c94bf2bb42a18b850a0d1a3e3478ade94bb071c0e18af891db1254747433591da0cd2449c8930745294e78e85c28c932bac441893b0a19190632486411ad235ac6b08d551672354a528caed14e20e8a527cadf14e204c2451c0bf0a711a46576833b15f629e42a1424984921a422ddc5bb0d2119d62dd86748b2b0ad42ca442b88563492214c4291a4d1a4645186908b6f228c77d459f8b3e1e442db8e1c93c3167c70c473f8b3e385a1f9cea907e51416554850515c1089e39f822715ad1cfe56d873f15bd11c64f08aea872f1a3c3228470807300e41cb4a0b822a282a05cc01f0171290e56b8105027a036a513c1150f6125e608a8a2690ff2a7457085051131015e05e80568e2705dc43f470d8d16165c386446f854e1c4a0ffc4ff08dd003600681fe911f0aac5214107877e041a1e9c88f12f10e3e78a8f1707a60e3a3b1c3bb0ec521f643e8adc893b12745724a4b8ece2b8a524c6890c0e18fc2874a478c6217c2511c685144526463f6899089a32a742684a458f0a2b92521c3b90ff128fe75383f294732b5c01b80da9467182c2874a27822221bc3d48a0a944b1a1c4ce49dd93ba2bb2511c59710a102fe05f8ad6942f092433a4817942e1254574405f80be2b7207ecad901fa2c541b046f19dd62bb43788f230c5e0cbc40b833d0c56170c78e8f1f073a3c043774a21914a3a8c1a64a1d8542261c2404207840e2b820aac1550325285e742836b1d0d28465768eeb1dea3c3c34e88ab065e205c19e862b10c222a2507c74515b1283620f8b810a71282e1e38a038ef6151a18ace371c6a0c5457346e38dc616e24fbcaeb110e14324f1c7eb04c50e463ed839086ef176c2ec837693c321740c487eb0a19277e4458ad693bb184c50483a2939f033c0c649a595c2354c24c89a39aba35ca207cad718d6103a4c3c91b15c926165768a7109e522560fd89a481730b1c05c488d8802031c204487b95da183c1d1485d910222140c44851910a16cc261429f88c2118a083c33104be0a7c3fc4045820e042402282c68fe72bac3e2c5d50f5511de6bc84771aa6)))) (q (q (ReplayFast.packedGroup 6 0x14b41e9816503260a040e582f90622051c21384069853040c163831104f60be203ccad900b612240a880fb00f208dc0ff84ff111a040c07c8c29031930b627f830e9853025c5f78c2886372b641218343058d0c4618d83109857246c1c88560984f2b64163818d012603f21a1cc27068530a60528083037d1f0e3e182e4970f2b6402d8b870485309e06182f6984b15540ad878c97970a0417b4893847a3022288c0bd0a210b3e5768a0915da2b7c16783df95de1a3439883ab1506184c4af83de90cb286c57243df9126131a167c645076e2bb450482cf18162b6402d8aed15be184c3988489079e1a3c34086890d162b8411b8aeb07be2194533cae10912255c0ba889902a22fdc13d897290cb13d428184410e96176c0948c1f01c62b5c07c860f012a2192220cae1046e016c24481ff02ea22640a88bf704fa09ec03280a9177a11024b9c0651839219615e89728c1f0514307444197de06340ea81be87bf2bb4541861315ca1e14533891b0722134c22081ff0ee61e2c40643cf95da2b7c39883df0b2e2bac4da83c6859f2bb45048c2315da2b7c54186130e62108c1d183d10eae1dec57582cf03031a243458aad13822f2c5758adf09ea140c0aa8129030221942cd80e30a560f3c49c8931123a3092167caed15be2a0c30983a30f0a2b943ab83d118162b6402d8731084606ce244813102aa2b5c234804111460b3c26d8305047a06ca5e5caeb13222f2c2954c258e022bea611c86d15d530862ea89ce98172bac2ea886d12760e7c07189eb15be21b436b8c0b15da2b7c541873107be229c4ee4c1f8716038a60ec16f18371c740df4c1980ae060a3c4c15717ae1e2260bc86d182130562cb83de8ca31cc43098502825f2b9448d8adf1262288c56f86810e622b943b28777025e13c4328852e895708dc255498795d62d44150898707351dce3b98ae490cf2a9c4334b6b8c3e2922175caef0d1a0baa533caed1436299a25ec991164112ee25e8b6b09750c965768a1b0c1225a41924c13953a0e54607c23715c11346577869909a11ed65f7818300b20bca38ac1cf03190bee02982fa88471ed4577887115be2bb4577868d0e291076211841d15f12e065c380f68ca319442af8bd510be1e523dac48917022bac1508b5115ca246c56f873106722bb454186131436299c40384d307461ed41e18bd515c207fc406886d0f15300e107830897032b7c19c8b8107862bb454189dc95231a345484b818c8a2e025d0c23705e5288e2ec8a2283672b640b783dd03660b94163818d032a0d84030845c97032bb419c8c0f14122b7c576861315061cc426983a317422bac244896312c227ac4e080e3083e2c9456b838b127625cc11e8b8115b22b8402d8a8103fe109c6014c0f95be2bb43098a8315d621b419c8ae51436303c1d14c1195d624ec2ea84a8981f2bac4b189bb12c22702606c93b0baa2f9c0718c0b8d122642217c5d50d021d142174b39858a2ce25f7c17917dd14b62968ae49813054c10f4c078e62136a5f9cbf3180b20645af4c0395b20b6c5e082bc9737051c307c1cf10f9152e2a5855517022b820afc15f0326183c0aa444195ca2e6c43c81f907221102600c05f17f3016c2604bf795c213fc0a88200881b13fc206489995c213fc44c4bf58e622ab429c445b88d2116a5f9ca470feb1fd45da43658e8a0d925d6cad903662eb245ac91b072222d2542cad902062a125f8c6990dfa2f22064c0b701920c025f7c17703052fa6346873117cd209e5038957104d2f9e29c8b6b09b52f966b982b88d472b5c63586a297c7390c3314be195be185c24c8ac4948b29142784bdf81d6072c1d44bdd95ce38841868b6c97b718cc31c4bd993c238b2043c1df010d1e2e473878a97af2da41a34bd58d021e342af4bd383be0b825e8c5db0bb227043a58bcf8ef623e25e6c6810f1a1aea5e5ca8d15ad2f26537899c978f26942ca4bc582160eba34ace43176d186673886dc8c0b258c34a86050c32143a5e1c3f30b75127e06e851b0de621ac24f4bc1812a03e25dfcaeb127617541cf4bbd95c208dc16b497f9e2a25fc78b4bbb953a059a586c04504852c0e08382c1030522562db8a10801b0044009800c822b044408a88948b3f08fc2cf465b8c9e196a319cb0d0c65198e581866297732c0c7354bb7960639a2215c42b160d10a62148b068573363c15c4bb59a462c12544c883151111ce2398ae2958f2b1c572497395ce0e2c49d897305f5282e0888a0a91eb23d456b40b9803a02e2513c111144d08a61138228968725745a14031817a00c24d8c9b115d92ece05f872e8e271c4c56e475d8d2a257430f875c826f23cc09b4255850209525d8c03b0d5704140e2804f00e511f6355847c967f2b6445f8b3f15f101e656c810500f12ebe11e824284ef09dc2994bad858e090a5d5c2270a712ea60b6816b030525e64bc826296ff0804032820895ff35cc57f4a9596fe2a525d1ce711cf12c5658a85fe8d5734f43554b9392361f641cd4b8b8fba2d7214ac29516092d9e7208b088fbb281c325864d0fba2d9a5c3c23d09b52e0e2ec899096ff2dec6b94b59992632445ac879a8e1b16bc38647b98c96098c3ee87b896f712646aa4b799ad235ac58dc21716352dde024851c88e71d1423942238386088a5a1c68316852dc67058ae515ce38841868b2a96a7) (q (ReplayFast.packedGroup 6 0x24ba028c05115cd02de04789de80a3014456e407991060b8a028c079091205bc56b80e506722b8c34684bf099e2bac289851516ae220c2b980b716ae145428984cf00a2039456b8079097e2bac441857309120ce4571868d01ce05bc19c8ae30d1a2bac2ea87f30c922b944f589ef13ca2fa45d58aab14a1039e56c80e7004605343b18aed081223cc53881f5070e1b1c0b341f595b2016c1618a7115d6220c346816681cf2b6402d8aeb110612240fa8aeb1106122434682db027a122c0738b3d116e1f6457242db95b217543f9864915ca2d44234804106962bb416d8a710aea059a0fac13d09161c64006809911a60a045458811081607d458640b795d229cc21189870f26295454e857515c202dc0ff8151083a2a74570848900b608dc100897310fd107656c85d50fe619241cf8ae50df211a402083070446279420e89848f272bac53489eb12ea25dc4e0850c8d8f295454e854315c20814108841c85872a74161457395d62b8c346851e81cf022c00680e713bd01e6571868d15d601e428fc0b515d9122e2568c1880f32bac1c5893b15b2016c4418ad700a22d5c03c895f15d901e603c813d00462bb45388a25058501e6571868d00f22b844ce88e085872b8411b8bc081cb2b9c072848b15d20b0c56b448b95d603941bf8ae700a213342588ae315ae0b0c1a8806b0116008c25681831106250c02b8c1115b10b0e5758877151a240c4c340e595d6220c57580e5073e0b0c2454343953e2642161c0e5073e2bac56b893b06862bac072848115da14ac1cf8051027a06845388ae30d1a2bac3ec81671322250c46882c286872bac0728481073e0e2c2958ae715c61a3456e816f0912016c1a18bad047a27bc20c43a5957a0a04230881085870914574411581261e4a072caed15c62bac56b85d515b22b9c28f805700a203940c181a1138217642ed868d0efe0e94575877b1322045416143a595d62ba44a18391144e0b0e467839a81cb147c5718aeb0baa2b6456b85d9017e176c573868d099a12fc2678aed14e21dfc38c82c301ca2ba43c9886b074a1bd43bd8ae5138211a4305820b08da154c38b82bd0f2e054c3638205042e2b8228fcae315d6175456c8ad7017e2b9c26684cf16a20a841cd8ae50a3e2b8c5758ae7055a175456c85d90bb6014426684b10fb6060c0118573012a2b843fccbf115d9147e28f85d90bb61a340d089c115da289c467877e8a3f12b4006851f15d221ac53986f515d91f6e57585d515b217642ed868d05861eae576877f94e21bf453443e18d1a1cc41f0471985860032072c2c30a3d01462668b5700a200540098ae7095a1fe205aca7101c901465718adf0d1a217c57481ad099a12c425f8aeb0a2614545ab8339016202d412e825f15ca2bb4538871915be217c5748aed04be2b9412e80b5016206b425f8b57068a014457347198fb6007438c80bf0baa27043fb8ad715b225a416389df067e0de444180e513421e7c570877f08391c663d58ad90e322a0456e47db95ce2bb4538825f15ca097405a80b106722b8c34681ad15d61f6c12f80b501622b8c57582f715ba2b9c57284890f8a1eac56c47db937a1f6c53885db138225a44418a8913422a2c570886903191f6e3ed8ae70e3203945458483123e06323edcad9127612a42948a5911221f6c0c4860b140e29423e2cae70e3229ea072c88301c90bde19f8aed14e202c419c81ad0bb61fdc47a842515121e7a028cae315d61f144358a7115c61a34575888301ca2a2c2418ad7011e063402882f710f627023e2cad90f8921ee47e820a85ef1c6417b486995ba05bc24482ce90cf054c2aa485f95be2bb44af8777100f2bb45718a9115d61a3405884bf16ae2f245708a8715b91fde57685db1382176437e860b0a851e7e1cc8adc8eff084405c4777899a223c5734761985a2bba255cadd0912016c2554715844e1cc45308ada8d532d1417c4657974e27ca1a9cae9139a0d4a329cae900e227342b0460d8c622b746828d0d17e5181e6a388971ac61ef22d0cb9315d515ce030806706a51586038806906a5157620786311a1a2d7c6a486a9093b2a5456f422384462b6a246ca0913e50c96305879e86432b6463e88090b910c4657488790ec10bfe68b8d1915ba1fdc38a40fb95ae2bac56c813d0de6089c07d8883116d03ee56c805b170e03ec43442eb8d1a1cc44da8321047a224c01c82e9063222da167c1c500a60dea155cef70bd908c65758adf025e0f0c1db82ea825f0b3c57582a115ca2b5c244886d1822261c56c838b00b60c9416782a115ca2bac4368c1115b2016c48d8b510a5602fc4c3893912620e2c1558adf0b422b5c3988681154e0c44118855f0c1a181c09789c117022e1c3bb87a90132042c43388d711ca285432b82ff08bd0c96570823701f2123425584ac85ff1d040ec42ab859e2bac1508ae516a21224155857310ee261c17f412f9272194c09742ab95de0aaa118c79510be08c2188c6810e622b9448d852d0eee1dfc4e0860717aa157c2ae8795142a1272155cadf059e0aac1508ae515d6246c5a88c230a5602fc56b89870716158403c8ae10d022b6402d873109122bb43098a830f0a286c3b984d3100e14b45e6859b032607340a48c29175e1e2217fc38b0baa2b6402d85db0bb22b9448d8aed064a29bc3c28a1b0dfa1dcc4e082ff10f6) (ReplayFast.packedGroup 6 0x30ac575460991062eea2f4cba115b90b3e1678adc8aeb15d456c45e792b601422aecbe915c5155e3078adc89d3305c575436586ca2b6222dc2a108b513765e98aee89a31edc51a44c795de13a45cf84c687230e4457142bb86660aea25dcae117ae155a240c38b1795119625d8ad888472834571441d97ce2b8a02bc2ad00ad0f8643986d685fb0bf4742401b8036005c17f43db8c9a098c32581f91405034611b80d10e5d022656b81030112277a0d1c1a315b50b7616e83da87632b8c3228bf486b306ec012835885fb3a1c40b82fc8757014c17243a58332065428e439588d20d2a012c1bb004a087a1c8c41f16fa10621c6c65713e90d6e44982ed966206d2175ca09140e2b6c0208ae485c72b9c247805b0d522a0216acaef110613445d284dc8577022c043422d84f629da114ce7f0cda285c34b88ab17b61bc44548f211e1a06ac51f821d97463a5210bcc1515bd084e78085b71e1a0aaa028c77911f1008e0288adb15c62bac01181fb95b21754493412f8bce1b8c15d8115892a3972011c02315b900de3bd89c0806715742ca402380a22b6c5718b5700462ba4097402380a22b6c5718081006e008c0198ae515ae0df45a0805115b613342588ae316ae04540ce818304be0d440974115843a269c10e8a5b00a200e656d8aeb0071032640983ab15d900de10e8a5b00a22b6c575803701472bb437e8039936a2b7a01bcad7011e00cc572837d1682014456d8ae316ae04bc0ce821d14aa133425884bf099e2bac5ab806b06a6194c12f806706d6081c57681830b6625641d28ae680672b5c16d803709520e2c571805115b6101401980130022133425884cf15d6022c09e8087022a2b8434c871f15ce122402d803905462b7a01cc039175a0bb4240403795be2b8c01984cd15d62b5c045808715c21a6426787190bb6067416d87aa8067014456d803701462bac57185d90bb6032447981fb00650326267876281471014573805b0e2500de0288adb15c62d5c09784b1099a014416d8213042e00dc52d8aed15d62b8c56d80a312d2259c4e08405090a2b5c064845117de2b9c13e87c48193121457384ad0f8a032413e82288427014456d8ae316ae08b40978ae9042625dc116421384261824576412f825e2b9a116cae315d60b6c1c584a9138225d45758ae305b60e2c25485d9116a2ba410e4229827a060c02a8bac843b084c10bc051042b2b6c576861315bd084e0288adb15c61914571805115b600dc09bcad917d22b7a01bc03715c6014407ecadb01032b7c43583e115d900de0288adb15c6204c5768ae300a22b6c040863f0c860ed401b8ae514362b7416d8aeb15be29c410a80fb81f610142ec880481f70e5405740a395c62bac2ea84a90bd2292a040cae311fe2b5c16d84cf15c62f9c26d88a3047a0204081814100ca03f4573408189b608f4571853911462f9c01b8ae500a22b7416d84bf099e144c28a8b57004607d411e8aeb0bb22b6c50d84f50ab62b5c0218503025a2b7409b8add01f6028c040887d042904de3cb813f15be293c53880af03260f6438c86cd0f022b844cf83d5042e04dc0af41f595be21fc057414195c62b7c538810d015d03ee57583d305021f540d68ad700f20e6402280db01f62b9a03cc779023201e209bc38b15ce12b4244805b063500de16d805115b6133c57180f3149a295c0468037021b2b8c56e89a1013b303c43f408d90d6204c26a4037899e2b5c079871914ae29341be805115b613342588ae315d614545ab8adf0e620f6457886ed004600be57082d9042e0874109809d0d2603d41ad802f035a14cc3b280c5011a14e2017cad706fa04f40c18037005e28e207acad704be099409e818d058e252a01bc2d915ae0df409e8183147200dc08482c70762099416a40f395da0b6c5718adf015f1a340a0409d95ae0df41a8825f0d8d0236450818c80672b5c232809d16ae2bac25f84b1099a014456d841d15be2b8c3468423125607d40c682c705c6008c09e8137027608b43988513015e252c0468032815f014456d8b57099e12fc25884cd05b60b8c20e8423071a119404e8aeb15be2b8c346892b03ea06340d882c7004604f409b813b045a144c28a8ae515ba00cc027819d001a022c38c8099012e02bc014810d0452036422984550fb20baa057cadd009e04f456f8adb15c61bcc521822906f203d40798235015e2cfc43e88b702a629241c8410d95c22b7407a810d01e608d459f887d0716054c612403395ba060c5f7805500661bcc459822883eb07d44cc80c501be102c28f46c7810e0d541a88183019606340198a4288cb24ac171842315ae133c0288adb05b6133456e8ae315be1cc43468ae700b61b1c09e8bb308c91b1e5738add00b62b8c56f87310d1a04545f78c13164a2bac57185d90d1a26d43d54575846e2a120fac33904ca07d4528438d95c62b7c398868d15d60e32211c05115b62b8c56f87310d1a2bac56c838d8baa2c9204ec05115b62b8c56f87310d1a12fc2678aeb00f602741c684bf16ae01ec04f8adf099e02745718add135a0b6c102892d11c10e3656c85d514960e34593441d80a22b6c5718add04622b9a171c98d00a22b6c161877685b7220c57542c38672097c1d181f590ca2bb2028c05115bd039e0c682bd04f60c02064c0c91332033c062830081cb2b7438e818d028e))) (q (q (ReplayFast.packedGroup 6 0x17d4348850902d2119439b436595b217541b244658b561192167cae11aa61264560404795c213fc0a8872717ee289c0328721008e283a029c48f00a60b3c5b9823d173d0b1632582c50f7100de3988aed0c261a042af8a830c8a2c9426d89b50d7a228454f803689071a043a28482862b06ac7808f0d0d3a3a3c5108b1d05560e3c37183151675003e57783b7002a003c0ee88f30ec61d825e9c6810e8a1c8a5e8cd7f16b61adc6358be09797300c15e493595d624d448c852895932b245234bc58d520392349c8b10d252f0e1858bb096630af4598818c8f330414598470d903e1e62075c021003e03aa354c017003203aa307c64b15d61754386860f13c62b94354850c978322ac38e44c795de1a342634ac5958a3852207cc05081d2eee3ec8645164a17645c0436795d22974551871d011e0d9c1aa415992420562493c5d5124d277613286d6914322844ee48ab91562b5a40fc16d006117265a48d050b911aa6573838b0d52207a4bcc9e312f12ee61db845a976f2b8434085ad0dd2152a3b8c7430ee1179e2f38aea929f2dac4a74baf936a0ec25d6c05f174f1edc3de4ba596fe306a5d0cae1154e1daa5cfc17107212b165548ac4973b1a3405a4b938c8a0e425c3c2b909322f9215ccb4905712e0650383c713e52dde22a82f2857335546ae8aa905711826538860895fb05fc268445d97b21172231ce1315f90ffe573874515b2118c1ff82e296e7054424787bc95fb25d457e4b459aaa35745708be50572006c554cd3d168d16562ca801b15512cfe0ea8072967b25745194395872a2b92422ce71092a39e47498e8f1785117634a884514f503766bf8add15b61f1c14a8b4910be165206ccad708ba037406c804314892cd65a8838b0a192cc60e2805300e5253e0c4885d0f52253a007c00f0e4e048a476c8ed0e3d2cbe7328e671656397448d8e0a860b0c1457243a987522b941868ae681d703ac5734b279592198a586cf0104512bf653d8ac99c4238a22facaed0c2629fc50c85f48a971544449854a94072aa43f8440f881e2ed4682897290233bac73e866d142e2bb47808e79043a08a451f8f151e2e1f2444a842710211ef65018adc8b2b34f42ca8ade89372b7c340849b178a1ef22cacaa90b2a2b1e24c8d55168d283e5318a65080513f60238bf689f313e427e8308902328843bb8e8e84fb0ee413e88108d8f1b1c507853e8ca3194456d4ac19aba2f92550c04d16ed29ee7228bb6948f39145dc46639c8a198a2c6c58d16cd27862c68b1692eb2784717473f8e7e25d215ccd75057116566ba8594885310a46a6440f881e291a318c40f0c6128d657583e118191dd63ba8188944f2614570406580ca2b720bdc17b09b51f6e3ed8ae291af28d456e48d1940e235a465c8cb15c9056653f81588f7b16b453d4677944e2b72306c8d115d5179e42e8c108b3f1f5444085e6885735fc682842b15c2354c550840f0b3e183432dc65b16c511fe5708d530932247a00dcb29003619dc23f465b9a9a35843de40e1881e18c421480e11a7a352c320865b0c1a181a550cd5315c20384548c6470c82126469f8d4a9517089c20e45f7992617dc64845498a922b6a06ccad708ba2b2406c435b95ba08f40a9835a91f317644e0899111f123b637088ec8f672b740ea87b285db2b742478151149608dc02d82ec8f672b7411b87b29503010c02084f48e3f3974370871e94f7166c37488e70a6d22864b08adf078e2ab44504a51939a008c271c3b709c5292e56e805b091e252251cc27d14ed28d602d8336944f05bc010801d003212140724a1595b604440878a1b0ab61bc2500ca29140227f2506c7b7090a2d72501c2ed043d27ae7108ae712ea1984597873e939b0f245ab830e930b2b740ff8175018e01924bbcaeb116e277a4bac65f1c4238b24b9c40f0bdd214e0a8885292932b740a882b28a131424576492d8e8e1e522fac5f515d9249e57187450a7d1e6608381828eeb1e643ba8ab4923f35846bb490395d623441cf888513210d6650383588e9b2bac3ec874d0a511d76580875d13210cb6504832c8e5f1f64413435985d611ec3978ae480cb2b840a8802511322fdc032835891eb11ec23489f890a7214c56e48e595ba016c470cadd029a214e247821e8e5f2bf446b427784ba09da17dcae7057a123c17d872e860b0c1442948d788f60bac165450989e62dcc28448d18a522e7429548cf8fb2281c1c648b58c962d0a459caa10e9228b44a444c7898e2bba23fcac308fe0dca455c113011e034a1d5cadd038a0eaa450cadf0e62085a43fce71092a39e47498e8f10e728fc51088698b762252432cae508d20a84563485f9a7a17fc2078b5290a70994168480595ba05e402a85e889072b8c52585d515d50c0600f802115ce0a8415e827b09060c022d0c5a115d51f6e3408c068f8b2b8c347881308391ed656c85b512761d142ea84c48f570f1c39444c792be131a3c9cad702062b023bbc4b503620bf21acc359028e06322d0c86d0b41131e53884c68ec70f2c52f472f90a6063238fc6191d211be611e83908de32b6c3b284f48daf2b5c16380b703191b1e29c853f15ba08f402d821f076a05c456d442b8856345c21488af0d3333c46778b351a31093656b804304991a4e6148ae687b7278c1ed46578f6a2b722fcc86d17a100ce2fc80328c1f) (ReplayFast.packedGroup 6 0x16c45882bd0d560394132830504f60d6417c89f3166a176c1e346a3858e2cc22c6c68115d6107c5728ae906fa0c540f180410d022bac01184c707c62b9c24bc05b091e041c40f88b1057a1aac072830504ca2d441ac89f312c2258c4e086f91756239409e8b02883f11cc56c40eb81d62f121f1c08f0f261c54451431598d618c40f187c71a0a34345af842915d6008c34086091eae131c7948e0b15ca038474d8d7f08e62b6463e832110122d2423b8b630e7e2b9c186805b091e0bb46a98bc71c2625d45938185092a288c18a8e5b08c6199c1a18cf117a20dde7328e7f10fd0d0e39889b509b60f1c1ad834309190c565758023098e1a040f1847315b22b9c0c28a831c162b940708d7f18d618c43e38d051a1a2d7c2148321169211dc5b1873f05da2f1c7098975164e354c247805b061a202463e816b008218247ab84991e523a6c1be81070e1a04f47758d3d006e126c044808b058233c44bf871517560f8c4f0858d04d7136c7338a4706b62c3454f8464830b123c02d816b02da2b940208ae906fa041c386813d01160b0438a8a43030a136c429823d028e1ef20f1caeb00462b6c32287310d0214e40f185d906ee1d720f1cadb0e6228243098645025a194420a8681136a14e426d824d0bb21d1c2b383c7092e2bf44fc4023898e2b9420f8b4103c612141db874902de2b9c02d88cb1c162b9407081e30e922b9c5dc8d7f02de107c5258d53093218c43e38d051a1a2d7c214891f16c61cfc18a855915d61a0423482a1090a191467886a316922f1c7098975164e31f4020822313da008c7ab85130a2a016c4048e9b18d62f8435b8bdd148e09ac470c67700b62b941508469008205bc43281070b56219c5d988e1027909ae5748e5b092a288c1ed8e650cce2dc41408e7f1ce2211447686dd04d63a4c51083f30dc60c1c2db8213071e1a6a465cae102a213fc11b822d14721c9c5d243159c162b9407081e30e922b9c5dc8d7f02de107c5258d53093218c43e38d051a1a2d7c214891f16c61cfc33b868100463d5c2898515061a2bac234804110123a6c2398c7d18d617245e38e1312ea2c9c18a8ae5054211a4020816f10ca16ac4518866862b2ba472d849504621a5467882230cce2f445f08e651cfe3a4c51f82491c422dc473886e1062a3baa433cae506fa27744a1485395ca0104574837d0f260afc04586d701ea129406783568e93107c56d874915c2219c573864515b62b94504848304622ba408386810e622d043ed88a3053e060c3408adb0e62136c11e8852914339f426e48678e922b843408adb0e622b9420f8aeb076a05dc217817b047a2b9c1188ae9020e2fbc09e8a0910a72b9456d823106172ba41be805b0542184c3988a810ca20c145cd8c27058e0c2c59f474995b6078c1db841f15ce08c4187ca3915d20c3a26ecae91cb6399443f441f898e2b9c5758ad90baa078c24283b7083e05bc2ac8391047a1d145138ae103be077451c8656883f078c1db8ae715d62b642428adb0bea2b840ff822d0e922b8427f815115ca08c4574810706fa1cc415085d502f20ed40bb8bef0e4e157415f84dd14a21454289843d083e139c11e8b7f11322f2c05489288e93156456d8731076e1754242841f0f8a08f451343ff95c2214c03280590e4d078e5728aeb173a2bbc573895703c61d240b783ff15ce1d2417681e287ff2b8445a83ff0d022b94575816f08d2010402d82a1091221941be8107128616ac1828339124e218c21186c70a7e19dc07289ef0c9a053411e82c7011e217409e897704850ffe5748465144625e44c88391183e0ffa431c5db10ba23e23a4cae703c6016c572895709122bac5ce8aef15b61cc4309823115d2041c3a48ae10d022a9c5b58645141204b43dc8adb04620d2e57487310c8a28245708681114630845f7844502f608f41a547b9976e1ee42ed85d917061dd40c9876b047a1f0a3dcc73108451d265ce8aef15ca2b6c11884f995d2041c187c2bb17de292a0f1caeb173a2bbc1db8ae712ae2b94150848915b224ec2ea81e302de01045dc85590a2a144c1c8823d0e8a2b845bb830f077b0164113873116fa1eec47983bd15d22a0c27c80e3146627944d7850683c72bac56c85d5173a2bbc5728ae70542122456d87310c2608c4574837d03c617d62418ad883c72b845c9855914120e5c11e81e3041d0ef65708ae506fa041c182872700c9083e540830500c9078e5ce8aef076e2b6c118803d95d213fc0a88ae5020e0df430987310baa255c150848902f205dc2178bef0e4e0afc26e87610a2a144c21e841f09ce232c11e87430e922dfc44c8bcb059a11b401e804315020ce40c683bd1432284c0e7820f01521a440f188628b571cc41138ae506fa1c54047876889f324ec2ea83e11322038a232cb830bf10c3e5758ad9173a2bbc5738ae50ab2175449d8469008205bc1508489146a107458f8ae90d121a2c1be8305072a264418389f706ce0dec02f84650613088c27c830909ce0c3a2accaeb0baa24ec32589ef0c9a12f642e850c88cb2bac5738ae515b222cc2ea893b0542255c398823102d319145048b93164a2ba43a186890d16250c4818991097a11c419c8a290ab205a21a5cae506fa0a844658aa715b6184c5408503025a0b2c1a583390616142461389c50e6e073c3c685ad10ce21f20b4cad90c26)) (q (ReplayFast.packedGroup 6 0xc6e38f8a210b6e3c04786869d05560a5672e827785fa093e371861884632204131847281a32b6c39886130046191457587d9142a0cdc56d86450e62105457580230fb2184c50a8a1b02b20a544ab859f164228045568a2d065a2bac56d8731049e008c3098a15052a167c55680d10c8a228c2a48ae704622ba424484150086131c15d805b09560ab41d684ad0aae060c15f82770762179c42e89c1063612a2196cad91276175460889350c1a2214401877106590cde5c0868b0bb22c92196c9570e9a2bec53c899e852b2b6c01187310c262854322824f15ce08c457484c7052a2b6419685e6849f2b6c39886130046191457587d9142a0564570868118422b64573805b08fa12241278957116a167c553894f140221744e085b309520a8c3958931125a152a127cadb15c21cc4322868109b62b9c2478adb15d62b846108ad900b61cc432286811146008c50d8613025a15243ec8a1502b208f43a0874717360af456d8aeb15c2308456c8ae700b608f43988613004619142a48b9b0e8e1d04247868111461f6450a815908ae0a8c2ec87ab02fe0c6c12782558c0a21741cd8919022d093e56d87310c26008c322854915d62b846108ad915ce016c11e868102b228543ec84c7143604b4247841500860ab41db823115d21d043a3871308aa115c15185d9078e1eac0bf88a31736040419b8a9f0d7a1b3408c84d1146e28f41c983d7049e046c19a82551579093e1278232866f0afc42e81890eea1cec3c6819309020b761ec833505ba236215ec3370f86224c33c8101153e0af442e846288fb2bac39886811775118e57d82df081f24641cd431b87160c6a1d8c05b0aae228c2448b3d02a61ecc20e857503190cb6344841c857b2b845498a74855b016c0bc82ad0a210a5640284ab05760ec208bc6810c261cc43ca8afb14f20f6202ccad9101231f469e86ac8047045c57080230c8a192c3268adb15ce0164073c0dd15d624ec2ea83e108e103761768ad880b32b9c08b80230c8a2b6c0b8864d0c96131c5748ae506fa0104575885d15c2123c176810715b224ec2ea84710a1a1a2c2d88b51060a0ffc11e87231802012e2628bc106f5008e0118aeb01ba2b94573811716a21fac3f68aad01ce2b642ea8295057a21b45df83e1078e2ce41bf84c70e4a010454581a1153e054c0258a83008226e44d789f9065a23d446881a3067226c2025cae109fe2dcc02c83b100962a8427e851c87631c8451c8182857b039c56c8aeb01ba1fac3f68aad052a2a2c5728041022e17543928ae716a2131c574837d060a2b840a884ff091e2dcc08383ff00b205ac5d4804b16050a560738aeb01ba1fac3f68ad90baa0ec456d40e795ce045c57082ed15d603743f587ed16a2045c5728adb14121944556873111462b9c02d8ae1046e054424781b50f66073c1d885d5150a039a06ec02315d62d743db8117098e3ca45728e9b18d6037408b8ae100462bac0f180e185da2b9a06ecad912761754324860d13ee038c7ab837f15d20a5457382bd12ae26cc1c689b7145228b42468a0506b2099472e8ae515ce0c347108e0b0f8e18c46828d0d081e10a444b8cf112e60ae455886951aaa0384330834f15d617545708e9b1afe0e4406e874308c6324c2fb8b590bc22bec4788abc88c7341472e8adb0f8e33c457387f105da399463d8e7f043a11f43368a3f16e216ec47682f99442225215ece5d1c42382c57280e115ce0c34330834f15d23bac5708053020e01043188d051a1a103c214889709fe05447808d7f07222d8c11e8ab10f7a1a5402c80470e4e05ac5d48b7f0096022c5b08b031a7a283c11481871a8e2de4732885f14050a5672e8f570c623414686840f0852225c5708d551e52382c57280e115b633bc5048973071a34f46a38d5d168a1cfc1a78ae71c420c3455886951ce2204473287f11afe16520f1cae1046e131c27f815116ba1edc56d873114122c04328838d078625844b187b303fe22344e08b1f040a2dfc57b411785f2192c0f1817115ca01043408aeb098e0a545a889e31706067451188510b662b9c574886b091e0df4182858d15b21ed449d874517a622ac60080d31162045a14ac2f90c962bac326885d062a008c17c864519e222bc14a842903c61f1c6828c6b12e62d2423b864b15d6193442e81710d0218247ab84991e52382c57280e11d36202415e84951446098c5738e2114160c342478a4b00b6198473882811aa60b3c30782e31aba2ac463e838b17c6185c1cd866515fe35fc70987f117c238a45238b2f1cfa21fa15ec02305f2191467888af052a10a40f187c71a0a25cc5a4847702e22b940208aeb0d0218247ab84991e52382c0708e9b1cba34f458a8b870e7e0d3c573848f1496016c6a988b11dd62d1c57f84630fe239c47328e7d1cf208743368a3f0cea06ac5088a211d1e205c17e82bd0f3116363868a61053e1c8a18acad9127622e217cc68115d6107c575858d14461254635863103c61f1c6828d0d16be10a401186810c123d5c7948e0b15ca038474d880905f2396c7388ae71c420c3402d848f05da19846a9847f069e19946bf847306862d8c63e8cf115622f8401986951052228217cc31515ca078c020868106fa0f8c17c8b5115ce016c247830511621a8a17ccae515d6008c34081e307c60df42c68a2310da0c540208a0d15ce) (ReplayFast.packedGroup 6 0x7ac293426997222052115c27f04d2326c64e8c93192231ac56b810b15b231ec6408c6f045612e2134c26918f6104c56b8c6b18de08ac25b414595ba05140e081bc882f17245ff426984d23212209c269190d104671a884f1c6d0a2636c8ae080bb01742b88ad8850728242de41f787062bac18c83d683e72ae42b241ef8812100406387af050503060f9844303de07dc11080c083e7340467f81f308760886144841104d2322c1108436882332842188269844210b2115c1fd18b5088620b81fd84d210442098221045607f42e4c5c915b22fec2b88bfc8b932fec02e8bfc8b8f377c3d78de08b832bac18c81890fbe242a2dfc193039606322dec9f9172e27ca193c327109e2b922d0c5950e0215122cac7050e1213422c7c329063e06322c6c0c3031916263f087e70311017602e8adc8b0f27c44b28aec8b0b2bac44885d91215160e4758afa8af323745b488da85cb2b740de8b2d05c90dbe31f836e89bf2d3426f457595d61f3c487456395ca05840b2880e8aaf2a4c57d454f95d61f3c29d454d926e236a2a5c941121d1516424884b15f515065478a9715f514f641d8b8f107114ee57588830a6b24dc4894531832613443ce88408a03236c5c688d889fb1bfc268c84d108e064a256c7e9145e20e224fc8e3093d12ae48e891715f5127e4738192890313fc28086de88c71e0c4e2899688bb2bac215c86d001510a656a8578881b2b442b1428395a60a0a09acacf026904ce567813287af2bac4868b9512210ec65758883001724dc485400980162b2c00443a9957e002a1d2caaf00150e76520800a8727254c005438b92a2002a003c7c1000d0c963df800686431d6c00543118eb2002a180c637000d0bee31a800685d318b400342e38c52001a001c5fd00050b162fd80028537171c00342818b82001a13ec5bf000d09ee2c7800684af162400342538b0e001a128c585000d08c62c180068413153c001417d8a9a000a002c0070a8a00120aec0070a820012097c0070a7a0012090c0070a760012000c0030a6a000208ec0030a620002075c29b0009038612b800081a3094c00040cd84a20002059c15d000902b60908000814f047400040858166001203ec0ad000901b6053800480c70214000405980fa0002019c06d000900ae0318004804700ac000400f95be2b5c56e8ae315da03440118aeb0066016456c85d50fe630445778881110a2b9c066805915b22bac2ea800f0175033650387d904c62e2c4f988cf17021edc1e1819703fe08b451c815109fe014c39386f915b224ec5d6805f86ca2dfc57b8208801f008c02c8ad915d617540668aeb00b22b64068803300461fcc577815101c2255c57384e918222214443888106fe003c02f888f140e1cbc19c89a90a1103363ec860c801f2bbc1db848915d209ec20689c914c60334007808b111e195a070c0d10066008c02c8ad90fe62bbc5738aeb0baa054427f83b704fa08b402f80bb847a15641c8405f891205bc56c893b0f7a0ffc02f836480b300cc06880e08067008c570868101b2008c0198aeb0fb22b84340805915061e14436891b0b42288c3c589bb0716176c5c083c70c960b1438b87750502200417187870325016672e8023006631ac31880d10f8e34146868b5f085211fc5758ae10d0218247ab8f291c42202457384991aa63a6c6bf842b16c627ac1a7805919e225cc5a48bc708ba02ec63e8be11052399473f821d0cda21cc38f831081b32b6405dcaeb1822221457582311821016639889b5177500ce573805b15c21a0457582d501a2008c0b7848900b20e745ce859f154e2edc06c83a90fb222d40be89c10c1a246c63586310f8e34146868b5f085211fc72e8aeb06fe38844048ae10d0212646a98e9b1afe10ac1968baf16c6198463e8cf1069e2f84019882908ba2cbc73f821d0cda28fc12480eb1c122f0c244816f0cee0c0407286d7011e02ec2c640eb99e239747108b2b0e3e28842db869b1eae38844048d050f8e19dc3bb8e710dba1b8c77b8f0f1e42170c78e8d3d0b7903660b78ae1169e2e840e4823d11ad01660688ae7091205bc02d802302fa008c635863101a21f1c6828d0d16be10a423f8d7f16c638844048ae10d020cb463e85c9178e2f6421589eb06422bac3048f570fb2281c33b8f0115ce12240b7805b0932354c74d8ac5164e01643ec80570d020b5439889b50c8a2c9426d88a30bb208f41ad829f078e235c1748195033221744e08b03093e06b43bc848b01160e9438188b70d2614b202cccf100b220a45648325150621b424a85a11376199c1c58e71017e39f47498a3f049234f42f28e671cf23a3c51085b71e1a1a74155812f1c6e03ac5ef8693011e0364400412f825e3824150879305f50c966788c6b0cee38844048ae10932354c68287c71cba399473f821d0cda28fc12483251c122f0c69e85e506350c9672e86771e0212240b78e2110122b8424c8d531a0a1f1c19286a907560714595823d125e1c7c0a98a21097616dc3738f0d0eee1a7415586e31a7a17aa192c6771c420bf47388f01101234143e38e791d1e28842db8f0d0d3a0aac37186dd062334f42f2417d95d61f645038ae10d020564574831115061e1443685a10dea28744dd89311272231446388c90bb6282c2a583c704c60c943ca89fd02fa267a06cc22701b10cb6575855908e5))))) (q (q (q (ReplayFast.packedGroup 6 0xaa4235402d95ca0aa4016402795d602444c580a115d602445748877004e1fbc295891b05522b92013c461004e02443af40e985662b72013caed01422bac0488ae910ee132425f84cf01d2091c3c280270a4a10f4225840108120314213818d005a0dfc1eb402781422bac0488ae910ee132425f8077130203fc20080c5031a0f5c01340ff95ca2bac21a83d706fe2b5c016846b031902860488ae3014103b6027818c81432bac2ed85d915d223a40d0818915d22b7c5398aed15d221dc3bd8371120e1602048c0911255026e57583b1126e1f942e04091831e02442898515099212fc267819f08a202840cf8adf01fe01d457587ef0762026a050c19f15d61fbc0768adf15d603fc571868d00ea0644050896c81db2bac3f78ae312e22b7c07f80a18d1a176c0d085d903121774441807501da2bb40508a710dfa252c1778ae508021ebc3d8419f927a0ac456f8ae30d1a2bac56d87d9110608bc1d885dd01422b5c445819b86fe14d20c7c0910962132425f84cf099a10f421a8461031e1df2014c5dd0051063e575892508d22b945758ae308c214940cd818f033e248c56e81b9009e00ac56c89410aea2b5c1c180d28743274c1d042b3809e0aca0a1c14302e61492192ce1f1c7e39042088e0b0da106962e7832480fb147403e851a8167069405981a68c5b1f8c314462b86fa0e0c575839b0f9e2b92145c1fd051622f2314c9411171189e1bf8947073518960e681928b7f16fc0c9426f95da1e3c787869d10c209ba115c7a71a0a2b7456d8cf10f8e08ac33846238f1e09ba146c78f0519129e3d384a6853b1e4414e42598f4e1e440db82591c55096e3c8825a8ae31e9c0db85711b1509863c8826088671e4421942418f4e0902310c7a7045509c60db87a704e108863d38220859306dc3c887a7059239d214bc7a70f2206dc14b43f5836e1e9c3c883f487e31e9c0db83f08acb1e9c0db8564855f06dc3d38791055e39421f4c1b70f4e0fa22bec7a7036e15f230bc1b70f4e15c46c243e58f4e06dc1f242938f4e06dc149428b8f4e06dc14541fd8f4e06dc0fe45638f4e06dc2b18d5e87f71e9c3c881b707f50ece3c783b28c1f2b7c34086e9046517f671a831f1c6d17ee78a880d1e2d17de0db87a71a0a0f922f5c151037517963e687d303110a6650389fa81831e9c14c85eb1a0620642f280c08bd7090406041b7836e2b5a2f2c22b044116be2e785af09851246248848513e90de61bc838115f11696248848513f513062d28ae0824f049c08f84c0898b131412884c088b3121422c459395be1b9c2c942818f5a26fa0b1c8d302c6237414081928bc70ca425245e19ad21bdc6b544379cca39e4747428f95be154c5b7843683fb31ac0fe41b7851e010c0db45df9a2e19bc68c45d79ad21bec6b545d38aa20ba414445cb907a2e2441f45c99ad21c1c6b543038606147217dc2fb07b1171e3ce88de8b8b16cc0c441638f3a23740b1884289a70cf424f88d8867b2da42d684d2865f3c3479042918f5a28bc421426f8c4a188c197862b05220cf413745478f461de44b085468b7f1ba429b45a99a8e3572273c4e708750b8e171855e8b4b1ba42d6855089a7127c0c9879d11b90c962d884c282cb064c0b2832509a516462c88ae08b4728ac4ff89fa89cb28c4272459d8caa19641d145998ab608e213ec27d05361312279caed09e6141c3c086110325164e30885528b2316a4374834716ea154225bc95b096d00a6014803301b512de3bd84b68b1b097c299458b8e861cb429f441982e21062141c645050516064b383fd8f46151a1fdc2c91cf50fd612c8e24853b0ff414e43f18ac635621f2c3e51a6509c61388d0e87d309c4684436985a60fec75042d385a60fd474642d385920fc473b42c985920fa473142c9855e0da472942af852e0b4c71e429784b20b247134259852e0abc12c86ae852f0a5c70842af855e15f62f185718bbe15962eb85638ba6172c1f2c3e505270a4c138c28b04e10c7e194885510b60c7c2df436f834225a434f836e8a4f28ec313452195761d4a28ccabb0e21145e55d867e89c32aec2be4287957219f2139c519050d04e628b813883fb07f4139428b83fa0a2a1d9c5c5076513667888f2689af38cc72344b99c623922219c2671c3503060608d2a8533030469441fd8c7607f462e426f9ef209ba148cf791efd08861108d128483088468840c18442030468a422b848233e2110c4b908660a64148822b0442330225cc24119f9129e1208cfa87673d7c1d944179eb6129a146cf2b05190fee74483f59ce60fc672f83e99c9e0da671c82d39c460b2614b8e0c84cf377413342619bb6098212dcdd904b50a766ea8258852f0a741fa83fb1ba6171c6f141b797da06da147cbeb036d0a361468f4507e23cea146c3691e9d099e2d185a50b8e37aa130c5990b3a171c6f4425b8b22164c2e38de684b316042c585c71bc90906146829704560a3a0dbc267036e0fa4130824104b2105a06bc1ad15ca0b4c016858d04b503565728ad70082035c06a82c91632163a25bc1ad0fbe1e943b742a985520ec2134c23d0e9d05860b08ae502ca09a42b1444389ae2bba21dc4e115dd10de35a8ade88631ae456f41e783ce2ada1d0c1d10f9507a60f4852083b7076c1d0442d82a62b54310420384062b82209c65d15b509fe26c8aee83d7) (q (ReplayFast.packedGroup 6 0x96a337c937052113563d684d48cbb08240c44659927616fa197c697065d195e69e85a08cab255c576422b84562c121b8c371160918f61d784da8c771c74172463795ba34143e382ae886f28fc71f85bb086e09ba31acaeb122e24cc1cd4073820a071403946318b221dac0c9462983a217ca07bc23701ed10de5848437144118963f18b5c88530174214434d9c6a38dc25b834c864b2b7468287c70ac903be58480ef06490a663db895f05321f422d7c5970b5d188e575891b13820f5a2d7c6850b5d18563e88614882f105c585461b8d660a74295c6d10a562c5a117ce79045d185e5378a688ba3362412d450b95ca142c58882d08afb15f414e432f865e174230ac957145e0a62301cf150b9e3c5a2fbc9c1086917c61bf85e08b2b17544a085be87070e0c0c4856f0471143e301861b0a1d13f62ca84fc89c313842b345e1926e1f8c1cd45bf92361f6448a44ef8e7a13ba2a2c7d913f913562c48544867b135419e849f0b7d0ff62c4877b12c20ff22eec77b07f916e650387d113f912b673c8a3f1d1e06ac5108a5287eb0fd458b434d90aa064a137caf50b6e09bc25642d395e62b34559834c84cf2bcc5598acd04cd06de5798ab3159a29b42dc8791036e1e9c1698e9e8baf2b3455985f68ba32bd43114259959a2acc53682588ae32acc566857084e32acc13842c995e62acc5668a6d05910a5e5598acd052d0fd65598acd07e90fc65598acd07e115965598acd0ac90fa655983e88afb2acc566857c8b432acc566861687cb2acc56683e485272acc14941fd956607f22b1cacd1566158a060cacd01822c3a1fdcaf3159a2acc53683fa8a8b25142b7883889fb168427e854488772bbc21d8b3704fd0abe5668af315660a5c36d82fb055d173e21281cb101917364a087e30a510dd65668ab307d20dd440c83e48b931a9c12d45c188f627ca17dce1f01dd055e0ab82fa8b4f05c456e458b8fbe1f940c445818d660a722bfcab315b231f4404829280eb01d4559457586aa38b22a3c5b511bd150e71a858f1c6d14d612d87fe8a5738d41458e368a4b288477a451d80ba0b9c41c434d94da0d343d38791036e0b4c752425b94da096a133ca6d04cd0a76536829c852f29b414b43f594da0fd2157ca6d055d13ae1be8ae883d313ac0f4451b92c60a0a26ac79d11c615e2264c5c915bd12de71a885b1c6d12b67758ef489472bac48d87cf07351286575811d021e176c04d446b938212a2230ca9d15d624dc1eb809b0b66118442844638f6e28bc0ba44619136236222ec5d904c5112e57587e30a7510d657583ef8fc61172110c22114d50f3656f8a7109a90ee62da84c484f309e429943a795b61cc420a43838b9a17440c4403391a62e6446a402b805600cc0da437199e209cc56d8d211a461f1c68185ee82cf2a6c3438a7102cd079e53c81e6856b1fb44f9425b856a096a120c2411a4908861108d2686d30d347458ea484cf16e43c881b70f4e0da2130c2610f22099c70e436d84c238621aac2611c2d0d361a688a484f72704571416595be2bb456d8613143e04c428183d904f60c040b2416d90e205b20a1c12502850cae3168aea864f18a457542ef8fae151a159c58b15c50ac644485808553118c576403580aa00d20d2c88503490a2e42a858f10b61892144c0c301d6100a13ac875096d09ce25385f084db06840c1424b87720eec0c141738a66060a0b6ca73144900d605e816d0069053e0a7817315f1091e4ab8a2f0e5108be7478a208143028457541b993ae3c5a0cfc01f003a1e6c56b419195d6221c49b84a8831f29f427741739c6a0c9c71b414f9c6e38d4191812b88222b92077ce35169638da067c64b12de27c2055c7ad095902460858ad680eb2b5c635828a805b17842eb8192804f2bb4575888312be133426784bf099212c4571802701222b5c077897d015600b4571898d134100b6570802d03422bac2ed85d913260624067402d80ea2b8c0d0802d0afe260c19c89990c7a0cac480407580ea2b8c57581a1005a04ac11b8adc82572b644a085c10d42240203acaeb07ae0dfc57181a1005a01d41008099019e0cac0c484c310d60d541228ade81ff121c250818c81e31cc439a8adb02e61eea077cad70122009c5758ae30962132425f84cd15ca23fc07883ef01de169a078caeb01de29642548b95076203be01381a115d62b8c25884cd0946176c2ec89930312033c4e8409195ae024401384b1099212fc26784cd13122414048c4cd15d6009c57181a10122128c2ed85d9031212c44c980cf8fbe0ff2048cad7131a024430a40a18fbe18a2048c4c9099e03c426684b1004e26644c681a115d6028418c8091099a12c40138999131a266c4c680a1004e0db2048cadb02562bb42a1878515ca0242050c98d004e2bac57184b10992133c2668adf0d1a0f3456d817315ae03bc0958aed0a86141c5c28ae504da255443b809187ae0dfc154876c80ef1d14144402d821e026a013cae311fe133c26480f1004e02840488ae915d6132425f84cf031e0dfc48d8ad715ca033c56b8ae915da29bc03b8aeb10ee2b8c3b3823d131e03fc4ca818d005a0e9a067cadb0082053c06580ce829f2b5c092818d15ca11a4020814f15da15fc5748a6f00ea005401682470a86092c4ac827504e624ac0f7418f95d22bac43b83d6819f033c45d40ff95ca) (ReplayFast.packedGroup 6 0x13d42ad8ad70086140c09680df15ba2bac3ea83d30f5e01e405483990855037e3cb813f15be293c53880af03261b343c08ae1133e0f5449b815e80f32bac1e987af0faa2b5c03c8399008a036c0cd402f85b6004c56d84cf15c603cc5268a57011a04342678ad701e61c6452b8a4d06fa004c56d84cd09622b8c575851516ae2b7c39883d915e21bb4013802e818b21ac1a840a1953a2b8c2508aeb126e0b6c0d0802706d615e446c87a30b89004e0098ade806b054411b820c802b017441c4013802a2bac4418ae316ae133c25f801309422b740508ad9018a02fc2ec803515ca0ecc574833902de1f3c06f8aec816f2b5c0e0871d058e02da06fcad70bb22b74441868d0efe0ac4609871913820154136403595ae2b740b7893711062b8c3468b410a3e121406f8ad70d1a18ac1328aed14e21dfc37e8a250e322b840c181ff006a227a06fcae915da2b74242816f11061a343bf86fd1792304c5708b1302a22fdc04a8734818b2bac49b88830fc61432050caeb11060caa04fc8590b95020e04a820080df0c640b3403595ae1a34479809f058e0ebc4ef886b0799005600a8aeb15ae00d4546844a806b2b8c00a8aeb10ee2b742678b51064e2b640d9893709422b942c28aed17e21a1c57081a1046e054416b82d8802b114c56e8015099a12c456b8999018a00d200acadd002a05bc26684b115c6020a01acaeb126e220c57484cd09622b8c5ab89430c5630441a8806b15b2022c0138172802b2bac49b888315d2004c26684b115c6046405083d115b20dfc56b835100d600d404580270305004e26684b115c62d5c0d6801315be0054037827915ba05bc041cae915ba12144b58add15d624dc441868d1822153c2548ad906fe27041a8806b10d61c744978147031a21ec576406f80de2d5c28a8513097e12c4266801315be0054571868d035a2bac5a882a5019a1124572840b0802020c10880df11060ec429d8c11017e27041bf8ad715b20d44035804510d60634484820b15d908464cc8ad680df2b7c2b9401595be004c57484cd096212fc5ab801515be004c5748aed14e2097c57280b106722b8c34681ad097e2bac5ab886b068a1f3c56b808f0d2624dc25083b10b0a06243fb820b0f3e23f4212401584be2b9457587cf002a0cfc037825f15ca2bac3e78ae305ee0ec205cc0b90422086457c406f80de0ec405f89de8e932b8c39687410a7d005657589bd0a9d004e56f8aed12be201c5758877002a004c1d98ad715ca0b6454685ae82af04c40ab8192873f0e7c44e88dc8e872bc405c4701894e2b746828d0d0e011cfe49b87e30f5a20e239ec227163d01f656d8ad715ca010403e8768893b01d42538d0d16be35242b1849c8c5f3c84454862e8e6b2b740dd888d0e391c5e0d98aea8d4f159435347059aaa168207bcad9012e03da296cad918fa20241f444419c121aba215c7a50e7510661db89ca87bf1a044e7841915b50f461eb839b079f1f7c4e0418f923a063a094c12905422b94575891b16a2308c4c38aed0f0a14b441141b390da0eca0c0c0d117dd04a65768a0915da2b7c1ef8645076e2bb4504818118162b6402d8aed15be184c39883cf0d1e1a043458ae1046e2bac53384f50a0611043a585db025210aa0c0caed1412308c5768adf1506184c398870507460f443ab877b15d606045768adf1506184c1d1878515ca1d5c1e88c0b15b2016c398870503650aa615481928ce719cc497450792b62f3a0aac1550a0d1c460a889ac8e13128437e470788be236232bc55f0a0604b432b470595da0ce45048adf15da184c54183a312c6258431440a581060294497470395c208dc5fb47018dea301237fc74109b506e60dc8f14848f1f8c123433b867626fa37dc05d17f11bde6a389a30ba11bd613987f48b9b1f4441345939a7a351c2c98ade89732bac2ea85cc805b387c33084b91c6a38dc25b8e2d10aa0d540168be48bc32a0c30585e1153d195623d865513f5187e5708aa70c3d128e1aa84a28ddf138421446df84c62d0c0c4412784c6258c1e38ad90e8a049a36dc2630c4917362e68aea8aff2b5c635857e8db3160424c8ade8d6b2b7c1f886b48d73104470546b589321602359c78510351abe70f841116551ab60e8878c8d57351c4d246a98fb227d232cc5d50cb11a9e2e48b7b04b508961b68e2c83d308940f446a38bb20f1a349caeb09422a222c9c5ff152911d64008593044e21ac23a468795d624dc25085850dfa17740c446858166063232bc301093d17ce4d285d08707324c2f98c90824f2b642da8945024e0e0a29bc59b0b5a14da1fcc3f907ee110a13fcb5504fd18e64b085dc8c6707f42f744a39c5a1a5220bcb5b16ce12dc36883730b010ece2518aea851b3bdc7848f2311520ecc3198639082e0a3478f8eeb0ddd193e704864e894724dc2514173806a05ca327c6b716b61042272caa509c918a62fb8aea87fb192c1fe82628bc31af435d450f92de1a2428742618c9e098211fc23f04c110ce327843284830904583422184422c1a2eec86f0bb916be2f08aea83c31a3c0f043bb90f216ba0a1c3bb028504d64798134826723cc099429d8cae0a7230fc61f00ed0ba66498c910c521e6a171c2e905c501de57085b500ed178e01f85e28cff1d5413445a18b420a7233ec7e313e119c66bf85d08ae335cc2e4425b8ae2))) (q (q (ReplayFast.packedGroup 6 0xdd66828add15b231f440483748ab735fc68281b715c2354c2ad8075047e1c0432d4345845634140db83448b8334140db822b0af235fc11f8b63068b0d142c845a1847e16845b145b996c608fa2d0cd4d112d164e0fe84a68b2335346a484768b130edc0fb457981823534320457380ea129c11080c11a7a352c32084330e02181a138cad918fa2024138455b9aa62b840608a908a9f06840a6816b07821624506873489571594255444188822b922a6ce1f0a9738a4077438995d62bb447f80b515bd058e14d816283d708ec1c481ea89571b6438240f795b2016c07b42df95d612ac16f839a8a8f163c252446388c62b722a2c6450ab914de575893b073514ce56d826508d21a1226bc4d715dd0ece2c085a109920eca225c6810e5a112a28fc2110c510a6e14d883889d72b8434087450b2103be0778b5a89c7273400084e289cb2d6c5b382fb0da1028627580a086c72a9c2a3420d94e208321aec36306ba297226fc2bb0759136664980911921135e1db840a867f06ac19f44d595c20edc4c243df8222043c1ef44cf8f2a24b4272403f807e2b6a266c7a91569031e06382fc8027004c74244c595d6189c4ef44c38cbe135c17d8e2c874b34f4303437180ea0dc45a983a485b701d42f742a7854a0a9c16d44bf9aaa34f46bf86f685b719c439382da875335fc5b143a58b2619c21c5c3a907160e9457d44b1854a14ca1e7c5d90bb60f3c16b449d82be384a249caeb13820ec21c1c9370f46234a1afc6b70705076e1af81da88c327544ec8afa882f387c2088b6c87070e0c20b444b8e821caa224c3ad08b5110e12f876c887328bc3f189fa88630eec45a89908857281c2a2442591e6068a01fc03f038a069a210c15100ba0f5c1798b5c815f2b642da8745015d0a6e12b884282b716d449d815a815f1ed449d829b015d106e57087450b6a174a206c86b0861102e57784ff01f9101656f868d07b10f961e184390b8107ae24981ea87bf098c1e443d780ba1edc10f43d38c2619a21e8cd3d02cd0f366048a328027004c74343c9945e19f21d9cac305d10e7e2c788ba86e72bac3e7854a82bf175c69e860100ea1bd42c98adf0b92057c594837303a20bfa1cecaeb0fc6020211cc7ed04710116022841b084222fa1ccc23702a221f21c1c2fb16b50e06714821596b6085471b436b9a7a17fc1a2c07516a506c659481b0867f3c3434d862e85132b94132828911750c6641c839d108105261bf814885ef02fc28641b189320dcc57081b115860632171c78d093e14dc0c9408590ba234a036c06d010a080a16dcadf1a7a1aaa16bc1890f462ad2162c49f0f3a21b401742c38a0a2a7407e427f878e16e213eca2b14621e5213cc46905b207da136cae508d20104243425d95ca246c522425b95da184c5048756848304a422d8ada843303842fe421596b6105c42a8e3484231f8431c420d95de09fc1e4420b90e2257c30b42078a1a0e6c05f837f0dad080602e88b083f72b7424285ea83ef05bc22c41f582360574404838315b107a609e8ad6836f090468b82210c421a620d9cad700861032093c961024d069656c84fd09a2253413e419b8d0617820b9c74507bd059e3538ade82bf096c0a5c3e50939009e1f2802682930f44575414197aa2b7a043c10f010d04de0a48788823311a432a4115870207a2086c3c103ba227a07ecaef09be110a070c021003a0bfa066c0cd01c2100207dc86b034903ce51785b881bf28bc2e640c98c9e2b92050c0a115d1031e0e684b4815f13140c9407195c61d945fa4069858a1972030c06900c2080a033c07100ce080a051c2131e1a1362050c25f06a102765318a65080d026e12e8278810f28bc26a408390da1962040caeb0baa25040714079879629c421d401391de23dc57d400180262b6c5718aeb000207ea01cc2c90dc606dc08a400180022b72013c49d0ba10006575800115d2009c0d98ae4804f00045748027086900be49b8578804f009c0008ae915c62bac2ec85db0ff1009e5758ae30bb2176c017886b00022ba45ab801315b62b5c5a082db099a12fc2678ae1010e08dc0138183035a00e44e0881315da29bc37e836f14d2054c1ea809d153208044d689cb015202543d780c7031a15340d882e3093d009e5708237097e133c013814b010500e657586a10d3e270404d402f80262b6c57180c880032b8c57580791356004c56d8ae301020004013802f15ca2b5c1be8b4100f2295416d84cd09622bac5ab8039033a060c16c825f0a660d443d78937073d00e603c89a700f2296c0098038800301e452d801315b62bac0518ad7011e00bc572837d1682004c56d807914b6101416d84cf000202841eb88ad098602642308bf68143067426684b1097e133c03583530ca6097c033820703060282017c2db015e00bc5768aeb15c625a44b389c109522bac49b407980f202be009821480f3004c56d8ae30c8a2b8c0098adb026e00be0178ae3002603f2017c01315b62b8c4098aed05b6133c571802f02822b7c3468af114e20f62017c02715c6004c56d80790c7e190c1da802f15ca286c56e8ad705b6133425884cf15d62b7c53880af0e3203ec31f864315d601540c181ad0586270431181f706a101e657188ff09b608f45718539114600bc572801315ba0b6c25f84cf0a2614545ab81f5047a2bac2ec8adb1436) (ReplayFast.packedGroup 6 0x281c79487c71cba2ba474d8615074608fc78086a913e62e0441b8a2b14620f0c4b083e712c605f42b789b51c3e0b0c2058d7f026e18343a483451ce2248400983a91dd60cba079c7c71cba2bac635842115ae0174242816f0fc6281c7758127025e0484128825304620ee41a68c931afe04dc2c5856b0ada341445885e918fa14b43bb8d530b4211fc1d48b490be60db41a78e5d0d02126474d8aeb18d618240c883a31eae33c40798e710d6a3c043328e15142e188c73e8e93147e06ac786869d047e09fc41b84031c3e399473c8e8f14420f4c155440f92d2124a1e9c6e30dba09ee69e83f4847f2bac2ec85cc83231cc432283d2826f10845af8a6a824f2bac3f18ae9126e049c26b84a102c2161437e41279dd62ba456b813715d624dc3f1812709420ac44b485850311049e6a98e5d1ce23d5c4ab8f0115d624dc20887e302de12143e3868109323a6c6358ad700ba25844b189ed138217340c8860d08e2049c106837f0ade202463e8d05116234f46bf823f175e0e4429684e119e20dac1a2823d0d6a0ea41ee8e1506da180c2c882fb0c4609643328e7d16b6285c0adce9304f504de5758937076e1f8c16184850d020e8c2158a2b146211843968733026e083453c863f081d04de0b7805d044e1cc409b8aab02b5103e57d840e88c310ac418805d09b614e41ad817d0bb22a7c42e85c103110e8e57589370412192c42e82ef08d509ee7328697095905863408a711339056e3408aeb00ba04dc308860b0d4a18bc2d685b3032613cc3ba811f02c104de399872d15d61a041d18a5f0eae1de43c6862f0b5a064c302813704f61d1c306891908c1000e3408745083601dc2608193000621740ad415f98d62b5c4048d5302bd0f9e1e1895f01f905b64af816c865f104463584210b1611fc2bc864104c219841a78665142e1a0456b805d031215ac682852d169217cc11286951cfa3a4c51f81ab065e3c542fd83e70dd216b431745d19cf23c0436e864f0c863c5478b87c9084e1dda278c6750ba10b4e56d87310c2604c40aa426795ae202469e8eeb18d6341433b82d309c23bd41338f0f0d3a17b2270c77705fa00ec23a415794be1d5c0ab41b38ee613c421484e103651a6e60e83b71119096e02e8ba682ab2bb456d86451412184c12d81548b7f16041af41f983f216fa32ac05d02a621f2028c7d511020142280cd550ca90f5628084ff07a9164e2c985d305721f1c56d8cef04e62d1234cc6890c96136a33dcaa90b01100e41288370805137e5a084de839b07340e7867a8d272b841888b1b0e1d10ee551843a8cbf209441b865e8d0f220436d46858d0a08a2201ce37080514ae7058ae51cba399410e8e79147e16ec1378a211d1e1c7c40b852a886f39c45158825002638dc74984368d0b086473246838fc619141e845a99aaa16a457042199c160862338ce130c45086610c83810bbe2d1a10cce0b15ca38a41c08b5b04322d1a32acb490ca9172636586cd11a5104e12982310825100e70f8b6c836f3bac3198e1f1cba34f458a81b71c26188c3338a1708062d1c1c08e651cfe08742e446238b22188a2d4cd3d0b5206dc00d85348cd328bc06746638e260b6232fce371c3e128a32ec17105c90e267ab8388893b31f456c8e0b0c46136424e436195b2025408183608cb72b7c34086ed0abd19663f1827514161ebc1db8a86884b02fc071428f95be2a0c119828f084a154a32acd5d036d0cfe73e86671d26285c51f833e8ca713ec27b8af88c9f1b844768e9507e619d419f46439d2a3a3c1b483f310d10dae6bf8add15b61f1c1158b4906d606da31fc88715d50e6e517873e85d7189432687e3003e008449b885d073614341bf85d913820f1c16b87dd0f4627ec19c8ae5108611ec17585468c73192c4f9440389b20aba0d4c40316aa101a03fc151029a2b8415f82d480f701fc03d81a887732b6449d85d50e8a0ee2277ca1b14fe2484277420d87960832158c779056118be2a8835b0aa9150e78a89db1e2d04ae2a1812a85f72f8c17d86628c57399458646238d2a29ec17dc2fb1c51185e57585d50c911806347872480eb01d45da8d0505b506de69e8adf0a6a06dc5634425844e10922ffcadf04222ab40c4860b0abd17be49b81628bd719141d345e596be20640fe44a7968e206425345e18e3a06340e785488baf2b8439387028ba7162c44b42218b2608847758e5d1aaa07f413984a7112e35740db8b63044a384c34a8e291cfa2d6c3368e65142e087473c8a3f03562844510871f1d1e2cac25a84c90b01172651f871f0b9117460d58a108b9b2bac49b88850a1917260d58a21142117062f2873a8b73121460e41fd83fa2ed468286328b4315e42c5864108fe16e21e6c95d0799081e1038aea852f0a5c5b344c3852e2c5a1b6c36d098516461b68e2e86ab0d5426141b79aea1742060c1b7018108861108d4a8b1708846a6457984420302253c5d70c0109ce2eb8d4880eb01d4139442180ea129a0fec1fd04e50f462108adc8297052c1e842d78b160b5a0b3c14b02cd0e0e440838287330e6456e42c5800a0b12079c95701e515162a28ae2810f04740434137826e2b82283c86f0a0d0dd6635823f00ea1c046bf8075094e08842d086810b821cc4322841c847f35fc03a84a704421c042bc823f16c60dd42c845a18af216822e2c71d06f5)) (q (ReplayFast.packedGroup 6 0x25412d8245051321b43f1821107fa1b6c506869a81231f8c34082c510da288c108893707fa16bc31482f7141a0dfc4b18a330c0a0d6c17180910c790a1e5a4828684db0eec36f416380060e72075c1bf09e900c612f88d080072bac075803104a608c40018ae900ba064456d856d15b2058a075c03104a608c412b800315d22b5c0148ae515c222d40c88adb0fc603ac33742679cca1c7c73f821d07e6288433684f0832328240c8403180622baa0e8cc6b05b62b5c5a383b2806300c40018adb048d00c60188aea829f2d04224411382de1134223826d0b89001e5708aa7116a1a044ab8ad7008213ac610893b08361cdc0c981d10f42044c23d8469056a001a018c00315d201740188ad9029e058e1998b9c829f397456b803115b235fc63584210f8e09c45af858b00522b945748d3d0c0e2d8c7058d470be619c41ba8355069e384c5708499101231f415885810d6e13947328e7f0cda087400188b50d02255c1be805d173a2a9c51787e3126e1eb4075829102c6387c5748ad7145e1f8c08c8115048e33c43d68b9d1eae2b845538d7f093231ac4048d3d0f8e0ac42c086811aa6255c020837d1cba12141db816f01fa2edc1118e9b09ee13ec7388737147e053c14085bb16563bac30e871f035617bc133863f0419058e1e483df02e2217417b8793051227dc0b1871b17410a265708aa70d02010410683f908ea2edc0c9828b03a20a22199c23702a2102c1fb87bc851301cc07240eb8fc628bc4ab837d177210a41ef8359047e0ce426686da806300c40a88ae90006175402e8b9d08160fdc3de823d0722082432580c390ba18b2018c02915ca2ba4001895715c213ac45a873715c230843a2868115ae010449d8aa70c6201dc0e887a11372044c47a847b0412001e284885d000e0d8a001c003046210ac575828915b22b5c0148ae50082000c574805d0186054411b82bb04b603ac1db83bf0e422ea4288803116a208fc49b86db0f460a6a061c2891dd6397456b802915ca0dd47058ad91afe31ac210827118fa17942c58d3d0c0e2d8c1aa834f1a8e000c1298d1904a2324c0978121069a01745708d530be60ac424c86810c12384c33885811eae1adc2728e651cfe19b42b580c3126e1f8c5728ae91a7a3c0472e8e0b18d620dc5dc8f2916ba19143258cf110ba18dc17b864f0f2625fa061ce1f16560ccc1db86771d361ddc06143339e5239c42e842898ada000e014800305122bac635842115ae000c1388c7d0bca162c0148ae515b22ba469e86071afe2d8c6a380411c1601741998151046e0aec12d80eb076e0efc1e08721175204f428880310f262d442c3864b07a50cce7758e5d15ae0dd41aa834f1afe2ba469e87c710123c046358ae10be60ac424c86810c12384c33885811eae1adc2728e651cfe087433686751d3628fc0d58f0d0d3a0fa419983310c7e39c45d488111e5212141db845b0fc609e41618e1f02862edc49b85fb05ee3c843c985c302563c745958f090e3e14921f4ce5d1cca2b8434086091eae0104574837d041a11d425a80c3076e3ca41f3ce7110210a2656d87310c8a10540dfc11f0dde09320b0c1610cba2d720b0c48502de06fa075c4ff07ce0544572804106fa03f40b08b7f0512054427f848f020e08b40754289851219f4325817107a70bac31d4289890a0a2460e40eb97522e92061ceeb1cfe19b4574821d0cea28fc0d58f011e1a1a747ab8ae11cba0b0c7388e7910223a3c7948a21090a116c0b782131c3e2edc371834d1675000e5758ae907d21f8c1e98adb0baa15bc014800308f6030c0a88481065608fc44086db155a098c392825a81872b5c5728adb00821f8c1be8ae10d021d14304811308d60744132878d094a12ec06180eb02a606a43db8a0d0c960baa001c7e30baa2d942b78ae900ba124c0148ae50d02182423587e30baa2d942b78003081d124e57084ff02a20f9c2d287bd047a0e4432584bc8903185c26b43d398422b8427f83e707a62c02235c5b50e8a30843408ad700820edc23480fd02261ab424043e995d600a45728ae907d2104a215c5eb15b50ad610482b4885320ac41b89fa82272b6c2ea8ad706fa1a043a281730e46069c38e808f14c2034c08987b488270cac4158837047e1a1a207c50d0c722172001c3e70a0a13fc0018ae087d30edc22d8adb18422b841e9c54509ad0f36517872e82af2bac48d81290f0a09043f18a0704ba055c08f81b286df2bac2ea8c11110a0212197caeb12ae28bc1d1842a8563354c5a382879a0a0fa2042caad04c6062439283cc80531c5c57580290fb2281c0428ae109fe017457483e70c722c044f985a515b608240b8894915b2179a014c08503b22b8426b8aeb0f9e29c434683b7090a2b840a884ff00ba14ec1d887f3016a0ac4249837f15b21c44446860b0e06081411b8095015206342dc8adb011a0dbc014865483b32ba438b4085810a1c5a0abcaeb10da14da079c72d0e821b940ec408581e62b6c3988613142a04dc56b8ae901e6021209bcaeb0f9e191411f8b80824f2bac3e782b1081e0582042c3b70586121457589370f9e2b6c3098731142a286c209868100ba1914610823f0ca2228c214827f078e15ec5158831050e136c11e87410e260734093823d0f86224c0808a9f0109049e0bc82bf041a055a079c68115d603cc3048f570fb2) (ReplayFast.packedGroup 6 0x1a74079c213049d01c606180030c0200e457287d9141a01743de81511aa61a3c0a98a9f18d62b5c210827118fa17943e3844b003a39742bc858b0c82382424c83a508660ea41aa834f15b220247808e9b126e1824481823f0a1a3d5c490891908e2047c2b5807102de0b941ee81c9018e180c0c88cf106e2384c33886671ce239f47498a3f0b761a5c6bf80f280e32b94503805d171601c42de8a2b146213b457d84cf12f62a4c0f388c30c5d03ce6828e090d6a03247328e791d1e288410986e30dba34f431b40c380720e8c5724039800601743f18039018617543478a0d0c021ef40a8847315c1030e32580390ade030a01cc7e300062b6401c83c312c2044401c896312c227041e18ad7003a2ba41be804100060174087846913da03cc0fb411195c2077c0ee8151046e09e412d81110c49043e3e38c6b15ae10841388c7d0bca007469e8d471a0a14b458a8f29093200e44b189611382257c7ab80030b16181c1d487e306ea397402e8e9b02222834300844b00e218943de8e37106e20d40a88e1f0a52354c3308b47069e15c411286951ce239f4336810f1afe1602087ce71106e387c5188e5d1c2a38a420184371242043a088c23f04c500e656c87e3003a000c02e803915c2077c0ee8151046e096c0b08111076e09e2088cae102a22b6411b825b0fc6189417682090c962b64574893715ae0df425e80bf05d602da087ce5d1cca39e410e88730a563a3c0ae8121096900e624c800318d62b5c210827118fa17942c5801d15d22b6469e86070752351c40487e306fa01041ba8e5d0f8e1a3c02e8e9b0072043c0888197041205f42b58a0d0c021cf468287bd14c22a842968151028e05340478721162a354c095818304f22d1c0838f29160216f436d85711c3e33c4503836d044a15f424e8e0b069e385459584031cce23b473f821d07e6288433685bb04de18247ab403980062b5c00e8ae90fc60df4020868f0072281c2d2811308d20edc1d18461044e1cc4550818f0345044e50383a30b7900e674d8499000631ac56b842104e231f42f2858b003a2ba456c8d3d0c0e0ea4404837d00820dd472e8f010f8e1a3c7058355069e00e405f879303662ee45a0846902de0edc70f81f71afe0a9c1528e130ce21c9c71482b1042a16047328e7f043a19b451f85bb1ce2182473c8f57022624dc3f1864b13d2117433b811d079d044e08981c1038a04ac5b082fd16561a5c09741b3803a397456b8375000631ac210827118fa17942c58ad91a7a181c1d48355069e20243f187c70d1e3ca45808d0519e20dc42b28e130ce239c43048f57037e18247ab85d909321f8c32587751afe16fc0d941bf93e2100c0d9ce65102100e600e8ae915ae1f8c1be8041000601740d98469076e07dc079864b007106ce3f180030d1e24dc11f850d08e222043258a9f0db618040a9825a831f029c13c412f9d1e1b7451086e3042504763d18339073e210a089c05d11f6136c11e82e481e7180439e8aa10cc500e649b823f08e10076079800315ae00e41ce8ae102a22b6411b825b166e1a3c02e8ae10fc62b6411b815110da24dc1088629047e16bc14483fd05ee04741bf801f003a0b1c04a83c715c62b7c1d78a3315c6136c2ff86cf0436080a079cae50106028e57287d9140e097408f8785123614bc41288210146258c4b089c103f1028e57287d9140e097408f878512361ca40d9409193820e4201cc39d00061264635842118fa2b5c13885e50b160e941d48375012208c4129819106e20db43f18257025e382c709859105f633c468284b715b220243e3868f00ba03cc5dc816f1c3e17a47148d3d1aa62d6c2be8a471afe2cac7338e7f0cda01740b785e91aa62ee470f8d3d1d3608c4129819119e2341425b84991e021f1c1fd8e95147e16ec73884950c1200e41648e8f1eae0da405140f38122094c12880f3022505b63998a05031d04be503891b0d65044e3f1823f037d024656c80908007000c57540f78c3a0a02075cadb0e62184c5048645025a03aa038c81d104a2d72014c56904da10c4283400380e215b4038825304620ad456b8029025e01c400182e315b205b4570823704ae2b9402e87e310da24dc33782f7029e090407b8a850c4e044a171c12f00061f8c13a86690bed05b645a856b04ea288c0c4412f80e2094c11882b505c62b5c56c8d7f00522b94038825104a612647808c6b084209c463e85e50b1634646498121025e0d34118800306ea382c02e8191050e33c423b8b6306aa0ccc0b78bb91c3e3a6c2ba8d050bd22f8c0138d531c260fc435a8e2907022cac5238e671cfe19b47388845092a05b473c8e931eae3a3c51f8d3d144200e4051c5b701450cce038825304a203cc0018a23037d0b8e5708ad90e0602540018099048a054411b825b09fe017414442b583222b6a0dfc86d0ad61f8c10883fd078e1b6c2de85a3106228c4502845f005d058e34087310c26136c35f86ba80e3000c541802900e2000c0b182b505c62b6457082370fc609d44368937037e091404c8702837f25e41f7817d0bf22ab42878333153d01c656d87310c26191420a811f037e17546108ae109fe0d8c1e3828300e221b432c43638e621a2c2cb86b08667127c1ea42b582c62b64001805d056a0b8e0b18ad900522b94001809180ba024215acae10e0608dc27f81510132)))) (q (q (ReplayFast.packedGroup 6 0x43e1bf8372820b38245728e1f0822128a059c0b30b0103ee398808115d61f7c3f285d5155a2c8a005c00b164903e62af82170d861d9426d40eb95b2202463e852d094d037602e82f281ab213c4268bb10b9d033e2338114819708bc58e40c385760df416c8443030502fe6bf8b5b0d6e31ac35a40b783060eb40928122816b29e453f8afa81670a4c25340ad802e0392051c645050628341e1888d00c900e61b6804d069e0cfa002cd051c3e074459580191c3e2cac01c80050361007e6358ad700a22d6c00f829c80df2b6463e806e810b1cc459289b50d460a0a026ce1f044a0132041c5e315c901ee3fe80d480e72bac3f1863480df13642be405998d601d416d8b490be62b5c57084991aa62b6463e880900221ad42a640519c2a152a010c72d0dfd007e0028b590033008400f812a800b046c002834c802f005c00c812a809b1a5435c86708053022c16c401d8006131a008c67b1c29001e60280748007001c56d864500061f1400e800300222cdc56b800715b6191450487310c26140c34780eb15d62b6411b864500ba091c34188a31666113c1b0815107321ecc44685e0803b000c0038adb0c8a1f140038adb0c8a0e9c08f813701d50046570801115d5004e25a866b002500460038adb184203ac3f18645074e047c001868f047e0f1c13f8831145628c456d84ef141219143988613025a136c59287410022217454f86050d9a1b2c55e833502aa064c53c8582802324dc17785c900172a7c4e0400795d6002c008848902de000c00381dd03be2cdc00e89570d1e2b5c02e804d15d201641bd8029016a014403785d506de08243928b7280df2b6411b805703d603e415f83ad070e10ea02cc00b00222ee4572404d80160044003800303ba077c00e8ad700ba01340ab8083078a122c56c404d891205bc0ef8ad715ca11240a7819708de2b6405f886d12760f8428687eb010900a60f681f10f790046575800b0826002c06e8007800e2b9400e832e800f2b840088745003a13ac56b80410016255c001868f15d630842ea81730e46001c234845b0f76069c05980ad11e604d40e4813b169e07940268a8300520aa2026cae906fa2a840f0400780062b840088aeb0d1e2b5c3a285d50e46007445a804d15d224ec0038569077211c407d8a60809b2bac00e886d02da22d44ab8aa7144625e44c889f313e217e44ff8a2d0896117c16f89c30dd6079a008ce9b18d610840018ae10f8e2b5c1388b5f020a002c56c881f15d6202463e8041003a28bc415824700b20464574837d1a7a01bc0b7844908b612240088063009a012404484b306a60d4406580f5016e01ec497406f95ae0dd4123837106da39741a78cf1061a2b8445a84991aa6255c6358f290c2a0f7c705806f1a0a384c3388eeb1eae15f435b8d7f16b618dc133400b95d6007408980030d1e01cc2ea800b056615bc56b80a315d20df43f181dd03be0074517895709720cac459832f0cde21741c9860b0c9619a44fe82d90eda28144ff83390d2101ce56c8ad701462ba41be801d0006002c0ee81df00e62d0416c872704be0cbc3b6407380162b6411b8ad70082028c57487e3003a28bc4ab805d07be0f240678171028a24dc337885d05d6081c19480728147007413a80a3073a007456b80030186002a051cae501460f3443c859481872b6411b8a2f0fc60464020827503ba077c347805d126e1c5c11f886d0c5210944bc86db0b5e2cf41b082d90caa0dfc243871c8017002c57540bd870a2352005c01d022600740878ae9001615b4003400b80062b5c00e8ae100ba2b6406180bd017e013456b8a2f0fc6046445a89570e42002c026868f0b1209e433180a701e22eca005c3df10ba002a061c10f15d22b643c9800315ae010400e8247145e1f8c1be8e5d06e231ac2108ae1093233c403a81050af2354c323858b074a09841b6834f0f8e1a3c02e89370f5a2a9c05a832f0cde0a6c7ab8e0b018604440b78485176e0a2c45d80730cee2772089c32f15c9044663e8ad9048e33c403a8d3d1a8e3a6c7948d051afe06da087cae100b3007445a8a2f12ae000c3478ad700ba2bac1ce82470fc605b4051827515b2046402089c101c6251c4168933127e043c1ed86db0c021cf40b78b410f76029c088805901f104461258278821f165c122828f0d921b14372833a803b007457541058b160e941d440c395ae031c25a81050c221b9c4ef8909081901c623c8114807334146358ad705b618dc5a3819f03ea186a00ec00300722b943ec801d0baa030c570815100e2180408740c3800600743478473018501c6104864b0bcd007601c8ae50fb2382400e8e5d18d610842bc8ad715b231f413885e50b1619040388ae11aaa174c0a88237075210cc1aa834f021e35fc56c823702a22b5c4048c7d1c122b943e38c6b00ba19140b88d0505da17a40a281bd0f7a33c41b8829d1e520a640e28e130ce203243578f571cca1b8473f82fd0cda1864321410f80ba28343de4071800631ac56b842104e231f42f2858b074a0ea401c8e09003a3974038817d01862b942ec827f0cbe15e4320843306aa0d3c3e38ad910121a3c3ec8b81050e01740b785e91afe17cc70984031cca39fc336821d106e354c5188a2b1a0a0f1c5068f011d3628fc2dd860908c23d5c398872d0e6633c400986b50d5e23b451085b71e1a) (q (ReplayFast.packedGroup 6 0xdf415f808b013900ce5f7819d02ee00a470f8e0b15ca15cc6bf800119de18845708aeb085e31f40fe858b08fe2d8c1aa8adb1a0a18cc398868102f60ed424c8d530c2600f41db8b41090a3c0474d8033033a387c705857319de18840fe858b08fe2d8c1aa863315c21a0424c8d5315b6184c39883b71e023a6c050819d15d624dc34086130e621ebc1f5806b15d22a0c43680790d7600bc05540a1880239c40408ae91cba003415f834f0126083417f80351dd62d247ab85f31a7a20040988e13009a2d1c10c834d12fe0282019cf15080e10243d785051ce20294575893715c22b6c541886d006623740b180ab913616ba052cae91cba003415f834f0126083417f80351dd62d247ab85f31a7a20040988e13009a2d1c10c834d014339f42c08e65165619b410e871f142e28fc5108b1c81031414575868115b6184c3988080806b00d4575408190da24dc3a3874115b6157c00486bf1432284c38340798d7e1b04469406b8d022bac15f80fd041a00d6384899c801304b449b886d0abe195c0a086bf0d82171a000cadb007a0edc014800102520c3a000c03d090a0edc27f8151111a07fc014817515b6184c3988ae516822bac0008aeb126e00f41db848502ea1ebc27f8adb0c261cc4572802902ee0024340817b0da61b0c36a8081006a1ebc15d803315d100d65f780d1016200cc57480ab06fa12bc062823280132bac01e802915ca2d04059845500122baa000c0790002035c34080a501c200d426584af0e4e06b405880f9133201ac5748341014100d604a868109fe054456d86130e6200d4376865b07b22ba41e5876106620afc0f7810d01860a1206bcae5076e12140ba81ff09fe05444468079046e2b6c30987311682035c34784cb095e1c9c070806100ce1d0c2af80a081c303a4052818c81af12141db8237144d030e09c813280f324dc3d7823709fe054456d86130e622d0424287e301d20294341818d1072072c04a89e701862b6c39883b70e4e034403c8154818700d4381865b0d02182426b8ae88157138c1e583d881031b5436983b7090a05d43d780330155002656d8731076e12140ba83b501ae17642ed84ff02a222340ff861300121a34538888302f61dfc54b80c30e4e10140d68a0906221bc40968269049a07cc3a8400995b60ed424283b709fe054444681750c261cc40408a090d1e1c9c32884f5025a05ec06887b3049a0c8403c856702620f6428c852106021a4c004826881af0a8c58f868d0101030e56d83b5046e13fc0a88485040a2dfc0548a09031a1ecc32840b382ee2b6c1da8485076e07fc11b84ff02a21cc45728b410baa02cc21e845101f62c7c5748bbd040a2dfc1be82bf17de047c05480d681672b6c1da855d0baa0edc24281750e6202043478b24810305441708bbd030100a62638aeb15b2175449d848515ca02cc0b7804108d21f8c4fb860d010214341bf8ae900522bac56c85d515ca00f41db80b30fc605bc0408ae90c1a0dfc020848502a213fc2ac80c280532b841b287b50bea2f4c100856f007e069c455885d003a1c7407f853303421454289835d00520d5a061c88d0baa0e4411e874500ca1cd439e808f00da034a059cadb0bea2b845758ad90baa02cc21a8ae8816700f42428adb0bea2bac56c80878baa0e5c2a284d71726115411e84d4807b2bac5ce8aef010e255c01e80b30186021c05982ed0079030e57088b501861a045728aeb02de11a4020805b05421224432837d020e250c2d583050672249c43184230d8e14fc33b80e513de19340a6823d058e023c42e813d098a090a061cae908ca10d2059c087007a016c572895709122bac5ce8aef15b61cc4309812915d2041c0598ae10d022a9c5b58645141204b43dc8adb02520d2a059cb9d15de2b9456d812909f100f65758b9d15de0edc043895715ca0a842448ad91276175401e816f00822ee42ac85150a260e4411e874515c22ddc05983bc807b2bac56c85d5173a2bbc57280870542122456d87310c2604a4574837d0bea2b845c9855914120e5c11e820f173a2bbc1db8adb025200f2059caeb15b22e74577808715ca15642ea893b08d201040b782a1091228d420e8b1f15d21a24345837d060a0e544c8830713ee0d9c1bd805d06122bac0438ae515b222cc2ea893b0542255c398812902d102ae5a08ae9057e137c361807907b1006e6358c7b03fa18842c5889716c618cc6aa8ae115b234f42d48e130ce208a47328b5b0d6e074407085df00360ba4059408795d62e745778ae5126e048456d8041024a2ba44ab80ab0fc6021c0618aa70cee28bc2298291072a0c7c4e380f681872b945a087e306fa01040b787ad126e2b8415d80c303ba050c57084ff02a208dc5bf8ae50bd2047c02e88bb0b1e2102043caeb0fc62b64193808715d62b642ea812115b605bc3f186890c3e192c1cd872507a1021e043885c81572bac5ce8aef076e11a449b81f7003a02aa092caeb04ea18a4575812115b605bc1ce8ad9116a2b842f4805d0735048e7478ba282432bac123411f890a097c1328bef00c9047638f8e8f165612dc063411b9aaa397470f8e0b1a7a16a470986710d0904664f489ef10721e8c131411595c207745bf854e8227341431b829d1ad235ac2648b2b0e160d32088ce1f18fa2b6410a84d90ac903be2e588410f5e118a037c06f01dd) (ReplayFast.packedGroup 6 0x131c7948e9b0fc618940428a0d145e28ac5188cf1001a21b40b682df0422117c54986eb0c52079c54f89db02a606a43d7802e801b387c6828ad9101231f46bf8c6b0f8e009c7098e290ae610846868b5f0b1614b45a4847716c60d542ba82fb1cba013469e84ab0222399473f821d0cda21cc38f8b2b002e04745d1400995d60004004400b8a36147a004cadb00071a040424001898e2b940148b41007a12141db800102de000c02d88cb0002000c014800915d61a04325864d10ba23845748a2307f90026575800102de2b942348003005219dc1508041090a1f8c0058008800700f45758001005224dc3f180030a2a144c01a800315d600043f1823f126e003422989ed04c6192c32682d7110205240194035890a0edc570815109fe22340ba87af046e2b94234816f168201942f481fb0e6a077c0ee872700ba071c030806705b202c4420803501710126570823709fe05440b784850bae1c9c04a8097174a02dc0764035864611b2019c3390ed900360018aeb15ca00043f1816f08d20104014848508a6002c33b800880172bac49b82270b562ba443685af05ee0dfc398807c80131a0445184db047a0f744338ae90019000e01e8aeb000205bc5728469076e1f8c11f893700522d0424281f7054a000c08c800b15d60004572816f0d02182401484690fc608fc0208485003a00241118677006606840a6892f038e071401a80f1014e01241138ae508d201041db837d00e21c5407e808f0ca60394299831d0949012628f8ae8806b24dc57288a30846176c4e083c710ba17743d182d70be22ba442083390f26151a019cae5076e000423481f7054a00a409e8b4103060024575816f0d0200743f189370082121433b8033044e1ccc3dd803f11e6214c541886d0c6a08442f88629075e0c0c302810b0aa60cf4267827d013d00ce34084db047a0f74429800d842218a43058a9f0d7a157a005cae1046e1c9c513400995d600040b78ae508d200a45a083b703ee0a94340801d0fc608fc49b84850e62184c4da88a309b619dc1e387ab047a1d1c51583dd001206840a6885d03120b5c49785af0be21e8c19c819500f62102004c68115d6060c429886d0c6a05b43ca855e800300a456d800115c20024006864515b62b94504848302522ba408386810e622d043ed88a3053e002c0c1400d80022b843408adb0e622bac01989b5001a06b401a8a8310da288c0c487650fb60e9c50483c7033616bc32888a70b3900d657282a515b62ba412f864515ca2ba41be83a7087e0122006c00115c22b6c006864515d61a0456d89b50fb62bac4368a23126e2b6c309873114120f1c1088629025a292430286cd09a50036019800115c22b6c575800d0c8a06845728ae906fa1a0456d89b50e62108c2ec83a708a610fc1e38043006a0b2a006cadb0c8a2b940148b4103062ba415f808b033a00045708aeb0d020032031ce6507cd002e3408adb0e62136c11e800a8093010c165403586720b5a019caeb126e00240008ae10d022b6c3098731076e2b9401484850c8a0e9c50487e300861944096803315d61f8c11f86810c8a24dc436843502da01cc10886290bb62a7c30287ab02a628ac518867315f62a4c269403395d200cc1be825f066206b415282cb05a212c43d7803515d61f8c56d8645126e1a0439887410e8e0074420831910ae02d40b240358e72176c4e0801d049a2a7c30288410632159c0a9831f0a2e19cc0e6403395d600243f1823f15b61cc4322800115c21a04014803309b62b6c2428645141219440a68673034208f40dd86790e8e2bac340893715b6184c3988b25136a270442e87a30b5e01e4017838b07b100ce574868115ca2b6c3228b4103060afc045800d80422b94574837d15b61cc43228613141204b432883a70086228c3f189b501b61eac1e3824d020628ac16985670796145c1a881cd01e900260008ae10d022b6c3988ae500522bac1da8177085e05ec11e800902522ba40838bef027a2824005400988aa0022005cae515b604a4185400980022b845758ae515b61cc4340817b076a184c0058a091502002457282a515d20df412f84450595002e006800115c22bac5728adb0e621a040bd874102ee0ed4309802917de04f40ce804900c600cc574837d00160f2c1a88265074e28243f189b500861944096824d0f56036c2b38a2b058e145c0e6400b80022b8456d83b50e621a040bd861307b21af435f86c10e622bac1c1800a80671a0456d86130e622bac5048008801b2bac49b8adb0e620004570868102f605dc1da8613076e2b940148b41001a06b41528a09025a00cc56d8731076a184c096865115d62b843408a83058a2f342cd8193027e2a7c314403395d20df415f82c30b1a097c10687af011a20041ec83570d7e02f2006cd7f000233bc3108ae115d610bc63e81fd0b1611fc5b18e0b1c3e15d4572857306aa341431981770d0200f41db802916823c0474d8bef033a00cc0a98147035e345c5a485f31c260bec714800d00022b845758adb0066054c3988681076a2c9454f8211138100365748e5d001a0afc161806b009a02640498e71041a0fb473e8555025600d47758f150cda1b9c5ad8f57142e1ddc0ad403397de05dc01e83b715ca00a45a084850066028401e8485076e00cc446800115c22b6c398868102f60ed404040a195d2))) (q (q (ReplayFast.packedGroup 6 0x15240bf80130cce091c1db84851e022ba449b86091eae354c74d817908aa115c15f801d0a6239c40e583351cfa2af474987af147e106412484fb09ee00240e781d703a607540c68379013a026c0458bee80132b6424c8d051a2e21f4001804f1c2a15343018e651dd6032a003c21f037600941eb805503ae074c29882bf0396178444684fb09ee0de404e886b0c1d001642e82ef0311000e56c880918fa34f42be400180062b8400286450c96193456d800101ce000400180050c8a2b6c0b8864d0c96131c5748ae506fa0104575885d15c2123c176810715b224ec2ea84710a1a1a2c2d88b51060a0ffc11e87230df6012a000c003000200143228cf10c4208ac2c5889715b605c43e3864d15d6192c42e8d051aaa2b847948e0b0ae63a6c70f89370fc608fc195851f18d6098c56c8c7d0afe39743d18809046e0ae46bf814b1a7a0d542558e13009a044c1a7854d1cce1c7c73f821d14420fcc33685b70492002c1c48f0102a23c3434e828d000e07140e08276800f24bc0de87b70029001657587e300022bac0018e9b000a31ac68284211a1a001c0018ae10002131c27f815115d62d743db8e0b15ca15cc404823703c61f1c3de82ed145e01540278e1f047e28ac08a800d0baa176c63e852d078e164c2de848d06aa15d45028cf10296384c17d800915d2396c43684950c6a0134333800100062b84176851f0c161a2424a8a831c1634146aa88090f8e052c70983f11c3e3ca474d8d7f0702399473f81231d2621cc7ab820b0a821cb426d831108090036575893700062b840a88001046e28bc780825b08423434003858b112e131c27f87b71aaa3ca47058ae50ae63a6c1d8860d086a3d5c1bf8ae91cba0aec69e87210306351c44680ef019a097c6ae8b791ce2142c5f28eeb10b6180c06384bf0071001656c893b0baa192430689f701c60dfc572800d00822d7457084c7145e0e44002823d16e60bd417382f114ee0f9416640059c3e2b9400680410f8e39745748f5718f62b642108d051a1a001c2c5889715c2131c6aa8f291c1615cc6bf839116c608f41aa834f002e33c416d85011c260134714801f1cca39fc10e866d10e61c7c69e8004802f2b840a88b5d04b628bc27f87b716021f1405183c30ec22dfc44c8187031607fc44680ef0152063401580830692034a006cf5715b633bc3988613141219440968e5d1c162b942b98c6b0842341468680070b16225c16d8d3d1a8e2d141aa834f1dd6131c5708b5d0f6e28241c68b01078605d40ff8f0115b231ec0a88f291afe0e44006823d061a0bd400d81b503aa180a006ce1f1cba382c57285730842162c44b8d3d1a8e2d141aa834f1dd635fc08d8f170f92109c17485fd1ce20882004c37d0576060c066803080072bac3f180030c962bac326885d062a000c325851f0002000c3228cf10c4208ac2c580090f8e341416d8b4908ee05c45728aeb0d0218247ab84991c162ba472e8d3d162a2e1c0068a4b1aa600040018645045633c4310858b00121f1c6828c6b05b62d2423b8ae51a7a2c545c38e0b09322d1c2b886711c2615cc1aa834f06fa20243258aeb0c9a217434086091eae3ca474d823f06560f1c3ba8c7d05ae15f46bf833906be0d6421c8062801b39742b98355069e2ba469e880918d6192c575864d10ba191467881711a0a1f1c70f8937047e0cac17b826318fa1e4c3d1832502ce35fc2c0867100a2399473f821d0cda002c38f8b2b0c6e38d409580171aa61edc11b851d0289002e74d8a3f04923ca417c40038d022bac20f8aeb0fc631ac21080090f8e34146868b5f0b160034001802f1cb62bac0008a0d00160bb423f8d5300b62b9418688091446125434086091eae3ca470585731afe11cc1a18b6318fa33c41aa8027069e384c33880bf0cce399473f8028801700045758b5d101205b443680090f8e34142108d0d16be2b9434086091eae3ca470585731d36387c0058635042228bc5158a31065633c41a2862918fa14b41398563153e18145c3802d02a615d41a7892f038217f434a8681093235fc010853515f6384c2a18e2916b63bac315402f95d61f8c000800316ba2bac0b6886d15061a0431a82110b5e09f431488ad0c16154a001c68115d6107c5728ae906fa003400480410d022bac00084c707c6125c5728aeb00021a040048ae907c61f1c6828c6b084234345af8d3d1a8e162c30388091cba00343048f571e52382c2b98e1f0fc628340018cf105b62c54016834f002e397468284211a1a2d7c2c58d3d0c0e33c416d8d47162a2e1c2ba86951d362bac6bf847306d631f4709832509560e0459580199cca1c7c73f821d0cda21ca00bc01901590036635842100121f1c6828d0d16be162c57580010d0218247ab84c71e52382c57285731d3635fc2398ad918fa14b44048b4908ee2d8c1aa800d061a016c24782ed1aa617cc709859105f6061424a8a23002e396c3388667068633c405f837680533a6c26e401795d600042638681001211cc56c800d030a2a0c7058ae50ae635fc63584210f8e34146868b5f0b1614b45a4847716c60d5417685f31c26164417d8d53091e016c186880918fa05ac02086091eae12647948e9b06fa041c386813d1dd634f401b849b0112022c1608cf112fe1c545d5825909860a5c135400d9c16002457580010d0211cc01086091eae) (ReplayFast.packedGroup 6 0x19dc5758ae105aa0edc0b7848f0e2e397457481270f9e08fc02d86810932354c74d845b019e38241aa834f003233c416d8b49001219c4008832d18fa000c0648e651cfe08743368a3f049200a41d581c517620c4c11d8235125e0c5c57c865300fe139a014c2d5076e116c7048f011eae397440487c705fa048c51085b71e1a1a7415586e31ce2009636e801f9a7a0aba00ccae10d021cc44da83c70c8a00142bb835b09b50036570868115d6000449b87cf047e007c0008aeb0f9e08fc00680178b3e037a006c8090002001c3e38d0515c2049c7ab871715d61f3c11f84110d02056474d80191e0200340008c6b0842001c3e38d051a1a2d7c2c5847f15c2049c7ab87171cba2bac3e7823f0822387c34082d50932354c74d816f0a262d5c24286771afe156c5b18661069e10fc0098cf105b62d242f9804d0022105c7328e7f043a19b451f8249065a000c00b8ae10d022bac16a800d065a31f474d800118d6108400387c71a0a34345af858b08fe35fc5b187171cba05bc2898b57090a004c67882db169217cc0268e1f0822156c330834f0932354c00884171cca39fc336821d147e092421f86771012049c7ab801b1a7a0fd418d401788821c7c51085b71e1a1a74155829507ba071401d823d11f6005c0d340199e522e2c5158a31003a33c40108d7f0031007e56c83650baa304449a8881003e01a4239401f95c22b643a285b50baa1a040ac8077068e2a9446688c10dce02bc0d287950f020e8200ccc6b084234345af858b08fe0b6c5a482cf1cba354c6ae8ae1093231f41f88571009a387c060864704c219841a78059003e0062010caeb0f9e08fc49b8ae10d02175460889350b6a1d1444084cf04c615442258556803f31ac70f827a803b0214575401b800e01040008aeb0f9e08fc34083dd038a00fc11e88fb002f1c8c34c80158bb60012009c0010e2e2ba457587cf047e1a0416a80070e6219144da88a309b60f1c002823d1492054c49781c7038606540cc86f3020604243298734801b2bac00e839b1afe001c3e38d05000210846868b5f003a00340098cf105b62d2479488090b1611fc57081271eae1c5c72e84111c3e12646a98e9b0b422d8c330834f002a1c5c72e8e1f082231ac2108d0d16be1684330834f0b1611fc5b1801319e20b6c7948ae1024e3d5c57587cf047e12646a98e9b1a7a351c2f9804d0022105c7328e7f043a19b4439871f07ea31f42ea8c1109722204405826304722e0200ace09020a17cc70984171cca39fc10e866d10e6005a009caeb0f9e191409b85db0b3100366bf8eeb00021c5c72e8e1f0822001c3e38d05084234345af85a10cc20d3c2c5847f16c63c0457081271eae12646a98e9b001a3824082801319e20b6c5a485f31c26105c7328e7f043a19b451f8675003600046358421000e1f1c6828d0d16be162c23f8b630e2e397400681051c3e10442d08661069e38240098cf105b62d242f98e13082e399473f866d043a19d474d8a3f03563c04786869d003a2bac3e7823f126e046433b8ae1024e12646a981591e2a3c5c3e481b90a8603543bb85cb002a28c42ea893508962bea009c00118d6108400387c71a0a34345af858b08fe2d8c38b8e5d001a04147048e1f08221684330834f15d62b8478081271eae12646a98e9b184214b45a485f31c26105c7328e7f043a19b451f867503563c3434e801b1d36000438b8c6b0842001c3e38d051a1a2d7c2c5847f16c639740828e0915d62b84610852d169217cc70984171cca39fc10e8a3f0cee049c7ab84991aa61f243bb8d3d01d61604009401b963a288400bc71f0d5e19ea00acf571cba000c009c4410e3e2884079400d80021c5c72e8e1f0822001c3e38d0518d610846868b5f0b4219841a7858b08fe2d8c00e8aeb0f9e08fc49b81190cee2b8416a83b702de3c040938f5715d21a0424c8d531d360f8c23484591a7a0adc6a38bb10be60bf45b08473009a199c075852d142e1604008854d1cca39fc10e8a3f00172c745108122801335fc2f9400795b61cc430980010c8a2bac3ec8a15066e2b6c00087310c2628543228549000e191457584c70fb2286c3988717047e001457487ab0d122a7c2488a3109b604fc12386cf064210b404385270cfd001e56d87310c26000450a8ae108fa2b6c57087310c8a1a0426d8007091e2b6c5758ae118422b6402d87310c8a1a0445180011436184c09685490fb228540ac823d0e821d1c5cd82bd15b62bac57087310c26000432285490e8e1d0434087d9142a056415185d90f5605fc49b825515b61cc430980010c8a15245758ae118422b64003805b047a1a040ac8a150fb2131c50d812d082a010c15683b702522ba43a087470e26115415185d9078e1eac0bf88a3173604040048a9f0d9a1d1c3a08833157a0cd40c988eb022d002615f885d03121dd439d878d032620bc16e400795b62b8439886450d02136c56d864515c21a0457580010e62184c50a87d9047e001454f81530c0a06842638137048e0edc24287ab0e2e2ba449b8c2115b2286c0968549047a001c5708adb0c8a1a0457580010e62184c50a87d9047e001454f86cb0d9a1d0411e81530c0a068438b8e5d19de188463580750b1611fc2bc8641184231f456c880904e60b3c13084111c3e19841a784c7143604b4682813702be01340ac87ab1462)) (q (ReplayFast.packedGroup 5 0x2c004c001000a2b640038aeb18222204442800301be0022005ca0704c627cc5c083c30ade0034077400995d62b642ea80bb15b21fcc57783b709fe12140a8816f15d613a457485d5021e24ec06e82f30e6a0d94047806d0012008c4ef40058006001c000800500020764000800b15d6167c3e7823f01bd001626382ed15d61f6411b89370e2e08fc5748b8b05761edc0a887bd04b6015439080ef001a192c3268004801b2bac3ec8a0713e62e044b185db04721fec481400b800e05bc001823715d600040ac815105da2014242867703f617a407481c900ba24dc38b87cf047e131c08c84ff076e05d4388888d0e6a03bc3d782070396025426880d50a7a2204443861113ce28c427e85230016181436780908017012410180b10ac21d8a004caeb0f9e24dc242815102de0ec4254860d15de221c1bf84ff076e05d402387350162023c033835680070004570868101b22bac00087cf047e005c0008c6b0842001c3e38d051a1a2d7c2c5847f15c2049c7ab87171cba2bac3e7823f101212640608d530c8e1a040ac8e9b00063ca45c5801d145628c4678802105b631f45a483f1059e35742b8826106da0d3c0058d7f000231ac21080070f8e34146868b5f0b1611fc5708681001a123c001801d19e20b6c5a482cf0e2e39746a98d5d0932202457581590f9e08fc5c58a2b1462008463e83f10ae2004431180c10c8e09841b6834f1e52049c7ab805b05aa3a6c69e825900de399473f821d0cda21cc00488b117860bf4091400b9c1219c46bf87c718d610846868b5f19e20b6c5a48d5d10120fc42b88e091c26397435a80c91cca39fc10e866d10e61c7c00f4009800e0104000871715d2041c40f8aeb0f9e08fc2d3816b170207a458185db1755000e003867715d62b8416a83b702de0034247800118d610843e38d051a1a2d7c2c5847f024e3d5c38b8e5d0f9e08fc40486810932354c74d8d7f0ab62d8c0018513087e0cb40098c7d19e21ad40138e1506da164431182fb001200046358421000e1f1c6828d0d16be162c23f8d7f16c6156c4048ae1001a123c0b78aeb05aa000c28983b7002633c4340832d18fa009c1b68d530d6a38542c882fb0e2e3974311843f0a2a19dc78081271eae2ba424c8e9b0082006c1118d3d05fa0964333806f1cca39fc10e8a3f0492002c1be8f1516c20e3c0228387060e076a005ceeb001500260648e651cfe08743368a3f049200241d581c5007608f447d8699002a14fa004c2fd1ce23bac0d58f011e1a1a747048c6b10121f1c74d8e791d1e288410986e30049000e0008c6b0842001c3e38d051a1a2d7c2c5847f1afe2d8c2ad800d00ae) (ReplayFast.packedGroup 2 0xcadf15ae2b745718aed000e00045758003000a2b642ea87f318222bbc44088850016002450387d904c62e2c4f988cf17021edc1e1819703fe08b451c815109fe014c39386f915b224ec12d805e80172bac000800515b2304444288810fe62bbc49d80030f9e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 7, ReplayFast.get4 done.1 0] = [0x400080000804000000040001000000000000090044000000410000000000000, 0x400080000808000000040001000000000000090044000000410000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x400080000804000000040001000000000000090044000000410000000000000, 0x400080000808000000040001000000000000090044000000410000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 7
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000804000000040001000000000000090044000000410000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400080000804000000040001000000000000090044000000410000000000000 (by simp)
  refine peel_all [52, 58, 86, 90, 100, 103, 156, 174, 206, 215, 235, 250] 0x400080000804000000040001000000000000090044000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000808000000040001000000000000090044000000410000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400080000808000000040001000000000000090044000000410000000000000 (by simp)
  refine peel_all [52, 58, 86, 90, 100, 103, 156, 174, 207, 215, 235, 250] 0x400080000808000000040001000000000000090044000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 (by simp only [e0, iff_true, iff_false])

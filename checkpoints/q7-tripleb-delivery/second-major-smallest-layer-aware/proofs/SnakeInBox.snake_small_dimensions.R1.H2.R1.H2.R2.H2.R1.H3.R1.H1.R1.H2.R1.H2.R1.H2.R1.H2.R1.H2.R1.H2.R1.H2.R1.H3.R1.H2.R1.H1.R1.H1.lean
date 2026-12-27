import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14620c11803)) (.fork (leaf 0xea1cc32855) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10813d) (leaf 0x130830)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x121892)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1346614c0)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1622bc568ab)) (.fork (leaf 0x16224447889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x116e2626c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xe65c5250)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x149e8c288)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc1c837)) (.fork (leaf 0x18624c41803) (leaf 0x1726dd2a0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x10c611266)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xdbdb024a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13f677282)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xbdd742e6)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x125e44274)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf3de0258)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x156ea6290)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(pinD h 23 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 29 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 43 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 55 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 26 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 12 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 40 7 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 19 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 47 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1021e43a839) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x106605262)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xd45a1246)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x139e6c280)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xb4d62234)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11e635270)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12a8a4)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x14f69728c)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2444788b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11161b268)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xe0dba24c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x144e82502)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x11f80e)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12de54278)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xfb5ef3dc)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x15deb4294)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 24 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 10 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 39 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 31 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 27 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 13 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 21 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 49 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xda1341680d)) (.fork (leaf 0xf21dc39837) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1035ff3fc)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd0d9a244)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13766727e)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b5))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11a62d26e)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x129822)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x14c691520)) (leaf 0x1e23bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xea1cc2a853)) (.fork (leaf 0x11e23445883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10e615428)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x12681c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x141e7c4f6)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x11e80c)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x129e4c276)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xf7de825a)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x10416f) (leaf 0x15a6ad292)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 23 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 9 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 30 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 26 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 41 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 20 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 48 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xee19c1b827)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x109e0c264)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd7da8248)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xd219422825) (leaf 0x13be704de)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xb8d6a236)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xb215429845) (leaf 0x12263d272)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12b8a6)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x10716d) (leaf 0x152e9e28e)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be35c4f897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11462126a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xe35bf37c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1448d8)) (leaf 0x1f63bc768eb)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x120810)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13e84c)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xfe5f525e)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1606b9296)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 25 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 28 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 14 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 50 3 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15222414809)) (.fork (leaf 0x1ea1d432855) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1025fd3f8)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xced96242)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13f8ce)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c678c7)) (.fork (leaf 0x1a224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x11862926c)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xe75c7250)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x14b68f28a)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xde19c27847)) (.fork (leaf 0x19224444809) (leaf 0x1518f2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x10d613424)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xdcdb224a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x140e7a284)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xbfd782ee)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13b8c6)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xf5de4258)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1498e2)) (leaf 0x1f63ac6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 23 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 8 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 29 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 15 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 44 3 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 26 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 4 4 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 19 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xda19416825)) (.fork (leaf 0x1f61ec3583b) (leaf 0x16b6cf29c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1328b4)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd5da4346)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13ae6e4da)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb6d66234)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x139842)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xee5d5254)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x150e9a28c)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d44e895)) (.fork (leaf 0x19e2bc4888f) (leaf 0x154878))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1358ba)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xe25bd24e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x145e84506)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xc758723e)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12fe5827a)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfcdf225c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x15eeb6294)) (leaf 0x6d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 53 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(inc h 17 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 14 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 36 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 21 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1318b2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xd259d338)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13866927e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x16a2744a893) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11c63126e)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xea5cd252)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x14d693524)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2023c440871)) (.fork (leaf 0x15a2444688b) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x110619268)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xdfdb824c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x142e7e4fa)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xc357f2fc)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12be50278)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x12e82c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x14a8e4)) (leaf 0x4f01e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 9 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 30 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 16 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 27 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 41 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622bc1882f)) (.fork (leaf 0x12622c41803) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10ae0e264)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd9dac248)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13de74282)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xbbd702de)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13a8c4)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf1ddc256)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x148860)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11562326a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xe45c1380)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x148e8a288)) (leaf 0x1f63bc7586b)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xcad8e240)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13365f4bc)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xff5f73ec)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1616bb574)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 25 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 3 3 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 18 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 28 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 14 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 22 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 50 5 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x12222408809)) (.fork (leaf 0x1ea1d439855) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x101dfc260)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xcdd94242)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x134e624c2)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x14224446889) (leaf 0x15787e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11762744c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe6dc6250)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x14585a)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xba15426845)) (.fork (leaf 0x13224444809) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10ce12422)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xdc5b124a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x142854)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x11d88a)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x126e46274)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf4de2258)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x157ea8290)) (leaf 0x1fe3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 23 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 8 4 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 29 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 26 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 19 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1422741081d)) (.fork (leaf 0xf61cc3583b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x107607262)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xd55a3246)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a66d4d8)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xb5d64234)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11f637270)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xed5d3254)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14fe9828c)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15e27c4888f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10314b) (leaf 0x111e1c268)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12781e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x145683504)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xc658523e)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13d8ca)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xfbdf03de)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x15e6b5294)) (leaf 0x6704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 24 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 39 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(inc h 1 5 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 31 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 17 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(inc h 27 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 6 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 21 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xbe13c0f80f)) (.fork (leaf 0xee1cc33837) (leaf 0x14d86a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x103e003fe)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xd1d9c244)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619431843) (leaf 0x137e6827e)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2b9))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11b62f26e)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe95cb252)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x14ce92522)) (leaf 0x1fe3bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xea1cc32863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x152874))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1348b8)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xdf5b724c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x14267d4f8)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xc2d7e23c)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13c848)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xf8dea25a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x15b6af292)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 23 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 38 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 30 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 16 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 13 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 41 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 20 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 48 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x16eed629e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x10a60d264)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd8daa248)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1418d2)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0xb9d6c236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12363f272)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xf0dda256)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x153ea028e)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x14227c4e89b)) (.fork (leaf 0x19e27c4780f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x114e2226a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xe3dc037e)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x148689288)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0xc9d8c240)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x10815d) (leaf 0x132e5e27c)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xfedf63ea)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x160eba572)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 54 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 25 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 14 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 43 4 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(inc h 7 3 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 37 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 22 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 50 4 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xba1340e80d)) (.fork (leaf 0x10c175) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x102dfe3fa)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x122814)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x136e6627e)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1a228448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13783e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe7dc8250)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x14be9051e)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xda1ac2684b)) (.fork (leaf 0x19226444809) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10de14426)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xdd5b324a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x14167b4f4)) (leaf 0x1ea39471865)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xc0d7a2f2)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x128e4a276)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x12d8aa)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x159eac292)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 23 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(pinD h 9 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 38 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 15 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 44 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 26 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 12 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 41 4 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 4 6 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 34 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 48 4 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x7e0dc17827)) (.fork (leaf 0x104a07) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x10960b264)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x124818)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13b66f4dc)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xb7d68236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe615429843) (leaf 0x12163b272)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xeedd63aa)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1478de)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3545a895)) (.fork (leaf 0x19e27c4788b) (leaf 0x180efa2a8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x113e2026a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe2dbe37a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x146685508)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc7d8830e)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x130e5a27a)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12f82e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14b866)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 25 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 32 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 17 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 59 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 28 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 14 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 36 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1021e43b869) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x105e04262)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x123816)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x140850)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x11a804)) (.fork (leaf 0x16a2744c895) (leaf 0x63e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1388c0)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xeb5cf252)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1468dc)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023f44087d)) (.fork (leaf 0x15a2744888d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x110e1a268)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xe05b924c)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x144681286)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xc4581300)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12ce52278)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xfadee25c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x15d6b3294)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 24 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 16 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 13 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 42 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 35 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 21 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 49 4 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xee1cc1b833)) (.fork (leaf 0x18622c41803) (leaf 0x150870))) (.fork (.fork (leaf 0xca15426845) (leaf 0x133836)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x12589a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13e675282)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xbcd722e2)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x125643274)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x12c828)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x155ea4290)) (leaf 0x1ee35c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x12223c46889) (leaf 0x15687c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x13683c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1288a0)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x14968b288)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xcbd9031e)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x133e604be)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xffdf83ee)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x161ebc576)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 47 3 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 22 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 50 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18620c21803)) (.fork (leaf 0x1ea1d439865) (leaf 0x14c868))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1308b0)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xcd593242)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x134e6227c)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1a224447889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11762726c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xe65c5388)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x149e8c516)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x20230440841)) (.fork (leaf 0x18628c41803) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10ce12266)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xdbdb035e)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13f6774ec)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x11d80a)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x126645274)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf45e1258)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1576a7290)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 8 3 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 29 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 43 7 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 26 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 40 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 19 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13e26c0f81b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x106e06262)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xd4da2246)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a66d280)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xb5563234)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xc214426811) (leaf 0x11ee36270)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xecdd2254)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x14f69752c)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x19e2444788b) (leaf 0x17d6f32a6))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x11161b434)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xe0dba372)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x145683286)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x11f88e)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13d84a)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xfbdf025c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x15deb4566)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 24 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 10 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 31 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 17 3 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 45 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 58 5 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(prev h 27 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 13 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 21 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 49 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xfe1dc39867) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x103e00260)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd159b244)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1376674cc)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xb155b2b4)) (.fork (leaf 0x13625449883) (leaf 0x2b7))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11ae2e26e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1298a2)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x14ce9228a)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x20238440861)) (.fork (leaf 0x13623445883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x134838)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xdedb624c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x14267d284)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x11e88c)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12a64d276)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xf85e925a)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x108a0f) (leaf 0x15aeae292)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 23 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 38 5 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 30 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(inc h 20 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 48 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1021fc3783f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xca13422843) (leaf 0x109e0c416)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd85a9248)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x141852)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xb956b236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xb215429815) (leaf 0x122e3e272)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf05d9256)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x15369f28e)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e27c4780f) (leaf 0x15587a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x114621440)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xe3dc024e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x147e88288)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x120890)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x13e8cc)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xfedf625e)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x160eba296)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 25 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 18 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 14 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 43 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 50 4 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19222424809)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x102dfe260)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xcf597242)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13666527e)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x16228448889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x118e2a26c)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe75c738c)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x14be9028a)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xa213c2684b)) (.fork (leaf 0x15226444809) (leaf 0x1766e55c8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10de14266)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xdcdb2362)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x14167b284)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xc05792f0)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x128649276)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x12d82a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1596ab292)) (leaf 0x1f63ac6d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(inc h 8 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 38 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 29 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 15 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 56 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 26 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(prev h 12 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 34 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 48 3 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15a29416825)) (.fork (leaf 0x102a03) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x108e0a264)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd65a5348)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13b66f280)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x11b806)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1398c2)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xee5d53a8)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14785e)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e27c4788b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11361f26a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe2dbe24e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x146685286)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xc758730c)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13065927a)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfcdf23e2)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x15eeb656a)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 25 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 17 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 28 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 14 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 36 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 21 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x105603262)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xd2d9e33a)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1386694d0)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xb355f2bc)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x138840)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xeadce252)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x14685c)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023e440879)) (.fork (leaf 0x15a2744688b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x110619430)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xdfdb836e)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x143856)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xc3d802fe)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12c651278)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x12e8ac)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15ceb2294)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 24 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 9 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 16 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 27 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 49 3 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14622c41803) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x10ae0e41a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x12581a)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13de744e6)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xbc5712e0)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x124e42274)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xf25dd256)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1488e0)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da394568a5)) (.fork (leaf 0x11018f) (leaf 0x185703604))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x115623444)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x128820)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x148e8a512)) (leaf 0x1de3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xcb58f240)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x133e6027c)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xffdf825e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x161ebc296)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 25 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 40 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 18 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 28 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 43 5 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 7 6 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 22 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 50 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1322240c809)) (.fork (leaf 0xfa1d432855) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1025fd260)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xce595242)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x13f84e)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x16224446889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x117e2826c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe6dc638a)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x102169) (leaf 0x1458da)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xea1942a845)) (.fork (leaf 0x15224444809) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x10d613266)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xdc5b1360)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1428d4)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xbf57723a)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13b846)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf55e3258)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x149862)) (leaf 0x1f63cc758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 8 5 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 29 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 44 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 26 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 4 3 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 19 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14227c1081f)) (.fork (leaf 0x1f61ec3983b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xa611421803) (leaf 0x132834)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd5da4246)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x13ae6e280)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb6565234)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11fe38270)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xeddd4254)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x15069928c)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c5788f)) (.fork (leaf 0x19e27c4888f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x111e1c436)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12789e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x145e84286)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xc6d8623e)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12f65727a)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xfc5f13e0)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x15e6b5568)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 17 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 27 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 6 4 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 21 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xba1540e815)) (.fork (leaf 0x1ee1dc39867) (leaf 0x167ec829a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x131832)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xd1d9c336)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x137e684ce)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xb255d2b8)) (.fork (leaf 0x16a2644a893) (leaf 0x2bb))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11be3026e)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe9dcc252)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14d69328a)) (leaf 0x1fe3bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xee1cc33863)) (.fork (leaf 0x13a2444688b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10fe18268)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xdf5b736c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x142e7e284)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xc357f23c)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13c8c8)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xf95eb25a)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x14a864)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 9 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 30 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 16 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 27 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 13 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 41 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 5 4 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 20 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1622b41882d)) (.fork (leaf 0x2022043c861) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10a60d418)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd95ab248)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13d673282)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xba56d236)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13a844)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf15db256)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1546a128e)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f636c5d89b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x184f02602))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x114e22442)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xe45c124e)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x148689510)) (leaf 0x1f63bc758ab)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xca58d240)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13365f27c)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xff5f725e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1616bb296)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 25 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 11 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 18 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 43 4 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(inc h 7 4 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 22 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 50 5 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13a2340e80d)) (.fork (leaf 0xf21dc39867) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1035ff260)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x122894)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x136e664ca)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63cc758e3)) (.fork (leaf 0x1a22c448889) (leaf 0x2b3))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1378be)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe7dc838e)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x14c69128a)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1922a444809) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10e615266)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xdd5b3364)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x141e7c284)) (leaf 0x1ea3a472865)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xc157b2f4)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12964b276)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0xf75e725a)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x159eac556)) (leaf 0x2023f47a8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 23 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 9 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 38 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 26 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 12 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 41 5 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 34 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(inc h 20 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 48 4 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xde19c17827)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10960b414)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x124898)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13be70280)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb8569236)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xe615429813) (leaf 0x121e3c272)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12b826)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x15269d28e)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc4f897)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x113e2043e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xe35bf24e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x144858)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xc8589310)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13165b27a)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12f8ae)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14b8e6)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 25 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 46 3 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 28 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 14 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 36 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1021e43a869) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x105e04406)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x123896)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1408d0)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xb4561234)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11de34270)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12a824)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x14ee9628c)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2744680d) (leaf 0x153876))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x110e1a432)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xe05b9370)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x144e82286)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xc4d82302)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12d653278)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xfb5ef25c)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x15d6b3564)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 31 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 45 3 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 13 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 42 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 49 4 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xf61cc1d833)) (.fork (leaf 0x14624c41803) (leaf 0x1508f0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1338b6)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xdb5af24a)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13ee76282)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xbd5732e4)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x125643484)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x12c8a8)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1566a5290)) (leaf 0x2023e47a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2dc578a7)) (.fork (leaf 0x14224447889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1368bc)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xe5dc4250)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x14968b514)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x121812)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x10915f) (leaf 0x13466127c)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1005f93f0)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1626bd296)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 12 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 47 4 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 43 6 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(prev h 22 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc0e04e4d882a105c30a4e4b818603146cd4e498f6e1e9c1f94e478d3e1f92722c7e70da6362436b4e43880a17da720c55d0fc210543f64e3f855e0ab46cb4e3d852e0a746cd4e3b991a32726f7cdef156938e66f78ab29c6f37bc5584e359bde2aba719cdef155937366e689c89c6337344e34e2f9b9a2712716cdcd138538ae6e689c09b7b36f44dd4e299b7a26e2713cdbd136d38966de89b49c4736f44d94dbb9b762672710cdbb1335387e6dd89989c3b36ec4cb4e1b9b76265270ccde11319385e6e489369c2b372449a4e139b9224ca708cdc91261383e6ea89149b9f373c4824e0d9b9e240a6e8cdd111ed37166e888f49bb7239c6ed8dc511b1382e6ed88d49c131f4c3324e078fae11e2702c7d50215380e3ea81089c031f440794dff8fa203c26fec71f0fd137ee12086630fd537e63ee85c110ce16fa6fbc5c30a9a16726fac5310a661fea6f9c053009e014428b864f0fb937c605d87d89bdf2aa46d28aaa9bdb267c2aa89a09bd705f43ee4de980ee01ca6f3c15f0b3d331e3f1826d198e09d26f2c7db0b3a21842cd4de3921a243c6e0c4a50fbd36ee4c88da3132536f64d789b11b97372c2af87e1020e1fb26e5c7dd020a1fb26e3c99f105626826e1c9cb139a36fe099813f0fb615e43ee4dcd937a36ac4df4ddf92fa25ec41289509bb3259405589669bc337844bb896512ce374c6f08dd71b9225dc6ec8927126e25246f08dc91baa25dc6ec897912ba257c4a88945126a377c4924dd39276208c49e4dd992ce259448e881b123d37866f08dd91b9224e46eb892b1ba6246c6e7890b1b9a36fc6e18dc71b9636f46dd8c9b1932226a6ddcdbb115136f66de88b69b97372c4604dc79b8e233a6e1cdc311bd36fe6df88ee9b9b373447e4dd99b92375c6ea8dcf1ba225344a7893b127a24dc4938929123a247c48b890511ee37646e28dc111ae236446988c71a7a23126ecc8e711c2238c0578dd89bc337246eb8dd512c2258c4a88ddd129224dc4948ddf922a243440c890e9bbb254449d881f1279376e6ed88c31b3e23126edcdc1118d376628a87d89b9324b46d4892e9baf37546e989189bab37546eb8dc91b8a370447488eb11c6235c46c88d3118e34ec4624dd79ba223e26eacdcf120d374e6e98dd11b9a23ea6e9cdcf121137464788da711e5373e47f8da1120137366df8dc911d936fe6e18dbf11b9370e6e38dc31199371e6e58dc7117d372e6e58dcd1932325c44c4dcd9b76229a6e5cdbd116937266df8dc511b536fe6e18dbf1195370e6e38dc31179371e6e38dc9192e325444b4dc99b7622926e3cdbd116537166df8dc1119136fe6e18dbf1175370e6e18dc5192a324c44a4dc59b76228a6e1cdbd116137066df88b91b82370c6488c8f1121370e6dd889e9b8336f44564dbf9b7e37046498c91112537066dd88a09b7f22bc6dec7d5115536ee3e8889c9b73002442f800a9b6f002442e800a9b6b002442d800a9b67002442c800a9b630024429800a9b5f0024421800a9b5b001440580069b57001440480069b53001440380069b4f001440280069b4b000440180029b47000440080029b4300043ff80029b3f00043fe80029b3b1f5c3e987f69b371f543e887f49b331f4c3eb87f29b2f1f443ea87f09b2b1f3c0054d938f7e002a6c8c7410015363e34180069b1b1a040034d8b8cfe001a6c4c67d000d361e33d80069b0b19e40034d838cee001a6c0c675000d35fe33980069afb19640014d7b8cae000a6bcc571000d35de2b780069aeb15b40034d738ad6001a6b8c569000d35be2b380069adb15940034d6b8ac6001a6b4c561000d359e29f80029acb132c0034d638992001a6b0c4c7000d357e26280069abb130c0034d5b8982001a6acc4bf000d355e25e80069aab12ec0034d538926000a6a8c48f000d353e24680069a9b122c0034d4b8912001a6a4c487000d351e24280069a8b120c0034d438902001a6a0c47f000d34fe23e80069a7b114c0014d3b88a2000a69cc007089e001269bc007089a001269ac00708960012699c00708920012698c007088e0012697c007088a0012696c00308860002695c00308820002694c003087e0002693c003087a0002692c00308760002691c00308720002690c009086e002a68fc4330011347621880089a3710840044d19883e002268bc41d001134561ec80089a270f5c0044d1187aa0022687c3070011343618280089a170c0c0044d0984a20012683c24f0009341612680049a07092c0024d01845a000267fc22b000133f6114800099f7089c0004cf98446002267bc221001133d610f800899e704840024cf1823e0012677c11d000933b608d800499d704640024ce9822e0012673c11500093396089800499c704440024ce181c6000266fc0e10001337606f800099b702240024cd9810e001266bc08500093356041800499a701c40004cd180de0002667c06d0001333603480049997019c0024cc980ca0012663c0630009331603080049987017c0024cc180ba001265fc02d000132f60158000997700a40004cb9804e000265bc025000132d60028023000d32ce0028021000d32c6002801f000d32be002801d000d32b6002801b000d32ae0028019000d32a600080170005329e00080150005329600080130005328e000801100053286000800f0005327e000800d0005) (ReplayFast.packedGroup 6 0x25444aa8dd31ec93ea649d809112793e9e5b78ed916e13e960b287da9f47097c1308d969d031f7407d818b1d013e8650085cb14053e7e18b8d969f3b02f43ec4f639ec623926e7cdcf12dd3e6e7488c5c9f333a4462d4f979b9e25c26f1cde312213d2e7a589209f2b064c2eb87dc9f271f8c01e8ccd04dd3e463ef84a11f1f1f7c30f85fa9f1b30c461983cb0fd93e2e58e829f163d3e26529862314a93e1e3ef861d0a9a17fa7c2cb6f0dfe2dc27c1c7330fb1340e3f1826d1a0609ba7c0c5d5034a36747bfcdad1b353df65478e1915193dee5308a6314a629545238841147d3de630787e09eef09c43f14f7582060d8a7b9c7e304ea20341384f719dc611d43ec4f6f830a1f727b6c6fb0dee1fea72ece5d0fdd3dae3f5823d1ed3100419c4f67878604a41cb4ddb8af615fc6cc4e19841a08543f086530fb137660fa81e49bbb07d40f28dc9837606e46cb4dd7896a145a6eac2db0dfe1f9a6f0c2930fc938563f5831307320ce270bc35f0fd936ee6cf84549b7b16142c08d989b9b1f7c2ff887d0bf5371e2a585f69ec33d846e38dcd1b7a38844d68dbb1c2e38546f08dd51bae37244c6897b131e24ec6ee8dd9127a25f4272890e9bb324544948dd9127a24ec4be897b123a247c05485130fb1376649b8925126a252c4ae8dd912e5385670a89451c32377c4ac4e179c32377c70b895d12ea37844c74dc79b86275a7b0c9eb13d23d844ec8dc713b53d8671089a91c5238c46e8cdc313a938867108dd11b9e25d47b08e1712bd37464c58dcf12de25944b3898912fa209c4bd4dcf9ec2256c4ac8ddd1ecb384c4a04f619c2638544a34e139c263d847b28dcf1ba23d8c6ed4f659bc6244a7b0cf4b12453d8e7b18f610fb2238423a88e29ec71f947b18f610fb2238c23988e09ec71f74471805b11c13d864708ee311c53d7e54d8daf15393d7656a8dad15ad3d6e3f48ae30d2a2b927abc7e9175a1cd45d54f598fc63d647ab87eb184a1e3c6134f598fb630941d68c269eaf30947788c269d233a4462b8f0d18a93a463f58e9118ae3c6462a4e919d221fba707cc7d1b6e31fa7aacc851b72321a70bce151296385c7a58dd7124d385670a8f551bc6383a7aacf4b12493d4e7a98ac9158e09243f64f538fca2b1c3388ac89ea307043f04f4f8aa617da7a6c0fd031606127a5c91d1ce2247a7a4c97b12fa14ec29a8d9c9e8f2c5c5958b2d163a2c7c588884f160d33963ee817d19ca06027a2cd9d1b52366a7a1c45d0b3d3d063f58d851afe1d5a79fcf190f3a0fd279ec7e50d361a8c2338f331b3a1aa43fd4f3b8fca1a8c34e8d8508ce3672799c6a71e653ce63c887870f093cde2fe87de9e6b154c2fe4f338d5a3672798c78b0f093cbe268845b08a93cb626784d11b313cae15487e29e531a2c3f44f2798060dd46024f218fba16ec7908d511b393c963f5875b110e1d72791c5f50fbd3c863ee8eef1ad216ea78fc2ab0542366a78ec7dd0c9e15747774f1b94a6295431787de9e33100c78687ea9e2f0fc43f74f158e8e1d246cc4f138b321f6a788c7eb1b5a1db41c24f0f8d7e1fa2786c7b50fbd3c2e3ec851b1aae341e2938d9c998f1f8c13a8cc70fd60d0419c8d0719da366a784ce4b1b3600ec0534f078d121a3c6cc4ee39dc6015c3ee4f0586d60db46cd4f03812602546cb4f0186560ca46cb4eff8fce1b5c44386d89aaf1f6428d8d570a2d339e3f68ce719e60d8277ece3d04dd3bee36987e69df31d643f54ef78e1e1c446ce4ef59ca61b62779c7e910ee1c52778c3a90fc539d60768e749ddf16dc3ee4eed8fd60db4076833c9dd71fac1b680ed067d3ba610781271cc93b9e1b2882f06bd3b9639487370ff53b8e02c84770fc93b860608d9d1b5a392a76fc5e30bbe1fea76ec5e10bce1fea748cc5518ae3a443d487e69db716fc43185bc9db31c343838d9c9daf20b40c14ed580621f8a769ca0714393b4643285209d9f02fc3ec4ecd8a8e1f7a765c6db0fcd3a9e1868ea69d931bd443986f29d8f19bc6be86f29d8b358c6af850a9d871f74740882f1cc53b062a485409d7f30f46d98c3e9d7b20ec0f24ebb84123a0a75cc0c10fb139c673884b70fb13ade5a08b569d6b2ee46d88bba9d5331947544eb38fb2083c05d4eb190a20fca757c6190fc13ab618983ec9d573a2c6384ea99d1631ba74bce970fcd3a9e20083f49d473a8c28e4ea589d213d474f8ea390c6147a750c7e1037a1f7c30e86189d3f13a427a851c9d3b19b43794e9b8f721fea74cc3d3021d3a5e1668847059d39ce6b08e729d2b17142e487fa9d27300c1b78c049d2331542048c569d1f1a8c43386a09d1b1c243fd4e8b98d236d46354e879d0e1f62744c7d909de13ec28e4e878a2e21d428c4e858cde3662741c1b103c53a060c387dc9cff18ec3ef4e7d9ac635c46ce4e7b8b6e22042dc4e798a1a21d42854d659aca367273bc66f0d3539d619e8847067d39ce6c48d9c9cab39543f34e71810212e43f04e6f84b209546cb4e6d8fd60ce41a08ced06d6366a728c25d1ca1360e3758d830de139ae3f087bb0c1d39a6081835a9ccf368c2a3857b0a8139960f6883f03cd398e0c087dc9cc310940dc814303c5397e18e8e5d882a0faa72dc7270e621fea72cc4190f7a1f82729c6f91ca5395e38d87170ff5395672286d71ca71bf46ce4e5184b6365a727c7e1082a)) (q (ReplayFast.packedGroup 6 0x421459d4f7d9ea63df45924f539eb63d4c5874f5b9eb638d47178e33157d3d6e7ad8af89c6b420471a90831509420683f908114dd41fe83e907f14b541f683c907d148941e683c907b145d41e670d9079143d386e7118e1b1411388e6e18e2313e937a66d08ca51c7e37a26e1ce2b1b86278286ccca1193e367c0278e6f005d435e83882fc9e8b0aac35586b305423d127c0c5d103423e0286ac7cd08f5434e10e81cea1a30c0417f4f9b87a60ec2707c42d07a141de21681aa9c2710ac1c34e299c52384a7a5ce2912d63d2c83b89829c5738a47158e0f12d941d683a8f9aa13b41d484e5099a1324272867cc01182543365ff8c12a197300460850c997fe3042863cbd517d543165ea8be8a1872e5c6e250c196da2e0a85fcb6b170542f65b68b80a1772dac5c050b996822d6285bcb4316ad42d658c8b2ea1672c6c59750b196322cc2857cb1b166142b670e8b029bdf29e46f750ab94f637ba854ca5114c9429e5278a64a14b29445334e21944a28e27b0cf611429387e7b08a129c2725ac7154e299c52384c4a14e29927e255a84fcc73213d38c66398c78a147428c4fe4dd1a14627ea7b0d0a31ec227fa716ce2d13c5428e8518dd11c6238a470f8e211355428e71689e6a14338b44f2509f98ea38ea755cc671d553e6e6298f9aa13b31447cd4f99989e3e6284dcc4d1f3141d66119074a133308483a4f63983e3d8a84bcc1d1ec5382e60d8e0aa12b3064705509397b63d5e8488bca9b8b2ea46e24e0d974e383275acba51d6a3d5c5d94eb59d6a2f02848d08f21222e7c7ab8baea1233ad45de508f971242365b9908b96ba42265a49087966e42165908f7d96163d4e7ad8af49c3b2b1470e4e2595863892713cac11c4d3d7655e8e2e9eb738cc7ad8f5d15763d4c5654f5d9eba2b627adcf5b15cd37be5458dee9c732a2471c4e37950e38da7afca831c6938ce8418e331ebe2a047be8a909ebf3d7c54f508394d6420652b907f948241f6515907b943641e65028e1b93e2388e6e189dc9c5726047a54dc3a0ee370c7158e23134625fc70d4dc39b86273a83bc9691c1f24fc4a94e1191a638427aac8d11c2138ee71d8f551c1e320a7aacf55191538ee71d90771c1e320283bcf55191141d683a8c3b1eb230ba83acebf188d3d8e7b18c391eb230b27b1cebf1889382e7058c371eb230aa705cebf188537166e28f57176d371675a8bc49c1b38347ab8bb49c1b3ad45e14de39bc63d5c5d84de39d6a2efa70ece1d1bc63d4c5694de39eba2b8270ecf5b15dd38967128e1d1ea62b4270ecf5d15bd38967ad8aec9c4f389c7128f53159d38967ae8adc9c4f3d6c5754e2f9c5e389c7a98acc9c4f3d7456d4e2f9eb62ba26f7cdef1c5e3df454c4e2f9ebe2a9a71cce391c5e3df454b4e2f9ebe2a9271bce371c5e3df454a4e2f9ebe2a8a71ace351c5e3df45494e2f9ebe2a82716ce2d1c5e387c4d38e269c5b370c4e94f4b9e9638b47128e1d13493d2e6e189d09c2338447a58de31c1a37147058f62a0e7155c3ef50718e7e1f6417d873d0fc93b8625a87d91ce212b47704f2f9bb63c1c6cc846d1e5d41be20a87eca0db04c46ec506b9b460c4407580e49e871f6c2e38f42a0d33684045807f00e5419e6cf8f2e9d83368c7604e758fd60db473a50659b4a08cc187822ea0c7368c09b810101c93a7e74f87d89d4b3a943ec4ea183623a826fbcdf70fb5397e72f87eea0c3079441a81e8a0bf1f7c2ff886d0bf941766d5836d01fa062c0768122a0b71fbc1fa883f07dd3a3e74787e4a0b316ec3ee505787e61fba82ac3eb0fdd414e1fa87eea0a30d6c3f6504f8c2e1f82826c6130fc1412e2fd87dea09317e43ef50478bfe1f7a822c6150fc1410e30887e0a08336bc32a503f8b7a1f7281ec5bf0fb940ee2cf87daa0730b243f350379b4a196a6dacdb50f8140d66d68684a0671a6c3f24db79b6e10ba818cda9099940be36c87e6a05b1b543f34e059b963812701cdcb1c0540ae6d2822ea0531b5c3f350279b4e1242812cdb10e85408e35187e4a0431a843f2501f8d3a1f9280ec3390fd5406e6d180e4a0330b1c3f3501785961f9a80ac2cd0fcd404e16887e6a02336c4184500f859e1f9a806cdab0ae5402e6d08072a01309b43f150079b3e00ba802c1830fb9400e13587e2a0031c543f44fff9b5a094a7fec3410fd53fee19e87ea9ff30cec3f54ff786ba1fb27fac3650fd93fce1b187ec9fe30d843f64db39b660f6a7f7c17f0fb93fb60b587da9fd7059c3ed4fe99b4e01aa7f3c1690fb53f966d185409fc707143f04fe183861f827efcdaf04493f760e387e09fb70a443f24fd984ea1f8a7ebc2730fc53f5613787e29fa71d6c3f54fd18eba1faa7e7c59b0fb53f362ca87da9f9716743ed4fc98b2e1f6a7e3c75f0fd53f1614a87e49f870a3c3f24fc18f461fba7dfc5f70fbd3ef63ab87ea9f7702e43ec4fb9816e1f627dbc3ed0fdd3ed628e87d89f67368424a4fb18a421f627d7c5170fb13eb628f87d89f5714643ec4fa98a361f626dccdb90869374e1b883770ff13d966d185f1036215042ae87e09f2f01043f14e1f9c3e3e5c4c28ddf12f625f44c3852d0fb2259c4b589551eca24ec04d893c9b9f24ec49e84e30fd13e5e7cb8dcf12ce25946e98dcf12ca3e5c7d48f6512ae24fc7088f4b1bc638346e28f631c16234440788d29ba7) (ReplayFast.packedGroup 6 0x488658487e516562cb47c58b11243f2bc457d521d964e2ca47c58af120f5486e82188851ef13d562f787de9ec30dfc3f65217a0e21ce47e14e118cbe3be270fd13f1c3e38444f68ded242e3d82708cdd11ec137b68cf89d8a3b72f1c87d8bc8a27f267c89f899f1342476c6f687dea3b703bc3ed513f8fd641cc4d04f8d9f1a1f943f68c33227e476a90cd2191c22117c7aa52198fb61f8c7aa80431c21455e8ab87e2a3932e748e48b9aa42f38b4851521589be12bc7d95213811e083c8bd51f3811e04bc8f952118262483e1dd8396a41b3e844ed520b87764142904c7dd0ab6174481e520783f645a47df520596122c42901c76f0eda3672900c2e505de1fe289bc08f226d47fe6cc8dbd09c211ac6dd4d3d9b32152c6de87df1b323c547b24d539aa634f46cc51fd89be13846cc4d8d9b1a36043765123a2461f828f9c04f23e535fe6c48d7f0de947ee3dd87bd20a547e681591cb048e1f948fbc799206547d63ed8d991bb6151c8a451f38066401a7d5cd431a9a3eaa8f8cd3d1a763eba8f7cfb51a823eba7e0c7ef0f763f028f6cdc10946403a8f5c5290a561fea6fdc7e71bf647a62518efaa3cf21ac76551d9a3b221a466e51e58fb236742338f0aa3c71f943ee879908e236f487f51e18fb214942548fb4a3bf3b540229006a3bb0ef41cb51db8f321f7266ec7df0c3a33728ecc7df0c3a154479b51d79de21faa8eac2352395474e3f2879908e240ca8e8c12f0fb5473e3ee80510fba0f24081813b1bd54736321863b03ce049c3ed4d719f7e35c482551cb848a40aa8e4d1c905da1f8a8e4c7250fcd471e3ec84671d0d471601b9006a38734241708d9aa383353c6a5850a9d0f1f6425a8e869cf739ec3ee51bf83ea04c40f34d63841e1f626acc7dd0b86156c6fc4d5d9aba35646ef51538412454a6accd591ac63eaa8dec5c31b39356e37591510dea356c6ce51bb8b8a41628dcc7bb096a1baa6aacc0d181e3a4c5f68bf69abb35746aa8faaa36f2fdc60451b59402067c50151b394a6189452a51b19f4227bc84851af82e63fb27a5c3a51e9546b63ef861f0942377a8d5c7df0c72186c82f4f4b880e36da6efc7df209221e48254e299c52377c7a551a980f243ca8b4c1f522d21f7a8d3cb27234b2bec58851a39402177450151a198061dbc602519f9402064c501519d8fb6366c87980391fd9466e8a38f12a33344ec7fe51978fda385c4248ff2a32b1f6c2a685dd1f95464e5f08bf6a32338c484f518f94021754501518d945228c28c5c20f03cd45b66ed916ca313294c3138a549def2dbc77b8b709ad741146b58f78a30f0f343ee5185840e084c89d5183835a06bc6cb5181840e079a8bfc7e5203e2224723517d8a8e36628bdc1f5024e079a8b2c7df0c3a45928bccb47169d45de50085d1140545d63f68bef1d2643245fd8c0d227944ee1b4913aa2e71bd46ad86eaa2e3294c3158a54a2df07e40f987f8a2db150c7f24fc1911e3f028aec61b22b945ae23887d8a2d3154c3ed516783ea1f6c0fd8f350fbd45963ef81fb03ea3cdc2a687daa2c735cc79b5161833a36ca8afcd9f1b91457631087faa2b72d9c5be515996fa2e4a790cd331a5e35147905157956e441c55c5155841e454e09e81e2a257351c69f8faaa28b1f6c8a2912aa2a31f9433686f51b1a408a8a7d1211ca61bc28a6c20b1d05344668887f8a29719b4811512190e612b489051499f9235247e551478f0e1e343fd5129a2521f928a2c8791e25450e5f2914197f630326eacdd51b3544fe61883cd186544f684c90971d56426c7188ea9213d44ee1b387f8a27335146a78faaa26f07d4774513583621f8488d88731d4144ce30f8d9ca263187c818512f84221fe2896ca31148d44ae7e68fcf03f636fc7325129a24e22243f284690f32391a893c7e508d21e6480f51258fb212d43788d831aca3ed2891c61f095a411288fc7d90e76447a890ce531b3a19b437a511f8fb212d42388faea23b078c41981e8a2371f842ad861d209d44667d888711f51445e3ec852509563ed2750c1b11d421f8288ac4b11f65444e251863b0a1944462bb85871bb21f6a887c1f3040a3992886c1f3040607a2750c55b1d41442e6ce8d8f1b0e3ef2884c7b71e1a1f9a6afcfbf1abe3cda883cdfb047e1f9a7f6c7db1fd620a47f651058952149429151038cba19a481b51018fba1e4c2e49058a1ff40cc80f8d811e4143f6188830f1b2d43ee3a587ef064e1fb287cc49f0a4a143a6c5cfd11b163be266ec55120913b5e3ee8ed71cc53e7e18a8f9e9d4f3a9c3f74cdf99be337482a50f78fc600dc87850f5864a0c8c6cb50f38316063c6cd50f18fc608f41d39008a1df10041fb4ee79dce1fb2786cf0d08121faa876c0350282401a875c66f206d43a63f1871f05da1f9a6fdcdfb0fc5439e5ee8bf8a1cb2f745f94de3979a2e846f150e396ea2e2a870cb4b16c9437e5a58b5ea1bb2c8c59c50db9eb62c3283dcaf716193d7657b8b129ebf3d7c7ae508394b229b2719ca5914e538be83c8a429c6b28b45215087945a292270dce1b1439370e6e189f8a117277c4fc508f9b8627ca848c9df13e5424e8468c0721262fc2846cf5721262fd27abcf57211a42445e74f579eae2f7a846d08d1bc6423c5d1508da11242345c65089a112422c5bb5089a10a42245b05085a10a421c5a650859efa))) (q (q (ReplayFast.packedGroup 6 0x79a998c2310fc544462c19110a1db09748764f758fda10547ba4de9993e37a2997d10908154ab619192aca53311ac94c51158d8a445289ec6ab1e3e1acc89e529d98063014793929ca65b17ac24b84a71f653d2e1748f4a9e33109c78c879f1e2d38268838e08a1174284845532b9c3219347324f9d8fb201f47ce521ba4361f827ddc6930d223662767c7d91d9e20847dd4d3d9a7a1f7a994c3a5073e1fe2993cd130ff14c9618f83211b2d4c8e04b900a9e033c048154ef38fd2400477984dd03cd4c865c99254a63f3c1c3f2531d88e23bba98dc051200d4c661d58db6a62f36646de855d0bd23f928e5d0f523954c563f583a106ce3ff27e0cfc10fdd4c4e3f28e19041e1f743cc8dbd262311bc87f4fc18d721e9c2f68fc0a61f117c804530d8fb6116c9024fe58a963f928f1c7dd0fca474c33791e2a617171c81f51998fd636dc8cc53098fd63d2c3fc913b073e3ff297ed2fd0fd94c169828f64a60f151430e9046a60b41cc80e53039ff23ff48398ef11f914c0618c831b1b2d4b263ef92c91f7d4bfe3ef863f0aa64b2490352cba5961faa97ec7bd0f76416c18687eea5f7025c04c8d96a5f31f647ce88131d9d4bde92e9256a5eb2bcc57d4f2ba5b23cac3fc52f39c46386c769919f13d94b869708f850fcd3dc67b884730fb94bc63ec8f9d102a3ae2977cb7925db494c5c78eb4a5d71d946024eb38fb2015475952e98a1e218428851bd8b8e46f2973c7e30d2a1a2c7ec92250fc94b9636786d11df14b8e6bb8d9ca5c32dbc1708b70a5bf25f44bd80cd246a1f628accb6722b2495296ece930fd93cae58e8f2b163d4b6e78a865f206d4b6658f8b1d054a1f8a96bcb1d109e2c7a871d0e31bc54b563f2873908e2407a8a5c7e50e5e452a969c7d90e723eba826d04510fe4132884d1090fbd4b463f6836d01fe465a967c4dd127a38a44b38965246a023c4a88e2aa55f135c24c85eb255d4b36096812f1b2d4b2e2a9878b1df13c363ef8f0d09f613d472192c9910a3c8a963d13b01b203747824d059a0a366a8e1cb6f23862dc2962c7e1147a3e24961ca4714b94b0601e9174a57f425c8a1d25122854af66069096a5773d1c9104f4d9e9a1f7295cc34f1edd47a68f487e6a56f1f7c31d8f86a56b1f742e1855b2079377e3ef861d1bbd4ace3f091ef1ad64492958c6c10d8a3662957c6c509663eca956c2ad046209548e552ab828a327c12e803525414aa601a9008a54f031c0648dd31c953dee5318f7b147a291a952c1eb103a078a751cea30fb14a8e04c9006a543365c7819006a53f11bc2ba918988b636ea8d9d1b32312367294ec37b0ff14a6e8749174a53315d4833529794a6491452a52958fb607d47f54e0d9c1a1fb27c9c7e31eee21147ea4efd8fc60e6477e5073a0e615543ed4d039a063e4c6cd529396fa4a46606928f97262fec92a928da4a22f92945c84520294a2624f8d9ca50f0df43f652858fce08ec9415107a20e1f8a941c7e72026205c80b52819b621fea93ec7db073a49f293fd2031b4e366a93ec03f1f493bf63f182571df949ee3ee900510263dba93cd1070cbe40e293bc2171bd549d63ed90731fcd49ce076836d06853ee66f88cd51f7141ce07790730fd549c65838b2915e641ea88ac4df22293d567aa81b30fc146ee3ee8649237549be5008a03034206946cd4d078a4a341a936cfa519d63faa7d4c7d91f5221bc7d6526b9b96385a934c4711f51499e06380c90ff1499607c901a9a1334246cd52638fb60e643f585530f1e3f22902c7db0aa61e2c7e44ead8fde10047564f7180b63dc43f24e0d8ce209243f251758fc6400c4268fd6a18b1f7407e818b200944f66d58d9ca3cf1f9c8f3902ca4633e345fe90cf246244f2861cf8d2392476c58b90af1d6e42ec86190c522ea2f945e98e0d17262df45b38b53167e2cb47a392049c5b44fc4f787dd0fb6276c8cf8e2d13ee282a930cf8d22e9497e7c6913ca11b47248ed921922ae44fc846525da392430a6f1d1db2392378a84acf8d21293d5e89f91db239248648ab8f5717f13ad68e48eb4a14344fc8504f5fa2ae3d7a7add13f22ae48647ad8b129c4f455c713507fa27e486483f8a729c4b455c71250ada2ae42b26e8d13f1ba1496e89f8e2c9b87486489f8dc2a14744fc8515085a432455c89f908516bd3d4e89f915724323d4a86dd219227e455c86d4e2fa27e4864717507da27e486483e4f7da43244fc8ab8f7d1671423e90c913f211d420689f92192101496690c913f20fe29b270dd13f2432386a711d13f2432388a715d13f243238aa714d13f243238a283cd13f243241e45244e219c3e388284ccf8d213141d67c69074a13b3e3484e4f639f1a3d8a84bcf8d212d431e8ed90c6a4af476c8625255a39238326e2d1c917323712929d1db17a149468ed8bd2a49f04dc09d8d96a49b040c7ee524b828605146cb52499ef6289c51852478fb234cc2328f0aa4771f6c7a1845d0b8e48ea922c62d0c563672921c61f1b99490634587e4a47f489480887f8a47b0ef40808deaa47721ec7895239963a3d1458f51e98e3a47a291bc12d1bb148d64be852d12f548ce10481eaa463303c5f78bf6a45f19846ce522d8fb6116c31d8fc8a457300c9018c04a453082c04781e8a44f486489f8e231da6386c7d089eea44b0a6414d87f8a4471f7410481031edd) (ReplayFast.packedGroup 6 0x382a7abd3ed27c2373c8518f56a1bb4fb486e4f5ba7c2373c8518f5aa0ff373c9f0907ea1734fb485c4eb7a7da3ada6e1cdcf1b8542169f68dcf27c2428c8424f539b9e4f847a950db9b9e4f8486d4e2f9b9e4f84717507d9b9e4f8483e508f9b9e423a840cdcf27c2420292ccdcf27c2496270dcdcf27c2386a711cdcf1c4538a66e78e289da74f847695079a7c2373c83c4e21a7c2388270fd3e11c3e289451d4eaba7de3aaa754d3ef1d5150669f68b3ca82f4f845115415a7c22882a09d3ed167d504690787eca81f3734825540d856e3ab26c3d1c11ca636746c3902ea8173ff41a59052a8131fbc829883d1f6d44ce30e9132a80f1f243f45405806e43629bbc0eb2035412e825905f22124ddaa01d0731f7d346639d91d2a7674ecc39787e89a233fec688901d1a323fea7bed3e127da373c7a990dd27e23df2901d3871b52480aa00ca5f145238d29ffc4711aae43fa9fec7dd08e21e6482c4e339c6638da9fdc7db007e1f6c07593f9874e3e92934c7d90e7249a29fbce511f3d4fd607c80e720354fce3f183a720054fc658392d716114fbe3f68c5f267231829f6cb330fd21b1c59a53eb949a3dea8b1cd7922c54fa631181cb0fc139f66a38e7ca7cf161c09587dca7cb116c8be53e39f7e39f482550298fce1ad438e9028a7c3285c7aa8a18a4931f8451f8a4b24914c7e69287e508de4c7a9dbc7ef276e41529d3cbf716f24e9a9efc29d1f894f769468bfaa7b71a1c3468d98a5530bac95453d99cde43da70ac7eb047a38529ebc57727694f5683d93d3a1063d7a77ec7e31b3600ec77e53cd8fd608f49e653d188be010c3ed53cf84164bec88e53cd88023ff294fc4d90d1a4a7a9e5cdcf1f421f6c93792df25e54f2652981c914a94f1e0e58a2714aa28c496153c5841604c40fa808f084a07ba9e1c6ef111a1bb281bcd99256240da98fd31f22fd4f066e787d912ca48d47114e2b9c56373e49d893d1b9e026c3ec53bf9466291c9be53bd88e21cec35253bba23a1f6a9dcd25316294ede42a8f169c5738ac714923512cd4ed64458784a7671f947a28e8ea7634b6c31890a4a75f43d48314ccb893a3c8a662ccc519963dda974c5110a1e4ba402192db1f494eb658e8f1f163d3d1e5958f47163a2c7c9bf8afb0d564a5c9d5ce3714ba29c29d4cb1d227a2c7a9d3d2ed17c14e962508d9ca7471fac1868f6a9c731c7471c53a19ee20a04819535181d6407266cd03919b2404a71cc4a30db938de8518e369bdf428c8548a4d1bde29848568a75216a38e475b925321762c5497b8b2b21922cfc9a8925e9ebf428c7af539fa14638e2855d0a321554e768518dee9ea7428c7a950dba146436a7bed0a31ef94e6e3f58401061a3ff29ccc5511a0d3bc677887e2a72f0bac3f34f9f9f3e4e561cc8396a727412c7df850b1a8239f29c8c68b0fd14e3e10481e2a353404c80a823723514e361fd83ff19914e2e3f2873921fd4e261ff8db6a287333c6688f50a16f2bec58b92bb215e2cfc85b8b5321762d9c97b8b7d21924c848a1925ea5772c5c95d4fe58e923f928c6ca611ef63e248c65387a50e3d846cd530b8fba11a49855385a48a1f7a988c7dd0d1a4c429c1ca010bca280a9c0c66d0df23b228b8d1710fbd4dfe58e86b3163d4df652f8a271c694dee5eb8be0a4ff3d8493f52e3a2924b8c7e5511fa23e193c3ec53798d1a11bc8195377a03a41ce83987dea6eb11a42e39058a5134a243f353738b8a172472d53719b5a367293fd28724fd4dbe6748ff4a6db1fac70a839919db33b47fe536ba5d2142c99b92db03d14a269448e54a6d34b6c7df53498fce1be49a4520ba4161fb29b3c7c70fd14d9609f8ebaa6c701f49784fc58fca3f1440a8de0a6c3153430e85c320193f0e3f283c900aa3f0a9afcf2122514d6e9ad87eca6bb1f1c3f4535b879239a2778cef1075a1fac3c587daa6b31f1c3f7535783ea1f6c3d992fea14729fc96d8a7ca18f431c851935513ed428e8518a0ea6ab280450189ef107227b28c3d1870fd93fbe4458ef29cd31fb420a8e68999306440c687f8998333046648feea6a7282c7d0934ca6a32d4c6068b6717f64d3e5be932125194d364ed908b0fb6282c506919f13da424275ecebd03cd4d2e3f38dfd20513bbe3ee8dbd1ddd411670c820920893a363818e8c9dc71f6c2e1854f1f953dc67b88ee30fb14d169a28dbaa69319848f350679a4e419a9a3cf07253d3a1e3ec873b1d0d419e6ed9066a68b010c3f150a583ca20840f54db58f5636d2854d0a9214a294c52a8a4b147e210451e5343a602100482d5341836248a2713c7d912ca373c71452519a9e35147d65303a6061faa92ed25d24a137166e29250a4af371492b4e379c6e389a6e8cdd1141d431e8518a10a4a349448634e1da4a22f9a75aceb516ea2e42712ce2522ae3874582533f9c4a2c02929ce2515fd3ad675a9252a4ab2e5492a4de788be379a99ed1870fd94cee04d84d50fb14ce63de841b0fc1461e1e587e50f36461a99bc09b09c61f6296dc6430fbd442e3ef87eb0fb6154c3c78d5f1f963cdc6a88d7522154c5e78a9316a397329c8e54d2b9a564b6a89acf5522694c1e98387dea4c70e74931533583ea07ec8b48fcaa48f34c4923523d827248f2999c1f503f645a47e451d9a3b21f7a8eac30f23a9473631a91cca3a318d4321863b23a2)) (q (ReplayFast.packedGroup 6 0xeec81587e49a1b34343ef5425871a0e241c88393071e1a2c3f2920f0fd934363d990898aa64b22a10c7db0b8e11747895409856e0b0ca0453538fd21f1c3f486b526a5508e85d92f6a6a74d4c3f587e92846135c26c8f1528421f9434590890fbe0e341c4839107260e3c9f193171a1a1f729b4c7df262e36643ee85e90a964da477454238fd250843f2868b0e3a40aaa10c38d07120e441c9838f241e1fb2a0fc4db09a645343ec508987260e3c3f090890fde1fa490487d90f924532844d33b0fd21c74844838d07120e441c9838f241e1fb2844c7e50d1640aa973c9ed25ce1f729bdc7392001351e6a3850e9b8f1ecc6e351a796121f943f18af31f16469a790c7dd1e42449a7f2c5810aba3f92701cf3320494b9e84792e6a5bb394c24f8efe9cfb11bc98b4d1188de36ea777d31708de3bbaa08c65f0e8e43aa9f1c65f21d533d683a8f9919e94b9e769920d25e5487658487e515fa2c4490e51e5a3c2479274ccb0715fa4aec588941324e22d4c74c4d0fa6924a2277dc65f1df536166c28e469f6317442ea8d9ca48f341c923846510e23ec274ccb6728322df45a78e98a767294c52e4d419a82144469f8d4920b135066a08d4d20b13c1e7839344a6a74d4c3e387e89ecb36a46ce5305a1b64372689cd410a1534368ee87ec9c8f1f94723886520453c3e3d991d89fcf07c410281eaa7434424724834b1ff94d4e3f687ef26a64e847f387e907761f9434583bd0fba0ee41f08f0f0e3a501c3ef81b90fc60e341c4839107260e3c904902b0fb2135c26c87810efe343401b8dc91c7e369468993051b3134368c084d909ae1f9434583e124e63c3c3ef87e320123ddc15b8d0d1a263ff480e913b20e607dc7b281e71b32386433791352765344e26c84d70fbe1ecc69e940d8cbe47a29d0d3a10fd93b163558d9c9cf307c410281e6a0571fa435a872f20014e863f483bb0fca1a2c1de87dd071e0e347f783b90e3a3f9c3f7940726a606c43f087df0fc60e241c88393230e345c35a872f0fb240048c084d709b21e043bf93a103621f843ef8da52056366498b834d1cf14e866e48037200e3ddc99393a107fa19bc98b940a9cf33d948398ffaa30307c48c04fef8fde0fe420790529fcf0e3c1c9935303ba075c3f4871d1fce3fbc3f24cc592f64b7c6628d9a9ea7187c30e915d0d5236727f3c391071a0e241c9838f241e1fb267aceab1d5246429a2c46f26893fbe3f486b50e5e3fba68ec46f1a794d4e9a987e3280e0e341c4839107260e3c68e8dd9223a079470c8d1f19ea1f7c96d81f70946503c7f38f5325d235c43f4871d264e010c73c850b1d8a1f648aa87dd281a0e248c38d131a1e099c3fc92e7054a4f8aa06cfd9281a1f741c6838907220e4c1c791870d6a39546c38d411a9a41643c1941122514f8e894914b27c534763f4933b26a6501c1c6838907260e3c38e8d1d1a2207c485292090fb134763f78d1f1a3a4a940f593b720ae1f7c96d8f0f22121004251850f0a1a503c7228e7d1f7d34461c6838907220e3c68890730fbe128c96e940707260e3c85292090fb1344638e933b0fc60e341c48391071e3d4c68892db03ee07d43ef84a30a1a4f449934d11871e501c1c990a524121f6274ccb6326422de494692ed17f62f846068bf7213a30247558f632322426e84d8ea8a413222c68b5353a80e0e341c4839107260e3c7aa93530fbe128c7f387e90fbe3d54a038393071e48240f890a503d61f6410187e10bd217ac7dd8d16a4134cec38e93530fbe128c07680eb20e63d543f7838d07120e441c7920925b605640fb81f503a6143c28690091eee351ca068d0d1a260bcc17a8e991a221fe41e083b91a3a380c9db8e491e1e4b247918e45248a3f72904d40707263d541c790a50fb21c7435a888b24c13f9e839911d03ca347c67a92dda5b605640fb8d11264f40247bb8d0d264d345e38e86b524c134463ef87ef07f2344482b87e11a2e4b243d98ffca6a70e241c687df25d24d4c3f44f538fde0fe41a18d1720ad343e1df92249a231fbc1fc841120ad34ae1fc83fd0ff14ba688487b320394d4e35a871d1f0a289c710838f07120e34a0387df09463d5457987e318921fbc53483910726461c4458781170a4d4c35a871d2676400439787e5241e1fb29a9cdd9223a07944a88e191a3e33d496d81f71c5642848639417146a42a49ce90ad24c21f644b39155229a1f744f687e1147a27dc7c492c90bd217ac525935314c2505453a8a31273e4b149298a711c6e2bec58b92bb215e504c85c92e909b21c4c6cc8d2b1eee3f640a88161281a28044ed8b4523d22d4c3aa90bd17b2344497b8bef1a1e25ec7a98f7d1eb62ca4a0c8b4f16d243845be8b7926424bb49468be117f635545fb90cf213a3aac8c88ea921363d8c96e8c08a5d31ad438e87e325d214346a393d10b2640247f3940d241239149444d2b871a0e248c38d2b071a0e241c88393071e483c3f64d2b8fca19bc6959023054a3442930c4d30e6640029e5d3e1279542de9f693ef216d48c69f78e1d246249849bd52f3a7c2373c9794de3a7da373c9f090a31bc6455c90c913f21122e2a6f7d3ed27de37baa0ed3ef2461430e9f693ef2185489e9f08dcf244d506e9f79260a4bf4fbc92f508da7c2373c9f690a32119382e9f693e11b9e428c7c6913f23b647248ab92192126) (ReplayFast.packedGroup 6 0x50069668e649b43300c93f8c04a95752aca2c533d94023ec450154c58fd21f1c3ef8af314d2276c92d90c71c3e1fb41e489ed13ee48244b38e292122505451b90a921721f8c7c587db06aa1f64a6283231892109c19293cf147a292c8c6946724a642cc97d911d040e501487a8b85061a2f5c3f5834518060d4c87d8bef0fba0ed41e28f85267a30546d093b5075a500401f945728b22c241758b15168a2cac75b9417217a4bdc864925f181a2fec946932116fa2d6c5b3540195e6276c92d90c71c3e28dc85490b9170a31247c287e328c65004a1c944f1e2e52a41ff82c307f60b04a6354a9970a3e145a28b5b216d513e71f944e9b431ecc88e82071b4250142c38dbd03ca197c0fb91e9295238fc37f8f1707f60b0ca63c2c50ff2402c17b80ad247d53163f0820b280a393c87a4e25944e3df28d4c7e705d646a2989cd271a464c4a9d7c1b9194a4eba955cca319424aaa855d0ab1c494e769ce8e24a15b42ac85650b9a73a42b2718ceab1c61504ea0990b8a987504c5aa5417a8262d4a6e8cdd1282d431e8639416a73f29dc9cf5415941a50526c3cd870fcd3b4676887d8a6234c443f25303a9264c0a9a1d3430fdd47fe7dd91fea7c71adc9f15261a4c21fa2a0fd337283d4d1e6929346a5534aa43f153c583624f1268ccd190fc94c7e691931ea0cf348c83351cb9946472aa60d2db03fd3d7ea288262a8bf1af4a2f4fe58bd23f9268bcd170fd1436604690d8a7633d549d84de7a0e6379a91ed23d0fb937fe8398dfe9c0341cc7005405825e5012a52d4a51ebd52fe51f9249277e514e53a8a71273e514a6e3cdc70fbd52f63e487e8a4b349647af54bb87060e046cd544f96b6513aa5ccf5119ae3f72a5bca5d1c65484e90993be9c6f2d6c5b1529396b64a4a923c7d91a66491aa24d413289141fe83f8e36a96b1ccca5054b38fbe128c3d993caa963135c26c8d98a85b40342d39134a1073d7c8418a5314aa3c6ca165141a1924502a57ced3210d52b671a943d1da54de63979378a95737f41758efe9bbb4b346ee54a98f6638e2a53c20b03624472a52ca2724b1528e3f4873323fa528267ad097212a33d27ebce3d1fad52863f4888b2001482690487e89c5b38b4a0a534da69a5052a4fcf5d28b950665949418a93b4a34a0d4d2ba27634aa9fdc7db03ea04b49fd5213a91e2972713ce271c56484c4a85191a5da30345f0909717ee41d46048eab2321526e3f2873923a534ae6959492a78f3b4c6d693c724dd52664be80d112f5525e3498691262d52563f1803f05e20eaca2c54938fd63ff44148ff8a80b0264a02549192f6034ca1a51af8fb6049c0e891aea91f3e2451f547da8fa3d7aa46d2a51cca02546e4548b92a2276c3ed87d912ca48d49795479947e29749be9479252d52265298a55252e072c0e48f7ea90f294c52a81cb039238f2a42ce1d17f5381e7b88e06a9072c743578b1ea9031aac150947f9ebe50f4a3ecea921054f2e99b84d709b24da27f5c127007e07d47f592a4a8c725444ed94631da636b49e5547b95e61f8c3f28b091f1650ba762cb1d163e4dfc7625479a31e3b4aa3bcda51bb93ea62338fa8a8eb341c7514d479a8e1432a39ce271c5644dc4a8527193b61f6c3ee89ef233e51529fcc7db03ea4fe296bd41925ae49c2a38cb1128b94fe63ed803f27f136166c78d84a8df036c963546d840e07b2a35cb7d169e51a69908b631b8a4bbc918546794ea4e7a9c3cc03270e3012768d1e51a0e3b42682cc49216d33366668d04a8cb282ca0a5459a8b24022a31c95113b61f6c76992f322ee3d22a30cf811405517e24d9214a8bb2c9ca0c545b807e4a52a2cc2792005515e13f82851ee551568488ed2a8a7494c71b90b6a8a31a543f44feb82e63faa90ac5eb2429513e5a290b6a89b1874806544ba6423da2a24cb53252743245b39292a88f3b4c5194ea99da638d28c8d191212a3e667cc8ea8a7ab4f5486e5445a0f64ea486e544395fa2c42a20ce3527a550fe5939419169d487690e9418a87b2804501926f1b523ec2a00ca3328014a4e949925ea87736b47a45401947a4b145239400a87329c471b54379da628cc5234e2f92a21f644b292351c5d50d606a87f8a86750cc3f151a7a34e5062a19cfd910223f5a840d0811ebd50c67388ea29ed343249469141a282497a901cc0324063012790cf210fc94dd69ba87dc9e431aac8a55381809a023487654098a9a417a86cc03521b1412ea1790dea7431ec43d687faa853436c7be90dd1cff3e2c578542fa0f643726a9cfc91aa64b226dbc1f905e236da9a9c5e90bd636627a7c7df0f663d3aa12d42526a6136c3f453e994a64fa452a53538fda0ef43ee83bb0fca1f7c251942526760e3c9a987db072650bc3f78e7f071a0e241c891870fd21c74a0f86b50d161cbc3f0942927423d548259409270244ca9d0c7eb0fba15dc3ef918703c64e8470c92c91e424ad48398f691ca950263ee85770fca4c2c43f8f20a8531f6c2bb87df094634343d992050fc250a4a04930ea85f1f1c3f44d4d9a9a142aa01c7d90e7612d47da519b8fb63a548cd5423a1923adca114ee38fb615dc3c58ee29ff73ff47fd910928054d1e6919346a84b50943f4542d8c521feaa15c7db0b86153481d54298fb615dc251878b1dc648ec9028e5326964c3aa13ce1925495096a12871d0fda)))) (q (q (q (ReplayFast.packedGroup 6 0x4d3aa4ac7c70fd1515e3e387e8a97b2f643f58afb16225174a6190bd25ee506c946932116fa2da45a890dd288241eaa6fd4df0fd61f6c3f487c70fde52f41d387e2a5a72d6c5b354df8fd2537c9ac5441947a51043f0516ba2d64b4aa5ec9db24b627b44fb8a3d0fc253143f594250fda3a4c1868f85182a2f6421390c71c3e1f6c3ef8a271f1228d48538a4b14c22e14a359091282a28c4962939f215652f41e283b50fc62bcca2b9495007e3e2c9298b0928b242cc58a82eb05ce2cac5a28d2b2826505c9be90bd1da64bdc71a8e3315f62c44a2e8b4f16d22df4990928d219646443e487e8a32329a49e98bef28f62fec8709190a97b1f843ed94c5284a1f7c7c48a3d13b6496c8638a27146a292c5308e1f214e27b44fb946b2122505451892c5273e42ac5c287dd1f0a30545ec84270fc600fca5e8a6929f650943f087dd0fd21f94a6287db0fd61fb41868eed0fbe109c4f689db28d64244513925b13ee505451892c51f1228f48638a35149629849cf8e1f214e42ac3f1803f297a53b45ec8b851f0a2bcc9298b07162a42bc5238a691e8e504ca1c8afb16225204a6190bd25ee07d4a7494f5168a4e6c15d82b706d6029c72594caa9eb33fc0fa8a69170a1f7451e87e10fd60c348c38c1517b22d3c5b48b7d26424a34a7a8dd903d204bc68f8f5f16b60994a0e8e0f18920f3c1f19314a9d31f843ee87e90fca461ca6287db0fd61fb418687df084e1f8c01f868b29d253f417594f71ed6400c2518f5520e645fc79094cea9fb109ca6294250fb61f7c3f087dd13da276ca359091144e496c4fb941514624b147c48a3d218e28d45258a61273e387c85390ab297a2f645c28f8514d230545a294fd26ba3122a7eca3d0fc22d6ca0e54fba0120bac9ae8b4518922d6ca0e54f58fd60fa4a7a4d518fca1f7489384691aa153e63ee8da70baa06a2a7bc7eb061a4e6c1a590eea9eb3124a0d534fa69e506aa79cf6d29e31bc444486eea83f1fa438e941f205546465bc9190a9df1c749bd54eda66e023c88f54eb8fbe18742f48545209153a688487a7281534169298d04a92352444be548f9c66523c83f4d5788e2355a923cd31248d49565bc9254a9cf4cfc58a54e596f64952a62d425298941a60db9068a9af1f842ad861d29ad538e4398eae9aa3354481f537b89a64deaa70d3d315f9537ea1294c4a9bb421c909517f8fca11a4359917ea9b711a48194d658aa23592718ce31213d536671592cf22f625429d9ced31c6a4f52a40caf30fc65174a0c8b1d163e520483d5479a8f24ecaa6bceaf10e6446aa6ad2c52871534e2e685cf0ff553463279134a9571284918c4ad2061528e42b8fb6a16f50149568dc8a7c71d1c9f14dfd97ae0e9c1a1535fa6be1f72a59ce29212150465959416a8d32d6c86f547f80fe402aa0ecb070fca2bcc3f1946724a62c548578eb721764bdca1c8afb25762c44a0b8b6716fa4c84946941d17c24bb45bc8b63169e5174a0c8b1d163e4dfc83d86ab054246cca3f54c5a98a51a4213941124121f62919c127246550463ed87e90f921f9444581f526821f843f494110e3a52cc81554c5a98a48243ec54c595e61fa43e48a6913b6496c8638e1f0fda0f244f689f728d64244a0a8a37215242e43ef8bef0fba1f8c7c583c50fb651a4a4a81f50f8e31245c28f85182a109c0479341280a53143f08a3d037606e46e48fe51f12292c5138e6f1b4a4ab45308a3116b62d14a3392c524a650e48598afb29922c24a2b827f051a0a2c1d3943317ae37f417390b729464a7406382071be153163f487c9084e51a43ed81f5214a2bcc3f487c914d2109ca3487db03ea4d0451e89db24b6431c70f87df0fc23e2485390b90fc63e2c3f687c7298a289c51a8a4b14c2519c92990b30f660f244f689f70fba00fc4458c152412128c4b38e292122505451892311da628048bb918f0292394ca55546b9c523dee9048966a9932c54595941321765322a34c7e90f92222c21387db24121c743ec946913b62544715908b2412259c3ec87e90e3a1f2453487c71892222c5c28af30fc63e143f68c15084e496c8638e1f0fb60f247c594c50fba27b4848941528c628dc51990a9149a3dec856946724a642cc3ef946b09461ecc57989db24b6431c4a88e2b211627b48489415146e48244b387dd28c628cc5268f7b1c3e42a485687e31f161fa43e48a6928ce494c85987db11161f1c7c49230a8d71f8451f8415294e06c472e93bf20ae4ceca1c885120562bec5a28b0925763adca0b8b11217a2d6ca3554698fca50448159337294e52cc3f05231a4121f643f4871d14d22bcc7c28a27210e2974a1c8afb2576504c9189411279640aa918c7e31f1629a46248b8516122c44a2e94c3217a48c4a3d93d31c6a28f420a81b11cba415c4288b45169e2da45ad9468a46331245a88b6916fa4c846e2923125da2de45ad8b62a99f44cc82450259e664092a66d45d28324dfc83d929727a5532e3ec84710c9e3a1aa62c7ed06461f8c3ed94051b925312a64cb11282e51aea2e8b6728d551a65be9468a8831f7c5138f892881531e5eb90e4a86b50d491f54a980923fa2695cd2b0fd5513e5b48b7ca6fb28040d18a029c9f06dc72750258a7240929e3c2ab2405393e3f082171c9d51e651f87e128f24f1c9be52899a6a34bc9445461a8c228029d3d3a71811) (ReplayFast.packedGroup 6 0x7928a9d153277537466e88a01218e496c4ed89d9106e280a8b6c7db23ae0eba7f1c3df1fc53c1e6918f06a91f523c3ef4ef39de61f6a83fce1b20fd34a6694916c9c37386c9094ca39946405aa81ce1b2a0535d66ba87daa69f4d3c3f35509aa121f6a9ebc79927ad52d6a5a87e8a6ff095c9bf537ba6f61fa2944cd3725113ac63f78eb120a9413682687e0a0d30abc834506584aa4192a71c7e129c6413a650cca1275d37566ea8b6eaa235444a6251b1a3624d32a9bc4991c8554d66578cab24dd54ce65a8cb124dd3cc62bb8f309e7f1f740939222a7774d9410493baa93b1fac5ec949ca7771e143e4878b2775396672c8f3eaa633e145a390deaa4354843f3552f9eaa39643d09054aa5b36ac7d354558a9e3792973d2e728a954ae96d863703d154a63f68ff510623fc2a93c23b2925549688390389bab2dc49708dd4aa471f646838d9d09563eb2a90c23120715476a8e87dea8df012c73152c7a58e51bc06b8f04aa3f1f6c31d9204a2db15648b6551d893a3e3aa0ec18f28393e4e1ce8f92aa3717746ce55199b9637aa7edc7e5079201547ed8fc2a8b71f6c1ce945aa98b53149a64ccd99b233348094fe38fbe44241ee8f230c5a3f8a780cf011b2d41a603b9068a0cb091483255178fda43d4121935aaa2b30345fd928d2642544e71b8b7ea3af1e3c8eb5511a8ca3e849a6545593da1f743ed89d91f4251529b7d36f20a1543e5b88b6f0c7218f4a854d739aee35cc6f2550d884e1f1c7db550b8e0a1c2c3fd55098c7650aaa83ce590f7641527fcc7ed1ff2366aa82c7eb1b3608e47365503a42650e2a80c72f1d9139de3978e76a9ff2dec976536d8fd608f49b6535d9ee240ca9a8d3510fd5533e87490f6998f3364663517f8fc2193490d4fdb90963f6aa7bd2db03ea1432a00cf03223a06eca0054fd9b2e39bc80bd24f26354a2e3f3928b202d531685087dd13de27dca62518d94624924526918ca80307d4a0050898fbe18ec8444e0f89461c7428754b589a652d2909ce2b214227dca328a3320f2484c3ef548fa0fa523a9acca3f24b13dbe6e58f6ea36b1f7c24d8d0ca92b1ccca4a526f9402280c93787db1f421f748da9358a83b067c78950fd8fda43f47734f5f8416460c88e5211873a4842725c7d90e6633a63ec8e59082a1f8425a912499c72fbc5f18bf7181e4274718909b1ec6531e8db94c718153fe678282431fe933c66788ff919d6338c0c44ced99da4072678ccf119d20622a7acdf7232a398aa74cd8322653d1e75b90baa24b47bc8924eeda1e60622a7dd1a327063672897c205225d3e0e02a8f82a69f468496e922aa91b1c746874ef38fd61f7c68685530f6612847928d8b25c552f625a87e09aeb1f7c2a68fcb1aea417a7a7c4a31e9d4b669718fd0a6b3065c6cd4feb832a1fe2a29d0ad28a546de3f68bef1d2646da690c7e1042e46caa62d1b11f8337b4a3252eba5d6300a6b6cd6d0fd535e68958fab1f9d35b62a78fbd1ada35e482154079ee201547d751b38fc210540818f50a49b1f8420a924ca58728c49619438a6ff0e747b351b1a11651948d89414a6c71f640619362a32f1fb407e836d232d53765138a3129ba1f7a7cec7d901863e72858cb070fca42d48588b1d163e4dfc58a86ab24a646cca48ca5d273d52ee4be897b01a24b7ca5d9490a32338ac8c854d98fd21f243f087df29b21fa435a87e30fda1f7c3e38c490fb61f84a0383bd1f8253143f5830d07921f943978f8514d23e2451e89db24b6431c5138a3514962984a33919f1c4e422ca328a31258a50e499f8e1f214e42ac5838b15215e30541e383b7024e2e1469087db0fc2501c1de87df1f8253143f583a7182a049c7f5945b1eaa05d49ac4d2192a21c7490494a10fb2259c99b8e791dd207dc6958d2125b2524459592f328262bcca5e50db9656504a717ce2f24e34f4c7c487dea9b3109c7e04feb9fd61f6a9acc7db0fc2501c1e487e50fbe1f1c6248b8526b21fac1d38a69233e276ca6c908b28ca28f492d90c7146e292c8c69467144e28c49629439267e387c85490ab160e2c548578fc1061a3e24397868b1f0a0f1c1db812713de49c4a208afd25762c44a0990db14d21f6ca03919f13b6536484594650fc228f492d90c7146e292c8c694670fbe289c51892c528724cfc70f90a921560f245838b15215e510457e92bb28261f943e38c49170a4d643f583a71f820c34397868b1f0a0f1c09381f528b600fc0c681731de652348748af3201233fca5e8fef28160ff479550db92a2128c38e8d1729421f644b39337041e39e477491cd03ee3fec695836925b25244a2e90db298643745a8934ea9b338a4a6c820f12c946468459464a8b7516c3ed54078fd21ad4a03537d811e46fa969c1bb012e4472a2cc6a71ea5518e6978ef6a2bf457c69e54df94624b129a7cbd90fd642f45b4934ea92b12d437854718fca2c247c59470a6b353149ac5407a80e52543f7942513b6496c4f689f729be25447159091282a1f8451e90c7146e292c8c687dd2412259ca3193bf273e29a4a1c933f1c3e42a485594c50fd62f6460a842718922e147c287db28822bf495d8b17215e504c3f18af31eba51647c5945d298642f4969934ea8b31f843f587df1f12289c5348bd918922e147c28a3d0fca2c1ca4094c3217a4b4c97b8b7d26424a34a0d534fa5ee)) (q (ReplayFast.packedGroup 6 0x56b43f084011d62556c725830d01d656e49bb4e4ba5f61f64ad88e4b0c9e17a488d5123a0b64bf47db8f55037233440ef81d71e963904047809925f625445c28da520ca1f94583868b2246506c3ef87ef061a56b420087e125fa3edc7aa87e50f321a2c6a789670e5e4abc6de8b8520b63904209823d074e49cc9a287ef061a56b43f08603095a21fc3f28cdb1c3e289c51a90a90fbe3e2451e8a4b14c229a4a3390ab16b6100411e83a724e63a4c8508c4908de11a42d885a31a7a27b45ec93a329264c544fb907306de52eca88900d25ce537caaf8d9d288250e474c933f168e508a9a2d01f20661ba4a5090e90e3a336478f9003268a00f4add541ba09a1874aaf9239216a2bcc9298f9f182a506cade8b46a8372c545959413217631243f78a69282e2d9c5be93211b8a5324a0d8afb251a50e45ec94df1a7a4d1c9a651238fde10043f092fd1eaa41943f287990d16369418692af047a0e9c93991350f8a448cadf8d4b08de11a46cc8d9d0aba452ca718f330f863d4a6a5c7e50e5e1a2c3cc8dbd203e40cc374866d29423674874871d1b4e352c66c8dbb2b7556fe3f2872f0f321f849578dbd1ef241342ae8d9908de4c7c9338d8d08ae44caadec71d20553e7e7288f0106ae3e7aaddcd3d2a4d353e3f2872f0fc211c425a864f25aa148c8268d8d1a9e44ca720c7e11c821f62adcc34f068551d621387ee9c8356c472095b6a42f1f646018c0523420d1c1a483450eda3d4490b9474ab6f193c25a921aab6b292c53054bf8ec61da43fd544b962a2caca098b1128ba530c5b390c125ee2fbca648b4f2abe544c8d0944aa77f1f8c7c58af32492519c9298a3f277e50e457d8b17215e1f645f78fd7297e53246018c0523422c243b684712a453f5e7eb87e2ab6725944a8948b25ce16d479855878fc20c343f5831d21f625944a8948b244e4b9c2bb878b13b2040c104812723664ed473895870b663ebaad8c7d90c9e4ce420a95b0ab5f1f6425a95aea6c3156c9b055af882a4ce43ec87331bae11ac327921b1fca56ba821d3370fc2023c95287d91c96386425a95971a62156caac9042ab631ccc25a8dd7243611acad7c55b2562392aa66cafb147a1f7c51394411c6a3d7490e9571aae25332756c7ef084a050c0a281df1c7e3ab2ad6c7ef0362563aad5c7ef29be563c96255a9a456514a6ebc7d90c9e375aad3c7330c9e12d468384650a45392e3ec864f1c9556965008a030ba6175c3fd531d8f324c727b2d3831ec9568e9d4945ca86350c47a855a1a9b21f9aacfc719294151d67389474a9b71f94a6d8d5aab3b1f243f45583893a4b6284acb09267e2c5485792211d6e505c5b390c125ee43245be9321251a2fec606909720ea38c47cc909518122fdc5f092ed16f2560c5b1559b9de20e749da4fc38fca09147e15591ab221f72accc7c90fd135166a29022ab2f12d43998d82ab2b1f243f455938fba01543ee81012b230f246f5558f8fde1054758558d96de0b5c5b8558b9a0e484a7ebcb6f25c23e9c1588dab1fad56263ec852b0e5a3ed2ac3cf71230e16d46f54fd3a30e37aa7e3cfc710fa3f4aac1cafb2b0556162a985a0a23344643ec5583a8e22d3a667d0f5199e46caac0d50b16e134066808cbf1b2d4a5e9e48f7f252d55fe27f9046a63b4c743ee557d9a0e3ed2abdc399241d49960749264a8774b7c8d1943b24dd55e61cc91dcaaef06643fc50f18fc60bac01f90f0aaeb0e641e18396a8df1f740c7946eaae7126488a4dad873250941cb507fa6721eec82b4e33a44e289c71a8e2b236253743ef8e3320fe4fa494b8dad24dd40f622d93d11f493a5674a903ca4cf1a4c6dd5557863a555a953d2a706e60de49334f81940628045298a5527d218b47c05571a7e25172ab7d42727a555b6588953fa8ba54fc58f5427a7d2509aa97ccb3196a1f9412b8e3d04860eec7e251c5826a09748e24eaf9d5e54bc821556b8fda0c2c1c99528a84f3e2494b87e11b4e4f246cd517fa2fe509c90d544d8a9a5132a55d1331ca652ac6ce4fe19892530c5b38b7d24ae45049468b852641336e8638dd124b642844f6947313b1328e04a80351945335666a8cdb1fc13d968d18f6524dd33063ee83c702063302ab4c57d0aee36fc9c787dcaacf1f1c3f454df83621f7c51394de9cef39dc3f255659b3219bc81b5563a266538aab0c7dd0f324dd2aafcfa71b4e375296cc7db0fd6154c3c5954d1bb64b62aaece190c96079a74cce530cda1ad4a80537783724dda7fdc7eb04760dac7fd5423960e2c5485794231d31555e1ce9556aab74ce43dd8eb0aab344cc3ef555784ae483aaaac7ef1b923ab2805c07500f6402aaa9c7910f2a4572aa8c7ef1b92528a7b3cdcb1d5d405e1ce8e51202d3e8e7d18f66aa9f062c076816caa9b1fac2a9878b1b154b463f68415061a4b42aa5c78b266955269668dd8aa8f493c75d554588b2550e2318dbaaa8354cc91c525f969e54565b490c125ee4324a8a925ea97b1f6470c8209297a3ebaa9fd45d299a1aac58e553d8a9a177481d5469a5da51a45bd553b896a47c2a9cc68927c5528e3f794a31e2d549e3f5830d0fd6366c7829526a98b1da46ce53afa7a21f8a827d1df1b2d405e09491dca5cf38ac9735227a44e4bcc3ed5339a6721fb29bcd3790fc94d2e9a591072011484e3ec84d30e663a8a9ddd2db0c6a) (ReplayFast.packedGroup 6 0x4b349d88f2309462d1c3f7855b0fda367c87a8eaf12ce468404789510b0a336c70f8a27146a42a47c48a3d14962984534946721562f5c96787e326762fbc62495af2aae1f943cc872f268e11bc9bc8af313b64d349339253146213cc27f92c512fa5284a1c92270dbe51045b89422ab5f1f7c89187eb255e2e14a3a8fe52b16349c04b87ef0fda367c87a915f20aa3054ad74dbba7ea4b6caaf8dbb08ae4f4422d8d3b15e64d349298a3121664b14a1c8afb2576504c85d92f728921fb49fa955f16b61fbc209858507fe0fec6248a6920e6418c80d8dcb069e300c8a08c152aae0e743f292750f324c7c9bc903f1e8a19b40d381a51f621fe46d482e322ea366a8a0cb8517ae3caca3390ab15e6494c859943915f64aeca0990bb25ee2fbc8a0950b251a2d1c990871d16fa40ac5b391a729855126964849d2892367460a87750efe362a6ddd15f0fda1fbc6cf91230fd61f7c7f292af1a4e025c87a93f52abe51d441081eb25b62e145ad9055082633441ff83fb03e23cac2c28cdb1c3e289c51a90a91f1228f45258a6114d2519c855949722122f5c96787e326762fbc6248dbb08de11843f28b092aae42d460a8af324a62c54595941321764bdca249089259253dc9a690730e3a28c480d8b472a7637ba7a8c7e1147e56b472f8325279e3c0c3ec896512a248d439992091b86561c5a395111c6a53748c6943928ce4cfc8558f51170a30545eb87eb189234e48b891a127a62bf495d8b17282e42bc75b9515169e51c457995709ea31f649048b47170a30543f787e1082a2f5c6248f510fb243ec3f593bd23653d465a78f5124122d1c5c28bd70fd634cc69b922b15e62bec95d8b171e653d4668392131ce212ac6ce92471c322bcc7a88afb06924aec58b8c031e655326a3390ab28724cfc85987d917de1fb4a298afb180630148d094c906921db46838b0924d21ce470c864f28614f1ea1c8afb28ce42ac9298b15215e2f5c3f58bef2992514c9e38b1c9e67505c8578eb72a294ef669b8af3234e2bec3cc868b1d8a19b43e1945d0f8a4ef47ae8f330d52420a8d9c7d9246a25444b28a3f1a0e484c73884ab267a36749238e1915e6469c8d98afb0f321a2cab889ed1e62276c92c55719eba55c28bac23722e954ee1a78c02a8932f5c3f5849d094648ac5a394489a4f349c3ec864f23fe1ccca9d55afa2461fac668910923b21f7c2a8861d234236ac69c8d352b1616147c487ef19b6289c51a8a3d149629848af83ff07f64b3ca3a87e31c3e42a499d87ed189229a420995af012e208496681eb276207c479184a3168e542c9628a31269a1e2c8de845b2b09562e3ef8f890fde336c5138a35147a292c53091230fd64abca4b8fe522be33441ff83fb22124b3c85094750fc6387c854933b0fda312453493172562562c6d591a10c3a15448ec905b0132025c41092fb170a4b3487a81eb27624154a8381f11e462d6c20984a3168e569c3e187eb0aa218749578f1525624424aab87e50e5e19bcab2950129421bac3e28775220e43a478686091fa247b43b18d772081569e60a94cf2a15562e89187eb0fbe3f949579497262e3c5481b8f890fde336c5138a35147a292c530915f19a20ffc1fd9109259e29a47a4958b22461fac3ef8fe5255e525c98b8f15206e3d248af8cd1259e4284a3a87e30fde336c70f8a27146a42a499d87ed14d2369cad387d912ce023c04c809710424bec4a88b85259a43d40f593f51b86415496d81f12abe54445ad8413146256ac9bb8af320222d1c38e951ca0231fbc1ff83fb17ae2fbc3f68c492aae489460a9453270e404494e53778fca1e642348e76ab1744cc6ce8fa7093a12b4844934d14624b14a1c958b14d21f7c7c487ef19b6289c51a8a3d14962984a33933f0fd642244ed8e1f215242ac5eb94750fc62fbc3f68c49011e026404b882125f625445c292cd21ea07ac82a950725b607c45ad84131e463cac83990b32036372c1a7921b1806193c4b3922728822bf495d941321764bdc9bb9557182a4504946932116fa2d9ca0b94c3168e4f8ca38537797ae1fac3f294232a722d1aac5d58b0fb1533e9628a31269a54440ae89f720c627b2a85caf31e56519c8558bd70fd62fbca1c933f21662beca29944b16de2dc49708dd5160e0af415f82d71c7a00f43fc83a320054106820950a9d5f193c25a8eaea0b74cec3f787d90e6612d49098f0d200154762518d46a0230b8c17b80cb05aa40428afccd12212448c3f587e30fbe4cec3f687ef036206e43f092af22be1f7c0d887e1255e525c7aa91d9267636949568d3d1b7a1f9423792670f321cbc22b93790cda44cc6ce84ad2a3a413428286e72001457e6e492fb22be367c3a38e4a99a3448c3f594750fc61fbc3ef933b0fda528c0dc8cd120b643ec19190f525f6367c725c1b10fc21f643278fe5255e1ccc89a9247292e457c88b8d9d206f19ac32e9036a0b71fbc0d887e103723d543ef933b20b64ce4ad792af25f6525c6d292ad1b7a34f43f2846f24ce1e64397903308ae19b4899904d095a1ba46ce94a10aa21414abf5123a59e51d43f187ef19b6387c5138a3521521f7c99d8bef0fda29a41868401047a0e9cad6927316b61f8451e8f89255e292c53094672156448c99d87ef0d8e0ab472581b91b924bec65f87d9299e52d2725c7ef055a334c96686c7061a))) (q (q (ReplayFast.packedGroup 6 0x1fa4ad687e126e61fac7498bd914d2289c66d8a3513b24b3c8d8918d28ce28c4ad59439267e28f45238b5b170a387c85490ab17de3124a6d81b903be372471f823526861f8c57990651f3e2bec3f28b072162305495d95bd1622504c5a3941721863f84a8a54db8fda1fbc99d94750fbe1fa43ed95ad0fc24dcc3f58e9308022f645348a2719b628d44ec92cf23624634a338a312b5650e499f92af16b62e1470f90a9215618ec2bb8bef1892556ca5186c71c7e368c6cc8d190fc64aec58b90af282643043cc872f2b7a19bc5798b4729b61cbc6cc866f22e61fac11e87ef08022f645ad87ed18923bc43ba8773279a33b460a956506de430c6bf955f237a156ca2654db9bee5084a6d8fa71d5a514aa88c68b1f761f943f18da3255a365a7f0cb6f16e24b845a7870d2b4543063f287ed0fd63a4c5ec8bef189251c4a618b6721823f847c28b47169e3ab4a8a4fe18fda1fac7498bd917de1f94a388ead1fc134665798afaa2bf1cbc33786ea9d5b3054756912384ae55ea9b9c7df255e1f6c31d85771dc648ec9868fe50f16154ca4b8f151b324ac46f287c31b4a40dc2e285c91b923674aad849d095a4b243d593730de21f1474654758fd251d43f187ef19b6387c5138a3521521f7c99d8bef0fda312453492cf2142448c3f58bd722be334c36382ad259a2e145ad8d191f16555c60a95110fda51d43f187ef22be0ab466992cd1a32555c60a8f8b16b62144363912317ae1fac96790a119b6387c5138a3521521f7c99d8c4914d206e419293f520ae56b499c8413081e1f8451e90431c823e245258951214a2984a3390ab299e1fbc66d8e1f144e28d485487ed064a56b451e8a4b0fbe1f847c48a6114d2519c85588510372415c20793391c8242940fb841303e24894957949727ea368caab8c151f162d6c5c286c717de312439795bd29422bcc5a390e924a642cc75b8ca713b64d3451895ab28722bec95d9417286616142378f0724ce115c7ea815b02a6418c80d8a0113da0d3c8488c031da65454a20949e9fab2bcc9128bef0fda3f54801828305622dbca298f27253a480c067923ea8672bcc39787df0fc2525c5ad8a691e2a4c5cab290370cde441c8b986eb286639c425a82870506259c76794cd1806301494e80cb24fd5336a1c946724a62bec95d94172a2a514c5a78dd5299a526497954cf961242d4a678b090fbe1f8495787eb292e4cec99f81f703e2489496d8f8b170a512c5a382b505720adc38e84a31c1e4004a7b907127a2400c1d19434a8972f5c3f5944b15e62beaa88ce3f25f63c0c7378d9f196e1f644b28951246a1ccc90494b51b862d1c874951115e6463485c946724a642cc75b958715e61f643999235182a1f7c9578dd7292e193c78a84652b66445c7eb94dd2b51561e3f08a3f03621054ad690fb2b0e53749df8e35287253246988d331b4e2bec97091b3270e4aeca61925ea93f527c5a74ca78f324a7c78a8f309a331fbc8af8b5b170a0ab466992cd10a21b1c8918bd70fd64b3c85094750fc6336c70f8a27146a42a43ef933b0fda312453487e5160e1e64345872f2b7a52845798b4721d242e468c808f0132208497d89511b9243d40f58da327ea415cad681f103ee4ce4209840f0fc228f48a88f2b1f124abc52590b514c2519c9298ca708de11a478a93172aca19bc8839173204648aca8994cf15f5544e75b8b151656505c5b390c125ee2fbc8648b112896517460a8b4f16c6544c990928d17f6303484e8e3121363d8c6048bf717c24bb45bc92e11baa44f49604ca78fde1b1c3f2872f29421fb4ad687e10fbe4abc6538967170a1a2cade8b47160e336c70f8a27146a42a45348af3217242d475b8a3d14963e24530946724a62c54595941716b62d9c86092f70f322fbc624901f1cee4c5c6de93471e0e499c4ed934d09ee28c44be95ab244e50e4a2094cd15f641ec5a7944b21ba2d8ca898c1521be4c845bd928d25da2fec8678ce321c62dbc5b892e105621c3489e929a9a331fbc66d8e1f144e28d48548a6921721f94397868b0f322c1c96787df26762fbc3f68c490fb2447c2388d190fc228fc33681b1082a56b487d831d064a43d46808c151e623c0c65c934d29164634a6e8e3528ce50e49298afb162a4aec58890af282e504ca9f8b4f2a2a468490b8e191e15533ea679438994f1f94397868b0f3211c432784b51cee148c27b91fea2bf448c5eb87eb259e51d43f187ef19b6387c5138a3521521f7c99d87ed189229a48af8ca71b4a32a419192ad046256b43f28b070fc228f45ad87990d161cbc7c48fe5255e292c5c28a611b3236f4a33934708de4c7c8558af3269a499c8fc92531462115c7288b15258a3054857943915f656f45a393c716de2dc49708fa70e1a36ac9d4944aa2bf457c89192cf214251d43f187ef19b6387c5138a3521521f7c99d8bef0fda29a47a8915f19a2448c3f594750fbe1fb43f78fe5255e525cac595ad21f60c949e787d91a4e12d498b92b1242640dc9cc905aab171f7c89187eb255e525c7f28f8922be1fbc66883ff07f644245eb92cf28ea1f8c66d8e1f144e28d4854933b17de1fb46248a69147a292c53094672156562c6cf8d27012e208497d92cd21ea07ac82a81f108263cac5ad8b851b762d6c5c287df22461fac2a8861d19a244248ec94751fca4abcac58d27012e) (ReplayFast.packedGroup 6 0x34e474c54bd841e52f2651c259194534a66968d28a6b304949ac4e6b895a39aa9c4c2e9271151fe698947e997b46f42a685a0ab571f1c3f44cdb93ee4a5ca3252d58fca1e6496a4f1da1523c7275ec1f51d79389e7138a6919b628dc9ce9467144e46326c0d46727393c7678e939ca0cf1a3c833531da63a1f72a6ece292141419e2369066a6631f8451e8f892b6933560618079014d4a5e9f4953527064a5a660c2391ee53efe738852d2425336e70f8a372151553e1d3954ea93b527466d87c90fd1336e66d8a691f7e42e2a4ec7e90f8e1fba7dfce1f2152289c51a5359820241aa83ed07d26b14f963ef863b0946444c9f28fbea2b32f6485e92f722b25272963d2c70fba1f8410c810319823354782508da016366a689cd3f1a25356e6a28d5aa6b349c49ac4f7fa5be52647bf8f489eaf3d5c8468c0aa8a351448004f119f2e00fc7e452f9a5f21fba7fac4b50e661baa7bcc4ff1f9935166a290329cd7128430f86fd206156deadb87e09a1b1f7c2508d0ca50f300c602876d250e280450195351eca480c3ed85d51dc3467c3ee52d7a8e24b5ca2e507ba66e136c0f15419a8ba50649f8907aa6330bc40fe93189b730be41e28db89a2f370424d9397a72e548293bc7dd00aa0f2493b535b8fda09149ad546b8fb21ccc6eb4e139b2e00dca7e559f8e4e567a702c7a5294547fe16c82d31991389e8638dd124b642844f68e2713b14c2e12b813d2ae9550e22b9542a6eb4dd443f930aab434b6c31981e89ecf10a471851cb92fa25ec96f8535275151fe69c93849e6b1f7c31d8f34a307460ca3f4de58fb61e2c6f252f9863a563a73fcb090fca42bc85a8e7f24a53e56238864f1c59392e2f9904ca20b193c8824ebd82623af2a4dcdc9084a41b2882c4710e724412920d24129353cb63ee89ed1f42364a78ed18d28cd4d36927938ea1670ecc1dc87f8a5cf4b9c71a552daa5a3752ac0d58116dd4e260fb842307564e22857d0af21664fc458a51f3a3e62594714934d29be1f243f44ce1944e46328f9c7ed23e606c43f050919c5642428f9d1f30fb604bc67087e523e61f6c6e487e90d16078409394df0fba4d3471489671b4a4f9c3f2879908e2049c78e8f2d0e76392a769ced3205d392e3f287dd08e2193c72554738fca1f74238864f0e721a2c725d10521fd33868f98ce11c96276c92d87db036206ec966812f03c2049c0ef81db0fbe537c3ee89ed269a161c4fb8e291c5651cca32896712a2280450187e91f2a069c97c91cb1ece38fc67d95a09ecf461c3f087dd1b4a1ccc95784b5299211ac98b87eb20ca1f8a8e5ce2b12a21fa497c81b10fc21f7471489670c9e09146d287df23963dc439992af096a148c7b384f90c4247fc78e87970f8647aa8e5c7dd0fd206c4714896722ee54cc12291cb1b9638140868e1328d638fc4458d16a8d706c43f08e2912ce193c71589510fbe20fc0dd8f5528d63b84a718e6b0fce3de4899933923f63fd49a183fb1e21472e12281bb23960f9482851cba39639bc3f151cba39651ac99887e6a9931f743278f1d0a4613e48ff4d179a2e1f9a716c4b50e76148a8f9d1f303621f82a39c9db24b61f6ca6f94731c5a27b48c78d92a3e747cc3f48e2b12a2023c3ed81f5037606e4a6487e51c52259c3e48e65016a1f8c7158951007e39bc95092ad28d61f9aa64d1f30fb61fa4a6487e323e638a44b3864f0fd24be439c8e2b08e24414a6e94df13b6496c3ed947313da27dca32933d12a21a2c6c090d91b924ab4ade87e6a9931f743e49472a9bb1f243f451f3a69a537c3e487e89b6b1ee46da4ed3a20e4ba27b3cf551c9a41447b38415037e4142725ce4b0fd149de3ee810324ed392e7258e2d0f92537a725ce4b07ce276c92d87db1da6537c0d8934d0fc238a471391f312ce25944f6864f13ee51948bb918f0fc61fa4a0292f90fca36042388739220a3672769c7c90fd151e6a3c94389c9706ec87a87eca9bf29a4a6f9438a3e751447148e2b12ca254479491f30fc94dce2808dcc9b031f94a4d87991b024b526c9c9f728c93646a6f939e9f8f3f1c3f54d959b2a36446c987faa5f338a42698966a4cb0c4493252a98fc609749545527996632d465787eb0802549a953c7d9254e4be28d8c1b124654b3e78a954ca8eb1fbc2138b5b0fda1f7ca3a87db0fd22e1451387ef19b628d44ec92cf2362463431d85771f42387c854933b189229a49b990fb063a0c94191830d10ae305478192fb0fd62f5c4a887d91dc648ec986878b1c964f049048fa70fc62bcc9eb8ed3168e1f94a6e8f8b29914dce3f694750fd21fbcad687e126e629a451387ef19b628d4a3a89d90fda1f7c3f492cf23624634a338a312b5650e499f95ad0fc22e1470f90a921564cec6248d9f197a32fc04c80950fb2259488f8951246a48243f28b09244e2d1c58a9441215e488490e9413282e2d3cabd87e11fca1f0c3ec87e1096a1ccc75185290c9e56243ed863b0aee1fbcad892b11d621f14a508f5509ee4acc3dc919aaaf71f8c5f787ed0fd62f64749957b182a54529b9d3732a221fac0dd8cd30802528aa88ca69144e1fbc66d8a3528ea27643f687df0fd24b3c8d8918d28ce28c4ad59439267e56b43f092af16b61f6c5c28e1f215242ac99d93732a22536c9a38b09162a1f8c85792212826346486054db8fda1fbc99d94750fbe)) (q (ReplayFast.packedGroup 6 0x489a74ccd331d31328e64f8ca2a11738ac8454eb985561f8a7cecf9d1d7241c49ae55a9a6e2540a8accc490fc23e2451e9087214e523c99890ad216a3adc8ac9411277254445138a30a077151c81d505d8f2a3db28cbc7ed0792465a9d9d3a92765339e673905ca8cb441c87552319d1a48c26e1cdc328c9332666487e6a3533adc85e538d89fa3ed2ad1d5a3169d4d6e3f6832326b53326664938d2351561e1d395869ec30df43b68f612b5149ee092810124f556067d385d92b01420e330876d1f7940863f2873b204150c68a48d5f1aea3672905d339241549a6397866f0d4936e6209821b1b713bb60598966a5034baca199281253940168028e631b96386490d551780aa1f8410b87ed2a2e393e3f081031c9d545ea8b87e10fda3fe40818415079204940da8eec9ff31fb487a935b1b2d334630186050dd53f1e7e38fd0a77f468c9df5351a6a21faa716c4670a4e38b296bc1b926b154463f08a3d1f125442954c7e3047a4aa2719d1711c65472ea2e91cb25ad514ea2993d2a1a70734869840c9f8342844fb8fc1211e33447fc4f33a756423ca4c93bda2e252229b8d1a327064dc29f8d0af27e2530a8b8c97d0a7625ea9fac32527e9472e4b391ca9bdf3ec45a7550b960e4efc3f25175808e3b0a8e5d1cb21013ec675493d324eb2bf458892d6aa9f07d401f954e99674504a17547f94aa51fc5294cb5996a32cc9d651419a5e34c476254499a6e34e47624cab995632b49d6501595e64a6a8d4d1ff23513f067e08e2aa6e34dc493750f39bc654d4a964cc98fce33249c690f300f20b7480a5423a91e33846c855afa6423da66248f689d5f0c7480b53b19a6a34bc7d34eada55a3ab26ddc7e3007e0bac11e90f110964fca82accd1148d4f3e95893cea52731249494ccba1f61d147584eeda9723bb29c2cfd1270a332c97150438fb627648d19042aae34f4cab84f238c561534791505ba55a384a66fccdf19414e667b88dcb0b5e40129e7d32d1b314236a578d7e99cb3394846558ba8322d3a7cfc9f71f3d3f5e51f8fd699a3422c6f69446a1bb537468c901f233e1f6c4ec908b21b953d6a7a8d9c9ea3407c7c49490a03f511c80f4ff9948e4a5aa92d45d298554f6a9e87daa3ab097c8ea4fc79f8e4424a925197a32e3fe29e3c14f02963b0a962cef12799485e90b92ec99532becab6539fa5c25112ad4d2392b51407e51f8a47203e4e7aac0d5811f4d485e6ea8b78aa7f08f42008cd8a9171f9c175807724bd4a5e9d592971afd4b0651f92c10fc155b6579956ca5372beca0b543ba88e50ec845556daa8255b48d18ea8aa832bcc3f18b112ada5174aa08ea899c73eec867d0371b3955de5b78b712a5a0b7c16b95769fc31f9c11e8401202633647f04fd7a88e3f5a69fd447295d3d767ae9418ab03176cac04d439a8634fc7e6504ba096438aa0bd5b1282d4b06513912d2581437651f8a470fc252449cf9297203f289c75452c19afe4a5c9d55513893a4b8a9a8c31b26a1408e7288396a0271f9c11e84012025497e3f3823d080240e28d9d59d14d138ce4b38e29144e28c452387df0fb238cca5b949929113ae63ec807d01863ae27fec7eb26023ff27c9cf930fc54efe71a93d315e61f8ca1795411ef956a6a1393d4a5774aec5f04fd7948e35faad9c413081e1fe2ac3c23d04ed50d696b87e2a7a31b1c3f454f7831e012c7f4544ba66228a48c64ea395f63a8aabac3132ae94bce0dd924aa3bb04f48ee527fa7a64a5ca5254cd95fa3d72767ce190c9a078aa4fcdc9254955e612e81412af1418e72895789ab7356c3f24ff78fda3fdc42b8ff0a00343a48004fd5879233928c5c08f23153c1e71a8ea925be5182702d1091c0950ce601876b18093b1676287e31f161f929d6d3ad0fc5533e86d93f1282539067158f2d13b5410ea598ea89e3b27b478e54539eca3aa2a0bd411282e4fc69f88b109d5b328c6cb4cc18fc60a5c660544d8fc648947bb5355a0fa50ba779d2db1de5385683985530fd6100470a4e2b9c565194a0a93552121541677595049aff289c3ef93ab28723e2451f8ea89fc347fc87950c3a2121e9478b4d5b8e5e356a95dd2ed2abe2de2672c7dd00aa083c67250b18fb2259491a908e9f3f51946f68e28a1833aa46f68e3499d70c7c122920aaa531fb41dd9528a8b7516c675927ca2d34b6c8b48f229f073e0ca034d19a91e49229a3c7ef084a56b2a6dd0911d515166a2c913299a71f7c25187b3211134269e68ced1a1154465239490a3ef1a2c8fb4e299c525194a0a935529653c76a6e89f7282a3cb44ed94b2a3231f6c4ec8fa123213b86845944713b63e8477089d89c43388478e4d81a10e523c85493311b015456843948f215249246c04dc3a9ba370aa0bcb2d282d530e59694c2a8272cb4a0950af9656530a99fd33f215d56c699f8b16a4a7494c8574ea3a4a62c5a9cfca5f273d50e652f94389ba3374451a557b9ba228da70fcdd11c3d431e8638a34a91f431c51b5087a18e387a913d227210d38d69138e34a117489c5194e2b9c56422a850ce2b214138a6714908a997b34d465e5037a06e3662a39c4d328e5460e64f9182aaeb095caba5579861655e2ab2d3db2ac9386e70d948e9e9f3d3c3ef510589a64412acfd59f0fd14dd69ba87dca4431f0c3f454418a961f7aaded5bd0fd1457e360915e9d33) (q (ReplayFast.packedGroup 6 0x13ac999857f0af64ac4a505075a0ea38fc5c28d9f25ee33645a7956d29664abc4f78f1527ad41d684987d9226e083c047949f1cca1f9c3f182eb0fd21f9434587e11fd61fac3ed90750afe15ec95880a5255e40e46cc8f1528c941d68498a6912ce1f6489b89d91c52083c047949f1cca289c51894d515e62bec3f387e305d64a945a394dd291e4cc4a338b07202a36048658eb716b642fc3f28bef147a1f847f58bd70fd61fa460a87db170a4bdc83a868b245a02943a386c124f243aa83ad56d169e41d266ccb5b17de41d65b192ed26424f7486692bb20e9527e3f487cb16b61f9c849813b026e38fc09f8b4714d2259ca6e87d9226e2764714948f2662519c6c090cb1d6e2c1c3f28bef147a1f843ed8feb0fd61e2c5eb87e9182a023c5138a3129aa405485f87e315e60bac57d949f20c23d546e48da5245a55b45a78b6325da495c66c91091962355403c80c3014e3e5ca8f4d5585d635546578cad1e1133665a38a3d144e2c1c3f2956d169e2d8c97692570fce1f8c11882eb17de1f849cb8cd91b8236ac6aa95350c764adc6e695410c3e3682659c17702f24142656cdc1211132c66588daa9aab2fbc9c38dd52192495484c8b8527ba38c495d8d549b5736ac6569533270e5502916c7db0f16154c4ec896729664abc9168d3d13dd55065798b070fca1f847c48a3d1d5255049e98b4f16c64bb492b90c9213238c484d9097181a4f7492a8cb329c9527e3f687e10fb607549998e050a024bfa8c5c23d08023b6416f8da72315331e3c591d7198d462e9948d0899673e9c65990de9fd73fac3e587e89fd71f8c84987d9041e1fb47f587e90f8e462a7f5c7e719464ab47f5949ea3172d1c8498a6912ce1f6489b89d91c525374a47820f144e4634a338e2714621f9c3f6830d2b5a535499f8eb716b63a4c5f787e9182a1f945839015217e2e148c58b850fce424c3f6830d16b62d1c53489670fb244dc4ec8e2929ba523c513918d28ce389c51895ad29aa4cfc75b9015217e2c1c3f282eb1d262fbc60a8137027638fc809953f1d16424c3f687e7080204ec09b8e3f29463d5492f8dc105d654fc09f8b85061a2d6c5a38a6912ce1f6489b89d91c525374a478a27231a519c7138a312b5a535499f8eb7202a42fc3f28b070fc23a4c5f78c150fb6154c3c58af315f62c44748861f0c3a55649d48d3328ba3e9c71d55598fb6556431d91489d2318ec6e64e8b97b24bdc86490991c62426c84b8c0d27ba4c848ad90a716e22d8c3868b4f275251745888af315f5462e8c592a51eaa3a2c4b389d91c52289c51887e70fda0c34ad694d5168e5374a47918d28ce405458387e50fc23e2451e8b5b1d262fbc60a87db15e62bec748857713de52ccab68b4f16c64bb4990925d21924264718909b212e3034a4292ef206a53fa748c96713b238a45138a310fce1fb418695ad29aa2d1c60a8bef1d262d6c3f094dd291e4634a33901525b62bcc57d87db0f16154c999933522921f0c3e28e91160e2c443f287c30f8a56049778b63169e517458f945926e53a46ac0915b26423a42745cbd925ee432484c8e312136425c60693dd2642456c8538b6f16e24b845b1870d169e4ea4a2e8b1115e62bea81acb6f16e24b8486f93b38e1a0b6c93793b2a40f1e2c96d87e705d6497c8098dc11f0e481c6e68ed90e9e1d4c3a687af22664ed4336879528b240d271dcb4f22b62d8c99092ef1d234974a428f59a192373a9f6d48527d94aee5f787ed181a303c6018c0523422fdc1bf92ba9f332f647cc55058fd60e9ca824ebf8fda10546d38f051eea3b9c8c38e0d1a894f868db93e0a1271f243f44feb826e328c3f392ad1c7e522c9274ded9bda364aabbd5771b4e3faa7c6d15b1d6e4c8485e93dd24ba4a346e75075a13241d289fd09b1c6147de2d891f6a4bf1f9c175925ea2af4a6c94952199baa4a4a8edcb63228250fa942ce291bda370a7f8cff101fa4a128e4cc0d17c2428e84e91b71c624f867b1909a9f332f847cc4e978fce01e41708e96a50b366c16d9284ab5f42ec8ad92f72b5d373e84c93ed981a41d66aa8e30a57f426499092bf1c614af695e909a9aab425c84d52bfa57e426a7cccbd90fd63e646aa9097213638c483a93efa19a4a34755ce9317d9427e5f08f98a1972bcc9294feb96de2dc46ea82df05ae3faa75acb791d6950564fb9414a1cb43946054e1d9c3a432a946d28d21953e669468bfca5db2da45bf50bf96ce42fa853cb6716fd421e84390a6a153421c8544e1f9c3e42a284ccc4921314276624909ca137312484d4fb39b823eca705ce0b1ba2496c4fb9091282a28c49f59467277250445b38b7d26424a345fd8a4727562bec588945d169e2d8c5bc92ed17c22fdc6078f631f32387c85490ad24a63adc85d92f7219a41d484f8eab18f5427e84f93ef085230529f7d3ef27da373c9f090a32392476c90c9157227e3e348498c171d7e30d47ac8c289d7f3afc62053efa7de312c7488c58a7df4fbc6318e3b18ee3a2c6364ce5812e33929b1d3631f393c967928fc69daf3b5c8024cdf99be1fba69ccd39197949a63439268a107420c3f5527ba4f61f72aa7c1272a9d54fea9f87e6a87738a4a1d4f239e461f7a960d2c10fbd3f567ea87dca3ef47dc3f25183812e460a691cd231a4a349a891c30b224541e6845907899d733ac3f65227a116) (ReplayFast.packedGroup 6 0x3bcc732513b8fda1f8472781b126b64d328cbd49f0fb2424c89b87db232e334c3f54eb3a5ee2d3c66c5197a93e1f646a99093226e289c3ed919719a62f648498d530fda2e14749830d293e1f647c28b5b1b72328c5348967226e276471494dd291e4634a338e2114620f245f78eb3041e023c95281e9026e07e40f9913b1eea535499f91b5168a3adc85d92f721924264718909b212e30349ee932122b62bcc94d51978fda0c343ec8db919460f247598055041e023c6e49197048a4194062829d00760f947f48ee720a206741b4816f22de39928cbc7ed061a1f646dc8ca307923acc107808f1b92091483283e507c2465c773905101860da41b392f122de335c732816f1fbe44ec9948db6a36b100471f94a29aa7109c6a94e618c8a451a7cccb631f31502630e94089aa7354c3e387e89aa71f9484987d9226e023c1078d5322aa04f474187e11cca4b6c7aa87ed293e1f6c73087eb0aa61ecc3ed91b52a7250c474c87e8a8631f6c6ed878b2861398684987d9041e023c09e915503760ef473093f70fc5354e3f68d530fd60c3484987d9041e023c75d949f1f0a2d6c3f68d530fd63a4c5ec8c1517de259c84987d9226e27647148e2714d25374a47808f041e289c8c69467219628c458387db276e3a0c95294d51eaa539caa290bb1c525374a478a27231a519c5838a3129aa539c7c28b5b0fca4e445c292f721924264718909b212e30349ee932122b64bd425192b72b7a139c7358ec528ba2c445798afa9d771f8472781b11d764d0488684151cba493c09d81f920ae33f467f8cfb1cd243f465983c702f60cb4963913b1be2342c7b952f5a5ea4fc29dbd49f1f0a2d6c3f68d530fd63a4c5ec8c1517de259c84987d9226e27647148e2714d25374a478a27231a519c8658a31160e04dc09d93b726825354a73954521763afc71f8b85168a4bdc80a92be9d7f527c8498a6912ce1f6489b89d91c525374a47808f144e4634a338c151aa64edc8308a31268253543f4813b1b923d5409f8f8516b61fb43f58e9317b22fbc75f909314d2259c3ec913713b238a4a6e948f144e4634a338c151aa64edc518934129aa527c7c28b5b0fda1fac7498bd917de4514a4f91090fda354c3f5830d21261f6489b808f276e41843f486b520a6104c72c87e51e5204ec6e481bb1eaa04dc09f87db046a1b34a788e711aea475c3c387e31ffa33b480e8f4b254e41cc70091ab01ee1f1486893a11b62435a6bac4b30fca1f6c31d8d74a28b2d1480a915b24ae432484c8e312136425c60693dd170a4c8275fcebf0fb61f9479487ed0fd60c347538401046a4ce48a291d7203a128c839863b259145163f286b50fb618ec9578d749d7f2d1480a915b24ae432484c8e312136425c60693dd170a4c82aa2d2f5299d35d63978da50fb635d48a791f509b255129dbd093027604dc09f949f1f0a2d6c3f68d530fd63a4c1868bd9182a2fbc4b387d9226e27647148e2714d25374a47808f041e289c8c69467219628c43f287db25b607e40f981d5276e38fc3f48b85168a1a2c74c872f1d6e42ec97b90c9213238c484d9097181a4f74990915b202a535420a8e49094656f495787c320524b2427684e709b21f1437d86f70a8e1534a558d991dbe3afc33791450ee24d8a9dbcf8516b61fb4749830d17de276471494dd291e4634a338a31160e528c7f78e5d276e1004a6a8413168a3cac75b90152176456c92b90c9213238c484d9097181a4f7492a8b63169e51745888af315f5354e84987d9226e023c107949f0fb6154c3d98d531cca3a0c95292db0fc21f6c8da8f550f161f94a9c8ddb28623a643f44d53a1261f6489b87db0f16527c3f6808f041e1f9409f8d530376393c0f495a126ae343499a4d53a126527c3ec91370fb6354c849813b0fda43d4927813f0fb244dc3ed878b293e1ecc2a9820f25b607e40f981d52292348484987d9226e1f6c669949e9a431f84690924d02061054ad68e5d00fa415c67e8d1b1c2e0cbc6799083265e49148694d53a682334c3f04d0daa721f6c686878b0aa645243d987e90d163a64a1892e3226636742f485d90bb6354c81587c50d9236d472b4f5999b24bbc5eb94851d263d629f6d09925de4fb2759c7d9011e0bdc0648eb29f334bbc7cc52bd9d264af2a4fd49f0fda0ef484987d9027a10940479155041e39840dd8feb0fd64fdc3f14feba93e424c3ec808f0fce083c730842522aa1fa489b813d1d061f847aa8e650fc64e046e48e3f20e94fde9c093f6a93f1fa43e3949ea57f43248ad92bea8cb43d4ad6549fa1261f64a4f9465011e3aec3e587e8a8cb527c3f687d90fce41a40d887e9026e04ec71f90f50f963972a4fd49f0f961fa2a4fd0930fb2023c107949f0fda1f9ca3290930fb244dc107949f0fda1f843ed8feb0fd61e2c3f387e319464ab46e492a5027e04dc9998e3f1c0a140497f54659cca418409d8dc9255a1f8a654caf3195141d66d280a525b61f6c3c585530fce4abc3f193971bb6390c2809332a93f1fa43e58b47212629a44b394dd0fb244dc4ec8e29291e4cc4a338b07041e527c5138a3129aa40546c090cb1d6e2d6c85f87e5147a1f843ed8feb0fd61e2c5eb87e9182a1f9c95281b915e62bec83a90930fb244dc107808f293e39949528f550fd21f9439792db0fb63fac3f5878b0aa61f9c72185010a06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f7e8498d53226e2d1c3f492db240e2f5caa585530f164a0c8b28f69037606e47288f1126661f947aa84b50e763c547ef92a11ee2134c27c8faca2172c1c65487e49e0306ec3f6831d21ea367c7b44fdf9b4a3f7c9cb4f698f16154c8a48b5b0fca29a44b294dd13b238a40d88d811f12523c6708d9121962c1ca6f94e72a8a405485f8b8525ee289c51e8f550f8e2fbc60a8cd9169e49d49e98f69093244527b4cc150f162d6c78a93d70f861f144f795812966456c7549321250e3da28b2cbd725b62d6c3f2909314d244dc4b294dd13b238a40d88d81291e33846c890cb160e537ca739545168e405485f81bb03723d543f68d53096a1fa434587e71b3e11b46e4916504624e5c60a9109077a096c78083971c1a442a903d2db03723d543f68d530fca1fa489b873b061a3b9c6cf920719a2126488a4cd18af64ac43458f151bb6559481b866f0ea6459c66891c72265481e3f681b9250606ec18693951aa61f9496d87e91dce367c7aa878b0aa61a2c9999149240e4f442808f94a5071f940dd81b91eaa1fa43f68d53096a1f9c09f813b249e38fc87a863b250555d60dc8f55242a12d43f2915f1bb61fac96d90eb2aea367c8be5075863a556a920c73b09c211b4a5e4f7583763d546e490f525053f7e8848d5f9abe4b628b2d2db229206ec7aa87c70fda12d43f28b5b1b9243d49cb910922ca357c7d3922b1fbd442e8859020a26f109c89b518b85ae462a90ac6c5242944de6a99209212644dc047820f0fb61f946a987e727220bac7ba8e65254a3d543f492410fd61e2c83a8d9f27020134945909320ea367c1078f75254a1fa40478e830fc249043f591371eaa399496d87e527221f6c6a9873b27a2475cab9922124c2376c3e287770a0619bc7238dcd1a8a5162945d28b21f60f7c9eb95190af655cc0528ddb24f25592a8cc7db0f16023c74192a51eaa1f8473292db23ae4ed495891872a314a2e84990751b3e083c7ba92a50fd2023c74187e124821fac89b87db0aa63d5473292db0fca1f9c9c88d53251615ec9588eb320a2390a759d093226e1f6c6a984b523f6457cab98ddaa517424c0478f75041e4a943f48e830fc249043f591370fb61e2c2a98d53096a3d5473292db0fce481494585011c854a2e3ed85531eaa4b6c3f291fb0a020294aba928aaa335464760556daada3aca8ebc7db0f16154c7aa9205229214047ca52bfa40654b495f4f95a22a373478a9133206e565c3038ec0a0eb49043f59093041e023c7ba8e830fc24a943f48f551cca1f9ca4f91371c7e41d46e45241968e424c89b808f041e3dd474192a50fd206ec7aa87e11cca4b6c3f382eb0fca4e44a4f87ed0fb6354c39d830d080208f49209395182a43ac6cf804d006a33349e883e920a244547c38f950fb61f847c38b8513b2496c25a87ed0fca1cec5838b5b23ae1e1c5798f6b19da400c7fd90732abe48e47a292c9208e456496a861b13de364c9308f650f8a365474e4f959f2a376c3378ec9014a40643bb8eb89f2b424c1078f75254a1fa47aa8d530fca023c3f393911cca3a0c3f087ed080244dca4f924121d64b6c6cf804d006a33349e89051222a08f417587db0e763e5403c9261203214241708fc91d92151c7424f95a126083c7ba92a51aa644dc3f6808f0fca1f9c9c88e6525b63a0c3f08f550fd24904a4f830d21d6367c0268035199a4f4411e840109a6498428484fd26063e54a0e8f049d73351476c541da83a3b0a666c7e7047a100418684b505d61f6c3f2953f2026497c8fd8ef31b82457c88a8d990a8e55d48eb8d0919da400c6668eb925aa3b0a875c7e71c7e029492f5395877a39449ca52418fda0c34849820f1eea4a943f48f55011e3a0c3f08e6525b61f949c8949f226e1f6c6a985531dce367c9c0804d248215ec9589051222a4b246ed8f150ea643aa920d093226e1f6c3c585530fda1fa47aa820f011e399496d8d530fca1cecaa592052292481c9e892410cda44cc2808dcca4831f0c3e28ff51d9249043dc8ec3232a3b7438187011b39414628192609de71f9c20084b524be47ec6e0915f1de53b9e3ed878b0aa61f9c20084b51eaa38fc6e4925f1b4a4e5c6e08ef3a22a376a7bac7e70fda04ec3f48f752126083ca4f87e7027638fc09f808f0fda44dc3ed8ef30fd61e2c773832310ae372478c81e925fe14049994ee7a1261fa477987eb226e1f6c3c5820f293e1f9c09d8e3f027e023c3f68d531dce1f9c3ed84b51c7e1f947aa8dc90c764a0a773c1e91c0a4ccc28092fe9eeb1f8472787c728c94a0e3ed878b0aa61f9c90293970a02390a9cbc7e704624e5c94191fb1b8255d27efcbef22b6495c86490991c62426c84b8c0d27ba2e149904ef39aa6424c3f4820f293e1f9c09d8e3f027e0bac3f287ed226e522c809925f249e370477987ed08020c348fd84b5027e1f943ed85530f161f1ca518f550c7655d2779c7c724be370418687e7080247ec1759013047a54fc25a87db29463a9c7f78f5503aa104c88a8ef30c76027c0519575208e475c31190031a1233b41518ccd1fbe4c22779cda50a8e3cbaabac7db2292411c7c38ed92266465e33693c2a93f04dc0dc92a49c071bdc7014d539aa61f8a89dcc1519b1354e8498d530fb2023c213913b1aa61f643f487c7084e527c8499137041e023c8cb8c15027a55d43bf87810eea) (ReplayFast.packedGroup 6 0x49c8cf87e90f8e2e143f68d530fca12d43f382eb168e1cec5ad8a69037206ec51390c72662519c85590cb1d6e360c99b947503ba025478189ef1c7e43d46d282311b26405ca6f8c15202a42fc967809d24bd4b3e5eb92f7259e3ebcab9809d1e5e3c5481c8ec12212180479a4d83968e424c94181f5236244dc4b294dd144e431c9988f89147a421c53494672156432c75b81bb03721f9c9c4803f024e467c3f487c70f162e145f787ed1aa61f943e284b505d62d6c8bd8e79265608449208f751b82485478a8d8317ae39643f29241242a3c543c587ed0f8a12d4345831d1e724ed43e194652aa6373482286391d35396680b8e59182a4f5c9da82b313de1f0c5b78d932176537c97b901522b64c849ee90cd2132519471895532136373484b86392502303272cd0931aa61f943f4928322f6490489b87e705d607d401f812726563dd46e092151e2a08440dd81b90f16154c3f687c50d16405c79c93b50f86461c31d909303ea46c43f39389024e354c25a82eb2592373472c915d243636c466493991d0d55b684981f52362049c3e38d53096a1cec6ec81eb266e02540498e19248243d48f7955b29d24114ab686c50d8e44cc78a8e052a9949466ce92511e7544e62bf857b2562154c3f287c5096a1a2c39d932b1eea370490a92c91b9a3e1c6ed8f150f561ebc30f861b0cde440c79e8d9d0f22119c89c8df5204d3ebe5f787ed16b63ebc8f78f711d86063c95f52cfa0ce1f92a32c4d32b11360e8498d530fca1fa4941917b248244dc3f382eb03ea00fc093932b1eea370490a8f1500f22d1c8d8896529ba289c86393311f1228f48438a6928ce42ac8658eb7037606e48cf87c70f162e145f787ed160e2d6c749830d2a9e4e549d68c1527ae27bc6c994df202a42fc76c82b316de456c9908dc521924264718909b212e3034a4292ef16c62d3ca2e8b1115e62bea76cc4b50e763b6426991eea5071fa43e387ed1aa612d43f391370fca1cec84992831b064cdc04a881d0126519487a955b259e360c04a87e90fda1f9c0498d53096a1f9494190f52ab6457c2f585e91e5d4b3e967857f1b7e15ec0f592b122154b3e3f392830fda424c6c18095012643d4aad87e90f8e519499b8d53096a44dc3f2873b259e4f4471f92b31c32527a967d0931aa61f9439d91370fce12d43f687e90f8e4a0c6c19337012a024ca3290f52ab655b440e878b0aa6381496790931aa61f9439d91370fce12d43f687e90f8e4a0c6c19337012a024ca3290f52ab655b4927863b1c854b3e0f58e19248241146bc92b322661b14967556d880246d4a51949f27a2442e70c92b29b074a0c89b896529ba2764714948f0fd21f1c3c58553170a1fb46a984b5168e1f9c3f2873b160e2d6c8498a6920c24b6c513918d1c4228c4a3390cb1d6e360c2bf85771b7e4d944f792a51d9e28f4a6a94b3202a42fc7ca910b26a6457c579955b15f60c3418e956ca21715ec2bf92b10f8e2e143f684b50fca1cec5ad910b2275360e5a3913712ca53744ec8e29291e424c5349283144e38848c6946721963adc51887e90f8e2e143f68d53096a1f9434587e70e762c1c5ad8d8320420ab41579547249e28f4a6a92a5202a490485f93530cde457c57991d32ab62bec4f7830d063a52ccab65021a506424c830878b26661fb4702850125fd3e567d5912b1f9955b65eb8c152ad9360e941909320c24b6c3c5855322924ccc3f487ed1aa61f9434587e71b064f4415682af249e4a9492085011f2944ee5a78b6325da4c846e294e92ab60c3418e8bd7227553a6a7490449b071f1c25a87e50d161cec70294a322ce1004899866d2a9a43ec3a4955b1b063634958846d20414a0e3f48d531eaa06e49418f031b4a3b9c6ed849922293b9e3f291371dce1fa494187ed03723c0c1918f551aa612d439d863b1c871f9c11882ad0f16154c175920522924e5c8848e431e6e3704899900f0cda5534383874927863b2430291f125613b9e3f681b925063c0c19187e9012a1f946a9863b1dcd4a0e941909303723d543f68d530fca1fa43f382eb226e481c732932b24823c042bd8f6917ae465c71f80351eea370490a8f152aca1d4c8444f69a1261fa47808781182a44dc4b289d90aee27bca598b5b14d2537471481b11b02523c6708d9121962c1ca6f94e72a8a2d1c80a90bf144e28f43e38b8525ee33648858b4e9eeb029c269852d2805465e1868ef29e03424c6a987e50fd24a0c9038e6524824cac89b8f550f16154c25a868b0e7635e431d8f0127a2465a780c7e50fd24a0c9038d530e76154c25a932b0f1644dc6bc8f0117ae424c73292410fda2d1c7e58f751ed243b47b88e869e03424c6a98e6524824cac7aa87c70fda12d434587e705d63b649e8863b232f48142808f949db31f9c20081b11eaa404c75392fd1c9a35ac8998ed9232d481e5ad909314d244dc4b294dd13b238a40d88d81291e33846c890cb160e537ca739545168e405485f8a27147a1fa43e38b85240e2f5c97b8f010aee27bca59910b169e33643c08c149e031f948499137168e481c5eb92db03723d543f4878b0aa61a2c3f38d532a964ccc8a48f0122ca4f4471f8d9f0a023e528b2d0932a96481c5eb92db25063d543c585531aa612d43f287e90d161f9c1758b47226e45947b48fdf09be1b149968fb30efe1de47928d8525c5)) (q (ReplayFast.packedGroup 6 0x4b6c99991f126a63c546af50efa1264a0c7f892a5040a08441048d53096a1f9c3f48733226e1fb41e4830d080243bcaad8fb7081e45fc36185ed2372372ca748e0d1b4e3fdc8fd836724013fc63f387ed25061fa484991371d2e1fac09387db0f16381409b813f0fc64ab4781906125fe14049994e978fce0c34200950ca2cf1fac0fa87db22ce53a4899933919965532941d2830fc54e9e901952d274d47ee3f387ed061a10048fd8ff5292a383474b8f051fe14a0e0dc87ed226e06ec75687e72412354a78ccbd7232544de89b87e2a3934f7497791c8a27f427489f52bd97de43343f68cd921322f5c95e8e30a26f44dc9048d52a7c330345b1909d25de38c45f093e09edb1ad43fd8f6d0f725252667cd291b393d665f787ed16b640548ad93211b8a2d3c5b18f58a26f424c89b87e1041206c466787db024e109c9524ccfa12644dc3f081b10412333c09384272549333e89b87e10fda06c43f487e7199e1fac18684270f8e563a667c78b0aa6424c89b87e1036208243f6924d082a1fa43f384270f8e4a94ac7949f199604fc09d830d199e38fc83095a11e324ccc8a4954d248a14048b45137884e1fb46a984b50fca1fa434587e7226e1cec84992830fb6049c0fa9521168e424c534913712ca537494187db03ea46c44ed8e291b02523c998946721963adc51e87e7271200fc093919f170a1fb47c487e905d62c1c3f28b5b23e606e40dd9015144e42fc7578c1526564cdc04a911f1c7e27bca598ea927a649d45a78b6325da4c846e2954f0fb61fb43f387c719b22f5c7f68ea708263f82aa7c7eb2a4e553ca9f919ca6574a0c3ed803f03ea049c3f687e90fce0bac89b87e51aa64cac7ba80792882354c3f487e5226e1f9c175909325061f6c0fa803f024e4cac7ba8dc1242a45ec92087ed037206ec7578c1516b62d1c534896529ba46c44ed8e291b02523c998946721963adc58391f3202a42fc5138a3d233e2e147c4868b0f8e4c246f78d5321261f6c09381f5265645ec01f87ed0fce0bac18691af27f23fb476c833302e20f947f94def93de2f5ca5992f71bde3362a20c7eb2a4e553c8ce55219bb207ac99b80950126548470c924121ea1fac8f7955b0f8e457c75893531c9a53a489986c50d8e4ac4a20866d1b1a3c5470286ed1c8e362c38087892aa54c263f2873b23a619bc69e52838fda1fa43f391370fca424c94187eb2612049c9c787eb061a1f9c1d38f6b029e41cc11e8401262a524c96b9389007e049c3f287e905d644dc7aa912f266e077404a911f1c7e559c95c8ea6a25f0da484981f5024e354c3f287c5096a1a2c39d917b265644bc7ba8db11b82134c95b863b2442471c76890472aa6452a9c7d5211bb14c263f692830fd60c346a984b50fd21f9c89b87e50e76424c984955b22be54849c78ef30afe4d942bd8ecf26a64ac48fe92b2a71f354c25a87e50fd21f9c3f692830fd60c34984955b22be0bac89b873b2126418496d81f31de64e3c9528ecf042249049a98d6b23164f44a7492b31f5644ac81d91fca3171f9c3f5830d2ab61004a51953f20261b0c8c59494a573502c95c514ba8b2452aa90cd53096a0c34aad915f0e76424c99b80952a42368ca4f8e19248247bc9a992b129d1548618684011c7e5432779c7ed0fd21f9c09b813b0f8e46d2984d13712ca53744ec8e29291e1fb494187eb0fce10047498bd9170a2fbc7c487e905d62d1c5838b5b1aa6424c53481b1037206ec6708d9129be28f46c08a272196539caa29015217e4bdc8649309168e38a4a6e948f19c2364458390151eaa1fb41868e9317de1f945ad85771b7e3bcc4f7939507d252cc60a90991c62426c84b8c0d27ba4c848ad90a716de2dc49708b630e1a2d3c9b88fb0a6134c2404a8f031c7e0274a90530997de1fb494187eb1d262f645c28b5b0fca424c534913712ca53744ec8e2903623604a478ce11b22432c58394df29ce55145a39015217e4bdc86481bb03720c349849395182a443c1f490991c62426c84b8c0d27ba4c848ad90a716de2dc49708b630e1a2d3c9d4945d16222bcc57d510fa5064c2488787eb212606e43f287e91aa6367c92090eb1cc9443e3f687eb21260c3488787e5226e06c47aa87e70802354c25a87e905d61cec97e953f202636bc3f5925f1b821f9c175901308024bf40dc8f550fda0c3411e87e50d164b6c0e890eb014255d46668cbb198d36be732932b042235ac8c586f10d863b62984cbef0fda4a0c3f58e9317b22e145ad909314d244dc4b294dd13b238a40d88d81291e33846c890cb160e537ca739545168e405485f92f7219206ec0dc8f550fce10046a987e905d604f409d81d5249e305471f8da52a42370490a930920ce1f92984cd990a8e559c3f382eb0fd6404c3f6830d047a10047498bd917de1f943e284b516b642647538fef1c62104c84d9097181a4f74990915b16e21c2c38282d7261236bc8a3863b272d4a0e3f68d53096a1fa43f387e521264a0c09381f52ada3d546ec81eb012a024c92090f526a6556c8af556da50600fc0fa81270f16154c3f68d53096a1f943f4868b0fce0bac89b873b2ada06e40dd8d830afe15ec2c685890b164ac489c9337012a3c0c87a8e3f1b4a1df43bb8ef31bb64f3c88a8fb31a2e3c948848d8522c649426c1cf89226e2594a6e9093250607d48d88a3d210e) (ReplayFast.packedGroup 6 0x424e3ec92eb2342424a889c45b22253d866018c0523423d82942d2851c81484612b92109ceb1fac1d38e74a657171c22e95849c271f74093959325f6384a8d8c13d224541865839060a61b15fc98653058fc228f47c49304aa43289c84053e18fda2fbc74990c927ba2d6c9f051c9969e2d8c8ad92552391490e24e9242a9b71f744f794da9f4b0e6c19b8fa4a8774244a1d5201a5c24bba8fdc4a922613fde85e8e9316a2513c92b90c9213238c484d9097181a4f7492a8b5b16c53e6657d8b1128ba2d3c7ac8f98a9d33f94a745291a1362d3c84b8e37252153a678a9036a8f3291c79951e58fb2300c60291a124061db48f28e1928dd3be64f787dd0fb248d466f4f199fe23c62a6dd19f29b54af671b8f95264237145f790e1290a4af2719c967147e25448488a271d521f847198e1aa11b32ac8a09202a6b725449ad4f3392a23ccc846535ba6b63be484653c1947e254471589652782422ca3c51b9a116291a6b1c4d31ac641ea7d4cfa90fb144c624e8525226133a696f92931b4256ba815c127041e41ec8154f8da4a63e327c0d3d31f0252926b6c20f249e078aab8d3592ae139ce3f487d91a464ac4a5a535ba11a3e847c089db26b541363f084ad0c3e4132821cb5b2b5d3a5e0938e96aae34bec107911ca53b3024871958d25393e369d58f8c9df325f44bd92df0a6a5182a3cca4728f1358687a958ea2cf1fb4a51840117ae33629eac9511c8228c452393ab15f62c44a2e8b4f25de438494993d4a8d33fc45eb50e1a1c251a271bce3725d93e565ad90bea22f1f643999116a7db4c8485e8dc521924fb297fd4992a093e3694d8f8c99bf25444b290b121813ea62938fa8a9731f840818209082a52e2651c9671c6945861b3839f22c1413e737904e9bc31f9412282551bc153de01e94f69c5338a45188951148e4eaca1c947f194535a66ea95aea9ff431c8544fd98fc60e6412b8239052e3f62ac3c29d2b0d54c653493d299eb2fbc5ec87eb16a22d8c976932127ba303467a91b717c24bbca9894fe9f9f3a343785429aa6a5264a144d3b92ce3d6a8abc9ed22ae1f72a5ec951297948364f687dd12a21f6c4ed9091241934de4a88d36ab0f00f4ac34d378fb2259469b50b192a242c2a56ccb52959487e86d94cf1f16487a96ed2dd1b3949063f486b50e3a4824a5087d9266e529a8bfd2ef25762f848f88bf7274e4394655904aa41b3aa49068f06a97b1f644b2923525cd4cce58387e528ce4ee480a9411275651fc91c5557a3de437a8abc7db13b23e84a6d53d5a5ce4f52705ce0b169d3e8e3ee87990aee4dd2756d3a723e13c1e4a88f071d5134de91a8f7c9e0f45dc71a8f071a6e3d22949d49922e254b276bd10512cd3e0e269864f1c5942ce5b78b7105ae0b7c85951ef95e63df29ffc7dd0fca4ffc3ec4dd997de4332651cf491c693fc674987eca71b51cc4b35445a5de53fc970944521bd45a63e387e89cf7156c73d4e41a1423902941d2830fde1f1c3f452459ba24cc2673cce70fd93a5e0c79175841e45d2830d4e72a89527e3f592cb0cbe4b62a29d42728a5382e93a87e2ab27083cac94dcf982a373aa03ce19280d479639c84d323c93d5e7ab8e0aa6b7489c9d54f1788460ffc78b4ded9bda38aa877cc15212d424e6a99124a26f30347b152c39b264b0a66dca3f1a32336cada550d88020c64a865283884e4a0a6a9c6470ca21fea941d2832412354a708c7eb0e8e3842941d2830fd21fb489b90930fce43bc3f0820926b61054a4f92a528024934781813f02761f6c83095a11c7e3a5c3f58e050aa6332c3c58d8b22923f4492292e3093a45a2877c7e90fce43bc9e88d532506424c15782ad249e4a9425a820f1c321ccc269938d296943be8778bd70fd63e2484992831fe24a941048a3d041e2594a6e90871c32354c25a8b85168e1f9c3f48733226e1fb41e48bef16b629a43e38a271946431c8cf8dd926624cdc04a809328ea519c8f78f8321ea27bc855955b1b263b5c518818f29aa480ca96933f1d6e42ec97b929317de1fb40ab814f19423ab47d18af1182a455a949c9db29663aa49e98afd282e4a4c60a95570fc5328e3f387ed25061fa487787eb0f8e289c7028bd721263fc4952820f12ca53741048e191aa612d45c28b470e6644dc1e48bef16b629a43ed89d91c52523c6c0933128ce154c3c58a3129aa4cfc75b8ca30d8a1b046ed8d792666079499b8095012651d4a5e8f8321ea556c8bf8ed70fc62bcc756929b1b4642fc95892f7248234ec8d38fcf169e35a40cf8b631f4e480c9769255274e43246af4ca38fb643bc3f5878b0aa61fa43e387ed250638148498ff1254a083c1048e191aa612d43f38733226e1f8c65192ad19be43bc5eb8b8516b62d1c8498a6925063fc49528209041e2594a6e89d91c52523c99894671b021f9c3f687e90fd61f1c5138a3129aa4cfc75b8af3253642fc97b8afb0fc61f6c3c585531c0a28f470c8d53096a3e2439992db25fe3e548b385eb1ac24ce4aad8ccb063a362c77c8c1519b22d3ca38924127ae55c49a989ef1d8e410c7394d618fd64bfc3c584b522fe5254acb8ff51ac236746b68d691af6376caa54cdf83ca4cdc0498f03297a43d46d18cdf2ab633a48bf8ff5256635b46b48d7b0bd6376c6cc8d3b1f9d357e9ee8c0d23e33d8c89f53338fb6376c3f5878b0aa6))) (q (q (ReplayFast.packedGroup 6 0x2d1485090c72662519c710933f1d6e1f9c7c28bef170a2d6cad751cb8fce1c7487c87ed061a3a4c5a28a6912a2428451390c70fbe4cc4a3389db1c56388451894d5267e3adc51e87db1f0a49047c48bef0fc641fc81595b716b627b44b390bb241a4f4c57e941722b6495c8648f5b23962d3c5b195569dd71f9c3ef8d410f6643e43f687eb061a44243ed87e3074e3bac5ec8d4d2676529c5348a2712a2276c7158a3129aa4284863933128ce28f43cc916909463dfc3f4871d0d161cbc7c18f55037606e48248c15242204c47288dad220e40bc72984692252351481991c10dca392a824c7e7168a353453489512142289c86387df267643e43ed94a72662519c4ed8e2b1c4228c4a6a933f1d6e28f43d987eb0fda0c3488487e3074e3bac7bf936922d22d6c3f38f850fda1fac7498bd917de2e14ad74f838e5e1f9c38e90f90fda0c347498b4514d225448508a27218e38ac710933f1d6e3e1492087df1f122fbc83f902b229e2d6c4f6918f1f0642ec8488ea912ce4f4c57e9417205a456c5a7925716c64324aab54eb9ee239da9b4ca6924821f7c7c48a27168a1f9c4a8941715fa328e9048ca327a5555e92a93dd181a47c48db8be12aae3ad26a0cb451a9a29a44a890a1144e431c3ef87e7267643e43ed94a72662519c4ed8e2b1c4228c4a6a933f1d6e28f43cc8f8522d249047c484a317de1fb46a08f5526d218742ad913529d63c3c6b890491c32193c3f58bd925b647346b791d112ce3a4caae8dc9241a04c49f38da527a6305481f8afd08de505c6cc92af170e410a9b4d0f91a9a1f7c3f3933b0fb6128c920936921f235346a081b903762d1453489512142289c86387df0fce4cec3ed94a72662519c4ed8e2b1c4228c4a6a933f1d6e28f48b492411f12128c3f687e3061a0e9c3f4871d1bf6391472a94d91e923e0c4b38e3527a62bf4a0b8b5b27da3bbc60a53eda7a62bf43f387ed1d263e145a28bef22b64fb45b18b4f15e63d729b4c7eb2a723f943f4871d255e1a2ca588e5526d236f4aa1508d96b64a6c85e8bef1f324234ad74eef8262408a6a0c7e71a9a4cec87c87db294e1f7c920911d1c32083c6a0855b29ae17ac77787eb0fce49043ef87db1a9a4cec88e8e19041e35042ad90f9294e535c2f58eef17b229a4513895113b638ac51894d5168a4284863933128ce3e244f69091147a45dc75493d315fa505c710933f1d6e45a42518b5b26ce305409893bb25921e046b78df8a6cf1f9c3f68e931f0a2fbc5c295ae9ddf1e64a9c8eee9a8335343ed87e7267644741078e190fbe1e6492084a31a8235343ed87e72676447410789ed14d243e4a53916924821fa487c87ed061a3a4c4ed895121222d148508a27218e1f7c99894671c56388451894d5267e3adc51e87db0fce3e147c484a317de1f8c38e868b0e5e39149448e55267a3aa49e98afd282e40b45a7944f16b62d8c9f68c15242204c49b391269a831faca9c8fe50fd21c7495794b11caa36f46a05367a77647029f6c7e71f0a2e149f6502d92a2424475493d315e63d726a6c7c90fd1409637b872b0e4640926a4cd491a993e665ad93b92822456c9908dc51f31490692087dea6774cec3f4868b2b79490687c92410fca49dc213902ca84318ec38e9420a4ef1f8410587ed0fba49dc8e78e4f026e3fe2816c7e72412259c3f4871d0d6a2e149208a271f0a40b45a2936725a21ecc9a49289267a32bc5ad8b090fc61f947c58a6912a24284a7f8af3217242d475b90bb218e3464a3387e1041628fc87c87ed280a4b4ca8b932513da390460a8a31148e3ccca914caf8fb618ec2bb878b28414b469b387e72412259c3f4871d0d6a2e1492087e512a2428451394ff218e128c7c287e121f240b40d88a690fda105451f8b450fd62f6418692d11c924a246fd8e45267a32bca338b5b215639fc75b8e290fda3a4c51f87e121f22fbc3f18951280a501ca8b8c1513da3904ad78a3128f24052714c7db13b218ec2bb94211de238a48d38b4f15e643e43f6830d1d261f8c3f28f8b16122fbc4a8909516c63054977952f04ae4c2c5f08cc5284e27b47ab5241a1f2109c4a890a1144e431c3f387e121f240b40d8820b14d21fb420a8a3f0fd22e1490491690d6a1c74397868b12ce1f143e194a12482507c99b87db13b236fca958e2b24925454a3390cf0fc240b410590f903624cdc3ed952b1b7e1f9c38e86b509461fb420a8e4f249a04ecaa390f51b4a3924a58902925123c8c76686fb0dee39546c39149228e344c22e8edf204d433e3ee8b5b13b21f9c2518f85168a43e45f787ed219e1fac5ec8e93061a3924a108e450eea38a460a8af31a09409e29b9026a05b1f243f450cf8fb61f9c3c587b32841548e8d38f58a7074e0c8d19522a77f2c1c9df87e4a5333eec88b9299219d40ce37086e32065501e1859210a77f4efc8f7532b8c764caa87cc7ef0f8e1fa2a10c7e7094637dca108e54a497492c8915325a64a4842972c7db0c76384497290f925b139ee6018c0523421db4a914e2d8fba134c3278471220a38b4acb8ff51b3a1a5c73d4dd788d6375a862c7dd07924314a038f4ca6974d2c8164d198fc225448508d19277a52649424caf947e1f84ada93bd195e509a986c7db0c764c3297fd2df25fd4ef651f895121423464ada93bd1b8545d63ee819f22e9553e9ba93611b39) (ReplayFast.packedGroup 6 0x4c343c58efb26923c5494493531b3247d46674d65a8ae1f9c3ef8d471f0a2d6c3f18eeb0fca3e2c5849241168a43e45f787ed12a242846b28a6925b630545c290290fce48244b387e90d6a1c745c287e30fda43e477587e51a8e359496d8c15280a29a43ef8f8516b62d145f7895121420f2402a8127041e4b4c51390f5218e53fc7fc8d6521f2351c10792d3024e1f9c3f486b50e3a1f8c77587e5280a1f7c25192410fda1ecca068eff26924f2c83d94a1037237248388e6f1f853fe63f58bd91d264b5c7fc8e6f1b2e4cc47e182451bc2519c8388ce71c7a42ac73f94a125be3adc6b192852b5e537c80a50298fba27b4720948f20521f9c90489670fd24abc35a871d170a128c7c28b4512a21ecca068eff1fca4d249448af3262e1bec37b87c30f8a52c499e911313b6371c4be897b22e23d2429e91330aa2156ca5f902aa0531fac5ec8e93144e46347109467216a3adcad7941115e64ee2815d4d32019371e5ad90a1215242e485a8eb72176422ca8193eb28ce3e626b2c7c90fd13bee3f387b31df53ab66068eaca98f2fbc5f18bf7181e531c8f84d47884e43e2933c45708c2499a707c7dd0aee153c95a85c31c3244746f252dda5ba1f9aa1dc95128754b6e18e9210a81b1f9c3d986bb28193bae87c84271dd54d6e513895113b638ac51887db26b61f7a8e4cbef0fda1fac7498bd912a242848638e41231a519c710933f1d6e42ec97b90c921f20c343f192ff280a4b9c583901527a649d48e45161876e0a9c8b0507ba0f6429496d871d0fbe128c9648e0f1a8e3592775c7e71dd61ad43f44eeb92a2428451390c71dd61f744f78ded231a45a49208b450fce43e43f687e31b8e334c3f5830d0fd21f243458a6926763884a33902b13b240a47aa81b1037606e4a6f8a3d267e3adc7c391dd18293e1e3f387df094618ec7c387c914d21fb466987eb1d262f647c28f89144e2d145f7895116b63a647a48b85241256bc4b394171c6a5382814ceeb13de25446e387e90fce1f24345933b2056276484890a1144e431c3ee8ded231a29a4a338e210fda490466987eb1d262f643ef8a311f0a45a47c48b4517de455460a8b5b2052468ca578af3170a3e32814c7ed0fce1fa43e48eeb0fba4cec10781e321f249046e38cd30fd60c3409f868b20561cbc38e87df0c76128c81491090f5a41fc8a78d2f08ba40946a487c51e264dac29b9146a0531f9c3e4871d0fbe18ec25192c920521f0c72a854708ba344c6a491c11a8e3c4c9b594b10f0e14dc82e9268a3bb0e6472891dca0571f7410792410fbe4abc3f3871d21f21fb466987eb061a18ec25187e3074e40ac77481271eaa05740aa8ec3009a37246d2823325d24b249f285472961371e77587dd0fce1f7c25192410fb61fa438e868b20563d5499d820f239a371c87c87e90d161f9c3e487db1dd61f7438e902b23e62d144a890a1144e431c4f78ded231a49043ef8f891462467c4ed9091295e524453481b1147a3aa49e98afd282e53fc855933f1d6e4cec10791cd0fda06e40dd8f8522d22fbc3f18e93061a405c60a8d710f662f645c28b5b2b5d35c687c81b903761fb43f1830d202e30540d88a3d1eaa1f9c38e919f1f0a1f7c7c484a3144e2fbc4a892c91ae247a47228e550eaa3d246a3902d17b2134c7fb896723dd371e3f595390f66371c66e8d0f2962351a775c7e71dd61ad43f44eeb9dd635343f387df094649046a0863b1eaa3e1c2bb87990fd21c74957872f253e3d0c729902f1f0e1f7c74c912122663b1c8be90469a9b353487c87ed0fce49046a08cd30fd60c342bb87df0c764cec2518d87221241fc7c78c1522aa3e8c3f4872f253e453c7c38d5926a618248af4f8f968a353453489512142289c8638eeb23224634a338e2114621f7c87c87ed0fce49046a08cd30fd60c346c38e49082a535499f8eb722d22d6c7498bd91f0a2fbc579929b170a56ba7a1c63b1e8611a48e08d470a8e49a4a584d878fce49046a087df0c761e6425192c90a9a151c3f4863b0fce128c38e92af253e4a2472a8d991b0e11a49344eeb8fce3bac35a87e89dd71f8c3f690f90fce49046a08cd30fd60c34775910925fe25448508a27218e1f7c6a6933b294e4cc4a7f8a6928ce42ac7d0863b09462d147c78f55037606e47c387e90e3a370ca6f933f1d6e4e4c60a8131272a39446d68fa3220e3bd29c9d0f90fce353453489512142289c86387df2676529c9989467168a40543f38f8522d235049208cd30fda1fac7498bd917de2e145ad95ae9b8725446e1920912cd3e3e77591090fce353499d90f90fda49046a08cd30fd60c342bb911d20fe386410795611ab2453c39787e89dd71f9c77586b50fd13bae6a092410fbe18ec3f384a32592164c2a3854d0f323bac7aa8f8f0fd21c74957929f1c8a361c6cc939324d13bae3ef8d41248218ec3f384a3259215346a6933b0aee447470c820f2ac2395438e87e89a831f9c6a086b50fd135066a68a6912a2428451390c70fbe1f9c99d90f90fb6529c998946713b638ac51894d5147a1e648b484a324821fb43f18d4122121ecc3f58bd9061a3bac2ad91770fd24abc34592ff23964da47aa81bb037244d4aab8c15242204c47288dad2aba08cc96d8dc9260e367c8e294eb1b31555e87c87db294e1f7c5348a2712a2276c7158a3129aa1fb43f58e9317b2)) (q (ReplayFast.packedGroup 6 0x2fbc97b8cd9169e3d749e98ea92a6a4a1c90c55a5a2aa27b44a88e4f21f2515c6b28e1328ea4e443ef92af194e276c8488a6921423904a4794a72662519c6c08a271462535499f8af315f656c4aa2872f182a28f49698e191f122c1c588948125ea3e545c28ca1168e2d3c95e87c30f8a3d645b78b710e161c1438695a523c6259c9aa4f61a50e3aa47b04f4fa1f2359470987df170a328497b8b47169e3362709c7c90fd154de81b8d991b3a12b48af51559c9e1e646b2945721f21fb41079155041e393c6b2945725a61f243f451558fb61e2c2bb87df261a18ec2a991550f921fa28aad4752722078c8aa813b026e1e1471f87471e2a528c9a99536a5a751d488e4e4f9aca515c87c87ed0fba5664727959914d21f7c3ee8951214227bc6f68d6528ae43e43f687e325a61f6c4ec863b2122384c7aa81b1037606e4a1194df1e9e360499f8b471d6e53ec18e813d1ca24e548fa92ad00aa372495193af0f0248128facbd70fba04f43f683bd261a1fa49578f150e5e1f6c31d8f551e9e2d1c0d88a3d144e490c3c5868b170a083c58390151f2a4bdc5ad91f51b4a1b0433791031b921de43c0804d1a8a53d28fac7db0aa61e2c31d930d17de1fb46ed91f5195237949158b4f22ea432471b8b6326424e9c6af54fb8fbe4b4c98687e90fc643e4a2b8e130fba1f6c31d8f55255e3c5492181b90376154c3c5868b041e1fb4a7d92ad00aa39bc6e4924f25f63b0c760931b0d82440c9d78fcd0bca546aa7dcc150fbe1fa487c8d652b322e147c489ef12a24b4c4ec90911c261f748508ded2846537c3ed863b1eaa3d3c5a38a690362360499f8eb7255e289c5188a3d24864c3458390151f2a4ceca7d8cab228254b46e94e4f8fc2393cad681b11ac20c8c04c9546a3b34c3478a87db0c76490c2a9878b23b255347e892d91b3a4b8c337877b1a894cee9868f150fb61e2c31d933b1b3153ee78a868b0d82440ca7d8af319523aa45a793d3285e4af2760cf150f1636646ed8ec10f0a372c7e94e138fbe4b4c3ed863b261a1fa4acc87dd041e3594a2b90f90fda1f8c9578f152a26564c7098c1522aa02646d191b51c7e4bec7028da52b064222709d59914d2254485087dd13de37b4a4787ed21f2515c6b287df25a64c343f492af1e2a544c513918d28ce1f6c6698b471c4228c44ec90910f1618ec5c2820f160e432c75b8e1303c602646b094d5202a3e548b98d2d0bd24cea8b9d59914d2254485087dd13de37b4a4787ed21f2515c6b287df25a64c343f492af1e2a544c513918d28ce388486587db19a62d1c75b8a31041e2e145838e1303c602646b094d5202a3e5487a955b147a1cbc4ec90911f1236649588ca91ba619bc7fa8b4f25c24a4c8b98967257a4dc48f74da38fd21a2c6d1923d1b323dc43bc8e76ab271f7410792ad249e078cac992faa67734a48fa8fa71ba5384e3ed85530f1618ec3f6813f027604dc6f291491ac246d457987c30f8a5604a6a8bd72119544e3ed85530f1618ec1078c9f194a0abc04b91b51c0a078c844954d2a254b4e3ef8f89170a5664534895121421f744f78ded041e3594a2b90f90fda1f8c09392d3144e384c99d81b10372537c51e8eaf182a4f2c04c804d1dd23b0c0aa89db19422d1c92053cb8fbe1fa44a887ed21f2515c6b29599170a3e243f187dd041e4b4c709933b03723abc60a92af14d242844f78ded291e289c8c694671c42432ca6f9061036228f47aa8b07024e3a5c3458dc91b4a4f2c5a39241202a276c7ca863b0f16376c8c48193031605540ab814f2b0a375481e8af31e2a36647cc8d29247146266ed878b1d863dc48c48f151b321e1476091871edd3286a9c93caa4832c1c4a890a10fba27bc6f6948f231a519ca738e21219641843f194db27a62bf493a93f11f2a3d645a78b6f16e24b8495e870d27522bcca1753cb8f661fa434595bd09464f2a99dc7e30fda43e4a2b87dd041e3594acc92d31c262c1c5348951214227bc6f6948f144e4634a338e211462049c9c48e970fbe2e1488e90a51fce02646b090f529aa3ac499f8413081e4cec7958b471d6e49043ee83bd1d5e32840a6927aa483305480a8f9524821f74ac68dd52b660edc7a6524195e63e62709d2ad1c25544e7e8813f2a25374e51e94d519523d62674cf9516b62fbc3f1895125ee33645a7927527a63aa4674908ea2cf2fbc57e927527e23e54ad792f71f0a45e48b350b9a1721f245344fff8fd608f420083a726a2501471f4fd59baa47fc6df8fd4a3ff1fac31d92e12a5a3c1422e930299cb1f9495687dd1d2e384c107812707920154157809720163f546728e631c7a08dc12191ff031a3ffc7ed82f71ba551b60f8946ca6ab1f8c4a892e125264ea49aa4d65884e43e28c4c4d92311515ea2b8951214235944ec8e2b291e42a43ef87db24823e243f38d471f0a2d6c7758b4517de1fb43f48b852412259caca8a691df61fac5ec8e9326161f744f68fa1212250ec9f59467215639fc75b90bb25ee432451394af275640548ad932127ba30348f891b717c24bbc5b191a7169d4c2e87c87ed24821f7c6b287e91df61fac1868bd92b2a29a45c2895121422764715948f1a8e2d6c3f18eeb0fca3e2c5848bef261630545138e930fce3e145a2918d1c42519c85a8eb72b5e504457993b89df74abc3f386b50e3a1f6c31d84a30f66) (q (ReplayFast.packedGroup 6 0x2764715948f21521f6c3c590f90fc6515c6b28e4f0fca2e143f487ed255a3e2c58495130aee3e843ef8f891fca1f24957930d0c76154c6fb932b256229a4a3a949715e637947d394e9217217242e291bd216a12b424e8f5f055e35b45ad89ed2122511c9f594672772436c85d8a2719a64224a578b470f561ebc9d58f991cb6305418e87c52ab63f3a731cf150fb6154c31d92fb0f161f8c3ee820f0792493ca7e8e631bd64ebc6e58fcd1cce17942ee8ce29ebf381496453df8fca300c901834727bd544e67290f90fc6515c6b28e4f0fca1fa43f687dd0fbe4abc9868f152b3a544cac94ce5a1f21f8ca2b8d651c9e1f945c287e90fda4ab47c58b0912a242849c490b7280a4b6c60a8ce50fbe1f2453494751ebe4b4c107820704263904a478d81289642d4a338a2714625354a73921f22aa0abc71f92cd21ea4294758840f244a4fd44ed8cd302c605740aa8b47203640541a783591f2a36cc3fc958d234e3d629facd650fc61fb487c94571c9e1f9485b940522aa0abc87a955b255a4b3471f93f519ca1fa43ef87c928ea2d6c5348f5f12a24b4c1078e41144e28c4a6a8f8b161242846c090b5291e512ca3394e7243e27b451e8f8925b630545c2909127223ac43f487c928ea4eec87c88510fda1f8c3f28a2714d23e245c28f8b17de3e1490484a30f660ae44b392c91e0e41cc9e9901b243a0d3c8578c031bfa56ba9c8cb47202a3e548d38f59169e557c6ea92bd0ab64e44a1451558fda43e4a2b8d651c9e1f943f190b7280a33943f487df0f9251d453492ad1ebe2544969820f1c82289c51894d51f162c248508d81216a523ca25946729ce487c4f68a3d1f124b6c60a8b85294638142008bd722aa515c87c87ed1aca1f8c72787e5216e528c2008bd70fbe3814a028ce50fd21f24a3a8a69255a3d7c4a892d3041e39045138a3129aa3e2c58490a11b0242d4a47944b28ce539c90f89ed147a3e2496d8c15170a54d44ed8fa119a642245a38dc1093a40549918eed19d154d6a2b90f90fda35943f18e4f0fca42dca51840117ae2d6c58494e7041e27b496d8c15170a2fbc4a890912a6a083c4f689512122515c87c87ed1aca1f8c72787e5216e528c2008bd707f6084c1038ce525b630549c48b851612482416182c50582259c9918f07016202b49e9923f1e4e459aa9acb47202a3e5497b8cd9169e48749e98ea92a6a54cc6b45155a59a43d46cb90a52ab645544ed8fa119a642240ae8b47093a406c80a8ce91b964e428aac7ed21f24fd4a51840117ae2d6c58494e70fd21f245138a691f122e145f789512122455475887e90f9251d49dd90f90fda528c2008bd71c0a289c5348f89170a1f8c90484a312ce4b24783907327a6406ca9d9166a2ab2d1c80a8f9525ee33645a7921d27a63aa4a9a8d68a72356dc4b34d69a50e35a2672c7e5216e4e243ee8db919c9393e6b2945721f21fb472787992722393c8aa8f550fbe1fa4345927328ae393c87c91550fbe1f8c3f487c928ea1a2c0dc81bb0f321fb485b872f255e56d418e8e511cfa367c8e294eb1a7939f66e48e3f1cf956d64a890a121f2455451390c70fbe3e240d88a3d2b6a393c3f194570fd21f2453494670fda42dc5838af327724abca7f90ab21961a2c6b28c15194e276c8f9906115f62c4473c89ed2122520497a8f95170a32845a38b4f1eb24ecc95e52738fb64c343c585770c7637dc99592431b3a4abca7453918fc21054ad681b125f2332c191832525f64e4479887db294e1f243f453b396de2dc497093b29cf3254485090f922aa289c86387df1f1206c451e95b51c9e1f8ca2b87e90f9229a4a3387ed216e53fc85590cb0d164abc65391f320c23054579872f160e4e24a3a81b91eaa1e646b2820f024e39e48e69243170a32845a390151f2a47e45eb8401047a0c341d392731d4e38fc6cf8d3d29d219bc8fb8d4529ae3672753c7ed061a3a9c7f784131e563e64ac68dd522c256ca8fccafb1622423497b92e12b46336273ecda5046239f48fc51559c9e3594a2b90f90fda45543ef8e1328ea41d43f48e1314d2254485091551c82523c3ef8d6521f2515c7279475294e4cc4a338d810fc61fb45138a3129aa4cfc51e92d30426081c70c938927223f947c489ed0f322fbcaa2831d25b63ac4583906116b64ce420794e7255e3cac5798afb1622517497a8f95170a32845a38b4f1c6e2d8c9908dc526aa276c84892bb17ae3a4c864878128e64d7c4b38f0727aa4f4ca4294c7285e437c871929321e555167098a6912a242848aa8e41291e1f7c6b290f928ae393ca3a94a72662519c6c087e30fda289c51894d5267e28f49c88f8913da30549578af315f656c4aa28ca713b64244ad292ad280a2e146508b47202a3e5490c8e1314d2254485091551c82523c3ef8d6521f2515c7279475294e4cc4a338d810fc61fb45138a3129aa4cfc5798afb2b625514ad28ca1168e40547ca940513da4e449578ca713b6424460a8a3d1f123294157900b236a2f5c7a78f5d27a63aa49068ed728c1486696690f51b2e3ac49fa921917ae100411e83a720d603acadc50758fb61fa49c88fe5255e329c83a9354a5772d8c5f793dd219a4aec8f8929d285e4f4c5f787ed1ec230245fb8ea917c254d4a999216a53b2fbc3f690e121be2f84a638bf725394d563cc8fa3253e383c78a9536a433) (ReplayFast.packedGroup 6 0x536471f8b47239133d63f687eb1d262f645f795af19ea2dbc5b892e128c247ba74bd0b70fc94416345872f220a193c8f154618e1a51826f6d27525e933c6a2b8d650fda393c3f590f9061a33c44a890a10fba27bc6f6948f2152358ca2b8d650fda393c3f58b5b21f20c3474987e3047a10043ef8bd917de3384a1190ab1d2e18ec0dd81b9041e477460a91df0fc61fb46b28e4f0fd643e418687dd1ac606ec0dc91dd182a515c3ef87e9255e27bc4a88e97214237b4a478ce12152508c8558b5b1d2608f42008bd917de470c6df857d0afe15ec6ed94df25623694337933f25f654049e3904f170a3f543be95650d962d1c75b95af2686505a9e3d4571aca1fb472787eb0fc643e46b187e91d2e470c2bf857b25621f7c9578ddb0cde54043ee8951214227bc6f69423291e338485490ab0afa537c99f88830e5e0c3434581bb0372477460a93c70c763d545ad8e9317b22fbc8308b850f861f143be87772aca39dc6a28d890d9638245a38667202a4354ad78e072b023e9c9bd854d1ef24ada8efc7e5161239fc7c592ad079201547378dc925f6493c6f58ec3170a477c8038fd5275e36e42be94df29ce4d0c86d9471215e56ba6dcc1bb0fca4ab4927805503724bec6e48e6f200e2e146dc83c91f162c243f5830d23ba30545ad8e93047a10045ec930306a23f6c7e282f704d2099c57993a32772379c86d819b2b5e466485781d929be469a678d5ad0fc1470e3f190f928ae358c3f487dd1aca393c3f587ed061a06ec0dc91dd182a289cad68a3d041e27bc4a88e97278e27643ef863b214237b4a478f8919c242a4a1190ab16b63a4c11e840117b22fbc8e18f8b255a0f2402a8e6f1b924bec927904f19e22e148038ec31faa4ebc981953d06d63dfcacc8a6929be4cfc9a195b1299e56bc4a89091202a4bd45a3945d1d3248247b289671d523d6c9388afca3871f8c3f68d651c9e1fac87c830d0fba358c0dd81b923ba305451394572b5a28f43f489ef12a23a5c9e389d921221f7c31d90a11bda523c7c48ce12152508c8558f55160e432c8e187c90fd1470e5c28a6929be4184a7392b9202a4bd45a392751d324824a0493d312ce3d24860534395e62bea95cc7df0fda1fac5ad8e930fc62f645f78f952b5e4bdc5b78b7125c2432416d870d24de4ea475493d315e632a4a178cf4a78f393c3ee8d6321f21fb43f5830d28ae1f8c11e84011aca0e9ca4993a326a2052c0a781bb041e4f1c0268e3f25724d0a74bd45721f21f8c3ed8d630fda42dca2b90f91c9e1fac20087e3047a1f6c1d393510fda289c3ee8951214227bc6f68d630fbe3e24a11948f19c242a485591f3267e0c3473a949313b635945ad8e9317b22fbc583906129ce56b40dd87e91d2e28f480b91c3170a536c60a95af25ea49d43e495309ac7515c6b287ed1c9e1fac5ad90f9061a3a4c3f184010fbe2f645f789512142528cac782af055a1f8451e87e9170a3e246b187c914d251d46b689ed1c82523ca258d8128ce4a7c7c58fff24961f6c4ec8c151f424244a2394d5267e398458494e721b6289c8ab93d3243a42bc7ca92f7219251ec67a4e619c9e1fac6b2945721f21fb418687e90fbe563c3f08d630f9229a44a890a10802528c15682af28ea35b4720948f2896519c6c087e3253e3ffc3ed8fa113da2764848944729aa4cfc31d8577249630547c48b85147a2d6c7498bd917de1e647d187c5144e455c9e98afd2b62533c7308afd2b624bd45798f5c9cc356bc5b78b711f4e1c2c38292b51cc237da94fcd651c9e1faca2b90f90fda0c343f487df2b1e1f846b187c90802528c15682af28ea35b4758933927a21f8c3f2868b0f324a7ca2b8d650fda393c3f590f9061a3ac499c840129464f443f487e50d161cbc6b1879922a2563c3ef895121421f843e48a69055a0abca3a8d6d1c823604a47944b28ce432c58389ed1f122e142098a3d16b63a4c3f1823d17b22fbca939389074e4c54a4992cd28da289ca1e8d2b27464d441a590a514625634777815d29aa30544ed906129ce56bc8488fb125e94a7e3ed929f1f4615dc31d8d5b26c237dc1b792c49ab71f9439791510fc2356c6ce866f26a641326b1d45721f21fb472787eb1aca1004a5182af0fc6358cace95929ac7393ca2b8d650fda1fac87c830d0802528cac787dd0fd20abc156924f1ac6083c4a890a113de37b4a47944b170a28f474987df17b22fbc3f187e5160e1a2cacc95bd14d255c40f18b4715e63604a3387db13b24bec51390cb212249945188eb7148e53549998ca91f2a2d3c97b8e3721924c849ee93e1181a375489f8047212e48f460a4e4f9aca515c87c8bef0fda254485087e31c9e1f945848f8b255a1fa45c28ce50fc249dc20a820b2b5a06c497c8ccb061a0c9460a8bd725f61f7cab494570fda43e43f18e4f0fca4ab46b28ce50fc256b419292fb0fd21f24a5355698fb627648c8878b2ad23e84a9585532656523c9248af3276a37dc6f28fa7215242e48c385ab216a27b4848901f2772436c71985530fc256b418681b1082a332c10582af230601fca518e051b8255347f191bc9c6739bc9ef8b5b2b5e42bca0891a7168e48247194ce5a1f21f8ca2b8e4f0fca1fa43f692ad19ca1f6c3c595131eaa06ec0dc8dc90fbe367c02792af0c76490c73185771bee525c91d94e91b39544e4a890a119ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9a787c42721f14ec6a2b87d909a61f9439c8fa912a242844b29235250a523c4f7908f1dc24fac3ee8c15160e42a487c87e327623d5441f81b11b221f7c5138a3d2156432c7c48a4719be52dc8308f0f168e40543e48a6927a649d45a791fb28ae1f6426987e50e723ea49d88f5521f2305441f81b1147a2c1c4a890a112ca48d4942948f13de423c77093eb1b22291c3ef8f89144e1f7466f94b7215242ac86590611e1e2d1c80a87e30f9229a49e99275169e3e548cf92bd23de276c31d9243170a3d64579939ea57b2e1495e51fb8fb627645c293bf257947863ef87d925d648ac8f091fb2486191c3208e8c9e1f1f7c35a87b31e1e394c71c91fb245d4ec69d889512142515c4b287d9246a4a14a4789ef211e3b849f58c15160e1f9487c87ed0fc61f7c7c484b5255e47e451387c914d252bca338e210fb6276498690cb19a6489c5a393ab1d6e40547ca8b8515e642345eb830d2b5a556c8af9353267552be3f690f928ae1f943ef91f90f9229a451387d9096a3e249d8868b0e72134c4a890a112ca48d4942948f13de423c77093eb0fba305458390a90fc6467c09394af1ea242ac8658d65168e3adc9d590151f2a33649e88b8520022bcc8468bd7061a4d648da90f72b5a556c6cf8cbf22be3b3c9a992b299b32544850945712ca1f6491a9285291e27bc8478ee127d642a43ee919f0fbe289ca578f512156432c3f293b123f235945a38eb71f121fb487c87c914d24eac80a8f95255e12d43e284d30e723ea460a94a31c0a100466c89db20ce1e2c84487c30c76154c78a8d8b1fa212746ce91630ec61da49a991eb22be182ca014cd9a1f21fb4a51840117ae2544a2b89650fb248d494289ef211e3b84a578a6927562c1c3f1907d24ea2d3c71b9257170a33626b2d4570fb2134c34595bca3f3109c87c53b1a8ae1f6426987e50d1656f43f35457a2d2515a846d29b211a4ec48fc5457a8ae43e43f68d651c9e1fac1868eef19e2358ca2b8d650fda393c3f58b5b21f20c3474987e3047a10043ef8bd917de25448508f891d2e56b40dd81b90fd228f451387c9210e431c534933128ce42ac72094570fda43e472787eb061a3594ad687df12a242846b18a27218e4cc47c48a3d210e33c43f187e90f9229a4a3390ab28ea06e40dd8e970c763e847aa823d08024bfc4ec919129be4cfc95c92ad1b922e14a6794fd0f321f7c31d857721f21fb43f5830d0fc608f420093af1daa50ac9818f051b523ba45a38af3253553f6a7e89ed22ae4f4c57e95b1282e4fc45a394351d3250249048f491a75533e3f187ed0fd6492c60a8e6f0f321f7c3e48a690c7615dc7c48b5b21f20c347498bd917de2544a6787df0c762d6c87c87ed0fd60c347498bd917de4ebc76a942b260647fc78295af1b523adc7748b46a99f53f48ab8fa327a62bf4ad894cf2b5e47fc7d3829d1eed4ae687c8e4f0fbe33c43f194571ac61fa43e4895125fe4644a6f89d91aca1fb43f5872f0f3229a418695ad2142289c863933128ce28f474b863b1f4215dc7c48f55160e539c95c901525ea2d1c93a8e9909461ad438e940927a63d247a18ea91c46394c8908d9d2262259a95cce4f0fbe33c43f190f928ae358c3f487c914d21fb43f5830d1aca56b44a890a1144e431c998946725fe4644a6f8f89147a421c855933f20c22c1c4ec92af037206ec74b8fa116b63a4c11e840117b22fbc7ca92b926da39441cc91dd279a27b48828af306d60dbc8488967198a4d84654950b2472557c5a8908522b62d8c75a925724aa52145f08e1d181a428a95cce4f0fbe33c43f190f928ae358c3f487c914d21fb43f5830d1aca56b44a890a1144e431c998946725fe4644a6f8f89147a421c855933f20c22c1c4ec8e970aee2d6c749823d08022f645f78c15170a56bc95c929323fe388c6d3896729a23e9a720c7e5161239fc7c592ad216e492c7378dc923222e1460a94df29ce436c72095af234e42ba777d5ad0fc139063ef863b0aee1f8c5b78b7123fe1c343838da7053a3b546ce8f779bee3bc47bb4ee99d32128c38e8f431b394bfea2b87ed21f2393c3f5830d1aca56b43ef89512142358c51390c726623e2451e908719e21f8c3f487c914d2519c8559475255e06e40dd8e9716b63a4c11e840117b22fbc97f83a7292639d485b93a306de2c1c865815d26c22e14774955f1c824414a6f896720c2539c97390bb27a64bdc93a92f52b5e456c60a93211dde4f84a1291789d2f358ca2b90f90fda1f8c3ed8e971c9e1f7c7c48951214243e46b189db1c56508ca2b87ed0fc61f6c51391f319e235943f5830d2b5a1fa485b8a3d255e1f245838a6929ce3c1c6b190f923e6393c3ef8f8912a242844ed8e2b28461f8c3f694570fb642dc58394e719e21fa43e48a69291e338451394ff21564cfc83087eb061a3594ad68a3d03760e9c9d19073047a1004a49836f26a239d497f8b5b1d262f645f791dd170a3054651855b0c3a50b2651d55f2b5e405497a8b47194649d2783c9ed212244144b38f0719ea4f4c6f64cf597de1fb472787eb1d262f643f190f928ae35943ed830d047a10041d393511ac606ec6789475170a254485089db1c56508c8f9948f19c2289ca7f90ab267e42dc8308f9525ee43244f6909114d22c1cad68a3d27124bfc5ad8f0727a649d467a8c1502623bbc8c090b32816) (ReplayFast.packedGroup 6 0x467c0939079218a3d446ea90ab144e386c99f908112a24284a2b87d9246a2594942948f13b6422c8548e230fbe1f6c3ee919f13de41e47a890ab144e386c99f87e3211e134c3f683c9096a049c39990c51baa3e249048b47170a34c477e8f8b21f22fbc83e81b1037606e451e905b2a4246cc0ee95b11eb6504485e943f1c6e4c846e2946f17ae3a4c8648b5b270d41f64a890a128ae1f6491a8965250a523c4ed908b2152388c3ef87db0fba467c4f790791ea242ac5138e1b267e1f8c84784d30fda0f2425a81270e6643146ea9209168e2e146988efd21f22fbc83e82af27a252d4acf8b5b0e4243a47a38af32536456c9908dc525d6432484c8e31213642fc9ee8bd726b24f648da507d92a24284a2b87d9246a2594942948f13b6422c8548e230fbe1f6c3ee919f13de41e47a890ab144e386c99f87e3211e134c3f683c9096a049c39990c51baa48245a38b851a623bf47c590f917de528c20087c917ae29a483e95b1282246a497b8b5b22b63c6499091e5161142063f58bd91d260c345ad95ad1e8e28f497b90811c794a3ea1f909b1c6e4a3a71ed0c92b6238f29c3d09916c638c4977909b290a42faa37ce372642423c3f687dd0792049ca378efd17de4f7486690991c62426c85f93871b522d6c97652eb8fb2300c60292eb286646843b68d532af94b963ef849d24863d547af51e59f524f748f28dce9f6b1f9ca2b92090fb138f6a088da09bb34bdc8648dd89a631f9ca2b92090fb156a67a395b125ee50449004dcfa19a373a78cd5b12822456c9908dc5288650fc5b192ef290a433484c8f191c6142b68509285291e42a484590ad28ce494c7a38eb716de2dc4970929b0e1a56a26eac7dd0fb2557c6ea8d3128de38f470c852d1f69517e3ed878b09a6517c3d9855325c938f6970952d1c7a53da77ec42721f13c6684d90bf1e3243ba947d28f217d423e4a890a128ae1f6491a8965250a523c85490f917de1fb43f187e5160e423c18e8efd0fd22e1439c84d31f5234a4ad68a3d28961f7c5138f89225a52449d88b5b223e4abc3ee89ef1df20ef409e94b70d1648243e28b47202a3adc7438f55037606e4831901720461fac5eb91d90fb6478498692f710fa18ec3e48f15219229a49e994431b3234b43609037296a1e04899957f24c53a1e4a890a128ae1f6491a8965250a523c8548d290fda43e4847831d1dfa56b4a2587df1f1228f4513912d29224ec43f484d30fca447c3ee813d0fc648245a38b5b1df252dc80a8eb7244227bc95784b50e723ea45c28b0717de3ac4aad8413081e457c7438e190c9a29a49e9944320ce4d4c6d193bf0fda423ca2b87d90fd2134c3f2911f0fba04f487c831d1a521f8c3ef92af1dfa56b49108eb12ab612d48af8e871c322e145138f8916b627bc9048b4712a248d44b292852142523ca258a3d225a524477c94b7202a104c207864d160e29a49e9944320ce368c85493b11d6e42c49c48fe71d5e3cac64f943f236a38dc3f58bd726424bdc57992baa77f1f6c4ec8af3277e562c86f90e116c638dca72948524ba43346cc87eb2af246d2833ca6912a24284a2b87d9246a2594942948f2152512c51e912d29224ec475b8b070fca43e45f787e320ce1f6c4ed93891fce467c7959305287e437c8708b631c6e5394a42925d219a531c5798de29d0f1f943ec87c50d1612d439c84d31f52445c74394032b1211b429493531c9a35ac31091332aa619b479e4d29a1f210948474d999f121f94a2b87d90fb6419c4ec923512ca2fbc4a88f151b322bcc9df8d292b16437c8708fa716c638dca7290e3290a531a6bec7db0c761fac7af8e052ab6127424c8f1525964b646bd8d7d0dd53bf63f3945724121f62847c7e528ae532c8475201a19236868ad8dd9a1324c8471893dd217e426a976cb6325da4c849ee8dd9213238c484d90bf21de36849009192a533491c94c87d89eb7386c83e8afd1eb544163f291050fb93e7e78e94dd1f3d4276607909ca1df303c8774f63981e3d8aa61cc0d213942fe60690eea1cf2f8487355b195fa56c284ccc152131436e86d90bea827504c85f4eb79d6e42fa85dd0db21754faea0990baa17b504c85e508ba1164faaa23d44727d55066a0c94c2aa6f50645a853dba7b654da849d4332125553eaa787dca9d3525ca744fa59f4a1f6a6b0cd610fdd46d68da87eea1bb4a1486e4fd99fb23bf296dc42525b5490e92187de99bf337ca5e4f179e2e1fba66dccdb0fc15026a0487dea9df53bc3f450c1a1824b9a847d169211e1fa29d8d0ab21953b86a338e212195423e4a890a128ae25943ec9235250a523c4f7908f1dc24fac3ee8c150fca43e434593b10fd62f643ef8f891e1e47ec0d88d91144e28f466f906109a656f2830d0610f9229a2830c9512142515c4b287d9246a4a14a47908f1dc24fac85490ab2196291ca5b9061168e40547ca87ed1d262c1c5f787e327a649d45a78e3724ae432484c8e312136425c60693dd170a4c828fdd45712ca1f6491a895113de423c9d88f0f096a43e43f687eb061a3a4c3ef8bd90fca1ce48509285291e3b849f58c15160e42a45f787e316b647ec20095ad2ab6528ca888b8524124f4485590cb168e56643788eb715e629a4a6a901515f63e54ad78b1125ee2dbc97090c90e1a4ea484c945d252238c28fdd4570fb2134c3f2868b2b7a)) (q (ReplayFast.packedGroup 6 0x4bcc892546b8fbe1f64269946b08d61f6c32792af0c763f9478a8ee3253146c67118efd211e1fb43f187dd23621fac71187e31dfa1fb484787dd21f20c746989347147a46c45eb94570fb21ccc25a8951214248d44b29285291e4dfc4ec908b0fb627bc2698f8b21522fbc3c591b91eaa36443ef8a2719a642ac7c48e150c761f2466f8b47248629a4a6f93d323424cfcad88d072822504ca1f8e3724ae43245ad8b63170a4c849ee94c31ece426c89b8c092326438497792e126e22bcc7be51b9a8ae25944a887d9246a388c3f18efd211e1fb487c831d0fba4dfc4ec8d31268e28f48dc91b117ae04f439984b521424a14a47908b0fb627bc2698f8b17de556c5ad87df1f123854957930d0f9252446be8f1514d24f44a2f93ab170a567ca5a9597292a3fd45a3872121262bcc856929b25ee540c864932127ba530c7b3909b226e30248c98e25299a4694717938316113896a1f8b6321c24bbc5b792e10e1a4dc471250c598123d8a698d4570fb248243f34e238fd2388c3f1908f0fda43e46988efd1f16254485094570fb248d44b29285291e2fbc2698733218a193ca6592471612512cac487dea8971fac5ec87df08023a4c18687c916b656b4534944b1b02519c85a9125226a537c7d394e721762e1490492f7168e432480a8da0a18b388c6988efd0fc6423c7c589512142515c3ec923512ca4a14a4790f917de1fb44f790c513b2422c70287eb17b21f7c749830d1f121f245ad95ad14d228f46c0946723724eac99f8a271df24f4cad88b8524122d1ca088eb725ee432484c8e31213642fc9ee932122b638dc5b78b7125c250fc38693711eb544963ec864f096a528caad93d12b6e156c89255898fb212d4909852909a6193cac487c51a464abc7f28f1525321f0ca5f93609c0b254485094570fb248d44b29285291e43144ec908b13de1ccc2698e23096a3bf43f1908f1f1642a487c8bef0f161f7c7c4863b0f92154c534946721562e149048b471c0a3d540d894df2486289c51e933f1df24f4cad894112342341ca1f8e372642504c6e290c9213238c484d90bf290a43845ad8b6325de4b849b88af31a6d3816a2b87d924122d1c5c28951214248d44b29285291e43144ec908b1c461f7c3e48a6928ce3e244f787dd0e66134c3f1908f0fda43e469892ad1dfa3e2c5f78e0508023a4c18694a316b656b4aad82af27a228f4acb8ff5249e46e49d58af3215a4a6ca8193211b8a432484c8e31213642fca428a271df24f4ca66943f21c234dc9c1947a9c0b43143ef930d255e3c5471185530c76515c3ec8733096a3bf43f68e050fda43e4a2b8efd1a62388c86287df16b62f5c3ec9209168e2e144a890a1246a2594942948f13b2422c3e48a6928ce3e244f787dd0e66134c25a87e3211e4ab45f782af27a2493ca5a959f0e424bac57990ad25ee432484c8e31213642fc9ee93212a064a6c9d591b9147a08248e78d609c0b38147af92cb093a4b643608d7b296a1bac74f86050c163cd2a09cb5b2825341e57994cca3431f646018c05234248ac3b68d071a863eb29c1c6992705540e3f687dd079227bca2b87d90e66134c3f18f8b246a25944a8915b1c6e2dbc5b892e1287e1c349b89503299a46947178b09147a3ea49118209020654b46619590a18b515c4f790b1211e1fb43ee83c90fb21ccc26984b51a623bf43f18f8b12a2428491a8965250a523c85490f917de467c0939447218a37543ef8f890f9229a4a3390ab170a48245a395a928ae1f649048b47170a27bc8588951246a259494290a1291e1f748cf94472152388c8478d31096a1fb439984d3024e43143ef87c914d2519c85592af1f121f8c1e48dd521f24ab47c58fe71eaa06c4a6f81bb037237245138a3d267e416c7378d9f1be63be40ee8f1527a65644ad88dcb2822399c8d48fbb2562400457990f7299a2f5ca1f92f728dd3f9e8478efd1a621f743f681270f921f8c87c93891fce3cfc200823d061a0e9c96b94a31d6238fc209840f04b200dca264f3fa8ae27bc85889510fb248d44b292852142523c3ee919f288e42a4711908f1dfa12d43f6873309a6049c86287df0f9229a4a3390ab1f12289c69f93ab267e1f8c1e48dd524122d1c7c58f3f147a3be49e995b1282246a45c28bef17ae4bdc97293d1296a567c5ad872125d64802972cbd7170a515c4f790b112a21f6491a8965250a4284a4787dd233e511c8548e23211e3bf425a87ed0e66134c09390c50fbe1f24534946721563e245138d3f27564cfc3f183c91baa48245a38f8b1e7e28f477c93d32b6250448d492f70aa618ec5f792e516b64bb4a1f8af3299956a63f58bd91d260c345138b5b2b5a34fc51e93ab1df24cfc9e995a89e7f1f7479f81552465388e3f489512142515c3ec923512ca4a14a4789db2116388c3f1908f0fda43e46988efd1f1642a45f78b8524122d1c3ef8f8920f2532c3e48b0914d2519c8558e7f26b61f6425a92130a52134c32795890f8a348c92392af0e663f94a748e732442341c8998ea51d12156c2a894bf201a534c3d592c8a6b71fac5ec8e93061a289c9ad8b5b2b5a405475b8a3d25ee430486493d32132510c9478e30a0f31f7c7c494570fb248245a38b850e66134c4a890a1246a2594942948f13b6422c71187db096a34c477e87e3211e3e2c85490f917de1fb43ee89ef0792) (ReplayFast.packedGroup 6 0x531c71890e32136437c862942f23262c7458f948317b21ac42a987b3235646b43fd94c52a9d37de83692b49f233d0483692b59f461f743cc87e70f861f142bb8e990e5e1ad495a8e192b4250248a78d9d2672182c7248f90a81319142bb94091bee1824305878729e54ad63f38e990e5e1ad43ee92b5229e367499c87b90942392472a91ad0e2e183474a4d5d9cee35746b391fc9bff1fac6ff87b301ea479c83b94f91ca5340e098839d007e07d41758425011e429466a81b9037639446814f418fd61ecc2a9878b1c221f947d187dd0f3215dc3e1868b1eaa3d042e1855b1bbe40fc24d8d1c9e831fac3f28f55235646b46ce86611e823ef46c787670ec23b94747538d8fca1f743cc89d913da3aa49c694b2a0bf1f943ee910120b217142c8858f20be187c3108ee521fd43669a387eca5e7372497990d8a407480c75651d58fde0c4c21291d5241d429e5a2929b234a2d143f3915b214e476c77b53478fde0c749a35245a50627b49224d578fb21ce46ab550daaba543271fc7ef1c7e1f8420091b525fa4132877d15b26424f7486690991c62426c85f90ef250e464c9778ea925d9555678e8a692aa944d694187dd03ea04c4836955d226956de3f0855b2b6e193c25a8ea12ab555569d594df20da4b82922ca6928ce289c922537d8fba193c6ac55ab884e56ac3f74f7b9ef652ca76dc7dd0ab6170c6ac8edb1c324df2873cbd921ce1faaa86d13503c9528e3e387ef08021f243e594a32a1a079415792ccaadf50fcab794cca3ab1fbc0a281431c7e4754aaa537da6fa1f62970cf1d13da1f743ed89d91f4252cca1b50a993b2496c3ed915b21522dbc5b892e1234a1c349b892c29f3f3e7ca778966aabf0db41b793612abd41367aa904c9c172c1c94b91a51c1532d685a9253196a51247b2901e9ecf3e9c8bf50e7a1ce42747b3909b1d563d8a976d3d325d94fae58394e727d5382e705943f196a5124a2954ad9c1650fca5693d2a8c72d147058b6328c5387eabd8e1e9aff3e7cabd4d3f9a7e35fa6e7d321290a373a854d15b1c6e3e148545463968a518a9f5cb0727d62bcc8d25419960e510ca0c5551a55a55426ebcdd70fb14396864932121c934d669a8fa6a1cb4f7484c90bf2136562e3e58e30ab1f0c34ac7550d855a543276dcedb0fb95336a66958a9d57302475590e49da71f9c72a8e531da551162a98de4a8c7518c69a94449c172c1c70553ef8fd62f649f75463968a1f9c9779463288b2c1ca2287e4a7df427c9f790991c62426c85f90ef1d262fb48c9556f996a5124ab754578fd2515c3f690f921620c7471187e10f8e4d1aa2bd4570fb248243f352eda99a562c5b155a3ab464bb286dd3b9234a549486d8dd925ee2d1c8648f851b4142c63f690f91c461f8420a94570fb248243f381b121623ac48588e230fc243e43ef94570fb245a43f481b124122d1c3f3873309a62e143f6841512a2428491a8965250a523c9248a3f17de4ed42388799084e1a2c665958f1f963cc43e4830d13b629a4a3a92d322a62f5c9e094672a2a38644f6933f144e491c9738e7b1f0256c457994cca76b43e421393b49d631fac18684271d614ed69da87e328ae1f6490487e70fda43e43f28f8b161242c471187e122d21fa40d88b4709a62e144a890a1246a2594942948f249228fc5f7958f061a2f5c3e48a6925a6519ca8a8e19041239fc5139247222e44b4973922b28724054a738dd915e646926ecd43f282638dc6ec53b5a162515c3ec92090fce1f7c8b487e91c461f8487c87ed084e3f2e3ed85530aee18ec3c58fcb0b921f0c77187d903621ccc26984151996563c9da830d0f2e16a42d291191e1647ac3d5954ca1631f1c3f454558fb61e2ca2a5169a2d21fa2a0ccaf32831373e6e28dceab6356c480a941325ee432484c8e31213642fc9ee93211c6e2bccac550a9968e50fa8b4d16921521fac87c87ed061a388c3f094570fb2109cad692090fcd42a687c84270f921fb48b48e230fc2515c3ec92090fce2d1c5c28951214248d44b29285291e42a492487dd13de42c43ef90dd239e4ec458390f9036208240818415297228fc82a8bef0fc629a45138cdf1fba50e49c48127233e447491990152286358465c8deb1d863a041db83c702aa55dc9d689db235252945ad8f189fbb515c7118a3f13de1f6491a87ed21f21f743ef916924121f9c5138cdf14d21f84ad6830d17ae0c8c1928b47170a25448508965250a523c8549249216243748e793b1160e06c41048103082a3f74a5c8bef0fb627647e094e7202a49fca21941325ee3c5c1578e3f16b64d349278cb915e63b0cac58cef25da4eb469a955f1e313c5e3ed87df0fda43e471187dd22d2515c3ec92090fce1f84ad68323064a0c3420a81b11996040c1048fdd0fc63c5ca5190c307f6473496591431a02441c6b0924f197232dc0f58deb19f20edc1e394c10ff208041718f9b22da40228e7d1690fbe1fb471187e10fba08248e790f90362040c20a8fdd28ae1f6490487e72b5a332c6b0830d055e450c86187c9239b473488e93650fb6547c3c585532a9a11749c24e238fd21f1c7115055a50a4152a2ac7db237a51546ce4e238fd21fb487c8e23063a3bf484794570fb21f8c26991b10e663ed49569347224a1f8c84787ed21f246c4a2b8efd1c460c74908946aa24b1fac3ef84012246))) (q (q (ReplayFast.packedGroup 6 0x134ca644e0f8fc63e443f6955523aa4a0c3ee94750fde109490887991f461fac7f292ad0fd21f64979955b261a4abc7078f1527b552a601d829d2951475612b839923a955563f492830fba1f142bb8af3293a29a47c887ed268e27b4a3a8a271ba24cc4a339253147a2fbc7c48fa10fde10945c287e5160e1a2c3cc8fa3277255548d28f4115e62c1c94187e90fde10947c487dd1f2251d43f69347147a289c2bb9555234a1f9439787e3293a29a44f68dd12662519c92982eb170a0e6411e8b5b26da3e443f1839925524a0c7d187dd0f321fa43e285770fda4d1c3f784250d6a1f0c71f8edb1ab218eca04536d968e4a6c75b936d1fca43c4a8f930d261e13b428492b128a13d063f58bd71e822d1c94d941325ee4e343f18e1505d610943f492830fba07d401f839d026241b489a955d1eaa06e40dd8e5120123e4c1188f21254236748998f71093a411c2c89058a71b4e349e9956f1c6e4c849ee90cd16b62d8c8bf8f6726c21d8ca878ee29e831fac94187e51f461cbc3ee85770fde109435a8f412ab641b48a78d591dc63864ad050f187324aa4878825b29354db63f7840107321fb45ec93cd26da4bdc1b7955f26c2456c91c9321287e4f82aaac7dd0fca1e64aaa947312cd38fe3f784010e5e1ad474c914f1b3a38fc0dc907e9f231fbc3f18f9125b61f8c7c887e70fde10943f492830fba15dc92587eb0f661e2c3f6921128414b6e3ed92db0fd9492e3f7924b0fc206c451f92830fba3e843f18f911f16095c3f38f85168a2bcca4e842514d22e143f489ed07322d6c3f68bef24223a4c20a89d920ae289c92d8f7b1ba23aa47968fd7286e336c7a8925325363d1c8ad93211b8a4324a6387ef0fda105482b8e9317de0e6412b87e71f0a2d145798cc127a653345b192ef290a530c718909b218a464ca948bd8a98f2c248d2943f16c64bbca4294c3298e38c4871909b21be4314a3d919327a62f64a4383351ee554a619a832f1ee609eca944cc184ae0e6466087e70d6a521c9e493e9284e3dcc7ec86f9220e43a48378e491d9550863f386b52841492e3f18f910fde10943f4924b0fd61fb49088efaa4974a0c3ee87e31f22492c7d087ef084a1fb490889d924b63cb451387ed1d262fbc5c287e31f222d6c3f38f851f162d145848af314d24a0c4f687ef084a48444ec8f7b2af6511ca3393b92822456c990949d216a3d1c6e290c90fd234fc8d2943f16c64bbca4294c31c62426c86291931df62f62925cf910fd21f8c3f7842524964a0c3ee87e929da3e443f78425224641b495a524b8fd61fb49088efaa2471f8c12b839919824a0c3ee87e90aee53b421281bb0fda0eec891924b03b6091411990651ee60f9414e827d050233ac9b78d9b1f72372c327931c9f231fbc21287e925061f743f2872f1f221f6c09893c51f221f8c3ed839d026200fc94a81f524fa516c4ed8b5b160e1f943f487e70d6a3e145a28af3293a1fbc2128a69170a4a0c4f687dd1f1253b474c950d1d7a41b48df9239147a49140dc81bb23e63dec67b8a27216a408c8d290a7295a3d1ca128d15264237145b1910725de37fc3ed813104723e94198943d17b2300c754909f251a4f4c82590e6a78b1f840d88ebd278a4a9499b87d91c32355c8b584b10d16478a7c8cb5b0fce1fbc2128f910fc206c43f684151c924c443f784251f221f840d887e70fda105472490571cbe2fbc3f292830fba1e643f4868b147e3e845ad872f160e1ad47c28b450fc62bcca4e8a69170a27b41cc8e93144e3744ab08e19254a04c40a183950726276492d8f7b1f3e336c960901f196a50dc70590151e8e513c5b193211b8a4bbc8649485298638c484d90c523262f6419a832f1ee655ac7f98e0d19fa03fc8e98e8f1e064d8aab0d28313da289c6e887e307321f943ee87990fd21a2c2bb87ef0fc206c451f8fa1160e1f9c35a8f85168a2bcca4e842514d22e14ab093ff011e4f14105914d13b256841ca925b1ef63e7c66d92c1203e32d4a1b8e0b202a3d1ca278b632642371497790c9290a530c718909b218a464c5ec85530f163b8c19a8f111ca63dcc9d2934aa6232f5c3f58bef0fda1fa43f2868b0fde1f840d88a3f25061f747d08b070fce1ad47c28b450fc62bcca4e842514d22e144f68a271ba24c4470c92a50262276492d8f7b1f3e336c960901f196a50dc70590151e8e513c5b192f726424bbc9ee9193219a4274a638e3121c6426c86f8f6121894c463f5878b0aa61f9494187dd0f3215dc0d887e90e5e1f9c35a84250fc655849ff808f278a082c8a695a107160e547718f111ca64d2c250849b26223c54a4f5363a6c63c7a9d2cf2127494ffe3f287dd0f321a2c2bb872f0fb24ffc238931d1aba4e2a7c8c7e50fd21f9c3f7842525061f74a768f910fca4a0c3ee87e929da1fbc2128df725061f743f487ed1d261f9c5f787e51f461e6434587c30f8a15dc74c8f891f422d6c58386b51f0a2d1457987ef084a29a43f18b8513da3d540d8942303721f8c0dd8e5103623d541cc87e50fd23a6489992830fba53b439786b5084a07d401f8131226a46fcaae9023229e367472994e320be347c99c91ad1d923dc423887ed2212383495087d9263249ac119918106d24c9aa11ca3d144e27649c68dd124b63dec7cf93d3266234fca118ee1202a518c7a3915b26423714a428e1d2986) (ReplayFast.packedGroup 6 0x28f4ad595acaabf1fac18685772abe3e9c9e693611de235ca904cbd90fd61f8c79890d914d21fbc3f4928313da1f7490487db13b23e8492d8d932af6387c7bd944728ce4e749f587ed1d260c345f793fd0fca2c2473f8f8b2b562d6c3f48f850fb63e847c48b852b5a28f4a1b93ab29ce42ec97b90c92132562c84d90bf27ba289c9908ea922b64f4ca219524a7d729a494189ed2412276492d87dd0fb63e846c98e1f2af643647bd944728ce4e747c28f310fde1fac3f18bd91f122e143f489672b564fac7c587ed17de3a4c18695ad16b628f497093ab267e4df494192090fd2222c3ee87db0aee1e649ba8e992b7a139c276950929554df658494e721764bdc86490992b16426c85f93dd2642456ca92944327a6289c75453fd8fba193c3e287c30aee1e6423893fd26ea3a649be91bb220246f4a55852f1ed94fae3f490d92b56259c534928313da48244ec925b0fba1f6c7d08d931c3e55ec7bd944728ce4e747c28f310fde1fac5ec8f89170a2c1c8658b5b0fda3a4c18695ad17de28f497093ab27d6539c97b90c92132562c84d90bf27ba4c848ad941927a6289c7545209a41256ac3f787eb0fc63cc420094a31ffe5014aa887eca9471f8c79882eb007e07d40478cd509461fbc3f4888b0fd60e9c200823d0fca1fb4a51830d1eaa3a64a828da7226656f4278940ea41348243ec4f319e624a0c3ee87db0fce1fa4a6687b30aee1e2ca104f318fce3cc43f087ef03ea56ac9a092090fb14a96952812d280153363f39209299a3cc43ed81f50fde1f840d887d92b5648a2a66c7e7241253349418f310fc229a43f787d912ce023c94b95ab294d53363f392090fc653343f28f8b16124a0c86c87e7168a3cc45ad95ab0fba3e847c28bd9147e1f8453487ef170a27b43ec8967011e529ca6e8f1d1afe2764970951524923dec7a890b5202a3d1c8ad92f726424fbc9778b63287e2bcc8d254cd8fce48243f4872f21b24a0c3f38b451e622d6c44587c52b561f0c3ee85771f423e145ec87ef0fc206c451f8a69170a27b43ec8967011e082ca5394dd1e3a35fcad08a2713b24b84a8a92491ef63d44754933f1e8e4bdc579929b22b64c849f792ef16c653349e98a5314aa51fc78d871d2b7a139c276862d0c52380c8cd5297947e1f844f687db13b24b84a5992969e631f9c90495ab0fb24a0c4f68f3113b6496c3f38f7b282a1fa435a928d0f661f6c0fa8f8914d21fbc3ee9341147a45dc3f492af0fce3e145a287d9250627b479889db24b643647bd94151c4e29a4abd87ef0fb607d49a0933128ce2d6c5f7808f0fd21ad43ee928d1fca1f8c7f892830fba1fa494694970fce3f94a9c918e9fe31f945848f8b280a3fc4a3b8bd71d6e503438e94b1269e499c98b518f8fd252c4ade5177a75650dc8bb918f291951de2c394771b793ade5c287e9216a405475b528da51a48243f34eb79d6e456c872528dab562d6c3f387e90d6a3e1494189ed1e62276c4b394b31afe3c743ec87db0fc61fac1d38bd903ea3e245a290d914d21fbc5c287dd2682389c51e93310fda519c18690cb1e8e4bdc94693ab23e650dc76990a4a51b1fac3f487e70fda3a4c5ad8f8517b22d145c2901522b64c8494690992b16426c85f8bef27b93b4e5009177231e1c7425181471da53cc63f38f3124121f62798cf310f16154c3f387b30fd21ad494187dd0aee384494187dd0fd23cc43c587e70f661ad42bb871d26564d248f492dd0ea24d82708ce110c764abc38e932b26924c5c96e845b1a713fc67f88a69250627b44b38d7f2662519c78e94dd1b021f9c7c28b4521b22e1499f8f47202a456c6e792ef16c650fc57991a49e6356ac79854a9818a52a2798cf310fde2f643f587e71f0a023c94187dd1f422d1486c8a69170a27b4a5389d9144e496c7bd8dd11e5a511c7138d3f28ce4cfc3f68bef1d262bcc94d91a925ee432484c8e31213642fc9ee932116b6456a798d5ab17de1fac3f68e9316b628f45ec8f890fce4364534928313da48244b394dd1e3a35fc6c0933128ce3cc49d58a2722593cc63f38f85168a2e1499f8f4725ee432484c8e31213642fc9ee9321202a456a6eec08f280a3772872d2f721c943ee87d830d1e621faa86cc7ef21b20c743f650d9a1b21f8c3f78e150fb610947c892110fd93e463f187ef1f2238543ed813103ea516c1ce803f252a340c3ec87e925061f743f284d3223d436686c87e09c2b3e4470a87e1268e1fb286cd0d91f2138563f787e31f22385494187dd1f422bcca4e842514d22e143f489ed1f121fb45f79347147a289c6e8933128ce494c2bb95551f1648444ec925b1e5a44b49d58ea323aa1fac5eb878b1c1e2c248d2952528264bdc5ad90a926424f74866947b0c9e1cccadb84b51af23e443f687e32aaa475466987ea9af32d1ca1f8b631af24a0c3ee85770fde1f8c70a8425170a4cac4ec925b1e5a44b49d591a51f1650fc5b187dd0aee480c01d829d009203147f485cb1bc935e64b28d79296651f47b3547b95e63e2451389d924b63cb489693ab161246943ee857717de3e844f6896729663aa49e9947b2a6e2d8c669863b26562d1c7718f669c1f4a0c3ee87e31f221fb4aaa91d50fd63f943f78425255a15dc3f4872f0f32383c32784b508e24c746e5955b096a4bcc6e4911f255647f4144920b22bd556eaad915f255e)) (q (ReplayFast.packedGroup 5 0x1e64a4b85870b0a44446de955d29d23d5473b84690b5a558a9afc7dd0fca1e649af887f1aa1329e9fd87e31e620bac3f787e925061f742bb85530f161fb4a3a8ca72b124abc31d932b261a4414ad58f1128aa07d4a02923725a64ab48658d96994f56ac3ec92830fba3cc486c93fb0fd251d43f6878b0aa615dc3f182eb0fde4abc31d932b292e329c78887e5255a515498681f51bbb377486592a4a61b15dc3c5932b0c764abc3e187c5261a547ca228ee329d213e428085c90b8a36748999230a19701dc6f480ad014d51569578f55216e490c98694e928a94fee79887eb27f6432c6dd87daa19756ac9418f3121b21f8c3f58bef0fde1fb418689ed2196276492d8f2d2af648245848b5b27f63e2c7c48a692b5a389c51e933128ce3a4c9d58a2722593a4e85a87eb1d262f645c28af321b5432e79887eb1b764fea904d5ab250627b43f790d91e62482486593fb0fba1fa43f58e7513b2496c796957b0fda0c347498fa30c9e15dc6ac8fa717de2d6c2008a691c4e56b49989467267e537c7db907f0d8e38b299fc7e9168e2f645c2933f1e8e4bdc86490992b16426c85f93dd2642456c579929a9ceb36ec3f553fba506432c3f492af2209432e9048f310fde1fac20087e3047a0bac3ec808f21961f6c9fd81f5007e0e9c66a8e75280a3ffca4590131cde4c04ac38d089ceb1f8c79882eb0fb2023c86587db03ea00fc66a928313da259c4ed94b30fd60e9c3f790d90fd21f743e28d7f1e3a48245a38401047a2f645348b070fda2fbc749830d1cea549c9d1939b1cda2d6c51393ad24de41cc1b78da71c42463469f94671d6e2dbc5b88fa70e0a1c2c2ad861d201a1f0ca6950cba506259c78e9209168e3cc43f190d914d227b43ee8fa116b6432ca4992e113b252cc70f8a271a7d387e3f587ef0fda0c347498bef13da259c78e8e1f0fba3e846bf89d92966511ca33939d16123e2c2bb8401047a2f6475b955f1b4e47fa970cdbb0fd5524e86592830fba1f8c86c8f310fd648244b387ef17b229a47d194930fda2fbc749830d2abe4b8451e95ab2b594b864f68f1d1c3e1f747d08d7f13b252cca239467273a1fa45ad8b471f122e1497093ab267e3d1c97b90c92132562c84d90bf27ba4c8480a915aa92736ec3f550cba5061f743f487e321b23cc43f5920916b63e844f689671e3a387c6bf8b4717b23e2453487ef170a1f943f68fa31d260c3486587eb0fde1f8c79887ed061a1f640478401047a0bac0fa803f27120e9ca498cd5274639b40a58e65230a0a8c9f950cb93b252cca239467273a432c5f7955f1e8e4bdc86490992b16426c85f93dd2642456c80a93ab286e) (q (ReplayFast.packedGroup 4 0x2c2485a957b2492519c44590fb230e154c192958f17ae44445f78a3f170a082c83493412b4239bcaa58a272292172c89693df295252245ad93ab15e6436aa53c1b1294e1f6401f81f505d6552403b8de91f7e029a7f2c7ef27f61f840d88f310fd61fb4ad5958ea7f73cc43f787e30fd24a0c3ee93fb1fca329c3ed9497255e4414ad587ed255a375c85b8ddc9baf1fa439984b509a6375c90992b109fa52d2a4bc7e31e62329c3ed87d90fde525c3f690b7255a56ac6eec08f007e07d41758ddca92f1fbc86c8f3127f6329c3ed87d90fd24abc5f787ed25061f74a4b89ed13b6259ca598d7f1e3a1f8c175808f007e07d466a8f8914d22e143f28b070f32109c39794a715e628f49988a271942519c770912d168e4ee49d5929b234a504c5ad8dbd26be566c94187dd0fd24abca4b87e50e5e4d7c3cc87c5011e1f0c7f287471e2a52c498f93791a22516428384f90a1214046e694a11eaa1b7c374911d20624c4aacdd59b271204bc8da87e925061f743f28799255e525c3f1803f1fca0bac7aa81bb259a369411894b1262e400c98f8d11227a141c92151b5825a46d45eb92f721de34d4ad153898fb6289c3f794a7147a2fbc9c48f8914d239948c0950d24da084c7d393ad22b650fc9908dc516c64aec97794691b9d36f694187dd0fca) (ReplayFast.packedGroup 2 0x7df28ae4a0c3e387e8a5074a0c3e487e8a5071fbc3f187e925061f7486c8f3127f61f847f287ed28ea56acad68323294e3f2c3f190d925061f743f487ef1e624fec3f094752b561fb4ad68323294e1f6c20a81b11fca332c3c593d70fca3e2c53489d924b627b47d08d932a2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800084000801000000000002000000000000000044000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800084000801000000000002000000000000000044000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800084000801000000000002000000000000000044000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 90, 157, 204, 215, 230, 235, 251] 0x800084000801000000000002000000000000000044000000810000000000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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

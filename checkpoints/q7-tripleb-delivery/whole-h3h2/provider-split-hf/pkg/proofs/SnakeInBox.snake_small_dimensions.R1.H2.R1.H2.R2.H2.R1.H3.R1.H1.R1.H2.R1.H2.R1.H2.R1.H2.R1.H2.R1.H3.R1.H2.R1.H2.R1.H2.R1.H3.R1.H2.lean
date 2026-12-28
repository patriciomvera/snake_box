import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xbe15c0f817)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xff5f725e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x120890)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee39c5b8a7)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x114e2226a)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe3dc037e)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x14d69328a)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xba16c2a853)) (.fork (leaf 0x17627c4e89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x10a60d418)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd85a9248)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13ee76282)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb956b236)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x12363f272)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf15db256)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x19623445883) (leaf 0x15e6b5568)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 25 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(prev h 49 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e27c4b817) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x131832)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd159b244)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13866927e)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb155b2b4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11b62f26e)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x1566a5290)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3344e88d)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10fe18268)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdedb624c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x146685286)) (leaf 0x1f63cc59873)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11e88c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x13c848)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1656c3298)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae2644b893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1025fd260)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xcd593242)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13f8ce)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3946a8c5)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe6dc6250)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x14785e)) (leaf 0x1f23dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0xea1cc32863)) (.fork (leaf 0x1422744d895) (leaf 0x2b3))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10d613266)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xdbdb035e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x14267d4f8)) (leaf 0x1f63d479873)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11d80a)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x126e46274)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xf55e3258)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x161ebc296)) (leaf 0x6704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 15 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x20230440841)) (.fork (leaf 0x1422644a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x132834)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13b66f280)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb5563234)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11f637270)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xeddd4254)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x13224444809) (leaf 0x15aeae292)) (leaf 0x2023f47d8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x14227c4e89b)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x111e1c436)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe0dba372)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14968b514)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11f88e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13d8ca)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xba16c0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150870))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1005f93f0)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13466127c)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x17a2ec5a8b3)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13683c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1288a0)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x14f69728c)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b23542c855)) (.fork (leaf 0x1762744d81b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1338b6)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12581a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1428d4)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xbc5712e0)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x125643274)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x12c8a8)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14b8e6)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1622bc1882f)) (.fork (leaf 0x13225c4a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x105e04406)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd2d9e33a)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13a66d280)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1388c0)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x12a824)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x149862)) (leaf 0x1fa3ec798bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba3544e895)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x110e1a432)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xdfdb836e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x148689288)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc3d802fe)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xda19422825) (leaf 0x12ce52278)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xfb5ef25c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14d8ea)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15a29416825)) (.fork (leaf 0x16e27c4b893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1035ff260)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xcf597242)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13766727e)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3cc6b8d3)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13783e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe7dc838e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x102a03) (leaf 0x153ea028e)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023e440879)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2bb))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x10e615266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xdcdb2362)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x144e82286)) (leaf 0x1ee3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc05792f0)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x128e4a276)) (leaf 0x1101df))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xf75e725a)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x14c868)) (leaf 0x7506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 26 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 34 4 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10960b414)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xd65a5348)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x10216d) (leaf 0x141852)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11b806)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12163b272)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x12b826)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x15d6b3294)) (leaf 0x2023fc7d8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da394568a5)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x113e2026a)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe2dbe37a)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x14be9028a)) (leaf 0x1fa3d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc758730c)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12f8ae)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x16bed029c)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 10 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 4 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2744c895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xffdf825e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec578ab)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11562326a)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe45c1380)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x14685c)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762744d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x10ae0e41a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd95ab248)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13f6774ec)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0xba56d236)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13a8c4)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0xf25dd256)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x15eeb656a)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 40 7 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 49 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xde1ac1782b)) (.fork (leaf 0x10d197) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x105603262)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd1d9c336)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x140850)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11c63126e)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xeadce252)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1576a7290)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2bc4f88f)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x110619430)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xdf5b736c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144858)) (leaf 0x1e634c59873)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc357f23c)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xea1b432825) (leaf 0x12be50278)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12e8ac)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x165ec4298)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x102dfe260)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xce595242)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x136e6627e)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11862926c)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe75c738c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x152e9e28e)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xee1cc33863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b7))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10de14266)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0xdc5b1360)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x142e7e4fa)) (leaf 0x1f63dc798d3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbf57723a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13b8c6)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x12d82a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1626bd296)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 23 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xbe15c27847)) (.fork (leaf 0x1b22644a889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x108e0a264)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xd5da4246)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13be70280)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb6565234)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x139842)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xee5d53a8)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14a864)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec4f89b)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1358ba)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe25bd24e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x149e8c516)) (leaf 0x1f23d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xc6d8623e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12fe5827a)) (leaf 0x1da3a4728a5))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xfcdf23e2)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x14e86c)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 10 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2744a815) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1308b0)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x121812)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x134e6227c)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba354668c5)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x116e2626c)) (leaf 0x10f1d3))) (.fork (.fork (.fork (leaf 0x10313d) (leaf 0xe65c5250)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x15069928c)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ce12266)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xdb5af24a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x141e7c284)) (leaf 0x1f63dc7a8f3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbd5732e4)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x125e44274)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xf45e1258)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1616bb296)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 29 3 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 1 (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722644b889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x106e06262)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x123896)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13ae6e280)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb4561234)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11e635270)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xecdd2254)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x159eac292)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be35c4f897)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11161b434)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe05b9370)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x148e8a512)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4d82302)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12de54278)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x16228448889) (leaf 0x168eca29a)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x103e00260)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x122894)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x137e6827e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc738e3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1298a2)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x148860)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x134838)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdd5b3364)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x145e84286)) (leaf 0x1f63cc71873)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc157b2f4)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x129e4c276)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xf85e925a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x164ec2298)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 23 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 51 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xde1ac2784b)) (.fork (leaf 0x13e2744d893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x109e0c416)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x124898)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13de74282)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb8569236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xce19431843) (leaf 0x12263d272)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xf05d9256)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x15deb4566)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2dc578a7)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11462126a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe35bf37c)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14ce9228a)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xc8589310)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13e84c)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xfedf625e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x16ced229c)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xff5f73ec)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xc9d8c240)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1622bc568ab)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x114e22442)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe45c124e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14d693524)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xea1cc2a853)) (.fork (leaf 0x13e2744d81b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x10ae0e264)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd8daa248)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13f677282)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xb9d6c236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13a844)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xf1ddc256)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x15eeb6294)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 40 7 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xda1ac1682b)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1318b2)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd1d9c244)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1386694d0)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11be3026e)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0xea5cd252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x156ea6290)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3345688d)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x110619268)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdf5b724c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x146685508)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc2d7e23c)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13c8c8)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12e82c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1656c3584)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1422741081d)) (.fork (leaf 0x16e27c4c897) (leaf 0x151872))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1025fd3f8)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xcdd94242)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13666527e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee39c6b8c7)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x117e2826c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe75c7250)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1478de)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xde1ac33863)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2b5))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10d613424)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xdc5b124a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x142e7e284)) (leaf 0x1f63dc798e3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x11d88a)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13b846)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0xf5de4258)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x161ebc576)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 23 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xea1942a845)) (.fork (leaf 0x1722644a889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1328b4)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd55a3246)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13b66f4dc)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb5d64234)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11fe38270)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xee5d5254)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x15224444809) (leaf 0x15b6af292)) (leaf 0x2023f47d8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec4e89b)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13583a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12781e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x149e8c288)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc658523e)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12f65727a)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfcdf225c)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb594)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 10 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 5 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 48 7 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x130830)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1346614c0)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f63cc5d8b3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1368bc)) (leaf 0x3a43686b0d41a630849052))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xe5dc4250)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14fe9828c)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x20238440861)) (.fork (leaf 0x17627c4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x10c611266)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x12589a)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14167b284)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbcd722e2)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x125643484)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xf3de0258)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x160eba296)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(inc h 15 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1422644b889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x106605262)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x123816)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13a66d4d8)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11a804)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11de34270)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x12a8a4)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1498e2)) (leaf 0x1fe3ec798bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17e2dc4f897)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11161b268)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe05b924c)) (leaf 0x16a2cc49833)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x148e8a288)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc4581300)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12d653278)) (leaf 0x1e639471863))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfb5ef3dc)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1686c929a)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 73, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1035ff3fc)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x122814)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c728e3)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1378be)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x129822)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x104a07) (leaf 0x1546a128e)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023f44087d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10e615428)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdd5b324a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x145683286)) (leaf 0x1f63cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc0d7a2f2)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x103163) (leaf 0x12964b276)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xf7de825a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x14c8e8)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 34 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1b22e44c889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x109e0c264)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x124818)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1418d2)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb7d68236)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x121e3c272)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x12b8a6)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x15deb4294)) (leaf 0x2023fc7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3945a8a5)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x113e2043e)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe35bf24e)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x102175) (leaf 0x14c69128a)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xc7d8830e)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13165b27a)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xfe5f525e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x16c6d129c)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 5 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xffdf83ee)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x133e604be)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x115623444)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x128820)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1468dc)) (leaf 0x1fa3d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762744d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x133836)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd9dac248)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x142854)) (leaf 0x1de39c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x104127) (leaf 0xbbd702de)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xe619431843) (leaf 0x124e42274)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x12c828)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x14b866)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 1 (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1622b41882d)) (.fork (leaf 0x110197) (leaf 0x153876))) (.fork (.fork (leaf 0xe615429843) (leaf 0x105e04262)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd259d338)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1408d0)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x138840)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xeb5cf252)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x157ea8290)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2d44e895)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x110e1a268)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xdfdb824c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1448d8)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc357f2fc)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12c651278)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xfadee25c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x14224446889) (leaf 0x165ec4586)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 47 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 21 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xda19416825)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x102dfe3fa)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xced96242)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x136e664ca)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe7dc8250)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x15369f28e)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023c440871)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b9))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10de14426)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdcdb224a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1438d6)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbfd782ee)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x128649276)) (leaf 0x3bc3f8700df1b43586705e))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x12d8aa)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1626bd578)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 23 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 34 3 (by decide))⟩,(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xba16c2684b)) (.fork (leaf 0x1722844c889) (leaf 0x15587a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10960b264)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xd5da4346)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13be704de)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb6d66234)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1398c2)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xeedd63aa)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14a8e4)) (leaf 0x2023fc7d8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2d4568a5)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11361f26a)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe2dbe24e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1458da)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc758723e)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13065927a)) (leaf 0x1ea3a4728a5))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12f82e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x14e8ec)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(prev h 10 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 6 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13e2644b893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x101dfc260)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x134e624c2)) (leaf 0x1ee39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da394668c5)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11762726c)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe65c5388)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x150e9a28c)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0xda1ac32863)) (.fork (leaf 0x17627c4d81b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ce12422)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xdbdb024a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x14267d284)) (leaf 0x1f63d4798e3)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbdd742e6)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x126645274)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xf4de2258)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1616bb574)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b22644b889) (leaf 0x154878))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x107607262)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd45a1246)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13ae6e4da)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb4d62234)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11ee36270)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xed5d3254)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x15a6ad292)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee35c5b897)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x111e1c268)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe0dba24c)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14968b288)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f80e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13d84a)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xfbdf03de)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x168eca592)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 48 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x152874))) (.fork (.fork (leaf 0xb615429843) (leaf 0x103e003fe)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd0d9a244)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x137e684ce)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xb0d5a2b2)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11ae2e26e)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x1488e0)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x63e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1348b8)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12681c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x145e84506)) (leaf 0x1f63cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11e80c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12a64d276)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xf8dea25a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x164ec2582)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(finish h)⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 51 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x15687c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x10a60d264)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd7da8248)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13e675282)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0xb8d6a236)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x122e3e272)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xf0dda256)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x13623445883) (leaf 0x15e6b5294)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de39c578a7)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x114621440)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe3dc024e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14ce92522)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x120810)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x132e5e27c)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfedf63ea)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14f86e)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88e114821f8446087c214422983d6145a113c229044e10a2107c34906490836106820f08591a8e6278c5e89931324560469989922afa342c4c9157919962648aba8cc7132455c44498892274a32cc44913a1195e22489ce8cab11244e646538892272a05dc0bb1389194605d89c28c9f02ec4e0464d817626fa325c0bb137902f605e89a68c9302f44d24647817a268a322c0bd1341190605e899e8c47002c4cb461f89be251230ec4df1285186e26f89408c33137c49f461784aa248a26cc4d91225185626c891089b7136c48244fd89b6240a267c8f509fa133c473461389fa238a2ecc7c50c8112ce3e084b288471f1421140c18f860302026c7c30099012e3e1804a8b8b078c192454b8d0a0aa4141451785260a12274c22f085113763e4833f06921f5c26bc4bb0a6913563e8833f03a207fa246c53b094e142a245c48b091a1f9a268c6310e421962265cad315aa074e0e987d089932ad40008ab6898f043c3e440bf8f8602e405f442192362474206c40d0f9501b6210806d0f9902f64cd8435133902ee4dc89bb017302e426384c90f9a02f43eb40b98f9202e405d87cd09961f5a266c9a9103226aa261c9d513ae038e07180f10f8e13a43e44449938e10e44e44089889202243e7449b9312261c409895e813302644b9400b8016260c4b984af0016134c26f8983093624d44a289570016137c12a8983093626144b5896d12be254c4a18517126512be4a488111295126e4b9892b100624b2005c54b0986137c4a384d31272137449484d91232135c25784cd09a2135424d800b18ba316c454400b801622da24dc49b1189135626a88ce89a3134446e44cd899a23b2257c4af11f9135e26b890a8987137c269825509b2136c4ad895d1296251449a8937125a249448989050b8a133c26188e511ce238446a825911a5171647a846d11e1152e26f84d304aa25bc4b8895f09fe255c4a289370a2f248c48d87ff123913fe4af89491016252a27ec4fd11a210c446944fd8986235226fc93b086e24f2269c25509ba249a12ac4df09fa134c26784c311ee23e447888e511ce238446a825511a513f626d890689bf136448a44dd89ba136c26b890889bb136448b44db91fe000c48044d9921a10cc48744d7895e134c47d44af899a12bc47544cd89a2133446d44d189aa134446644d589aa135c62d8c59114d135e00588b489ab126c46144d3895e133c47444af899a12bc46c44cd89a2133446544d189a2134c62c8c571149134e00588b289a3126c46044cf895e130c46b44af899a12bc46444cd899a133c62b8c551145133e00588b0899b126c45f44c3895e231c26184cd18a6314444f44cd801622b2261c49b117512be25784c318aa314c45044c3801622ba257c8bd09371f0c45c400b8f7e22aa004c00910ba002a24cc00910b6002a24bc00910b2002a233c00910ae002a21dc0091096002a003c0091062002a002c0050fee001a21cc0050fea001a21bc0050fe6001a001c0050fe2001a000c0010fde000a21ac0010fda000a219c0010fd6000a218c0010fd2000a217c7c50f821f8a216c7c30f7e1f82215c7c10f8a1f7a214c7bf0f861f721fbc7bb00150fd63dc800a87e31edc00543ef8f66002a1f6c7b100150fae3a4800a87d31b7400543e78db6002a1f2c657000d0f8e32a800687c3194c00343df8ca2001a1e3c64f000d0f1632680068787192c00343c18c92001a1dfc647000d0ef632280068777187c00143b98c3a000a1dbc61b00050ed630c80028767185c00143b18c2a000a1d7c61300050eb626f80068757137400343a989b2001a1d3c4d7000d0e8626a8006873f134c003439d89a2001a1cbc4cf000d0e5626680068727126c001437b8932000a1bcc49700050dde21d800686eb10e40034351886e001a1a7c435000d0cc62198006865710c40034313885e001a188c42d000d0c3e2158006861b10a4003430587ee000a181c3f500050c061f8800685e30fbc00342ef87da001a176c3eb000d0bae1f4800685d30f9c00342e587ca001a171c3e3000d0b1e1f08006858b0f7c00342bb878e000a15bc3c500050a7e1e1800284b70f040014259877e000a12ac3bd0005094e00383bb0009094600383b90009093e00383b70009091600383b50009089600383b30009079e00383b10009077600183af0001076e00183ad0001076600183ab0001075e00183a90001075600183a7000107361d0800883830e7c00441bf873a00220dac397001106ce1ca800883630d4400441af869e00220d6c2b7001106ae0ee80048353076c00241a783b20012068c1d70009033e0ea8004819b06d400040cb83660002064c1b1000103160d78000818706b400040ab83560022054c1a90011029e0d38008814b034400240a1819e001204fc0cb000902760648004813702840004095813a0002049c09b000101ce039800480e301c4002406f80de0012031c06300010186030800080bf017c000405d80ba001202dc05b0009016602c800480af015c002405580aa0012029c053000900a60148000804f009c0004025804a0002011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x18d434d4211964a084459348f194ba16bc52f48cb8a9204d42178839800a10b241bca9b03362a6240aca6b14da297452f8a51105e29222ccc5990f992026141880905151ffe30485da8f6317b42ee434986921f423bbc1d105fd0bf605b82fc8e5b1f6416686b986820c6a08bc1170f911ad63bd87770fcd188e10b82888c230a2441b828286370c8c41c831a8c1b1ae435a87e68b271cb43ed44ff851e0a8c14544ef8f9a107c3d844df868e035c193419b8c1a1f3c0cd86110f99134e0a4814708510abe15682af083e11d2266c7c9098a14ba102c2050fa1130e1a588ca88c31f2c2c9887b0b1d11463e5877f089312942c542558f9a12f42d4859c817b1ffc3e640bb84e609bc3f24099964a0854593400b899a205422480bb09b226dc05e84ef0986002c12a84d309be265c4c38999129213fc04c894b1312114448e4099924624dc04c894b131211844964099928a24cc4a1895912d602644bf44c38986254c311849b12cd13be311849b09de25ac4c0800b1331205607389e0899b27d44f9881513c613344f2481589b226cc32886590c93039c4ef44d98c92205430d898109b213bc4b64815932a186c4bd89731326262440a89868c3713644b4896709fe136e267894e89b3133c2618954899f186c47888f509b2136c47784ce91eb108449048f1822624c2477c7d111ea23c41ee88ee91eb1f24478804911dd001e5538007155123b6570800515c523ae3e88aef03ee2bc2474cb91056a2e4a473cbf70e7e2fd230fcc210f1a307a30ecc3f0932310230bcc4700123122277c4c312b2187c08984d31269130e30e84c30842185a261c1131265039e4ea80e713aa130c3e784ef13ad039e3e389d701ce1f620adc15b0f9923963e5877f11c712b42c548dd8f9a131430285a091b702bc08d8116822724ac036892c80730f5c3df8038821f1f24087809f02251b1e3ed877f0ab61dba361c1c903e206da2c8c6c70d861f9a14ec5910f95080e14e82930406116246cc68308020fe246bc8c9087f10f421f842a91ab1f2c3c0858c872b1f2c1ce83950b19234e180842e91231bfc44887008d231a443e945898b121f2a1cbc7c90a5e0e5c29948d180ce10b22dbca5d14be16dc3e548cf8fb61d9c44b876e89d308ac274416382c61f322e2c7d9067e17121b3c3670fb5233630484749197074417b45098a121f1a071c0e309de1f3a3c6c78d0f95232623c88c1118f120c21748c5810e0a1a461c2d705aa10a233bc32906661f9233ac6750cee10ba460c479061e11d245fc1230a321f2224ac6930fa5124e1b982bf06d9124624984950fcd123e391871f0e3a1c84217848f09221f9a45ecbd90e4a2f6a45dc6bf0d8210ba297c52f0f9122e63ec8323107a0c721b2c21b06c905ae52e816b14bd154e20084548a9f153c2a987e690b31f243e88859068e201c0ff810f01a222de04f842c916b1e6c3cf87d70f661f32459cc27072230a23eec7cf0be61f72458c4c50fad22be3e786070ade178240dc5f30bb91f763e784e5088218243f947d590360452101c4070fa500c610187d0805f2844513402d890a121c3c84025805e008c0168031004a22bc3e387d50fba1f7c45888410fa522c620587ca915f0a943e848ad8f9e13942f248ab8fb20b2419f88a491531a6c3e948a78fb20b24427c341114905e60bc87ce88db213c3ec446388c611b422b484f8636213c18f48198fb20cfc40c44dd868e1372452c31b0fb1228e186832b08f5228660484671815227e41581788fd71f3c0ca87ea911b2d9413b8b668c5f10bc317869a9107086c1b347718ed6222c3b84841850e2104141487396862d4a21dcb9d08762e7a42bcc2b10ad2196116828290bb0b241b0484390860da22d1c5a30f99216e15f836290b31f441a382029007200c61a4857900630ca3cbc71f0e3a1f9a15ac2b50fa11e3e27184c10f1d1e463cb87910fcd1c5e38b87d6906320c423d484b87be0f8c33448338be6110422b483190ca11f240cc2b906351ef63d587970c161ef2409c7c70a120e8428348118fae1c4c44e8716878f0d3c1e3842e8feb1fd43e6480b887a0fe21b2c37306c90f1e1e383e10cd118062af849c878f0d3c1e3453d89ca180429e8534900f1f241a38748860f2f641838bda900730bc24b8c308fff183c3fa47fd8aee15d421547f78dda1d9a3fac79d098a16623f4c6890fd11fce2ef888b0bc915ce23a887108ed15c62b9857108551fc62f9844108a91fbe42282848fdb13143e447eb8f9e04fc0bb47e98d0e10aa08cc1190f911f8e1a883a7085d1f8629788830a611f7e22a887108a51f7636882868fab17ec3e547c58f8e141c44185048f871e4c3cc87e68f831b2436887d304420a121e3c3c7085d1eee52e816514bd1ee631a877d0df505ee0bd87ce8e531ca43e9417782ee1f3a3dbc7cd0ade1e742cc4207840e1f420f2c1e503be10a23d9c7c9016e0d04263470583da1c123d8c7cd0f3e16623c7c4350ace128424e4783816e0bda3a9c27504e210b23a7c4e30de11d2608987c88ddb1bb4377842a8e630eec21586e28e5f0b24396c38706c11c9e35b8726847308dc11c84288e53145c34b87278d7610ba382c1e908511bc626086ef09391bae3e4853710fe14ca36ec38906c11b6e39086fc8d7b19e433e842a846b08d411984288a2f1f4c34983c70d2d) (ReplayFast.packedGroup 6 0x39c4fe461393d227f2265c4cb11da2caa265c00711d62c5a003c4cb0c2619140038aca8997132c58146138dca184c4778a908dcb1b644738a7a8db31b5c4708a648daf1a8c46f8a4e8d471a8c46c8a388d47194c4508a288ca7192c3298a128c97039c32589fe81cf190407389ea83cb03bc3e780d701ea1ec43e3402b801e0034218804303ca00aa344c2b50dad190e2a381311195176e3e784f30c1211342ed460189e21b8c21a84c1094a180220dc68907fe10cc2b4841b101512d63d786d8884f1ebc321439b8f5e109a1ccc7ad096906961cd81a482730e6c09c40c78736031a028c39b00a10ce61cc833883170e640c544cf899e2442210c4cf12ee10843bb898e8c83133c32086a312f1187e372861e91d323a4486493997aa2f9a49bcbd717c924d65ea8be492672ecc5e2493197662f0a497cb810cc924b65b18b7492572d845ba492996c62dca493cb6116e524965a18b5492472d145a9492196422cd248fcb23166d247632a8b0c89932a14264491b950e132248cca5b14dd245e52c8a6e922b296c538400b8016287a489c00b143924464bb8640899f24442678950922325344b246179872185a32ccc370c2d194661c8c3c8c9330dc61e407980f2281a27ec0791409002e03c800b1411136627e89ec80f3244432486590ca201e426c89b4922313f44f8490f89fa27ba30bcc3b0c2d200e61688028c3f307430f490d9836187a47dcc1911f5242e60b88fa8dcb2fcc37248e997e21b9234ccbed0d311a165f586848ccb2e3c3324657971a195a21dcb8b087623a45cb443b88762e8a476cb1311d7132c57f465595a21952327cacf0c9d1936566864c906f2b2432244cb800e20dc4758ac709962b5a475c8ed15c920de4758af289932a5c2644619952a186230aca930c29198e5478612800f23bc3318007151a20dc54e4007800e2aaa477ca7711cf2984470ca4b11bf28d446cca251143283c329c9fb0c97039c4f34641931a1082073c77701ce194c32589ad13161902073c0e713b11dde4ba86a3929a2582089c8e10225187646f81128c2f1a8c30b861d1889185e30b8c4c8d471a8c3bb861d18851dde30b8c4a8dcb1b9460388e717f91b964508c108d331a6460288e717f51a664508c0e8d0b1a1460188e717f11a164508c0c8ccb19944748b9a8ccb10ec5d346578cae23a45cc465788762e9232ac6550cae132c56f465791da2bb232ac8eb15f5193e327865509962b7232ac8ed15d5193e4758af88c9b193432784cb15b5193e4768ae88c9b23ac57b46458c8a19342658ad88c9b23b4573464591d62bd2264c4c90c8a20dc5524645800e2aca30cc6990c3220dc5514619800e2ac230ac6850c2a20dc5504615800e2aba309c6650c2620dc54f4613800e2ab227ec4fd0cae01e44d8864e89fb039c4ee4421884219543268645135d108607389da8227186408984210c2a13f430988ee896312c43e542cf859e1f5c37246c397fe0d2460044918dd212942b3849c85430a5c3e9877d0541123e3eb83850eed10f600086c286cb10cc21e88d881d30d943ed4065886601a403240b38e3a1c7c248848e814710d407480b30145154e22285528f7b10cc405400980121ef2246c48d0f8d068e0cd81a289a3001426846f1886a1bc23a7c4350e9d1cbe39787da90032624244898686370c6c3ec47f384d62004132478f88ae21a422e46ef8dde1e3a29ec53d0f911d2e3f987ce8a6714cc3e445378a6e1f221b4c3690fb50d861b087da86d70dac3ed42f785ee1f5a2d0c5a10f9916762ce87cc8b1f163c3e5458d8b1a1f2a2cfc59f0f99166e2cd87cc8a6b14d43e4450d8a1a1f1a126c24d0fa51886000862088cf119c3a547138e261f5a38dc71b0fad1e9e38a87d6892f125c3d347118e221f5a24cc7190fad0e8e24c83a28bc317843e745dd8bba1f3a34ac6950fa5030605c80c0836f00040db442380da108a34bc6970fa50fce00183f291f310d405144e1887213823fcc43300c91ed6218802a822b04543e442f985f21f5a17fc2ff0fad0bee17d87d6822304443e4410d821a1f1a083c1070f8d042608487c68217042c3e3432386461f6218ec31d0fb10c8619087d8863f0c7c3ec449d886a12720afc15f0f9905760ae87cc82c305843e6420184021f42192c3250fb1141628287c68a17142c3e345078a0e1f1a3b7c4990f69082610487d08edb07fc3e8476b8ed61f6a3b3c76f0fb5191e3b387da8bc7178c3e7458b8b161f2a30dc76d0fb517963b487da86c70d8c3ed417d82fa1f3a0bfc17f0f9d0fe621983f88bbf17943e744db8bbe1f3a257c5db0f9d0e9600483a480f3191c03c8991130e12244c4407991f2186c4b984af0c3625cc47c807909b625944a686190226108430a84fd11de184c46f87f911c112be4af8963095e136a03cc94900f2252a442c7cf0bba22142f04105820a1f1a484c1f103f210a2483c7d7071a1f5c05b84c2920b02140408428920717bc205845881631f2407580b1098d20ce1e988328a87282c2a18a0c92030b0c21448ff80120e9226bc7c90a76135a47ec7c90dd60e5c29f842e91e70c8c3ec48ef91de23ca30dc61b12f5187e30f8c2491f7187c61148f98c3625f2210c421123d044e089892e91ef037407284e891eb1f34035819f02b51a4e3e986350d961a4a298c5310f910a863e982a10d37))) (q (ReplayFast.packedGroup 6 0x2ade367876e80b3041402c810a8fff1ffc3e74ab5816e0582559c0e30f8e03843ec4ab18fa610ac552862909292abe07b80f908512ab640a8a3114752aae12283d9119116ce2da85b3085d2aa61528282954f1f2c2aa85ab08c12a963408683085528163ce89898efa28124c3c7d9068e03cc4524623852e188a4a5c7cd0f3a13142d04489931212244c349499292110c4a548778fa62d24446887695471b7c4a2870095431f3c077819502fd2a7e2fd8506953b2f6439b8bda9537044c361864b005e194c2a189f895330cd40708a97863a214c18f4a958fb20cd406b832095271f240ca8a91816e045a547cb110fa22cc45998a8d84222c6457e8b04950f2cb4597821115fa232a2cdc59b110e166224dc6070ada126a53dc55d0f950c2e392830b0fad0a6e0f5829b0fdf1fbc1434913854a085c130400b8d86244c54389f7135629ec0054a8789fa002a4d5c9f513c526a63ec8ba9059e2eaa361c9a9096226aa30ec6c30fb1044e08983d70c392a165c386d1170929ee26c807894ef0384538c33f064d29be2a189e485ef1f5c0e8833f05ed29963e984090d821a42261c4c30fad1cde39b8735085d298e036841f04c92846508849894c312ac52dc62b0df5010e0e882a504d500ce02180330f69296623d82c708e9293e21789590c620f8c3394a4d8f9612ac2c683ad0df9292e24183d11362290e43384569473121424387e691531204209847e8c6f1f4c31b840b092921a643488a8946f1204209847a807f009401f87b4946b1f2c112824f095625641d6829c8f7b10643de4a298bf60f4c3ef49538f9616a44a94a278f8e1cf425687c48cdb06f450e43c58cda0f143354a2581be1f1a50fc7c9008a1f241a580b701da131a1d3c58b074e163a4dcc7cb0bf626e250ec1cb036d284e20f85728fc31f843e44a1187861c42507c7d901c20cbc18e4a0983e6281e1528808940b1b7c3b54a03883e1692431c213085914363e3853b094e1234431850c939b1f3c0ca89cc8c4b14ec21746218c4a1882097ca0b025e28324ffc54313f2184a267c7cb0b5610242674877969a2d6c5b544cf8f96163443b858e893710642cc4421899e126c21049fd9416153450649fb97b21cdc5ed49f59416048c506427f96ca09fc5b349f38f9212ec24c83ab0a6927c65dd8bcc93df18f421745ad8f92133426285ac93db282c2a48a0c93d728cc51d48bb96ca22ec5b3439d8b3e0e742cc434f91520d3c24a49e983ea07bc21449e7827604f421449e1894210aa4efca0b0a8e28324eecac30c722b124edca5d0b66297a2d6c2e30a69169e2d385ac93b312ac39186f892fb1f342d4897c93af127421549d587520a724e9c0e30f8d16b62d687e693a32d745b749cf8fb207cc4cc49cd81de05da4e5c33f0649272602280d488ef0ba41628476938f0a5c14249c58a0e0bac28549c3977e27065e88be0937f0ab440442f191d21a64401890b0c92215c32c42e585ca0bc423b483b8b5610ba273c1f503de134a144c28910760a12271c4e309ce10aa4deca3b14a1209641287d893771f641a0899a9373129c2c549b787fe0fe2410c6fb07521c0a0bec7cf02ee20840be49b58f9a12e42d485a0873f0eb41cf85a0936711fc436847885db19ac17686728c5f1f4c3948727081218ba4d8c3d10906116a4d7c7d901c226b63ec832f1171269e19784de934b1f4c31a878b092926664cc87d893470f4c39e866a93430cec193499f8d920f4c4cec40b0bf611524cdc7d901de22924ccc0ef132f0d1c45249958f9a131420f87a30b3125ee2f9897a93271f341c680b711e9264617882ed08ad263e2c5833105392636240840508b1262e4a28958928f0cd43e384ad0e821c020acc9470f99055e0ab8159098d26164b2826084070a6c240820293070d841c487cc80f701ec03e8428930305140a188ea92ff064408b497d897a16824bdc4e50bcd25e61a4831e902f1f1c08388170219213e06b884e92ef03dc07c84e892eb0b3c4b5497189ea0384257496f8f161f2a4b6c4f309e210aa4b5c8250f9225a627a831c92cf0374214496580da01ac23a4963914e1f224b0c4ed09d610aa477c90511dd0d46188835108f525763c586350df9256e203848108b1256638187010c62255e255842e92ab1c041ef86fa92a712ac2c649518dc21b8c21546978c5618821bbc7d30812163c1bb8696929f03bc06b87c70bda038c2ef494d865a20924a3c4130b56191e2d188810b3d061603f818482570e241c88646824b04940958752928b1c84391842e928703bc06b87c701c6206a4a0c77f0bc924fe0cd81950bc1058e3e68161100a058a3eac7c90faa1d22412c31d104a0c92480c2c1120106460c881a10fc906e60dc81b681ab00cc03e80d50f6924f63ed838906c224ee0a28143085124460de81b68bd3180c2f485e085a7046c08f875285a30b4c1688428921b046c08f842c91df0aa414648ed86e60db20c2c195030a034c0c0444b88960fe2475c1fb03fa10a2374c6e70dd210aa1dcc3b307721c421ddc3bb076a1c42473cb6f16e222345ad8b47169902d63eb838d016a0bda470cb4b16b1237e5948b3c91b3001c58a48cb96022c5241bcb011635198e33188369143298c53c480b94c629fa3d8c6a314991ebe51b8a4c8f5b28dc52946538ca6289a073c0e714051dde4f48a028c8b) (q (ReplayFast.packedGroup 6 0x1f642728b7d1299226e39f832d0df11ca618587288e272714579850a8e231f5c388889b0e252e1630784c50b4902665928b270132218a5c1c77d15812b263ec89cb104622aa29bc5370a6a01241a4876c88071f2c20185690b151c9639287d28e530c2456447258e4a1ca250dc3db14352c2e3e986b716152e063ec833516ff038445c4b7d866a1f1a5bdc5670ad210aa33acb250cea2c9a59dc7d10696011c3b64a8b8fae0d2c3c14a898f92065407787b290bf245442f895a943301ac154826093bb2a2c2ff8a8880f3277403c8829140101e603c8a189053282c50689f9105227da59ccb3b04622ce25bcc6e913ad2dd6256863516e71be45b4c89b0df52ace55989690f9d2d8e38a88a480a70154029810c96c30d2419f849896b302e425f8aee8acb15542b185650f9a1f6c1c3822110b91e0e3eb83870f05272e16489ca806703940194b558dfa223c38041218aca1f2a08ec121023a1f92426c40107f1130e3eb84c30696074442682f89607085c1528b0296a727943bb87c7142a285c4fa89f70c25227e3e7889f02f52ca615689e910812c0e0f08b02961f181c220847a961b1f1c29d84a90a152c2e31986c29613251425e87a696070a4c1454abb8c56268a347c68f0df5286e3e4860f0999246603f829a922b101c240845a825b0b2c1668718824f049c0968752901b1f3c0bc880d02fd20be48c891514ba297c52a8a49105e291a4c2c8c306c125fe3bf86fa92671f2c3bf898e8657115c195845484e7004400b84e903920a94130426f8f9209cc13782d312fd24c61c48984921f243c49946658cca24ca326c6651261185630a864c89fb13f450c49dd80f2286a499cabb1265195655d8bc08c9f193c4ee8655161d2b863278b0a8e8f193c584465796fe195a38cc08b16191c561a487d88bff17fc3e541ff8fa21f5c38c87150e8e074c0ff4859959a2162555c22516050b4600a82d08d2f076c34b4a99921210a44808ae0940b0b5c1668a050fad27ce4f987d686ef0ddc3e54a258d922ca230ec7cf0c12187203ac225155500ce03a803293132a643ec498393121f6a336ca050fb5031606280c3048209aa15ec2bd0cd925ae2f787cf0bfe17ec512817a92c713940718962909f213c3ec4947865a251a4a6c96b0fb124462b187db0aca15544c145e98bd21f3a225c5610806112a3b4c7db0efa1b7c3b442fd857a073c488422f8fb207ac4a641e98fae0e1c17e41b983d20b2c0dc41bd858208640de843c80cb04f4045822f00c9126e24d87cc8f7f1e343a88366838718e43df81c28eef198c3bb4b4b843209b25a2c2170085166e2cd87cc9687065c3e64b3d8f02186a59bc2cb059a10a259ac5630bc92cae0c186769653102c591c6350f161a72590c2c90fad2c6e3ed867b0f36262258bc7cb081617ec4724b15865a0c72589cb7d0cad28763c5898a81db03b402287b485a30b4450e4b0d811a10a2581c94509561bf2580ca11085d2bfe17782c70a6d16263e585890b152bee487893095f322f43eb43dd8c96194c01789f513ed012602483dd0f912af65b5843b957a2dec21d4af788b2217c22d46258a7e189257ac3410fad2bce1d5842e95e31e1c3b748478fb60d8c423836895df1f240778ada90fb167c43e859c81b7036c06f84288b13221c2c441f783ee1f42576c1ab08592bae3e68a4711e22ba65288a66953f1f1c1e98a9e95cf022c4754a6d8d32270e55d89c291b7236c3e447bb8efe1c0a0b5c16b0f761f9240aca6d102a291c5284ae584360e242494ae38fae1b7c41ac945093108163e88205106a00c2570c1c90432244256fca5d0b66297a56ecabb177d2b6e1a384c68be317c439d876e95b301b456a4725880e10ba184c3090e4a1f5a56bc349067e1f5c3cd871a95ab099c41a826490371f3c4b0881a958f075c0ea8ac70f9d2b4e0e981d115a31f5c38d887f0f4d2b3e0358266959b1f443e48041068e00c402e8806959717bc205845495931cdc001842c958f17b44b085dc90f31bf443c8702958b000c13d842c95871e042c54a5b88561ba452d43e187c21f2a560c6df0f361dca53dc4b102110f862b188e485db19cc17683e1085d050653d81410f992afe3ed813f0db904d636486d10fa6085c145413194162834098813508592a161598a7f80d60982463c481118d21ae23c886b08f906e610c81cf0371216e3ed837310b5012602487d0938f110c22c47f78fb61e743fb421f843e271a53cc439085d022604380890bbd1a5e3748696925f1b1436787e690d31f4c3c086368d871f4c43486948c3b11042ef44d98d8627e43e487c713ca27d426c8a0114290bc630e82f0921f2a1449746858c3a1a1221dca850875198e361890e8227277433140078d8627740898007163519364ee864c8db31b0c08986d914fd193e4ee864e923b277448e44fd8d8613f2529c6c309b1039e08986c301cd01e6361807891b3044c36189dd11b11ec636181130f611b5e36181130dad132e08986c313ba132c59e464582261b0c32246e58d86044c37249a982261b0c36c8a788ca71b0c08986528c971b0c089864a8c831b0c089864088431b0c08984208d471b0c08986a314a523a630e88e88c3f187430f46998c3a1a62499c9a9126524c64d489308caf2a1432b4665950a2e0c3324abd93522eba55dc9a917612ae622284470855) (ReplayFast.packedGroup 6 0x2d9413d8b66970719ec5c14bf9805e29bc1ee4a8796221f445838b19150d243621b890c958b2d945b3827f158a22ea5fbc63509292a8e112824f09562a8a5fac63312cd1c9658587248a8f151c2a4842e97e718b43614bf1918e01d41ec886d90da11fa5f7ca5d14cd2d0646384589673085c1144aa984622aa2558c6c915612bde57b845b15370f5c08245698a8a119a2b3c5670ad22ac201eca9b0f9d0096012803c9537060c0c7817e948b2d9413c8b66945f0f0438b4a2185d614c24a4c2350879242e4858856872f231c2358396924708b450448b3967222cc49143dd944225241ee49dd9442252454d42f191660bc246fcb3911bd001e510894913ba001a36cc94914421b62492cb39124921ce59c887281cf252407348d99292288446c47b1929228843d846d79292288436b464592921912372c94914421b924d4c949144226a2329c9491442194a210c949084100be510802e8d4728844a486a2801728840058a2f1489200e459880290af22cc42b4b3f96722cfa516ca21145928ae5108a2a934b2ce45a047b58d92269201ec03d0f692fb63ed836b105a0d8a5f5c455089e0a0a5f3c441118e117a5f2c5171445203e142880f05152f7e28b87e297af0ab4043828297ab1f5c25d872311252f4e090813f110905960b2815c907716a441d402b806a00aa5e7c035010a00aa5e5c90505052f161548864978717fc44f44cb94422ce44a48b1109952f064f38184977f12944bf4bbd94422524322802f1356194a5dbc7af1017202c30a4bb38fb61dfc59a42e78f1a0b9c31a870285630ac41d248b391662ecc3eb8c270f4a30a2459c8b30f992ece613838f1851205652b8814824f1014092ca2313c102ee092812701752ab64b686090bcd278622c886108b927561d689d48b5f16bc0b487cc8fc7160c481845505d21f8a1e4c3c913c1288e2c587e30b1d288651081211445216e3ec833510491b6e3e68a4914aa2ab2338c7db06e608841b145f78fb608b41c4820e8a331f6c110885a841f1f6c2fb83608283050410788870aba1f2a107c217041e1f64441828303e61f42107c6710282083c3ed85630f95145628a8519142119c61df81410fae1f3c03f808d01162ef422188830fa21f640f98135176e19c436d8805037a2eca338c7d702820efc10787db110e19c41e587cb16f618ec26846db8fb21f1c3e580e1063a240436d89670afa15e432e8454977b2c0c3e84bb995ba2f42074c7db057e1f6c1c480e8976f1cfc33483d30f8e0cbc4b3c7210e052286072896687ab2284089403787aa00dc3e34bb392022abe557831c900b1c8443c43e384d2201413543bf877e0f8c5684bb194ba059c52f4b7f82d228c452f8a3b15d105f63e78197010e05f2443c3c107ca2b42441c2a50fa1214639f831e8f8b1f6415f822e8e5708ec14147158fa20d1c0f9876c8d2b1b44145464b929225cc244864a8c83252432043df947a29445794141877a0f7c5684121828204843e745578712220a107c20f0aad16463a38b1c8abb1f4c364855c8ad71f4c14586cb0abb102c348455784a21f5c1228ad112890e4e1b982bf10b620b41b5420f841e1f2a182c42900d20982107c7d70fa218f431d83c30782074c10787d9060a1d942b187cf02820e4c5bd843107120d6c4618069054a09821c9c59116fe1f62182c7d90712157415f86fd072615f438a8557062e156421587cf08660c142b588c30d2a086c1b382a5011a15ec14647158fb20afc16b86fd0e060e4c39f8557085610cc2b0890911861f3c07c831e8bef21441b3459195ca1b0a2bdc24304d515762ae87cf045a24422aec22d157d15662af85610855155e3ec82d7071210c4461823500d20a94130420f8fae1f342628a110e861d143e887d90e2a2ec456883c10c760ef45d987db0f96221c2aa872b0f9e083c15f88790e061f1c39f80e103e60c7a107c7d90aba1f6c2aa87cf108e2dfc3ec85550f9e155c2ac842b175e0dcc3e9820f0afa1b24348420f8f8e0f342c8857b0f8a1cfc0f9820e8b231f4c2c486910bee16425bfc8790e061f1c39f8b7e97671f342ad87ca8c8312243204bb18fae09141288944975f1f6415f89ae975b05041b14b918e320a945c8472b8fae1cac56883c1092d2eae0708ba9866a0c7a449c717112612624cac7cd0c1e265253cc27b0d7e29e253fc38d14fd2a160e8838d15092e9e3e785ef11092e963e785631109098e0358262974718545338a7c97430294216483f812a056a131c261107e098a5cfc87708752e763e9840b173918564ee861482272774089461993ba186248dc9dd123513264ee84c891b3277446c44cb93ba132a5cec7d30f0212525cdc775147129e653c842c9733027c04e810a972f1f3c0ca8176972b0dbc1b8811c87470dc41d144bf8f9a183c26284130b35124625f849086431f6415c832f0641017e02f806102b5018e02f806304c12e4e02483db098d01c6135807104c12e46149821705192e3e3ed87810cf61daa5c6c1f313870d1c2364923960a2c7c5c5891f1682248c5a7892716ba2bec5b789351626270c1784b8b963e2a3a5c4c4410bde179a4f5ca6b102a23c44f5430b8efe1f2a184c309061610b2167c2cf0fb116ce2d987ca865b1cfc1968890970f1f6419a80e106392df650585511419276e4ed87ca95e729a451887ae938b)))) (q (q (ReplayFast.packedGroup 6 0x1cfc58289d9163e2e2c48f8925124e2bec6038c3d0c1e1ebc1ea88cb145a2d744738b1318b630542ad86df0f3a1ee40ac8a1116020ee42528c7285db2cd42ad895305da20f43e84b358f9a1e2c31a8b3504422eb41258c75107a1f4263ac28b054a1f4259ac95305da20f43e842ed81c21f345c3831d0e7e2cd41764c7387a210fa638cb530fad2dae11286d88caf2dac32b47eb8f9e1c643f54c6f8e721c743814c4f8f9218246274c4595c22c72444cc450ce921be20585ef074d12e63e684b90b5221ba3dec8c3111110263e684090b561ef42d14c6d8f92181427983db0999275e4b689d6945f1f5c16782bf150228ba4dac64d136931ae4a28951093125363e4860507a216b44a689c50e7e19aa35dc4070d761a72634ca2d124a3172517ca2f085d319e036826898c71f5c3e68c63098a0e443ce826b06ce074c090871702b22512567c389159d31962158951094a1bea423c78d0efa211a631c7d7097e221c21745958f5a298a24fc5551076165224ec49f093908fe11f824704cd314e3c6877d06c530c62628a10985f07ac045808d11862e1a32cc5ef0ac62e9430e875712da0ecc38d46498c921962616ca7b0b152fbe3e785550c0a177a5efc63d0e2126d632b8c5a892b100424a483990722fba437c5a310de26d25edcaeb1819215636483cb1595157e42a836288931f2c2af85ef08912f662f7861c96ff10843094b31966228aa5a8c221169f0a4c4074b2f845a0e141b04af395fa232a541cb5f16dd04ce50581331419232e41b8b2f1622232a1d0c3a10df920e652487cd10722dfc579441d888a10724d2cc2d14151ca65ec872917b5246e50585471419219615288648b031f4c2c08bde8ae3076c0ea85708c9f246c32744c98992193a48ec91b1239200e264891c8ca3200c328464990061922492c9a5124928b64d28b50945726945a744fd89fa28b203cc079145918665418618942f285c5154391871e1f5c3d283910f99211628b88448fc716043f14b9183c22e42613c2cf117126164c287da94cf299c3e74bf798621f3a5d5cbf70fa51ffe3ff87ce909b158c42642e78e7e0b9a2abc5570fb52e365d587d89397272c3ec4aab971a1f62191c2cf06452a061278aaa912709d41c68217054a019c0e8826c85a30044168469783ae1a5a0a6c121029906262ff818885b30b3c16c414b8242052a3dacc2f0f9d17663da87d285fb224c3eb421984320bf2025c049009512ce25884b281bf074c2ec402b81be00aa089cc53022529f652486db07be2a0453e8619184d31861e8872695e302cc4a2840713c11b363668af0935326a40894c5f8bea17ac3cb4bf194e63032531ca6307bd1b661228bf08c2b1b6430a4a59883e1f5c3d18a3708f629644a288930e3612f431e88c690db231c43688c898bb249c5ae8afb16de2c4c62dcbc70fae2ed445e88d898b32f5462bc7271449315601787ac98a728c44d44c5190761692627c3db0a5d31363e7813f02f92d4e3e687a3083e183c262859a89b313645154b3f96a628aa597cb2f167d30be22086071861299e22087fe91f708b447d4a639882299a3dec3130d39159e3e585170ace0e9c3de47f3985e09aa21fc8c7087e116a2b9c7f304d6298c15a857290931ed44248a2496ff00bc0028b7f026100ae041802a989727a46144b018fae25f45804c4982b225f421748d5848e0f8a1cac7cb0f020e5424c83a9075a2352273c2a509ce2192107c7db045a083a623c3a1085d0bbe17782c70a61311621c8098988728e44f04c4191e2292240bc817021a12c437d4c3d92be27943e3897309120f724abc957112120e65248a6715e630f456f416794ba297c56f816902ce20e261fc37b0b15195632a8bd08307060c0c04c3d93da00ba5fecbfd08a930ee4f287c70f9227e44fa8c2a98732c64596427996ca2d9c13c827d0fc930de4828bc4986b2a0430c4c338552021c2748610986315542f785e0985f01c4576c05d15d9285650a8a2a860b13a41824c2d8c862832596cb2d167d122e24589449857184c0174c29845a281a613c7470c2a22ca612c2a9120a1842611c4bd0e4612ac2d484e0984300bc51e4c1f92e612243514c1d805e1eba468c75311a129e65b28b6704fe29e247dc2a9010e184242bc8fb10ad306e5838b1894f31b0453c4c198f5e0f5260bcb2d167e2d32593c05908592c96139871884272c941098b26950f2a1c59f4bf78efa2fda608c5ad11bd303e4a2871691a309ac13381c711a1303653e861493830724130494992be25cc24487b0809b012402641b7839206da372c6e50225237e4f98b0091b324d456e89c105e122264a484288fff18243ff888909b5132e46c84cb11be2d0e1088afc966b183c0ac49b98fb61e0459a43938fb608841c948e38f961e2c47145af94ba16bc52f484d8f9e04842ad8b4302ed21163e585fb13721ef61bb842e8ae315c43de4287909a21141434c0b832e021c0bb4c09879e120c3c748fd89ae1f2421783d911f9301e0438bc48dbb08b436e41918322056a602c7cf0ab22e9a601c8c70f1d15b631a8690883b15b420e4c01895a162229fc7c70a7e0f3c2844bff847e092c5f64bf993ee2fe43e44bfd85d21162228c7cb08161142224c40b0f161122426c6d10509107620e884c97f319145fc42878da20a1a3dac40b0f692fee13f842d04f7) (q (ReplayFast.packedGroup 6 0x26a63648acb0f9525ee3ec82cb109d23fe364844112b523be3ae886307f21f1c3e487d901ae1eac3d488ef08821b2431a87c70fb2035c3eb87d1068e07cc18f873f0e06286c57848ef8fb2229c0f987d090c71f1c3e487d901ae2aac3e847e3861e191a176c6d705d9154e52489a888230b3c15f876a87f31e043e542018d92154a098c41107f104be3e88201107a081a094ca0b141a04c43e385430f9204bc09446b5842e23ba0aec09f014a057208fc11f00821f5230dc7cf0e32279c5cb44138f3a104c2d244978d6a125a2eec33514ed0e0e1978a7684b307cc631825907061f6c3e585630c360b3c16082c313721a0c22085dc8c370e0c3e58c630fc6186c43183830f96318c3f1861b089e2aa2431cacf133d1f8e3e5844107061f6c63187e30bda31ea3f1c9070f99196e36483d308a5123e3ed877d091d119e32d84668d1f03bc18f45dd8d021f8c40d45278c1225ea247c6e90bc9100e368880e842b08544314383985211044cf87ca81a30aac1c188fe806300c4068876c87c3066c293425998c61f2c2f684ad0f16123c3ed83e108062dd416786e712c21cf43e5848f0fb6158c2f683e10f1612b42018c630d1e1b7c37487d71332213c12c85dc96eb1f6c2b1878b095a1cf4347425984b2141a347c68f0bc9123e3e5878b091e0b245ba87d6891f18d42474c7d8c66201263dc9cf115d07be11581ee98f3004c00b82d7170d31de056842c806700cc2144c7580f60a125bec9fd16fa10ba285c5ed095a142a1c0c1a1070131ce0cf80b098c7318c3ed888b162d18be3c0862e98e31cfc1924c658f162dd2631c1f3045a2824432844f133e1f2a62dc40b11c5300e2f98c0296eb1cf45ba42b187160ac230dc7db0ac61e0430d448b88f223042454b738f3e22d40cf87cc96d303bc1934129825210b259ec19b032a1cd244dc7db0ac62cf239ac5f308821d2a267cb691135123e1a38b8b0f9617b45b98b9d0f1612b43eb8907091e1be43e687350aaa133c564871296e72e743c584ad16e52e0e2b18b82892f125c3f34c5981c62aaa626c73f06492c060798b008a4f02e429384c6988327fc60cc9ab1429301e5f48698937f07cc4df42e585ca19a212fc7d7070a0bda12ec25f04ba1db238fc94510f1122e38e871f09150e061c082b097ff012402384749753035c5d44bd38f1631925e5c7cd070e02dc0ad4ab58f9a0e1c55a4bc38bda15642ee4bad94762ba460644df866a137a4ffc777142a27fc50b4b9d8e820c925c5c0e311492e1e1a389871602229259ac2ad17952c06075842895d70a941464acf8462281a44ec7cb10aa112435e4595946228ec2ca87ca8c37186c44e85e48bc7177443a85e291031c6c440871695730894255849e94370f44241845690ab111c42a46478c8e1f3244ac3d108ad0d261a487d88abb22542ae49d987aa23c43e547b18f961ec447883d492df28e4418494d94361f22335c6350cd521be15f89ac873f16641cf85a083df07bc0db47f58f9a1f5c3ce87c9098a1fd44a585ad073f0c441cf485391d6301a424ca3b15d5188631087d88fc71c6455446d98db210ba350c56f0ed51a7655c8ba6873f1264508839f085d19760fd82c1063919463648b9c8c4307ac5c3461783d627122d1c4130b45162632886168a931f240018549026d12e61c4823506d9112e090856306c1102643787ca880f2c640178c19160d0d3e3c6878117d90c663e686050aaa12e218bc6bb12890c4e116840885cf110c2ff89e0847f1f6411f83470fa108fe3ec82e706921f2416782d505ae0c5c15f831910a61f5c189823f0f960d3c18b8c290fa10d3e3648c590816120c1e88a4b08a6110c2208bc2847f1f2c3c5863515020e2411687d11852219415284430e320a2c36485d9144a212452587cf047e162430085ef12062154565806d12b6231c225898b08561974310431390a60c4c3e58c710f910c4e42982bf062e0d243e687c90c1e08b43eb82cf0c6a1f2c3c58a81062630a43e843138d92176451288490fa2219415284430516292c1258c6285db202c620861485cf0bb43e486350fb21f1c1c4822d12de1a843eb82e70fb208b450487d085cf1b244a682e7129a1f2418986c90fae08b41c4896f0f962444424840b144a17bc2c5858f0fa20a94220828b0b121f8c5ff824b07ca1b7c1b68ad10eae2f4a189c5d90f950b9e3e78c4d01c204fc55f8a0f063a0db436f873f05ce2fd439188c713b225141a7840704961a743f7828b0626110c15a883093b31b243e888650886292c3e5494d907a1f423d2c5ef08c11a863ec833f0fa116260e986a104d510261548ace85db1f64176822d14121f42176c7cd13ca294c4fb8a010f9218d43ec834912be1b243208613142e1f2c3c585d91092102c512822116ca0bb43ec833f0fa10bb63eb84c505da18142f78555081216242c789d9160225343d2879d15c51e963c5840b0aaa17bc2c785890d921e943e84b01907a1f424ecc5ef0fae289420585d90d9207dc3e882a50f4a2fac3ce83d115c51e963eb82a508820a2c3f1824b07820dac3d2871085db1f3452389e514a601e45208a5513d6002c4178a3114762bac30c864f0fae102c3c586c90c6a0d243e387cf14ea30345708c7116ae0bb43e380e10f9a1f5c262840b11e21e2c5f486c9148e2ddc31a81f7141e2e1c18e8bb515fa) (ReplayFast.packedGroup 6 0x1f2c3c0840b0b1d029e05381b503821f92057c47d015e10b253ec70310f21cfc53e87c699271f341c883851162166a646cc8d0fb529c619a8a7099231cfc45c4c8f87221e7c4214a7183c629c25dbc7cd148e23c45db4c578d7a315a247c7db0d02123a646c6e90efe179210fc73f043d322e39e88fe954f1f2c2028aa6991307cc4324c878462085c33687d296771f4415981d1167529fe3ec81f3159124b62eb85cf0bc90bc65a68b5f125a2bec49a8a7f05e1321655987ca990702e42628aee8abf1f6c2af8366990302e405b859898ff0e441c2871098f31f1c4b085068f0f181445641f98fb207e44c3476f8d921e1c39d85f50edd318e220899e927f158c2f7893e97cb09643e34bd98fb20b344524bc197ca240a3dbc7d1038e081c0d5826987c609a43e6806d0c0e1eda5d4c1eb11e92a561ff89e095231f241a08a908ce72f0433942a7854e0e9205ac7d703a202d2517c143028a24224eecc63152926d632089b487bb27741ee87c6904f13a4612468b87a617cc22f465994121f42329c5ff0bde05e227ec4410cb113de27e8a0b00f2294c4f289e3104e283206cc7c90f8e036427b421d8fa6087434543378e7e0cda2c2c2c9145d16062c2858085db0bb43e546158c2a0e3e329838e92ff194c4bf4b7396e61f225c3cb870fb12ae61298ab886b70cbc1ad411f823e1f22477c8ef0f911a3e34787d8965f31e43ec45278882149a39ac7350f9d27265ec87ce91eb2ea43ec44df83c6137a44ccb2f0fb5194632887d28cbb19743ec48438fb6210c1b045e58fb61d9c44c85e490fb21f43e647718ee21f6a378c4f10de110f647a87d8846708cc21e41f583ea27222f1c5e30f9d107633e841c948b29142bd49ff93fe2cfa5a8c1eb16a12fe600e80190251007e010801f02512dee3e785630bde178a57bc4590bfe2bda466c75307c508265bd89b707fe11944f040578412015c3b643fb96ba249c466413187f604c25f2cbfd17c9208e3ec88a510460c925e1c6df0efe262a586c5f316191fb63ec88a513321fb45b048cd976a233241fc09b107d2e863e585590f1e162a3acc12107221d641b04b9b8ef22e6a4f5c76d098e032404a8718936b2fe44f548cd96ae239c43b89b488fb045c1f08ba0840f1f4410387fb04110c36240830d08f920763e7896117851a7646388cc821b016c08642ff8f9e158c34e42fb8fae0bfc40e82fa98f70afc4d3457d9202269a2bcc57d0af2278263bc295051e0472466c6a50d5211f2389c9550e2511361ed844d119931ce06b87c698d3158c3bf876698c707cc3e844a18f8e128454f4383857207cc1c14c4183e62f5a600ca4b085d2f06430866e96eb2bbc3e8481f8f9203bc1a381950faa045c0208c7687c3045c02a84c682230f8440f811096df17bc22b845907a210144a2457b8af62cfa586c7c709ca2c324aac4ad0efe25525b6c56315871dfc3b540eb8fb203ac16b831a92671f2c2b187cb095a17b449946a18fb61e743504ab3895a1dfc3804a958fa20a9426a4a7f97c22f4456e8b130e9f22345b744a389461d3a53ec0d7063d29de00b8011046a0e241304a638e7e0c723c7c78d0efe2fb222ec0e1007a1f9433b89a0849b1e3c22e8457081a1b441264a578f9e11045d34a45942a150c59f4a0781c213d43e74a0595660c724f5c9f70f921f1c4f18543185526e648488aa93530e443cf83608de315d4378499194c61f2a4bfc38f181925c65b6843a91cb2b0c3e548b791ca1f2a02ec05d116d23fe256897e817b01b405e4033921200ca431cb550e061cfc43148ef823623ba47ac34703c62a52477c0ad022d09be35187c904de1d4a472c5630bda2392431c4b1095a042a3fcc0d712e21f223dcc56308561ba425289d684df02b413746bb8f9a181c2cd46a38f92035c1a3811e8d27263c4ea842e8c1b1f241a3804718e510f616a843c8af7198c3e489f914023102287ca3b0db6295c4f5450d817213140ad44778f9617ec600423d847a15ea1fcc04909a90ea62218282871f19043318a01142a28f43518a630f950d6e39f87b8867b073c53f43298f8e139428642e587a61cf428742a1976a31a213ec6c90d7503363ec80cd03e61f4210fc7d906820b2447940cd91160fe44318bb5071e087c5ab80cd0fa1095e3ec80d7067a0646194831e819b1f1c3e487d901ae2ddc5f489e514a601e400589f513f2280450a8a41105e0d1c4e48acf185228245d488a5063e304c10b80cd09d22bf4167832906662d1c166809b140a02543b587d7178e1f3436d8391117a2f0448e88f514e625cc2108c3b14fa2d945b38a4504ae09f40c8421f871e218c1fc87c70f921f6406b888b0f561ea433d87d1068e27245d488a511de087c58d87d7059a13a4503421f8fb20d1c45282cf0c6a0c7c39f87030df60ea433d88a718f2230c1ad82d506ba1f5c03d821f18ea202463786cb05421a4c15a860d0e4e103430187f900da11dc17248ef859e1f244df804706b62dcc3b5438f88820fe443188ef11fe222c3d587a913520e3c3e843e5909e1f5a1c7c6c90c6a1f1c3e487d901ae0d1c0f98ba9114a0c7c167873f0ed61bec38183a9071e264453b438f8f921f640f983470c6a2bc439b842f0fae0f941c786c313721e7c3e680b703a20be253bc3d10cd126e65a282a5042e091c14549a9911626a41e584511549))) (q (ReplayFast.packedGroup 6 0x16643ed441d8fa205d440887d902ea07cc452833f0fb205d445c873f083a1aec35287c90ece0b0c392807f010e113c3048075085e231c2c387ca90232ecc3eb47678e4612ec40847258dbe18c418589668d7705d40f98b62883b05d40b987db0fb21a943e4841d0fae07cc5b1822d0d531f6c55f83610f9a131463f441d883a1f6a352c9cf0fa11a7e1c883890ecd046e056811b0231056e3e6806702b61f2c1c8838918d119fe36e87da8c2b2f0c2408586896f31fc1b0413182621aa44e787d0826304c425b87db0f9a1aa40b986dc89a31f2c3e9889d0bb112de03f84b709a21aa40ba861489a3021c22787c90c121f5c36f879b077e2dac21788c70b0e1f2a1dfc7d70c7a221c1df84d08c2b2ecc3e840af8f9a02dc1f08ab5179601bc05740a18142029408545878bde161a20ec7d903e622aa098c1310fa61aec25b86a902e6113c046808b010e107420f86150cfe1a943eb87d1132a231c587884713521a7c3e982a51636181c21a89e904720a2c368872516d6273c3e4469f88561a7c5f949a987b6273c3e449958fa6211c58546a582ea1aa45d987d08cff181c3e9886d108e2c2a30ac0870c0e04c43e9841d096e1aa4161817502e6113c33f8c530c2a1f6409887d30cfe1aa40b989a9010e181c20e817502de113c02486a50d52273c3e846a58f920f6c3e886bd1766283c0f98b5916c61c443528a588c2b21b43e88bb31172283c3eb873f17e904c63e886a9026205d45d945b18e66256223dc6150f8d04c635d81310fae26543e486a9139e1f42098cbbd192e1f5c36f8c4f02e61aa464786bb096e05d40b7844f010e1f44303841f118e21b423d8b0f00921b543ec89cf186207cc64187c918be16945b58b63085e1c442d8863f02621e5c3d48aac992f1aa40ba8bb30fa1313e3e886a902ea313c3eb8bb38fb20cfc5d94c638fb207cc4554c4f8e422ef436f81730d52323c0ba8c318fb207cc3f6424584a209144c5873f11712ef60b986a90fb60e244214bb383e622925c9c5ef154d105e217883b082e1692507ca0f0fb11aee2aa87ca873b1f34303841f073912de3e884b70f9a107c35d81750d522e4a35dc7d70f4612f435d87ca97271f6419f81f311492dd63e383d30a09280e3038a02896f12dc3ec4b0d8fb60e1c421429d8f96158c14e49ff889a1f2225bc7d10d5205d44ff81f3114a0cfc586449d896e1272586c8a513320d2456bcbd50f912a8e0f989cf114a1f2425d8b6093ff05d435487d115461f6c0b989ff0712210a551c6df0fae0cfc0f988a494232d2445949ff93fe1f2a507c17503e6273c4528349067e1f5c636895093ff1f4c3c585d90c6a1572405cb0d0f8d1536091854d0f8d1b364f1810313c90fbe62f879712b60fbc36646a990161f2a23dc4870da611ea098c63d085e231c35481309017202c3ec452d80920d2429684c693e71c0c43d86fe9017202c2b187db05ae0b5438c469d8c7a1a724f7ca3105d9202e40582cf058605d4046808b0fb204b446187d70fb61dfc3cd85e5125a1dac2e687a90f5627bc2408483016623e418f83490e361f4431e834713e6231a4f7c08b011a230c3ed8687059e0b0c3bf892d010e106c096807f02ea05bc22789ff0d521a1c3eb879b08361dfc2f782cf019227bc18a873f1546283c390886d0fa20124152876c941f1cfc38187010f4e129405c842b0c622e4c43649ef8fae1e6c18f89e1069210143e883470f922dac4a28ad713e627ba4ffc719086a025421589b300920f6c5ba48f98e7e262a354c6a90d4a11ea46fc04913d5202e3ec81f30fa11f8641f87188777120c1e8824c835706ac10340cb87a61fc2014c0cb005210a2161c3bb0fb20b04161871887770eec3e881f30fb1161e20289e08a83101421745078f8e2584281c73d095a2a7a1b9c37304360e241b644a1806e140c0824463854a04d21ddcbb30fa605cc50787c70ce20eec3e889990f92149c2b187ca87fb1f1c27584a087771f443e585d7141e01fc3e385f302ea298c4cc87c90a7e20640b98bb308da0d243e9867107a6204c28384b10b9a1f6422784a108c61d543ad854111f202e462783bb1422237c21588c707fa27822a0c08b011a2a62231c5d702ea298c507807f0f8e17cc1e9850913321f242a0881902e62ecc2368349011a1f4c338888b0a0e202c2e687a901161f6454c87d709620f4c2f9867111f202e462787e1054a04d45f5883308c60ffc2c3802d0d761bb4572876a9017085c3e9461587a6141a2d7c3dd14621ebc32089ff0b2a1f2c40586150b5e2b7c0028128976701fc50787c718c61f2a58ac2a5051529c658a87d89417102c4e349d38692208a4e2c1e3138a1f241a384df17161f1a499c9f90f92257c2448bbc921b0b2453845b5941a282c52e8a5f0b5e16d4321481787a20f5c217890d102d234e41189d31149217661887d6909712b463c47458b5e1d122d0c22d137d06ee0dd81b68b330e1442e43118b420c442cc46698fb203bc55543ab875619a442588d291db08844764871810e152a32dc99f0bf6102c438865a8e831f6c36f8bb2899f1d04267471f92661b7c3bf871e944f1f1c1e98a268e8b23c456f87cd00062ec421640098e8a0022068c1990686034264ac121027e26523fdc7d91212229208cc7c9022e1fec08c488191021f5a424c13f03831f2c5188848836b) (q (ReplayFast.packedGroup 6 0x1c2c391894501be231c0978311084e20c44eb842b0d1a01b437b84350e3213a45928a770d3e1dac2df828b043a1b444ad41ab810e0014014844f02ea0b0c08687d900b6041c02487d1054a07cc1ed87d70dbe182403a81ff098212ec215812f077a1eec3e5412f885e231c35241078fae0024304807508f2230408383490e861f445cd81f30dbe0c7c47c87ca820f1f5c03a88c1128a1b7c57184bb11920ef43dd87ca80b71f5c3e8879d0f9a001438687070e1e0e44014808700120b0c36f87d9021a113c304807503a604c40ba817302de05b415281f3040a01241ed812f0e2a06ac03680671062120402d84810ffa1b7c304877d06ca25b421589d70a6e128c24e84b10f8e231c3218bf50e7e042a02dc7d3042e081c0e9839104d61c1c3ce86df0e7e082c21c826915da016c39e81068417231c020877f0f95081e10383bd085e10e410a85690415081e3dd87ca835704c41618175122609c43e98a630efa06aa102c7d903e61e743e680050e1a1c1c387839105861b7c0148087089e182403a81d3026205d44608965122609c43e98a63139e1df44488bf5188e14c2020c7cd03a60ef440286fd014212c402041ab8c6a1c0a095c7d70c1201d42ba87fd02820f6c46b88c100a504363ec810d0fae04b40ba8bb30fa104363ec80050fa218ec22782c3026200a4046808b010e04341d783b507661b9c0eb81db03a605d4095812d176504ae3e882a50012182409585d70f5206ac4518351054106ae3e881f300ea251421784bb03561f440f9841d009210b40168b9b0ed6230c55141ab88f201243b681ff09ba1d341d0412b8fa207cc15280090c1201d40d582070902121c24288c7128a10e409587f70f3a230c3f6412b8f9a04ac139806712ca0124097820d042a19cc39d87390409081e418847900da148428e8273072204ac1888ae283571f440f982a5001218242f385f50bd606ac024876d0e2a0d243fa812b040e121c46382050a8a1372103c83100da081a0d5c4791192121c25d81ab040910b625d81aa883b12ec3e8876d03fe13742a2802c84e70a94103c91304c21f4c116876883571d0c2a28538821b158c3e5405389762b8a020c3e304ea1d4c029812f15da0432014c02904e601043e682c30fa20a9422780870c0e28dc3e4800503a61f641a381f30e2a1a3c024873f10d6120c5e187ca823710743ec407191862662020c7d100e200140e980408177085c466404182620a943e4817502de1f644e7834703e6096415887d3042e01041f1828b02320a5405d4071800a081c3e487d102620e240b781750f8e046c0e982a5045a0f8c03887d90fa21f2435181f3035610b220ec8c3139d0c360968bb2840f05bc0ba87c90f8e1f4408d802904e61b7c00281d302621f643e585630efe0c343a08c690d3e08c438787d10f9207cc152820700e21edc3f9881e861b0d1c161844f0b7e01fc0f9868f08c61cfc52587e684e71f6c3e487d9011a022c46189cf0fa102b6205845e80531f243eb87d9025a273c3e84005800a1f5c20e812d0fb1001603f841d0fb2001416a82d70e310016227841d010e00a43048075059e1f6c0568273061a021c22782c3083a0b3c014860900ea02b413987e10f9a1f6c3b3816f02e61f440ba816d072209c4036806712ca20c42268481118e25140028717098214743e585630efe23e45c48755136e10ac00086270e321c7c049829c861b1c6c4a288a306a20a863e585630f490a760508b2684e71f6c20e808700520d243a18273005221fc056844f083a021c3048075059e1e9c3918721128a231c2c387ca84e71e741c880090fa2182422780750fb20b3c161817503e60c7c138806d106212045cd88f90f9509c6098816f04e5082e5cd802d022f17d43d48ab6815b107409687d88053107401487db0fb20b5c16a8718814b0e44624405d90221f62014c08712e610843318079001615ec520882f13f21f245f487d9083a04c45ab82c302ea05bc046808b00fe04b4461895f1266304c2448a3d102a01743e389e513ea307c4c886190c9e02943e68a4913de2b843e88b1100520a941a381f302362c745fd89eb0d1e247c54780490e7e118c39280ad044a093c4ed8bc314661b945438b77054102860508b9902c502b622788c9118e16e44e38a1b061a10ba052c44f010e181c51b879d0fb2107409687c9059e0b0c0ba816f0fa20a941a381f313d61a3c024873f10d61c942418b09118d01763ec841d025a1f2404382cf058605d40b7844f0fa20a941a3873d03e62b344f5804900ba1e743038a3710d6120c4a287e10e4a1e9c25e852c80bb04c43e482590fa6085c1a382a50be605d40b9816f0f9a010408b8163014a1d4c1f181c708fa1f2c0b4830b095a0a72020c21703e61f241a382a5012a02b438c80c907c609c413a8753103e010402e820a84d310e42168753038e0f8c13484bd0f991f9e4c68bc28eeb231c2c346c783e6118a1f0c79d0d8d08163c887e70eea1dca014c7c90fa20d1c0ba816f00820f8405880290f921f441a38019003a010440f805d040920461a381e311e91aee0f18b8c85e70b3c1a482f30e350bd616780b905ea1e9a296c60706921f24043817502de113c46388c90d76025429647e1946e251444046bb8fa205d40b7844f0116021c15289e911be21aa139c2730fc11a9620788308b33) (ReplayFast.packedGroup 6 0x1f5c167803902ea113c3e58a4b0c2a2dbc447803b8efe17bc37e845709622a6a01cc3490fb21cf41a3883d0f9204d430484e51066135c39288c6806f037c0d382cf0586001415a80010fb22fa41a3883d06760c5401b862b16ee022c0468719118602540498135182600e464587ca80732bf44fb84f700fe257c32086631402291452086db010e12244b989b514920f7c30c8747001620bc48e817302de04c40b1808d0f921f34161812f0fae22f45e38bb5000a0ad45ab817502da113c4f280a100b204140858bfb00720f5c055803b027204dc2a481fd02b605a42e985bf0b5e06d450841fd8216016405087c70f9a0a7432181c7122a02ec3e94037834e1f641a387c9006e13941a482cf025e1f5c1618005089e2c0c48c808b011a1f4c461877d18fa18b434086c30ee2182443c83e707ee1c2426b88fd0a6a14f4601850107dd00de0fe87c7034e1f6418a8001059e04bc3eb82c302ea05b4227877d0c5a1a0463781ff0b7e1ea448c8719185e024c3b886c9006e04120ffc2cf05861df43168c6f0d021f1c3ec800103ae076c0ba816d089e01fc38c8c2f0126123c3b886c90ede04142dd803683fb2c0c3e94037805a00dc22b41e9859e0e441aa877081bf1f64043860700fe0234045812f0fae1e740b6817502de037c0d38349059e001415a844f068e20f418a88c30f92321c262885d05161c4424c86d10e46231c0f482cf076a0c2c35041e983d210642d2847f07b220ec3e541e98fae1e743e4885d098a126439188c718da181c4b68b79182212c4209833115ed07061e5843e835318c44b341a7834e17bc3e541a780fe04bc161800502ea113c0d387d7056a1f640f98135143618543e541a78fb207cc428414d8d9218d44ad8a1b104210ba097c14d02ea1f64097833f1149053609687d88187054449d40af8f921f5c0f48783034e02ba05fc29718e901de48f8b11163900363ec800d12e6108459f81ff187a1f440fe8c28806728c428740158fae1e8c5ef84168023011c1a3876c801b003426c81ff187619044af801103fa1f62008c07717890036008800d002a053459f80330fa10046008821d167e1f64320895f0b421f42019c64112be16843ec402f885208d44e040118fa21f1c3ec8011005e1904019895e805f2cfc0e08c0d10a629ca008c0bf04ce1f5c262801113ca1f1c090813f105a1f2c3e789c90bde13d427987d9005e1f1c59f864104e2257a017c1ff005e19044af80330fa100be0d487d1145e26b411b8a6313ee2a9c309802f123601f44a883ff08c2165c38881d30c7a083205fc0bf0f9a04fc3e787cb0286051400887c70242272427a87d90fa21fec45c834306760ccc3e68a2f0286051441687c70066030c3e6813f0f9e257c2688641044213fc59f82148187083461b80c3046502fe3e682670f8e13643e8813f028a050c3e4826b146228ec0cf8047017e0d1c3ec427180661f4211bc7d9068e1fea0a8c2b300d6072453b4033855a054411b803284d7035c3ec42698c82184a133c7c714fe1f42132c5ef08161e2c55c421d801e005c0a641fd83f607f40a6421582d6082a106c22d143106a6292851313ee2834615407d8c621c844f9401183520044006809b041a06a4008809b00fa06a43ec800d013623ac43287d0841b07fc59f842112e6083447587d8841b24145e2420b8f9a292409f8a3114e62eb2102c839181906a60d4864112be10844b987d90b421f420d4cb3f029a0b543ec415381662dba03ec07d120a30f20a8c8eb10110536269814d17e1033e06781a904d5053649d81c0821f280450a40bf898e29cc6068153021e131c0ab80bf029a031c0a841538f9a29240a98204840f30d430c884914e5081652e8ae883ff1f2c5188595181a2edc09f8a7283570b3c1648ad083330d24469418f84d609942b982b512ca1f32097c1f30fb104ae0708087109a1f2a086c18f03321f92083c2cf0dbe2afa06fc1210ade05fa03ac349171901ce27284f506421f1a037c7cf0c1222b202dc7db12761b72029ca5514d500a64638578804f01bc039826680131f441668b371212009c26a40058fb200143ed800905ae0b5438c4009800a1f6c014817502e6113c00487d7010e19fc11687cd06c218242628a37072201d424d894500a6283c3e840538fae30c43e8404183aa1f2c2f7855907fe12ac2c5400982e62264002c1750fb200140968bb30fa100163ec810d0052021c304807f0116023400281d302620b0c0ba844f0fae002402d80df0e7e014c1de83c30fa207cc45c831f11860d241a38107025600a402d80df02ea1f6439f87d70fa207cc18f8349020e023404588b9118607542bb812f000a113c0ba82c30262074c0148087021a1f6402d80df00a61f5c36f873f0fa207cc18f834910ba05bc0b983c3110605b410b80410efe1f2a097c7d3154a260a095c96d08560f6c29983eb02562e6c23c412b8fae1b7c42e8251020e10ac226842307361a34212839904a604ac402876b0dfa087442a84b280a71cfc3eb860900ea014c24088c709762b8c1a487d103e60c7a029c7d70c1201d4418847900920f6c3e882a503e61db41a48107085604bc2078052820f1f5c36f86f109821bd424c40df80b60b0c3eb86df0fb2043403f8029010e113c3048075011a00140e9813102ea041c1ed87d10ffa0a940f981ab0786))))) (q (q (q (ReplayFast.packedGroup 6 0x38401784350ec61d9433d82310fa20a946208c8903e6022c04687190516230c3de81c9049201443e881f3054a03841c289dd121a0cfc1c180cf0386015c026405196c601440f982a50f9e04fc06883e3097206b40d981bf08b901460478051117105363e587cf01c20d74329845080a30dec1ad404d838a0144026408f8f921f3430787f4805f1f641a8802f0fa207cc564402f8fa21f5c1a887cf01c22a942188763112e08c41528c8903e60c04145808f01161b4446188b9066a1cfc19781a9029a0f2c31a85ff0cd6245438182bb056e00bc1d5817f1332066c37543558f96102c472435186a21f42188c6d706210d463e38765112e1a0c340835f0d920d44221835486bf0c043ec43558f9617ec205899d0792162a1a8cc890fb10cc63c086a082231f240cd80b902210cae27284f5135a1f1a008c0110fa10c564d38be4862327642a94301845a2822104c20908550bfe3e7896d139102be3e48195027e03bc05742f78f1615b2175c7db0cf61e7c3b842e9854a188a168c2c3089e1d2a15ecb5710ed057e0af87da85430cbc06b88f2853b1dfc36f8bc3085e223c540426d87b618244d94261859e0c6a12dc7cd0aaa181c0ac424581c60c7a0dbc6951065066641a87d6817b1f6c116836a80b70e441c2876a802f005c00780130fb6230c02d402f83ee02f4017841b0f9505be53f87d6805f1f640178199005e1f3c1af82a505161b4461483a90242096c0b7825b005e1f3c1af82a505161b4461483a90fb2076c21981d906ae0d7409081b70f960bfc1ff85ef136e1d743a88beb08b20e9c5fe806d07a60c3c21782610f8e074445087d710de09120b7c7d3080205bc3e5419983321f2212dc02f06be0a941d481210ebe2e9c3e5402f8fb20d744cc802f0f9106de06281b68483240c56585170bde0ba4511416f8bde1e045e040bd8fb20d740fb816f13321f24017c13f0f9a183c0a3814906ae0d7409082a509ce08640b8808d09de2ecc01780bd0fad05be0b787c903ee06663e7835d068e208c3e382590fa6234c45288250e7e261c597835f02420a946148c8908820a2c03086d112861cd42f983d3170e2a643de88330eba1d443038813039218e43e688c712ce2a2a0b7c7cf024207dc0cc875f076e18244b6816f10c906663e781f70332113c432419982421f743e38a7f0fae096c0cc8757174e1f2a0ccc2410fba1f1c53f87d703ee0d7441183490f9e18241af812103321f340a181ff0f9628144b68ba709fa1cfc197800107620ee43d487ab0ca2147424580bf056a1a54049425b8dda1d742ed424186be0d740fb880f055a1b441418085053a1d5c3ae81990f9a24ec3e5824105a229fc4e5863910d21f1c39f82bd11fd09061af89bf0f9e0d740fb82ad0506021414e87570eba06643e687cb0bde048449d800112da177c40786d10fae0a843eb835d06be26fc0fb82ad0506021414e87570eba06643e687cb01861f3c3d587a9101e1b441a482eb06be0d744df81f7055a0a0c042829d0eae1d740cc87cd0fae1f3c3e5893b00021eac3d48061101e1b44260842b04b608740a183570fae1f3c0598ad103a608341568c4b186e08cc035822d04da1344120880e85d70bf40a942a1904631c43e3848d0a7e1bbc215825b0656142428a842e83331f3c09086050332177c2f787ca833307dc469896d03320cfc45883b8853b04845d387ca83cb1f640f2899683971f5c0e58a8a852f1e6c5b642898efe157a139c0d7138509c60f5832684d700dc5754267856a0a2a12fc047100d08de48089ac843302e42628b2104bd07ee0fd8218846b1f5c59b82f6843b290c22d4215890a17e450541ff824227243e541fd83e61f420dac4a512b9069e3e381d703aa1cf41e68c78815f1f243e687d7068202ba0c8c3910f36210a0bac7d903d626220b7c44f006e12ba0b6c2530b6505a63e4804715dd058e3ec81e31591057e1648b0c82b70b5459a412f96221f4403b892116861d1a085c33b0321037e16786df07c902ae154822b050502863e489f70a86043a04ac6d1051101fe3e687d7059202ba01cc0d715b5000e5d88adf000600e201bc095006e04bc3eb817502e6001430480a10fb222e40f9873f16c61f2c30080ab0f9600dc0ba88b90fb21cfc0f9807f025e1f5c00282b50586113c09a809281571f6c33f822d0f9a0d843548911098a31b41c88c93093611bc507842b099a14c41cf83af0766271417583010cdd028601b89ce812b00dc4e787c88127292c30a4059936a1eba01bc0370fb61f6416a82d70e3100ee1ec8a2080730e2401c40278f9a019c013815e8073086c46840378fb2016403f8005056a04c40d3883d026a021c227803b0b7a286c01b83470f9225b42e7808b011a230c60980df058604bc3eb803917d227dc4af86410cc601e4005848912e6039c5228a41105e1b6c5248c3d07be186432789e516ee22f45e38bb516ae11941b287d3169222345818afd0e8e16bc459403b834e0d1c3e48609000a0ad403f883d026a0c540b68173058604bc3eb803901be0d240ba816f089e024c3e382cf0fae1c84318803b0c621f5c39082510f9218243e683e908d61214299852f0172058c3e5877f0ac601f443185ef18de179c1f68643005a0fd40b48887092d00ee01d87ca81270e5c02cc005056a01fc0d3883d026a0c540b682c3025e) (q (ReplayFast.packedGroup 6 0x1ecc3eb80ad13ca2924266895f071e06b450081c7081e2dfc6108a5112920f2400583bd105e193c03b84d5169221cc3e988bd178e2ed45f48b7714e6044c58383dd03ca14ac0cd86070f9a1f6402483ef0f662f1c03d87d7117a2ed45bb89f905d227d4244847312e6182c301887508d211c405689e5149213344af838f035a28040e3840f16fe308452889490792002c1de882f0c9e01dc26a8b4910e61f4c4468a7302262c1c269892915f624d401c8b030fa1079660a81e500250af638e892f16dd079658187d080731dfc5a487d3117a2fa43ec8af3169a2d7c3a78b1315ba2f445f086990c3e162442b868517ba2f345dd843b057a22d456087d10d5607cc01c81e508c62dbc17a44d58bde102c4f044d387ba0b82266c7d9099a085c50487d0899b1f642ec823114121f42056c7d9015a1f4c26687d3042e1f6450487d0899b085c2f7873d1066278424586d10d9e1b142068797099a001403281070fde2acc00b88ea899b1cf425682b71036254426642e980f614ac0cd86070f9a1f6402483ef0f661f5c23482e90f8e12b443a86030c1617bc21e873d034e20cc24585c90d9e1b1440e89510f2e133631586fe85d31f643e380ad0fa6085c50487d0815b17bc1cb407b8fb201ec06b8aab0fa101ee23487d90f8e0ba43ec887508d21f1c1e980ad0fa6181c3e6852b0336012403d87d085d320cc36387d0815b1b24056407b868e06f417480b100f50a6e14d8b390fa50a6e0f5829b050e240a0fdc1fb1601132611682a90fb21f4438a81f308f6072459a44c7842e2d3a261ca3118390bc63e98b4905e110f621e87c689830b3c3c744b98fb20b2435c443d895a10f2163c2c7058a02b2259c4ad05c912c61638894895f0b3c42d44a583f224f20efc7db0dbe077a251c0d7100d12861ff8460893b08941278253053910fe53a803714e50f3e4fb87c9079e191421f4497879e114224ac8cf005e1dca228c9f70f9225cc4af84890c8a1142249c95f0912039a248c2c9181d0f965988a8d07c9123e52883c280272bf441b88cb07ca0bc2007c7d90026003c06e8236891b18bc3e9448b8bde2a5223fc0531466143a23ec7d9068e208a23dc7d903e62cba056c5ef015911e65c987ca88ef15543e542c38586113c456446f8436124a235c6e10df90ca63e385ed065111964b1873482ef1f3c2b189c8813f066c3038176813b027c04e810883eb09640fa87c688bf0b3c36f831b15ea1f62144c78d051111764a087da88b7038c07a87c7140e1f2222bc6c91755108e21187ce8223167c43e81110b3911464b98801087d09c619a8270813302643e8444d8fa207cc59d43df85be0f7a1f7c44112861f2430485270ff21f1a050c3a701422792131c1d1071a0acc13143cf93ee0fba170c3e505bf2c4458c41ef8f961f4c205878107a20f2c2b3419d8fa61a0c24a40fd81fa1f5205ec5ff012e0f3c3ef40b583e60d1c5b440738fae074419f82b9016a067403981f3054a0c9440c82e112ee07bc38c828280e707cc3eb838d00e61f6c15c81d1033a02f416f89ca80e71f3c22087d7067e0ae40f9844d0fae0e340a687c90f9e182419f81f300e61d2c2f687ca889b208c3e3443f984229bc1d540558f9203bc5498055151110f63e3873d08f510e62788490886b11fc4d98c66886331ac3eb442d8f8222521d3c3a7142a285c4148268878728c43e58ba3078623c45248c1c88531e343bf8366884f18c4402442592e6122432241c7942a26ac1cf401d854a00740e380ba85f730744d583ae833b1f5c19f82fa81d71f641a080ea82d31f240ce8168884717cc45644218fb210f45f241c38f8e1cf40e1441d8a161f1a207c3b90db510063e784f30ffd0f362fd8a2683870f340e141658f9a064c0b243f78f96102c3c58476829b05343eb43f595621f4a1cfc39f142a285c4148b7e87df06b45008a17014227945bf43eb8fa60fa631a878b0aba17620dfc3b3077220bc36d81be87cf205c3e3404d809a1f3a073c1ad01cd0f965998a2a87c32ccc51643df9666249203bcae100ed0f765708b1e87b71d1c03b43d98e8e2c7a1e4ca690c310f0e5348c0c877b13dc520400b89ee002a03cc079147d0ee603c8a40876701e400543b187ba1eb21d7c3dd0f5d0eae1ee8a3c874f19043bb43a18c82198a1cfc4210eed0e3e1c789ee8737160c2c04237846e1f621ccc9b90fb10bb61c782ec856f0adc3e7439798b61f2a02bc8c300ad02be05787cc85ef0bdc3e942a185421f62085c10b0fb107fe09f81fe807300e43e4425f84be1f22139c86f0fb1076e13987d88083076c02043818dba1f6a1bdc6bb0fb10d361a6838086d712c425041df98d21f6a0ddc1df03750d7e3c485f086b708b4643435197521f6218ec38919250c065b687da810730bc3ec4025810607b407c802482db08940b642b7888e2b1a124c6df0d41071616786df13761f5a0e1c7c70bda212a0dfcc35099106ce0f588c4835b1084331414d816e130a029c7cd148e23c402940cf883e1e8c5c2408f80f2002c520882e80af1f6c1678b370fae0f82028c25918e500be0178051154a1f443ec830110aa1f2a028c02f089101363e58b7b081617bc61f402f8fb200bc0f987d0805f013401783510ec61d943e580570f9e034c028831c80af0d6c2524051886a1f3c16a8719029901361a887cf0fb2) (ReplayFast.packedGroup 6 0x2d1c0a6416d85be0f82033c06704ea2b52074c2a506960744074409994be05b452e401b83ce089433a40198032006c04c42978fb61b7c14b424984921f6a150c7d906820ae4150436d8fb61e740ef434d976a2d5c4468c5c861f30641d342c7914a214423682cf00f90ac657e8af3106e0f82038c7d9029201c214fc5ab0b45096e5898c1511b1072e0e5893a847305344e8409786820b2404b42078a9e1072009cbe913ea291c3e68b490fa61ec458383dd002601743e841f786fa0db20f8c73712b1025e06b82708017110400540918fb61e6c5c74031928a1b8c0da400b8fa2002c364840b0fae17bc02487d904b201441a387c703e20a940f98aab057a214401882cf00fa18d43c58a8117ce0f9c04880970fdd07c600587d10fb209643e3834700a21b2416387d70bde07cc55582bd10a2256c1678a1c823f1f6c36f87e9052d04760f584c682070a9401340e9823e02ea005c4410015009e0f9884080171f4c3e8821700161f6c2b187d7004e1f644a781f3068e1b1c17888511412024a06ac049017214a408a40bf8f9a15542d587e30b0d029662a83c2801711042f787d90016158c3e981210aaa1f34074803304360e241b3878d0fa20d1c3eb89110d8e0b3c49181f3143601b64c68851131501962bc8b548067116c06b843c80171f443ec800b089e3222005c7d9004e253c3e8800b00660b3c36387d70206009c1a382bd00c900ce3e887d9001602fc01387d7068e253c363825b0206019402e8afd17d217bc49181f3143621443eb807d148e1f3447889e514a60ecc48b8b110fa21f4c10d888d169225145e180a5131620ec2178c49182a003443d864707de12f42708391160a01b45ab851b15aa2c6426c8275077200cc444891d040e2484596814d10e60fea05fc0270fae0d1c4a786c70fa6086c08180650bde02fc2ef8037191102964c5807d014a10a2032c25b0f9a17bc3e3843d07a61cf4256829f00f6251403286ff00fa18ac41d80d50a0d040e013840c817f0a7c3e683d30e7a13ec0818c2300ca01f405f41038bde196425840bf8f9a20ec2178647080a0c3c3454065895a17bc167895104c222941ff81f713460f14379849e80171f443ec86c7004e253c1a387d304361f5c2f78049085a08e401b85df0a461f5421d800b059e1b7c0f8400b8fa208e421f80270fae1f4c3ec821b068e253c21680490bde00dc2ef85230faa1b1c21d805d15fa27e4005810313ca294c26c83b9105e200c4fa8489117a2ed45f48bc716ee248c26482a503e60d344af8a1b12e60a2c27f885104d218541d5829500fa305440a8c1f023a02fc03242398fa232243ec41f1894a07c423e4103868e08e402e85ef020622e418f82d703ee242421982b088771f5c2f787c707a61cf42568b7500f6153421d86310e4201f426086f8887717bc2a08be6885b0e242378a2f08d9056e15e847b02b5103617887d887d307cc23d83e916690fbe3e687a312f90fa600082d508fa141a1f2c2510ee90bc6220894f15550ac62f78abb12c212ca11cc0490a36048c3ea41ad844a093c4c541038092040c3ea851b0a4612ca056ca49015906061d589ab184104765ca811d06fa0d9a06ac4190c8d02fe0ab8a48816306540988180807330840d640278fb200e42b187db0aaa1f34090852b033601243e882b100a2009c3ec87d1056209643e386c90816066c024852b007215543e683470162158c3ed85c30bde07cc06a823907d211a448180bf1045009e1c4822d03e60a940138858817f0b5405f42e983e631ea158c7d90fa20d1c01c85630fb615543e685c1024214ac0cd85ef00921f4c1c4821b05620d9c21e84a3172a07cc27f42e38892102462b42c58cce2b2a06ac04901aa11a422c42bd83e611f214dc5ef0f521dec55b42138fa619ec24641e58c6a2f4a0e3c1f3062906b65248a5109860f220b3cc4507c9053658284d2815b3084247407b85c60b1428240778fae0e340a6406595fa2c443e88a3116921f4c60e83c9025e164443983c3160a0f9458c801305e20f5459682130e8900fe0f9857c80732ddc29589f9033601243ec8be908e621d4244860712e61f3452481ad1402071c207807b176a00e42e385cd14e606fc61a803f0fa62d2410b8065117a02b44fa80d70f662f1c03b852b03361f6402480ad0072171c2f784ad05ca048c25187d080ef27945bf8c2114a20f0c03b887302ce1f6406b87d3042e1f440f983471412118c0834167982a059c02e87d082cf2bf458283dd0026044c4af8a090fa1041e4288092815b00e42e385ef087901963e685ef0fae1ecc06b843c807f11a443a85ef0816278429587d9007217bc01f85ef072d00fe06687db12461f4201cc52b13f20ba44fa86070f9a122423989730c16180c43a846908e201ec0cd87d900920fbc3d987d7015a279452484cd12be0e3c0d68a01038e103c5bf8c2114a225241e4800b077a20bc327807709aa2d2443987d3042e223445e8bc7176a2fa45bb85ef13c210340f28005020e019414d8afd14622c141ee84d312522bec49a803f13f227d44af838f15fa2c142f789e10fb21ecc5e387d7176a1dfc01c86e514be16dc2c182bd16a900fe3ed8c15002e2afc461801311d600fc372842d02cd079629589f905d227d430387cd091211cc4b9860b0c0621d4234847100f6066c3ec804907de))) (q (ReplayFast.packedGroup 6 0xece4398bdb029a096a1d8c349058d006600c8a7904b50eae0e58ba2873f0dc41b3410f821e0e9a133cbb9117a099a1c5cc45160a0f1458c8afb165a24d40b6838a84cf24d4133439392522a0c18a410f9356043a17bc9d110e62c4c4948bb9121e0bdc133426f873e26ac073425b924e274457d825a84cf09bc5f082670c910bfe49c82fe871709bc589838b0c91099e34c8266871729b4133434d93a20c5657d8b13060b24d45dc82ff853e2f84324869905250bde56e893685e32d7449542cd96ba2dc215ec3b3122d0a9e1d9882e853f304c47442939826242a137cc1511d1099e60a890a84c30b3c24840d98faa03620f7c86103dd024e1c58092822b04543e742358f0e1f3a0fdc2bd0fb107d614f87cc83ab17ec25941c388ae1f4a010c1d503850076010801c83bb302c3e740bd8da202f20ecca970fb1072e0c283b0834f116c13041a188b625e20b3c1670fa106161d383aa81cf039c50a41158f56182c2f04107880a118207ac41b05fd036608a87490172066c2cd404d8fb61f643eb82c902be07e40e540318e26251a001c7d901ea00c400187d301b20b3402687d08007000c3ec81810fa1036606c80030fb206043e840d98fb203d401882c90fb60362018c0030fb21f5c08381a10fa600c40d38c650f8e07643e68185027601343e841d98ac61f5c1ad8a090fa1069e0d387d080631f5c0ec81a1020e11043e9840b0bde215436489e108ae0bdc5fe8aa506ea00c20ecc7d1034f000c3ec80ef155506863ec800303021f42002c22903d600120c0c0370205048e3c08408820f1f6c00187d901d21f42002c29304ce001207ac003139e1f42074c037191103663e985d910aa1124552409383420a9a001c7d10fb2000c50482170462176202fc83b082501360fa84e91411004e32f866113e5000e00987d30cb6000c00987d30f021b24026819d0c69013600180130fa61e0420585630bde21541fa81dd05fe033402640138026017c1ff87d914521b1c3e8405f8006004c3ee81810bde1f640498013000606043ec805f00061f642b1860705e21f4202fc7cd071a02dc06c80f503f62cf402f81030fa1036655587d08127069c3bf84ad0066018c39a84b30336181c0918a910f99018e39e84eb09da296a009c01308661f1c0c080030542024c00181810f8e018c150877f0fb21ea43d584410026122c243848307ca0ffc2b185ef0c0e15c420c8ab90e961d543ad88c701b2147c2d285a70e7216c206cc1d503b2036427c84b50fa227743448bfe81271f341c680b708821f643e889dd020e011411a406388821f643e380d703020d0400185630bde22142f088af03361f3446d80e90fa1004e0c080130f9a1f643e380d70682018c3ec81f30fa1018e4bd8bd9071a1f444ee81d1054a0114182401380260a943e840138f8e1f6406b87b503020d3454b8333114e304c1a08851109e095c00180df14e6257c1d083b313ca0e9c1dc882f06a22bf44018489062a25cc1d58815186a0f6c1f282a10efe2ed44fa82170882158c5bb85ef05061a5450d8093153a2f240098a61149e0edc3e8800900b60744031401385fe27e4066897f16921f4443981d1002609bc1f1434d8fb207cc3e843158fb211340c041a7895a1dfc2f7873d034e0ff452d42658f2e27ca0c0c7d70006060422081070fa106063ec818104ca1f442f78c590879099606b8aab0fa106063ec87c701ae2aac3e841078fb217bc019834703e61b1c083415b83e6056a001c7d90fb608b400185990bde06043ec80030fb608b416489110882181c4a78bb30fa106063e689810066229a001c3e914e606040018265069a1f6400181eb0882267c3eb87c7095e0c521a6c7d316061f4218ac40b088217bc1f286c914361154333830f8f162fd44a2895684cb29cc1f4818100061f143ed400392be0e844b98493061e103c61a87db0f9a06fc52487d708821f6460a8b770bde2bf41ed826500660c544cf87d3169221cc5188a3b14a2000c0f987d080072fa43e8834d068e0a940a682c700062e8a18ac7d70f9a09943ec85ef0066257c4b98493061e0e840df840f186a2bf41ed83e5091211045bb87c713ca27d432583ab062a07cc3e8431597d21f441f383470d8e0af43c5885114360b3c4c542658fb21f6c15f85f7072626043e983150fa106063eb84410fb21f6c2f785550c0e177c0c081eb0f8a09941fd87d316061f42132c7c700ba1f420c0c3e90882002c30388a90fb215544a78be90fae257c1d083b312e6124c18783b9105e12245bb85ef14e62bf440181810882181c2aa87d9129e2aac3e8418184ca267c3c3841d13f21f4432283470d8e06041638a1b102a10bc61a89fd07b60f9a132c95f07420ecc4b98493061e0ee44178afd10061104005860711521f642aa894f17d212242f787c713ca27d432583ab102a30d41ed826503e61f42132c3e708161b245fe87d70fb2099421782c7068e1f421fdc4ad088217bc2058c090f16127c63e8633099e25d21f3cc150fa62d241fd83e687d310341e982a90fb21f6c11685ef083a04d45f583ff07d21f4220ec7d903e61f42206c7d90f8e1f6c20687d903e61f42206cbc5010a020446182bd0fa10fee51880a487cf0534439834c87cb110412783e482db2d5c0b643e187222b620b6c8e702da2d721e2cb571256249c5ae888d05bf) (q (ReplayFast.packedGroup 6 0xfac110844117fa061c3e5802908161b2403485ef08822ff41af88550cfa19e435e87310ab206d42f0860b15e1061e59183170e4e12ac540846b059e2e8200cca7f0fae1f640f98be9178e00a43e580db00d2015c1c482a5045a005c1c08367088229cc57e895f074231944f283a707720a9c40180030f922e9c2aa840f186a0f6c52486c9081617bc5f583d105aa27dc45e8bb516ee30dc14589730496122400c40db80d203a43ec40698f9601a401481870f8d01a63e78baf00d200a40fb87cb0d9200bc2058b230d6e1e0431a827d0f9e1f6453f80e10fae0a741e88a4b0fbe110c3294069805207dc02b87cb054a1f6401786c908162eac10d8b2304ee0f8c3e7838915aa01a40e480db007a02c2032c183007a042c032401996222bf45a388730b5e00620fbc7cf00ae19fc3ec8c89002e0b5438c405780521f2c02b87c7030f267c2218c890fb1015e3e687cb00ae00a41f38a7f0fad03563e584d50765015e01487cb0fb205a44cf87c700ae0fac06a8a7f16a61f5a02bc0290f961f640b4899f0f8e07cc3e686c9191208b42cc87d700ae1f6464487cb00061f3c045808d0235015e3e482190c1e2fdc52580e1011602344c2805707220c744e98c91097e106421883cb129a0aec33541698886322202fc4c50c1e017a0a8c95f0142292453a85ff0bf620344f284510c9605065288204812b2bec5a6826709822c4a03ec1f30626054400b855704861ad2014c1690fb21f2c3e9807d005201fc3e583cd0f9e038401e82a5016101fe2f7844101d22e92014c07d02d21f640f987d304421f2c1e6818300521f3c06880e1007a042c03f828f05460a34045808d11860e0203fc7e50cee0252032c0e101a207cc11084ff030e02c43f28677050201fa014c7d30fb208840b481830f9601f41e681f300520344070803702160e24135839f021900a63e5807d0c120f943ec87d3088214640b482210e5e1f5c45e8bb5178e2fa40f98b4915fa257c1d08a730f6a299c52b840108b613942b0855913ca0e9c20781bf186a0f6c43981f70c5600043eb89510c7e00a416b8b3516d625140d589f307221e843ca873b0e7210a451c806480530f34411878f19221d64259814100521bea0fbcb57003a000c446838913ee019c1348129015a05345bb825a821b0a3c086418789fe0a1414a810c83070dbc1be8366821b04340c187e4816307cc11084ff07b2038406881f30442032c33b89a10fca025614a807f830e0e8a03ec0b10fb21f241a3816903e61f4c11087cb09ae11ec03f80ef091a26644558851059e0b543eb87eb0e3201f41f2809514960a7203fc7c909ae0d1c0f987cf0f6a2dec2f783e50ac6124c49f845b11a617a408a885100fe0b3c1a9829b093a01f45e188c707a2292c12686c50c720992065c36f03ed02c63ec87d30a3205a4110872f0fae1f241a381f30f96135c23d84dd01a203bc4cc868f10a20b3c16a87eb0e320f9400180b1012a292c4c58945085227cc1be862b019611bc59544dd8f921f640b484d70fa61464110872f0fae0d1c0f987cb0f9e17bc1f2803310a2229416784d881971f1c28383ff019513663638389149610a44c544d7888611044e644cf8fae2f0c571834910a105e65eb83a9174d05a63e687cb02f21f643e987b509aa1f2c3ec87d30f920a940b441f58f9a156c0fa81f301c229fc26787d7059e1e74266c945099913563e6855b0c1e08640fa82a50d8e07cc11083d90752292c1e684cf83e6038453f89af14c62f0c3eb43b3854a1f240f983d9133105e63e5895f15fa2d243ec87d3044207cc28c8bb5111a16645e387d7117a2fa424487cd0f6a0a940b4817916a62d5c3e688f10742291c15e80a1077211fc48e8b7719122f5c21f8973186a0f3c1d943cd879a1f1a266cc4916c20b1a24dc2cf12a20d841c8849a87670f6c1d941798fa61f6415287cb0f9205a61a387cd03e61ed41ec899a81ab29fc3eb81f304421f2406b834703f611ec18f82c705aa1f241a380d70f9a1f5c3d181f30f6a107c38c809f0b3602e425e8169099205e407f80d5142621b415a83a889931104005886c8987140c3e34307860e2ed2260c88d150512a6446892883871f4c01781c282b7056c3ec40198716006c00c42e58a7612a427282e480332d1c3e98b570716053400c44b5891225cc4af8a3b04de125a259c349068e2b5a1ecc2d505ae1c6425143458da61abc3cb8ad085c30f641704093868a024a258c4410be63022257c2c114e10c164658304894b06f438c8102894707cc42044958fb22aac334845b0f9e181c39a44938fb2250c55544918562096a247c9e9054a21040468a98891b1f641a382bf1335122e0ed81f30fb1009e156802688e701e41534471810e0ab4420446f85460a3c1464469855a2414420430596ae2d340b6830488c325dc0ee445985720cfc0f9882288af08c433d8a84889f2f3c413444d92be113211cc927168e08e418a442592be109221dc27f0875099e3eb8bc704cd11364b9848900b1112630b87d8887b1ea43b7430596b60c1207bc0f717b110ee13d8128800b085c0024433976a0c52216cc1d14de0eba20ecb4d0819104e24089e0860f0c1c57c440d911a0e4a050c3a101410f9e36f83e687f71f6c3cf8b8e87d30ef436d43e78f02156c3ce8494876f2c141e2816d06290c1632b864d0609) (ReplayFast.packedGroup 6 0x24745ab84ab13f62ed404c82cf0fb207cc64482c905ae0b5461b843f0fae2f1c60f8c35093a1c8c5d183db12ba2c143e98b4917d20b8444682f680cf1f64033829d02dd019e48880030f9216641c083610fae1f341c885a911b9015e3e880650032049c3e587d900ce015c2f780d508822b940cc40d58fb207cc09380650f96019c15f85ef0f9a03540c987c90656181416882a5108103563ec8067057e01943e980d5038e1f220ccc7d30386102c3648bfc83270ba424a87c6824f019c2fb87d900ce146409380d50fa1049e03280670fb214643e982bf0f92071c3e840d58f9a019430287cb0fb2019c3e98555057e17bc19580d5133e177c5d787c681ab11040324057857e17bc001822d12221f2406a87510ebe032c1b987d30ca207bc20586c910aa0d54100862908a611542b3896d0856172c02b40d580061f242fb87cd0c0a1f4400187c9057e08b448885ef08820cac07485de81971f242f787cd0c0a1f4415f8441065603a43a540b3975e0cac5f7406780ce1f4203ec1e704a2049a033c065003203543d487570eba1eac3e5806707d6088405987d903e6110412584ff0fae032c12587d707d608840f984410f521d743d587510bde00cc1a38b2f01a222941a982d5166a13241f281690c0610bc3628797077618e403e40cb8f920f341df8183004e0ab44078081010a1a5414a88c302a6032c4e9882309320d0c19d87e503260e24035850c83070f9430486d881ab1f44059867f0f961f6403383eb044207cc06a82d705aa2cd20b4c3e5180104360a98ad081ab01943e5806700321f6422080b307ca07cc1f582210e5e1f5c1c483810d8e1efc1678a4b09b210bc4a283ed0e72223c03e87c9077e1e8435986b10f2a25ba068c033068e0b1a03ec34714f9019e3e887cb00ca000c3e483cd045a02cc3ec801903e60a942208a7f00ce1d7c3ae875701d205dc30480030f9213cc22d87d70c021b1c2f783e51496136406a842f128a324428e81ab15a618ec104893080cf1f2c03280030f921f64059822d079a29fc3eb88bd178e2bf44af83a101420ee415380d1081e24740f98441054a1b1c1c489f716ae2ed41c08017059e0b54086888d003a019c03e812912e61094518803909120f9426c83db0e7a2fa44f282ed160a0f741ef8168821b11044fb85ef12be1f4c2ec899f0e562fa44f2843f04d204320b4cafd05da2c145bb8c8904b610fc18882b0821b2bf44af83a101420ee4153840f123a30d41ed8a490f920f345da87d3168e102c4398b77166a2ff44b984971176294412d82050299034603280190fb207cc22086c70f96000c3e483cd0bde086453f80d10eae03a45f7845b01a903463e5801900ca1f6405980030f920f3453f81690fae086411681f308821b1c2f783810aae060c167847906e2292c26c842f0e7e034423c82cf0fae15542f781a104c2066431d8597094225b2068cbef006e0384068826b021604320b4c7d700061f2410c822d03e6110436383890f7e17bc3e981b5081618d448183810d222ff416780e906ea262c217894517de1cfc1e081a10e2d03561f28a4b099d02ce3e880650f961f640b484410442092c0fe87cb00321f6412587d700ca05a422081f30f9a15542f780030d8e1f243028219017e08f43a887ab0eba1d5c3d4894b01aa2fbc22d84cf07a22ff410e858301662d5211ec7cb00ca1f640b4824b054a1b1c110844103e617bc1f28a1b085e1f5c4a287cd00061f2410c80e905162fbc22d84f3058e126c1a481990e2e0e440e9823d06cd09363eb81f301120204042845b12da230c31f8b630e2107f63eb87cd0f4607cc2aa85ef0c0e2d4c3e4803300160d1c15782c70d2a07f2125ca7f18c6116c26141698fb207cc3e687cb00ca17bc3e981b502d20fac2ec840b0d921e2c31a87c7000608ec3488a7f01d21f2422087d717de08644818bfd08b60dd42178945058e0f041a48585096d07f650d8c48816312ac5aa83ad13aa219c2c640658fb207f43e58065079a1f244e687cf02361f42032c7cb00ca07f43ec87d1036a1f3c070803d054a02c2121c087191107f63e580650f9e1f640da80d50fa105b6202841280cb1f6403287c702d21f2c1e687cf07661f420b4c7cb0fa6267c0b487d082370234045811a812b12a404a40658fb201943e7808719121f42032c7cf00ca2ebc3e840658f9e1f6407087cb04861f240b683eb0442019453f87d080cb1f5c5a987d103fa01920b6c7d90f9e05b433f801705aa1c6464487d082db1f64116859915fa257c1d0824301420ee41538451102a247453a8c3507b62ed45f4848912e62ddc3e587cd148e2f6c4788b0507ba0f7c1e28afb04ce2c4c0b688cb07aa28c402c42438f9e1f643e889cf08f60b5438c8c8884270f542da8112841f192c05241d58c4a07520fbc0a50a8616d44f283aa83871f4c364821282b307bc3ef409f89021f3420281590336027c173817e836b1f4c20581c2830f1e3420440db8f461314302841680ff251421782f3058d01a62208c4280531f2c1f582210b321f5a00cc7d10f9600a406d87cb00520064034807f170629fc3eb407f8f96006403480030fb201fc3e440db8cb61f1a02bc37915fd006601487cb030e006406d8056830f196c3e340db8712083a00cc0290c6a1f2c3c580db00d221542f780570d92102c53f87d70032)))) (q (q (ReplayFast.packedGroup 6 0x5dc07a89b3059e0ae43d484f50d0e18ac243848510a20c0441089590f861ccc0c1403994922bf44af83a100ee27941d383b9054e25cc2448185102a247400e84410c961f1c5bb80190fb61f244fc89f5071e00e458283db07ba0f7c05b87d7178e22f43cd80f10fa62d24446814d0f96002c14b81df17d21ab435384750b9a29cc0898af3169a0e4c5da848b0fa102de03b87c70f921f3400e844100321f6c1c68341016e1f2c1f282a10fa202c63bf80d703e61b1c06f8851149607c44c580b0823f1f6c0f9833f0132208c3e982cf0efa0baa07fc7d70dbe1e6c1df8563030603d4259849d01c211b207dc601023d03c63ed879b0dbe1df433d877081330ab40f9833f014501de3e8807700321f6c3ee801d088217cc172873d07a600dc0f981810d8e1fc450d83c71552026203bc01d0f9201dc00187ca814721044118081010a2cda03bc7d1003a110405187c90be600643ed81f301e201dc2b7879f0c0e1d2c06f84eb09da1fa4185876a80ef1f2407880d7003a09643e98217054a0d1c0f9873d00321f6c3e686a300ee1f2c16381db036e127446340778f9a1f5c03b8907112602dc1c682cf01620c2464240f18f92007400c80630f9500863ed802101cf1a1c14b40cb856e3232031c5f30fb61dfc25680330986106c555806280430ff4010811e81471f443e4801d04b206043e9401d803a1f2a04cc7d30efa1a6a036c2b9135d017e5cf865505fd015e524895f074e25cc32581850281007e5fc801f017501565548158809f1f6400789af03e6129416087d30e321e04554841080971f4c55285d8807b1f6c552824706ca0f843b5401d8fa200743e787d900d2023404589010cd21f244d783cc803b026403680190fb6017c00e83eb007a1f5c24e81910dbe012c3e887d90206110c065404b8fa21f243e7806d139d00f63e8803d079a01b43e787d901c22eca01ec09900be01b43e787c9032a03545cb804b02fd00763e880190fb601543eb86df117a12745e387d90f9e013c1e680e1013200f45f48b5700be12244b9806d16ee1dfc5da8a7515fa257c1d089cf192207cc3638069117206a44fb80a108a2208c08584430666231c21283b9102a0d0c525821d04f20a9c48e8c35015a0a7456f83d307b610dc0b689e502a2015c582812907ba0f7c00e823880ab013c3ec87cf079a03840368bb30fa1013e03687cf0f92273c3e8404b811a1f244e781950fb22a241a08a9111e6015405181cd0362012c19b8339009d028e1a080ff01f60c9c0518ae68133039c1e680190fb601b43e787d901c2026436f87d717661f4204cc0e7079a1f3c3ec80e100321f6c03687d10fb21f342ad877f17661b1c03487d708860262073c7d10f9e1f2403689ce81ab03c406984c280db01b400c87d10fb612743eb87cf013e1f62058c7d703a20d2c17c409f825a01a2036c7d1013e017c3ec82cf00321f6c3e780b101aa110c09687d70f36032c3ec81f300321f6c3bf87c90d8e01b206ac0b107d6040c3ec40cb877e231c3eb86c7149610bc20a898d106217e42fe86d5068902c63ec81f3013e017c244897317d20b3c5bb80190fb61dfc5da8a750f9e2bf44af83a116ae1b1c0348443025a292c3eb8bc7117a01b43e489f701420f3c1e684250772205407082a7123a30d41ed80ad149229441028b0507ba0f7c1e283b7062a2bcc065843704a2101456f8a2907aa27944a48bf9003e04a45fd801d0161032e52487d7085e109c4f28213146210b2058c2df13a102b63eb879d098a133c014c251005101b652587d90f9e2a8407783470bfe01b204fc0190fb6027c3e8406585062104032409f8f9a156c3ec82cf0efe1f3c3638069088604b43eb80998f3a1f640f987cd0f9e292c04c87c9079a12fc30784c501c2133204cc7d90f9e03bc1a38851013e262a034c2a503e6040c14180658462176202fc17d03ba1f1c07184c280af29d457e83a101ce0ee41538803030a205461a83db16ee29240568b0507ba0f7c1db8af307aa28c421640298ab6017a00cc02900ae1f2c03285ef003201a419480b101320c643ec80cb0ea2222c3ae80d5070e102447687d281ab1f5c25d87d103e6274c4ea82fc81971f2c00c806500ae00a403480b1013219fc18c4099800608b448880990ea21f640658ae508121f4a04cc67101321f4a058c029057e1f62034c02900ae1f2c3e480690fa21f6455581fb03e60d1c22d87c7189a129c54f4099830e0d8a034c029057e1f62033c5550b5212f450140418f9a15543d1839c80531f2c03383eb00ae019400c822100520c64034878f0fb201042b2815f0eba02c2020c7d7093a19fa014c7cb00ce0fac1108057095601943e480290fa21f2c00c806500ae019c3ec82c90fae0fac11084ab059e1c8c5aa87bf01320e240fe40298052127439183630f1a01045aa86e10a0e07ec3e840298f9601942f787d90066019c1f5822100ae00643eb85650512087c014875d146901a61f58221095617bc167806905921f62034c7d717aa1c8c25d83f10e861f643e88b5505ae0b540f984410f121e143df8469072206ac51c80690c7e09b41ff857f13ad026616487d70ba2172c1c483ee80cf1f4411680570f96019400187c90652094c127822500ce2ddc57e895f07421f2c032800301420ee415380570f92277c4fb85ef05ca27941348c21102a) (q (ReplayFast.packedGroup 6 0x1eac005805b0035002e3eb802101a20a5c3cd8bc300220f443e5800b0fae0b3c22085ef0066000c34e81830992231c0b4819b0c061b143cb80130e360bd41f988bf0231006e1a3895f074228c423980790fb61f2c3bf81f316921f4c57e87cf14ea0354238880310a225cc244826f0a1e28ec61a83db10e602543eb86df013227d433482c7035a231c0238099068e1f3c0f9868f066619a45da87cb01aa02543eb82c704ae2fa44fa87db0dbe22f45e38b4912be0e84518847315fa29d440180790fa611c4244897304de143c61a83db10e62ddc3bf80190242106c3cd876b04621a1c27f80b116a620ac00d8a5d02d6055415583a48037028c4f2864b03960f0c582814d081a2d3457983d5183a29240568b11003630e2058c7db012a1f5c36f801902421f2c3bf87cf03e61f4c238834701aa214433481ad176a2fa404c89f5117a2f1c5a4895f074228c42398afd14ea200c03c848912e609bc2878c3507b621cc51d8b7713f2109462a83c3160a05342068b4d15e60c444f284ad0bf6263c33a8b2d16222c62023cb57111a085c1528135124e0ea4023821d13a20f4c0a689e5041d028e25685fb09c6263c0ea4099812a1f5c45e8bc71692257c1d08a3108e62bf453a880300f21f3c0f987d308e212244b9826f0a1e30d41ed88730f9603541a38b770fb61dfc00c81210f8e278c1e684ad0bf6192c0e589f917d219a4163898f176a2df41e18311160a0534465841c812b1f3c3e5809f139d018e4158a1f13cd016e3e5806303e61f4c00c805b08f9018e00180630f8d024e4af897309120eba040c7d902e20c3203fc7d31692025203bc15b06b207ea008c2ad0fb207cc008405b854a040c0308008802311f4008809b08d100463ec847d01920042028c7d7059e2eca023c7d7178e22f402d401980321f6201cc133183900de1e885ad05de175410e402798420f945be401f8bde007c42a840b0fb61e043e383d3133e0804221802707ea1bbc039401f8fb61f24001805104b2011c33d8b73019a226a00ec33f0572208a00cc01d00321f6c01c8037003e1f2c02fc7d30efa1b2431a819d0006102c42a87c908720fd200fc0190fb6007401b8039003e1f5c36f879d0f96000c1b683010f921eac3e887d7098a18143ce85ef0dbe010c2b781f3030211043638bef02a613cc27a8ad116c20b1c1da87b907fe0c0c5fe8c5080b72fa45bb8aab0865007e3e8801f00ee02643e3401f8fa200743e580190fb600e400187c917d200dc21c89f70882181c1f2877f15fa257c1d0807713ca0e9c1dc82a712e612240c28815123a085c446856f16ae1f1c5bb81f3054a060419f81d10d8e11641fc828b104629cc4e48a4b176a017c1678c3509e613d41ed885113162f2400f8b0507ba0f7c493831513a205345a48247154a016c0c7401f830a2f6c00f897e80bf1ca454e8275090610d2021c7790e76045a01bc0370fa101062d789ed071d00de01c801d0f96000c3e480190fb61dfc3e6803700821f3401b807713ca257c01c801d0f96000c4fb82690f922bf41d083a707720a9c207891d14921f1c0c0826314e61f5c5e38c3507b628c451d8a51040a2c141ee83df00722bf458283dd003a00643ed88bd0efe158c2f780770f8e2ddc03484410102021403e80b717d22ed424e83b70cea2cb45888b1880831f4c2ec840b10aa1a0c22b83f50c021f5a01bc2a503e600e400e87cb000627dc3e480190fb6158c2f78afd12be0e8403b89e5074e0ee4153840f123a29243e68b570f8e2ddc4b9848908820f945f486c700d2292c21f8037153a30d402b861d07b62c141ee84f109e613d41ef804b078a223410b828b0082085c4468a9d17d20a940f987db0efe2bf41c6833f03a22ecc190804310a2007c1678bb5048e262c0898b4917920c12020cbc7007a2d240a68a3113a2113458982130cca232c02f403d8fb6110400187c90bde00dc5d287a90ac604543eb81530dbe187427984f100961dfc4818acb042a2a94123803d090e0c041f1842b0f22074c39c87430e2e1a5c28884668073007400c87db0072028c2b780b10fae0d6c02086050fa2110462087cb0bde03ec27985de8083006400e80b10fae03c43e980a30fb61b7c2b7879f007201dc3e387cb0efe077c14b87ab0f521ab435587d10bde1f2406b81f30d8e11040498047068e07ec555885102a60f94020811100fe1c042c18bfc8163028c01c80770f8e007400c811f0fa1028e3e880b1003a00643ed86c701461f5c36f879b08821f2c14b81df0d561eac3d4810c816f003c54c40a380720aa403b87c7003a134419f81f3014502c603b87cd00721f1c00e80190f92264c3eb80f10fa61f44049c2170f92024c0cf80d700d60aa40f9860d04be203c23482d318ee07241bf8b4a8073007400c87db088200e42b7879f0c0e02c45b580cf003a02c43e8801900ee1f1c05b87ca819f1f5c36f80cf077e20ec3e540b18fa2006400e80b10fae1f6c36f80770f8e1f2406b844103e61b1c1a3885115561f2c3bf83e51496262a058c0770f8e007401c80190f961f443e482a107ca1f6c3bf8607083e1e7c2b78c810682110405881fb03d227743538bfe807301dc3e3801d00321f6c01c87cb0ac60fac3e88181016e03d407387d6816f0f941f587db0efe158c2f784410c122dac0f982a5067e06041fc8823174a) (ReplayFast.packedGroup 6 0x24c0fa83d50921004e00087cb0032048400887d70f9e1f343ed879d054a1e04005840b0d921b7c3b582310fb2013c07081f3075226c405640118f9e1f2c00c87d9010201a2005c7d90f9e0064005813b027a242400987c9068e1f3c0698011007d004e3e7800b000218d43e58019027e1f6c3c0813d0276242441587c901a60d1c47786a308161b24090885100261f2409e813b121225ec03140138fae2c6c15280690886023438c89b109d207245e180bb14ca0f8a005c00b0f9e1f343e4834701a600043e5801902421f6c3c08013065e0c8c03687d70f3a1dac0f980b51552026c1608718802700043e587db0f021f3c3e687c9068e034c20586c90032048431a80130fae19b424e86df0d061a040f9885117ea2efc0e081e480271f3c3e480d30f96027c5d9400b8f9e1f2408d8c8880031f6400087c70f96006c3e785ef00320484220806f00161f4c00982bf00321f240fc847b002a051454c40158f961f2400d87cf0032048422080131556253c30387cc8027006c3e7800103e6002c3e98b7713c6257c3e583cd13f209a43e4834717d2130c22d8bb514e62bf41d083a707720a9c40187c716920064631847b17161f5c1ae82d5058e11a40138973102a12241f28c3516fa0f6c4bf8a3110e62c140a68311004500063e5801b0f9e17bc00587d3003211040198001057e09cc05980e50f9a06f449d400180361f2c00c81210066000422d89c88003006c5398afd12be0e8400c800b0fa61f3c0098a7f006600dc51884731006050c5da822103e613fc2208b7717d22d240858015149200840ad880f08d227dc050829500020b541f48823117230d41a183db02d621cc1058b05029a006451887cb0f9e17bc53987d302422bf44af806f01ea279403f8bed04d2232c1b783d5007219da010c7d30016006c3e78013006600545248a7315fa257c1d0801914fe28c4239880300f22ed422087cb0bde04843eb81f316ee2fa45a48973096a12241f2860900de20545b589e5001a30d41d78b0507b60534439802100fe232c10983d513ee034456f4015803229fc01b8143028a1f5c22081f304421f2c2f781210c0a1e8c2628043055a2ca42348695049a0b541ff89d30f1e2ff44a9801480871f5c26287a30c0a2dac03380db0762005201bc441044207f43e5403380361f3c3e9800b088229fc0f9822116ee004c5f48a7316921f2c00c8afd12be0e843e489f9068e27d406b81db08fa01dc087831f176a0d7416a8973084a0ee424481fd18420a9c49d8815100628c40228c35014a055c3ea83db029a2c1452486cd10e6044c011caf300fd004e5f487cb00361f3c2f78a7300162d243e9801902422bf44af83a116ae000c446821b0f9202841dc82a71006004c1598b77191207cc53f84630886018404281790fae2f1c46180b70186274c5da87cd08fe22f4302821917de08d461a80bf006e116c00683db14c605344398bc304b5004e00d8a7315fa257c1d087cb0f9e000c05083b9054e200c3e48be90bde002c5a487d30032048422883e508821874037881508b6003461a86c704e60f6c0a68a4b176a21cc00984a90c9a2ddc53f8b130fae099c010c35d19222f0a00dc00b003600843e587c70bf600640a38149121204fc3e68121079a130c39e84ad0f92116c5ba8347115601c43eb80450f460b1c20f80d904aa1544217883b020d008600d800b00321f2c09f8147029224240108b5315921f5a010c01b0032002c09f87cd028e0524484841f01c21f2c3e483471156046c038831f0fae03b402287a30202036200dc00b0032051c0a487d3091e2ed400587d3043600644468b5715fa257c1d08a3108e61f2c09f807900a624740a3814912122d245bb84e704860a9421f808d0e3212d41458c3517b61ef41ed814d018a21cc009838506ae249c3268b1317d2099a009cb57111a2742008c08d008a03b407e889e80171f2c00885ef0fb6002c3e483cd14621dfc0f987d300320484220807d0026006c3ed80130fae1b7c3e5801902421dfc00884410086002c3e483cd03e603ec14b879b0bca075c11887ab01fe0ab434a81530d562b4200dcb57042e0a940c080690516018414a801b001e0cbc0de80b702962284011814f135a1f740c582dd020a0424054818880371f4c4468b4915fa257c1d0847300f20284287891d030229cc61a83db10e6249c3ed87cb17d21f5c45e8bc716ee2ed424e83150cea27445988b110b21004e3e5801900161f241e681f3067e0a9403480610012208a008cafd12be0e84518847300f2002c050850f123a28ec3e587c9079a27dc5bb81f316921f4c00c87cf14ea11c461a8973084a0f6c244887300221f5c5e388bd00361f6c00887d70dbe22f45a48afd12be0e845188079001602842878a75186a1f3c0f987d308e212244fb842512e61f2c3e483cd01c228ec5bb877f0032048420d879b077e1dac5f481f70d0e2c140a680a313ca013c009401b96ae2234034892700c202345f480b7176a0c544e881f70299004e5e38b4915fa257c1d0847300f20284287891d186a0f6c439848912e627dc3e487db0fa61f2c5da840d169a2bcc18889ed0b6a02b41ea8a49089900463e781f30f96002c3e483cd067e027c411400b8f96006c00185ef00661f6c02183470efe07cc3e98019024211044288aab114a01f416785e5146a))) (q (ReplayFast.packedGroup 6 0x14402987c880a3000c3e5404f8fae002400d87cd0fb20b2409f838100171f2c00587c70cb61f4a005c7cb00021f5c3ec8009012e1f240f583350592013c00587d6809f1f3c4b48176806717ec604401b8036000458187d0803700cc00d87cf0ade181c00487d700021f6416481eb00a21f1c04b87c9009e1f2a028c4650f9d006e00087d116061f4c3e887d90fae0024164800100a2006c1fb87c6800f001c60b40518fb201443e480538fae002416488990f960484027405180021f443ec81e30fae002416484df0f8e1f3c30384410be6258c23b85de809f00043e784491391001e1768311160e001a014c1e70051012e3e585630245011e1d0810f014101165f18c0680872f84603403f97d20a7a01ec87305e100e626587d0803300643e7403785f6016200bc001002e00245a887d8802f000400b87cf11f60022019c7d30fae00243ec82c900020fdc31087c6802f00dc01987cb0bde005c3e4803900121f5c00087d90f920b24224403988822fba01bc00911f60002019c7d90fae000400484b9002e1f4c06b87c707ed008e0708270802f0004004801711f61f3a00bc7cb0f9a008c3ec87d700120b241c387d30002083411681eb039e1104225834f006600bc00b8c24806717bc3e9840b0b1e162c201839a80470fac3e5401180021b2416240098f9600441f58008802300043ec81eb098e00443ed80230fb200242f785630fae00040f58019131204c43e3839716721f4a011c0110bde1f6c2b187d700021f2401187d3081600e43e388e280471f243eb80010fb200dc00087d90f9207ac01e87c90fae1f641a080330f9a004422087db0ac600240008131032a2a2407780230092117c3968a9106021dfc22e82230f321e4c49687a90b9a07b41a889b310a21f1c2438206807b1f6c3eb8009002200e43e383410836158c06584c30f8e12b43bf87d9088217bc2b180010b8e038c0d3824510a2251c4aa89d50d2601ec43640398fb20d041a84037857208ba00cc7d90882000430484230c3a13d400c87c68067002400887d90c0e1f6c3cf841b088217bc2b187d700021dfc0198039001200443ed877f083e1e7c20d85ef0fae00040ba80370fb207ac3ed8131004621043b882b50dd207144ff40378f8e1f4c256867b081612c401b40398bbe03d44b087c90f8e0d041a840379616127a019c7db0d0e1b9c3b840118fa200043e787d70fb2078c4c480110f9a00cc1e687ca80671f3c3ec833f01ee1f24544899901de0114165861a805b2cdc00d401180021f3c3eb87d903c6262400883f70f8d009e3ed855b158500463e980010f9e00443eb4023846208a2004c0090fb1008613780a0802b08ac4f3401383d60aa419a81d901ca037447b833d104d002600080090fb6004c3ee87c7066a1f3c3eb81eb0029007630b817680271f2c00087d7002605d432d87c68037078c2ee4019866a0762009c7d300121f5c3ed800100261f6400281eb0fba1f1c19a801583b21f2c27a817680271f3c00487d7000205d41e687ca80231f6419f87d903c606e407b8b90801b04743ec40098f92002400187ca80131f2c00487cf0fae196c3e3800b82ea0002004c7d90fae1f241a087cf01de1f4c3ec8001063604b459c40018fa200043e580090cb61f1a004c00900021f2c00588550bde102c3648019024211045fe878b05c5002600587cb0032048400187c900261f64004800d04e6116c4e4400d95fa006400480010f96002c3ec81f30882267c0068b05002629cc4af83a1000602841dc8a310a1e30d41ee82a710060f6c1ef840b0d9217bc5fe87c9024222145648bc70fae2fa45bb8bb50f1622f4204807d024a19d4008802f0eae1d744438a2480232c441c5400980161f6400a800903e6007403987db03e60a943e580030f92000442a86c900d218040258217007a0a2a004c0010f961f6c3c0800b00061f2442a86c9003204840088635087a110c481801b003201843ec81f3054a0cfc004882280371f5c36f860118de2a940168982802b004c00587cd00021f2c3ed87810fb2000c3e488550bde004421c805f08862a945f78249144a116c3eb8277176607a45a24013801600640b980118f9601a43ec400b80161f3c3ec80e10032004409f882b00021f2c0908015065e0e0c00940158f9e00043ed867b0f961e0420586c90032048431a8b1b144a1f5c0408bb302f60b3c2ff8a4d18c21f7a009cc2701221f5a005c0190f9e004409d813d0fb22424070813f0fb620ac3e5800108161b24009800b065e197411b871912d60152005c2a50fb21f3c5bb8a7515fa257c1d08019002228c4239880300f200043e5865b13ca0e9c2878c3507b6004c5a3887309122d5c09d813d121203845f4813f0fb6002c20586c9176a01942218081010e26c43eb8bc7015a015c24e88bd160a134c1e288bb0699004e00c87cf002204ec09e87d91212000415284a3042e1c6414581c911a9004600887cd00161f3c00087cb003204843ec80e1002605240a38399192a1f5a009c7d901c21f6c1fd86df00a100463e780010d921f2c00c80130022139c2218a4a802329d43e5895f07421f3c00c8013146201e40298c35000200443eb8baf18ca003457e8b0507ba291c3e688f1057a200c1ed83df13ca22f4205878b0242254c5da8be90fb2002c2628bc716ae22ec5bb82430c1e) (q (ReplayFast.packedGroup 6 0x1f440018b030001000e00183eb0f95000e001800d000d000e002800900061f2a004c7cf001200543e540098f9a00243e680070f9e1f643e880010056002a004c0170f8d00163e9800700021f643e881e300221f6c00287c90012004c3ce801b0ade181400c801d000e003c3e8401d8f8e17cc16184230a96111c22286ed0f961e043b8401b80261f3c00a87ca8033004c3e5801580221f6c3e980050f3a1e042ad800700021f643e881e300221f6c00288710dbe1daa009c7cb0fa21f3400487d9002a005c00887d3000e004c00f40178fa61f4400382b300021f640f180110fb61f3c00581970366021c43880f902f6008c3e5840b017900563e380090027001c00787d08017310400a803280131f4c00887db0efa001436f87c90fa2001c00087d903c600240058005001200443ed879d0fa61b7c3e8800700021f640f18871004e1f2a005c7cf0ade181435086830d02152c4b680890bde1f2a004cb1100021f44108895f01420e843e4800914e606fc49089f700621b6c61a87cf14921f345bb8005117a2ed45a387d3000e00443ed8b570fb21f2c518804b081626f445b87c713ca004c1348bc7040a059c01e8afb126a00fc324829300862ee458989d1059a2d945b3827f158a2d6c36089a51762101c60b40098fa600943e8801b000f1f2c3e8800700061f3c3ec83470fa20004581837b0049001e3e580010fa21f2400380091606002c3e4860f000a13143e580110fb600a42ad879d0fa20a9400087d903c62c0c03a86df0fa61e04205876b04622aa414583a9011a022c368802d10ba0e54463842f00760872005c7d30cb61f1a004c0010fa200443ed80050f9e05dc58184f109e61f4c36f8aa50661001e3e580010fa2001c581865b0fa5001e00087d10f921f1c3e5895f12e62c0c3e984891622002c4f28b7714922d1c4fb8b57042201045188425006e084c60d8c1716b6005c01089bd07420ee428783c902ce0b34589808f0c9e04bc01e866500122c444af89f70f9a25cc52484890f9227940208021146226f41d083b90a1e109401b83c90fa200045818b4702ce2d5c047864f025e00f43e380070f95002600087d90fa2078c00887db0f9e17bc2b18019178e0022005c7cb0fa6102c00887db0f0200043ec87d103c629d421f804b088217bc55482870015001e2ec8231000d003e3ec8001001e007400087d903d600bc227403388c23102017c7d9095e0002012c7d30f8e196c3e540238fb21f2c00887db0fa61e04205800103c62f5c0438977050e2134422400d801a000200ec0e511ee209c16081ba803700043e680110fb61f64009811d00ba078c3e58781081604ac043862110e20dec58b82870f9a065c035800500221f6c36f876b072220fc28b87d901c21f2400083350f9602ac61982d9004a00d44b582db185a163c1bb80c7027206bc2a3815d0036059409b40098caa24e401f86490526010c022830713e1001e0008b03168e1f64070833503d60c7c1a1810b054a08440ba8bc716ee12244b9801116ae00144af80090c220a4414c808d011605ac11b8bb5117a2bec49a803f0c920a4c02180071771005e51887cb157a10ec00b401b813a0302008c0010fb21f4458187d300361b2c0f5822d054a0ea400e80050f96102c01187cf0bde2ff401782cf057e080c008830e805f1f2c00e87d100461f3c00187c9045a00ba011c0010fb22c0c64481eb045a0a941d487d300361b2c011808b011a230c55f87cd00661f1c1fb403397020002011c7d30f96102c3ec87510ec21d7c434823300661f64000871905ae2c5c011403384821f3a011c7c7047e008a018c047077900be2f787d90002244430b861c803b007401780030f9500be3ec801d08821f2401785f309ca1f44074860909b500be3e4801d0fa200bc30480310f95001e58989d1059a09fc13d8b5b0252001a018c7d905aa08b400082d7184a0afc167801b0da20a641488b030fa60a9407487c7066a1f2422081eb000a17bc3ff8bf714ae10042058acb131a1e2c5d2845b03421f340908c0517fa0f5c4a2830f063e042c1c4862d08d60d0c1b3856b06d629ec2c280a7015202e40c48161031a06940d1402f8f9200743e585ef045a00043ec84411222185c30485e6803b00043e7822d0fb200743e88b0319121f4c045808d118600cc3e787d90fa23224045808d1186110c000801b0da22c0c3e9801d000a1b7c3be802f00621f2a019cabf07ee1f32018c7d310be00043ec81eb000a12b40198637128a08cc1968aae803b00043e787d90f8e1f440418c88803708b4004401796ae2af44b88b6516ce09ec47086bf0e8a00e2005c517168100260f08b14800b002c3eb80090fb20b2400d87cd070e000401887cb000a005c00587d900361f3400487d7000217bc0248005002e1f5c00487d905920074000404982be04840a181450e0a0062018c7c9015e0d0425c80eb0f9e116c06b80f30f8e089c2f987cb089612b42f180490f9608bc0f587510eba263c0184049809a1f42002c7d90016005c002800080631f1c19288d3173a00c200bc7d700121f6416487cf0f96000431083cc8017005c02787cf0882002c3e987d700121f64164801b0f9a0e1c00087d1067e078c0b185c50842271439f87c903fe202c304859306d208ec3c68051161621b4024825c80a3013c3e7800b0fb2) (ReplayFast.packedGroup 0 0x7d100021f6400187cb03e62b3c2ec400380021f6410b8a088003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4200400600000000000a000000004000000088000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4200400600000000000a000000004000000088000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4200400600000000000a000000004000000088000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 91, 122, 157, 159, 205, 206, 218, 229, 234] 0x4200400600000000000a000000004000000088000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

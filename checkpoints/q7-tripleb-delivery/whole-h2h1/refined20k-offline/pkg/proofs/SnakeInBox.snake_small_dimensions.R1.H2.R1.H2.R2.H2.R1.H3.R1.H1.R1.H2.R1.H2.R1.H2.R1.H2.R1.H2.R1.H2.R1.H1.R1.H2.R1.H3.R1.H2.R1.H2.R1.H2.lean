import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd8daa248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb956b236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x85)) (.fork (leaf 0x1722c454889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xf25dd256)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c678c7)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x128820)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x120890)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf61d439863) (leaf 0xffdf83ee)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xdfdb824c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12e8ac)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x138840))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xeadce252)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x140850))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd159b244)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x105e04262)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10c177) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc48831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdc5b1360)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11d80a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6704e)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12d82a)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe75c738c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcd593242)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17e2ec578ab)) (.fork (leaf 0x16a2cc51833) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e899) (leaf 0x144858))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe25bd24e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11f88e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239462865)) (.fork (leaf 0x15a2744680d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb5563234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd55a3246)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x108e0a264)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdb5af24a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c718c7)) (.fork (leaf 0x14224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbc5712e0)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5602c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac668cb)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe65c5388)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x101dfc260)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d459893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe0dba24c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc3d802fe)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xfbdf025c)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da39471865)) (.fork (leaf 0x15a2744888d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb355f2bc)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x123816)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e29c4782f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x107607262)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021e43a859) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12681c)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22c448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc05792f0)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x79072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xf85e925a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728e3)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1298a2)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422644b889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x108153) (leaf 0xcf597242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc4782f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x103e003fe)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x116a2b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc758730c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2b45288d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xfedf63ea)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x149862))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xf05d9256)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23bc738af)) (.fork (leaf 0x17a2744681d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x124818)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xa213c2684b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x109e0c416)) (leaf 0x1be3746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd9dac248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xba56d236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x87)) (.fork (leaf 0x1d22e454889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1a233c668cb)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3945a875)) (.fork (leaf 0x16629c51883) (leaf 0x14585a))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe5dc4250)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x130830)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2d459833) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x145683286))) (.fork (.fork (leaf 0x10815d) (leaf 0xe05b924c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xfb5ef25c)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13a2344580d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12a824)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd259d338)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106605262)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43b859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4568a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdcdb2362)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c638a7)) (.fork (leaf 0x16228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbf57723a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x6d05a)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf75e725a)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14685c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe7dc838e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x110197) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xce595242)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda19416825)) (.fork (leaf 0x17e2c45782f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x1035ff3fc)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(prev h 23 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422744c821) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x19222424809)) (.fork (leaf 0x1622b44682d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfe5f525e)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da39462865)) (.fork (leaf 0x15e2444788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12b826)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd5da4346)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10960b414)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c23746d89d)) (.fork (leaf 0x106a0b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc54831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4781f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdbdb035e)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbd5732e4)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5b036)) (.fork (leaf 0x15e2b45588b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1b235c6a8d3)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe6dc638a)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x121812)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be36c6789f)) (.fork (leaf 0x102a03) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762d459833) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844f891) (leaf 0x146685286))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12781e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc4d82302)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xfc5f13e0)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb4561234)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd45a1246)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x132834)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110619268))) (.fork (.fork (leaf 0x17a1f41e83b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x143856))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b724c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x12e25449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc157b2f4)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf95eb25a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d639c71863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738e3)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe9dcc252)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b22644b889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x122894)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1318b2)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 62, 94] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023846f8a1)) (.fork (leaf 0x2022043c841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba354668c5)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e821) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe45c124e)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc8589310)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xda1341680d)) (.fork (leaf 0x1da2f45682d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f73ec)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8569236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e460881)) (.fork (leaf 0x1722a452889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xf15db256)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd7da8248)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x10a60d418)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 25 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc39837) (leaf 0x133836))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd95ab248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4780f) (leaf 0x125643274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x7)) (.fork (leaf 0x1d22c454889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x12c828)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d639c728e3)) (.fork (leaf 0x14622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee39c6b8c7)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1101a1) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1288a0)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x1005f93f0)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xdfdb836e)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a62cc49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc5588b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xfadee25c)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce38c51863)) (.fork (leaf 0x19a2744688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb1d5c2b6)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1131a5) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xeb5cf252)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722844c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd1d9c244)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x105e04406)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdcdb224a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11d88a)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x6a054)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12d8aa)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be36c6b8d3)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe7dc8250)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcdd94242)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2c45788f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1035ff260)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac578ab)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e23a473869)) (.fork (leaf 0x16a2744c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc658523e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x15222414809)) (.fork (leaf 0x1da2c45688d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744680d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xeedd63aa)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1161ed)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd5da4246)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10960b264)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de39c678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdbdb024a)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239c718a7)) (.fork (leaf 0x16224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbcd722e2)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5a034)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xf4de2258)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce39471863)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1be36c678cb)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe6dc6250)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1025fd260)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e821) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe0dba372)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc4581300)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x14620c11803)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfbdf03de)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2744888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x107147) (leaf 0x11a804)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x110a1f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x102169) (leaf 0xed5d3254)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x123896)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10760740c)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e434859) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b448831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdedb624c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45582b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf8dea25a)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d639c718a3)) (.fork (leaf 0x19623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac738e3)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xe95cb252)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1722644b889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215429845) (leaf 0x122814)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2c45782f) (leaf 0x150870))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x131832)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2023846f8dd)) (.fork (leaf 0x2022043e841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227448821) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe3dc037e)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2744a815) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc7d8830e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb7d68236)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1622a452889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xf0dda256)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124898)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x10a60d264)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc56831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12589a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x12223c46889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbbd702de)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x4f01e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf3de0258)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba36c668cb)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xe65c5250)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1308b0)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe05b9370)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a2644a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xfb5ef3dc)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd2d9e33a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2bc5382f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x106e06262)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e43a869) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b454831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdd5b324a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbfd782ee)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x72064)) (.fork (leaf 0x1762b45588b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf7de825a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x129822)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13225c4a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xced96242)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x15a29416825)) (.fork (leaf 0x1de2c45788f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x103e00260)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021fc3783f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17a2ec5a8b3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1822844e891) (leaf 0x148689510))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe35bf24e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc758723e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xfedf625e)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1da39452865)) (.fork (leaf 0x15e27c4888f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6d66234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622a453889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12b8a6)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd65a5348)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xea1942a845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x109e0c264)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x108177) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c457831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x114a27)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdc5b124a)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbdd742e6)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5d03a)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe75c7250)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121892)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe260)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x104a07) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12789e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11f80e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139842))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xee5d5254)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd4da2246)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x152874))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1328b4)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdf5b736c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc558a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12e82c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xea5cd252)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422644a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd0d9a244)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x105603262)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x2023846e8d9)) (.fork (leaf 0x20220430841) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3946a8c5)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e821) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe45c1380)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x120810)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2b44682d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xffdf825e)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8d6a236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x5)) (.fork (leaf 0x1d22a452889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xf1ddc256)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd85a9248)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc568a9) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10ae0e264)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x102640b85008803262423788e90b850ff613f827b03e50a06141828087f71f3c0ce87d487c308fc317854f0a910f7e499892087bb263408c81c887b715bc2f943d9847e153c2ca854887af08344f5820687ab1f5c52187d4876b16241da43d390be21840fb43cf931e10ac0d8815304050f360ca81f710910f1e410882713490f16203896313190ede3ef83b68787204440589a48777253438c88b511310ee61c887b5076f1f8c10e4281850207ca1dac56f10c215221d6c5fd145217da1a1c3330686250c1cd40e381c2038c0ff43a1928e24cc1f5439b8e0a22a443e43998f0a1e240fb43978ed626421c8c9930f6206f43da438384a60a421b9c2d505a607ca16bc9950f060b5a1b7c32b132a0dae3c1880286d30b0c16481fe86cf388471842a1854231ea1b2c2a118f10d8e1508c7686c30a8463a435f854231ca128c251171d0d761288b8c86b709445c5435784a22e221aac251170d09ae1358b8086a709ac5bf435184d62df21a7c26b16f50d361358b7884db09b45b1434984da2d821a2c26d16bd0ce61368b5c865f09b45ad432d80162d4a13bc27716050c9613b8b00864709dc57f430584ee2bf2134c26915c509be1378ad285f709bc568427184e22b12131c2711585095e55a825704c62a9a178c257154504464bf811085db20544ca42eb932a1ffc525880285cf1c8444b42d9932a1e5c16bc8250ff90b362b485fa856717fc2aa85c8855f14b429789a4855b08f4258879109490aae06c8986854b32343918c8e854331bc0008c70853701c4036428d90ca219c0fb4033852200cc14c428b9312172450785c6850b2b6c56e82738976262a136cb57047e2d62135cb750aea2dda132cb6513ae2d9a12ecb91172605060a08591131109465c18243170909365a18b4113a22c62005cb07001609d413b8b3d049a2bcc5818b13001609dc1348b3d049a2cfc5928b2716322c3c580828515e109365978b2d15d22724575400b85160a3413b8b0504ea2bdc1398ae704de2b64136825104ba0994135824d001638bc7168a688017002c53b424d849a2a12135c26b151d09961328a9c84bb0974556425184a22af2136c26d15950a365838b16851709dc13a826916522cac58c8b0716262c0c57a828595c62b6c4e28adc84af095c54882351525095e12b8a9484ef2be41208afa84eb09a41398ae484d309d413b826904c6095c55b8ab915622a945538aa1152a032c549427784e22b1a13ac26f15a909ce139827104da2b22139c26f15ad09c655f8003158109be566823d159d09b612882691575094612e825115550976132825d153509961358265151909ae135826d1c5a38ac533426d801629d2135c24d150509a612882631551094612e825115310976132825d1515099613282691c5638a45324269801629ca132c24d1501098e1288257152d094612e82511511097612e82631c52389c5314263801629c212ec24d14fd095e1288a8704ae09747128e2314bd09760058a6c84af093453d425184a2095c7138e2514c1095e0058a6e84a329f4126c98314f1002e4bf8a6a80130024506800a84970024505800a84930024504800a848f0024503800a848b0024500800a800f00244f8800a800b00144da8006848700144d98006848300144d88006800700144d78006800300044d68002847f00044d58002847b00044d48002846b00044d38002843b26144c089a083ff260c4bf899e83ef26044c2899c83e725fc4c1899a83e325dc00541ef92ea002a0f6c9710015079e4b7800a83cb244c00541e3907e002a0f0c83d0015077e39b800683bb1cd400341cb8e66001a0e1c731000d06f63978006836f1cac003419d8e52001a0cdc727000d06663928006832b1bdc00141838dea000a0bec6f3000505de378800282df1bbc005416d8dda002a0b4c585000d058e2c1800682bb1604003415b8afa001a0a8c579000d051e2bb8006825f151c001412d89ce001a095c4e5000d04a62718006824f1384003412589be001a091c4dd000d048626d8006823f1364003411d89ae001a08ac4a10005043e24e8002821712640034101892e001a07fc493000d03f6248800681f7123c00340f3891a001a078c48b000d03b6244800681d3116c00140cb88b2000a062c00708ae0012061c00708aa0012060c00708a6001205fc00708a2001205ec007089e001205cc007089a001205ac00308960002059c00308920002058c003088e0002057c003088a0002054c0030886000204bc0030882000204ac009087e002a049c009087a002a048c0090876002a047c4370011023621a8008811710cc004408988260022043c3bb001102161dc800881070cb4004408184e6001203bc271000901d6137800480d709b4002406984820022033c12700090196092800480c7048c00240618202000202fc0fb0001017604b800480b7025400240598122001202bc08f00090156046800480a702240024047810e0012022c06b0001010e03480008083019c000403f80ca000201ac05f000900ce02d8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xbf617e899286030c044c94331848a0cc217fc2ff1325161e12185868d1308f40364685846a00aa1dec805132909e60028278848f091c1de417b82f626220bac175131105c60b8898882f305e44c44549847e15220e2c1c51319071e0e3898c8d031ff44ca45c98b9226222e1c5c3131119ee125897285830b044c842b98572264233bc9251331002600489788ce7247c4cc46718cb6262a336c927133119ae490899881af035c4c340d581aa261a1f2c3e513310826104898e8417082c4c743d787ae263a28dc51b130d19a611e84a48a3f147c4c345158a2a261a28ec51d130d146628c898688731a7c4c743458d36263a191c009087109c61a28323169609345a08b43169a14ac5978b33163a2c1c1384323864619a41918b0704e22c7c58483050af20a1417d82630b660bc454f89bb154119a658c8b1d160e09c2251cd31094634ca333c98f0d3a28c4350417382e62622175c99510260baa143c287051207ca332c6af09721412330c9950ffa291c26a4659978a181c5e34337866e07ca06dc0db130d0b362ff82cc828f0eb40a386030439195e47f88d71492233a2d9c5b3156516062c08df48ca316046f9432386462ce2142c28515bd15e62bc8aec8c9f23d446b4035806e00d4149464d931612dc323c98b0cfe197a321cdd11202374a320cce10596338a31fcc170d063062318cd310fca34ca289c2311056144c06b4177932a1ffc0bb84d88c330a4403b82928c2f18440cf821d0c2b00140ff461398aa08c4629460f984a309c60b8c19181a27b4602460b99c21ddc67146098cda26322fec815101e09f414845eb8dae1a6a1d8c3b1121a26422f2c29913720a522ecc25f05f1171e368898c8b8b1f843ee89a48b830ebc09b8384846f16542ce81f684631b6c4c78231046e263437389868b77263c10a8494840b263c10a82050b7306cc0d881f28b6f133428a45b58ae617ca1edc8ff07b5117618587e513250af615e8990865b16b42d781f684eb08d422e426d8b5216840fb426b9316198c512865e84d3154c32d42658f221e340fb4251932a200452787fc801709942da825104d609bc5b9826d00162c1c1348b0f065a0934590400b865a093413a8b251676002c5aa45b584ba2e72132cbb1175e16d45cf8265174116d61378b6f06a60d741a4c25d173509be1a485b506462cec1378275164d16d65a88323166e2cb45978b4f1686274c5a0432384de2c8c583827184ae2c2a137c25704d22c4212bc3230b6a16dc13782710b66095a2dbc28515c116d62bc8aee8b6716cc4c38ab109062aba2d9caaf00a22ac22d8cc61000e318a2cdcc9b000a32722c8c99519521d5c6554585932a358c4158d608b07160c6e388ef1b91160e4c48dc7074a37222c0cdf10a1637ba192ce110496384a13bce190012386a13ac269162a09dc2bc827515e509a61928581050a09a22c0c57915e109765c8825d131e16c45c941c183822632207c995081e07dc3a487fc8aff262c498857d8ab6196a2bdc98d0ae61b4433a457995d201fc575457796822d0c29d85350439159666d8cef19e233846718cd513fa332a2b1c4690b9515862b485f88abb142c48c83ec8a8b1de42a2454b8cc2262a2a3c55b0cc115163bf821c8a87118422e45418aea01fc33581c08a7f17dc0a3810b043914f643f8a3f110114e63d789928a6f19644c541478be6051c2fb4533982e3064348898a839307244c6453191a228cc46c43e987d22662297c6d70a2914b64cc895110ae247a290c84f10a207da28bc5c5131105060a0859b131d14463c989948a1725144c544ff930e146426f84f18a4a087203ac07503fd13b639087d889cf1d2c3a881f689cb028405181f289c70d0419f81f289c3264c3da8a3f0f6d137e4c38519023e145226ec3690525136e102820f13de1a9226cc7b11325135e1fc833307dd1356401899489a71ab44c544d18a6e14e44d244cf9156229c45288a9043a14c429989a48983369c4568da8897b263c119848582660f5a028c051090a264225dc9950f4a1ff20edcc1703b63062207c7a5081d128e3f987ed0439128645788b51349127e42d885903ed0aee15d8990893b2f2c5f0449b8b120f6a06ec0dd130d12663dc8992892f1f6450f87d6892b08144c744939136290444f44918ade225a247cddb048e3772246c9e70409037e4c3822d01bd122e4c7822b0859122619983ec890f08e406f447381be261a236c82907a903664c389c701b1119e2c788d480ff01fc267898688cb341468c445b9ada09146b74459920a236a228cdfb08a1115e4ff83ea88ab19dc4c6445386660f92220c4411c0911462208e02889f229c45289a487c316242b783e0889b146c509851c836b26340da898b0cfa19da225c5570439112631385488877257421d44478c0217ea222c6010c0a2692221c7ef134911066ff82491c0110fe31e863b03ed10f61e9891e887715cc336441d8f3e107221bc98709da146a21ac59911ad10ce41287d6885b263c0d482028853163c46d441d8f3a07da20dc995105a200220cc12902b6087220bc5f3145a17d220ac12b0439104e4c485c3145a17020e8cc1703a23062204c6b50811081e103898e87730ee44c942038406263a208c6d70d3d103e3d181f6857f0afc4c8407f80fe13444c6420d931e08cc106440d841a263a205c3e71331)) (q (ReplayFast.packedGroup 6 0x1fd64c7820313ba08223f9c98d0ace19f433a47ef88d61494283470391c6210c38147eb930e148c261851a836b06a40da898c8fcb264c383894309b11f262648668874f0e9c1c247b989721af428047b78b1e16ac2dd89888427263c1098223041106d62b381b48f4f26342b984cd12ba1822080c6b50f4d03fe08080ff0a05152e33881270a951ed629184b30a091c0e3bf87028b2f1ab42cb86a484c31c2413089928f67203440c844e8f630e5401c82908f5f07dc2d182748f5b1ab43d3c58b0d491e8e4c48619031e05d2231c46304e9168e2d1859f03ed1a8e09d81f28a7f10c4351819b0a7d165e2cb859303ed1e7e2d28905119d1e7614989f5052d1c0e44188810e061e4e2ac821c838722040e1887a8f171ab42cc86a4866f211c19b477f915222ac10e46ed8b32239446d43378e021bb219ac335066d043608681788ef306bc0d681f28eef00c43b6477384aa07cc084833d035a1dbe08d810282e305c44ed8172831f062c0c781fe8edb097c1cf82908e570cf4387c3f907dd1c3611582150266083a0a7c02f029e1a12385c9950df71d543404183902a0c6c4c9417d82fa060c44b45799b5615e237ccd891b310d866be8d5906c11bde69a8d468deb343469346f39a1a3482378cce719f91bbe65d8cd08b6332ec66b45918b62164230bcc1d1865184e60e8c388b372fcc604458397e6303a14dc29b17c10d7e5d28bbc814302845db434f974a2eda17dc2a50e1e34da152c2a50e1a348a152c2a50e16343a152c2a50df633fa152c2a50c2633a2152c2a50b36334a152c2a505f60d3c1af8c84854b0a9465e42fb8b020bec37c8c4a8b03129437b8c34894b0d5437a8c1e86ab0d343798c0a869b0d343788bf4869b0a6c3778be2853709741aa8bcc84bb02841a68bb8802708f4009837305350286197825d174d00ae007800d046a012c1fe802a80db08f40508071034e01b2224c60d032e185a217c59f109208fc2b7855308910d9e3cf84ad047a18cc26484a4834710bc0d1425784ae1caa142c25716660a142c18b48865f095c19783671669123e24785808e4f123c39347138e261c9a3b5cda51b6d1da66d18db68ecf36946da47659b4636d23b1cd831b291d7e6c18d928ebb35441b2475b9a5e350a3accd2d1a851d466978d408e9734b46a047459a0a346a3a0ccdd19e51cf666f8cf28e77337c67a473986b6331a150cc3f05411cde62082a08e6b30546144733982a30aa398cbe917fd1cbe5f58c008017002c5ec472d80162f5a395cb33065d095e395825716191cae5848b1e84ef382413b435d9c0e09da1a9ce091c190d267038e0c84df09bc5e042f184de2efa005c26f00162f0a138c2f1175109be395834906ba0d4c138826f16e11cae1788bac8e530bc45d542779c1609da220cdfd088116066f685808e4f37ac2c046519bd21942392cde70ca1123e6e2848e8e27370c24745b39b8216ca2c2cdbf0b6515e66de857886cb357c1b243639aba0d8a22dcd5b08b616146b3445b88b635ca387cd1f0e1b342c385ccfb0df73394309cccf0b370a9465c435b99160d6a1abcc8906ad0d4664383508b23320c1a742a586be16442cd8c81054a32422cdc59b193d16462c88cac854331441504339989e0ce2182cc4d060916c662482fa86bf1be41af85b1188e184c62b45b18b62319237ccc310def306c37acc070de72fc4378cbdf0ddf2f241aacbb5069b09745d1432f968e0a1212ec58304ba0d541a68b69168a0cba12ec25d1729160e598836796122c6a131caa104c50c9654f826284ef0d9c13b83251c2d09de13b8e1e86cf0d9c2c183251c29160e13b8e1c891f123c6ec85831b9d123e2478de28b6716cc6eb85831b9916ce2478de08af315e46ea85831b9515e62478dde86cb0d942c28d6a86cb116c6bb436386c616146b4436388b635d21b0c3610b0a35921b0c45b1ae10d6e1ad8361054a32621b0c59b194d0d6e2c88cb486af0d5c1ad82a5192d0d6e2cd8ca486af1644659435186a20d5c1528c9486af166c65143518b2232c21a7c34f06a20a9464943518b3632821a7c591195d0a86150834f0c26317a1a7c5b118d90ce61b283390c26317219cc5b118d50c161b183050c26316a182c5b118d10bee1b082fb0c26316217dc5b118cd0bc6178835b04e22db41a842f184ba2e62142c28506ae0d3c19c8b6a850b09745cb4263860a15e414282fb04c60bc42d9455f8abe262a195c8550aa618bc2a4424f906e261c1958833132101d60008299006601d41274407880e13b2376c0010e921c7437c46eb931e04fc2dd43218632264c19089950f061ed2255c23d095612922b0c5ff0ac1158e4c486030ac5150e11e809b00fa01b2244c99907f21222268c2350a85133e45288a709a2133a0dac1a903690ace1598988876b08fc1da43ed8c520ab21f3c5031432142206ec99907da27ac1f340d981b203721f0c86107c10266120809887d70fac4cc43e387c62662373c3ed133119d633a898c8cbf197c4c5465d8cba262a331c663131519be337898c8b97172c4c442f985f2264a371c0010df11b6e124896888631d944c8424b849610c2350c6a1131d1a7634e898e89d3090427446d58f66264a362c001049d1ae63da8992848b091442046a98ede2642351c76913211a7e3ff89948d3720044ca4103847e040a17bc2f71325) (q (ReplayFast.packedGroup 6 0x23fc42d88d693d727440fb87530d01279e31084cb0fed2786583824d165e2cb4490809f16320cba173c8fd05cd277e25686211391277609c813d03e5276e47f826d119d27662ad88e510f50e661cc841493af28d429b49d5931a300c31f8907981a3082402cd9f100915962b2890692e325c44ca44d989b2264a4e9c1db03a2268a42fc0e310bd10ee21d898c93a31e543cc81f693971d4c3ca869e93931e642658668938f05540068283005e26da4e2c02f0521183e613860f180630324e1c20b139a080a4e0c77f113d26ee4148660889b11344c349b9814e1a124dbc1f309ca1a124dac47f0b1b16342308274936726543c789b190261a7a4d7c58d09a11046208898e887b188c21e49ad982e1a2c60c49ab931208540ba49a9852a27cc14945d98306204c2ec8992862b0c544d140358c3200d40ff49a7929e363a09dc989027625f24d0c25903fd267e25a821c933b03544e580d69337157c43c4997904a1f3a4c2c9551251260e4508a29113526061b4829492ff1abc25c850092fb26241ca897685770aec15f83b10e46225a4bdc62b126624a24bcc62b131525de01c817289bb09f426e49758e3e1b8a4b9c931125125c640b869e92df0c643d848af932a1a0438588ae908b23fc42248af8ea610fa422c743115d13b641284ec881311bc20446b3908a254449446258d5a1acc0ba43878556011c06a41ab8c4a06ac4c6419f870e0e9a0cbcbc5178e065c0cf81fe89e3148c278496d84be0e34148496b82e6019c0ba4969902e1a6a4b3c2590531039e240851881cb039407389a292cb26242ad88ef0b85254e4c4855b11ca170a478c6d70f5923b63a688ec88a726641fc8452887b26644a9843c91db20b434048059b62161439244999326126436a46438c8620123aec8ed0eb90d8647888ed06c115e6321857888b723b422d4729864a1ca22c8c8370b210d4641b8350894b0c9413184a518710d5e41b83568e7320dc39c42f1864a0bc2138c32504e109be192826e86ab0c941318354854b098c41b83250549028613183250141160619282630b01258e1318325094a30ca14dc32504c60a6a12ec32504c60972197c32504c60cba126c32504c609321a6c32504c60d34607473180161cc2397c00b0e5d1c4e3218712891f190c24747278c861c9a2d9c6430b65161632185848ec723c43b1475f91e21d7a1b1c8ed06c50d964768d5306c925864788d7e929f23c46c041498d5e24aa0a2c145029207ca2f5c5eb131d252e2d484629293054c0aa81f2928f183c5f68bf6928b237447089a4926f261c05f847709fd24964c4856308d2180c492468b8d1e1a2c10e49358e9a26420bec6350c6e1b442b9817d03ee168c07485b4925b244419889a292571b5c2d286a4924f1b5451e86b8924b288c28b44d990261362491c9910902242c2184921968614ac5a0491f931e052c48ec22b04151f5608f87d49233263c116809f0411245e131832504ba196424e491590261a7a489c98f042a04fc2064911858a0b1c4d1490f904a2022486c6230c5626340d5822b0819241e4c8864119dd24063208cea91d71104392845111d523e63378a350c11124e2498721089e241c44b46258c4a262a474c8e311b11cb6380887a80170c9439688f9176623cc474800a91f30bc400548f3910e2e7a478cd7910ba35ea192cb650abe2d9a131c8f104c611c419248f193120c9401e826291db355c18d8d5491d7383c13b48e984e209ba263c4c70cd1235604f813d1171072e32c8ba0837b086c41f8670833704f401641998336072c3eb418b837a06643eb410d83160432400c98f013e2002465c95310ae24a2463c1f704da230623d8274911f223c44f48bb83ee127c2b883d89173012c01647ef909a24a2016c02d0d09146e065851481db146c076851488d7149423587ef142e140a45ac5270a522692384c9930e12136625c84d88933286424c453f93222414240826d0a7d22be4748428912b2624476855b0825207e4c88905090210c22a5c98b0d7a153c2a5415b8ce2056c32f431b8636207c4c9489180621a12447c1b7112d20ce4c78215027e081a415c98f045620ca1cec5ff0439048e3e7882b0fb2048c10e4285899a1f3a12bc39d07fe092a126c257049a0a12446c073031d20fe10a883f1315222e6758889997e3352443cbc503262f1a403c807132121a607e821c90cf1f8c26187d490cb362c6cd40f18b6a15cc0784863978a18445e3486197de2fda0aec98d0ace17ec0ae84548ceb26342b3867502ba17ea0d3c12104390476091811d0d71049e09681270d7106960d281a703e5217e03d809890ab2f143068bc690a71f6409187ce909715cc47f85b501e303c42fd48418902261a41fc55b1311151e10a89890436151c4c5483d930e08cc06a483b9a5234f241ccd3d1a9920de63e826118fd20d64c782331067052c101426784ce1b12415c9910e2a1f640e586a8904708b421640fd8b8603f42e4481d91be239c4d248159b3e36c2403c72111fa1aa222ec45d03fd2016389858508821c941a4845106b92006400898e9007240c0044801842a12f20dac1a9131a1fcc50f81b48cff19fc10e45898b1216340fb47ff97ee303220ac4b10cd10fee4c384cd0faa0fec20a851a8ff7261c41887fa8ffb0edc10e87150fb11fee4c384cd090214523fbc4ad0cd1) (ReplayFast.packedGroup 6 0x65c5008a209597305c0ea8c1895930764483cbed18322fdc4834ac7845a04fc10a809f0856083a0efc19d03be260a489c22d013e244a401c82f10051f4e3e98a530fa12b160fb89d10dc5032658380cd01922cbc5a0825c95872c1c4c38b2d12420972197cb07065d18b65fc8c0d154906ae0d5862d131d2b0624088310ee12afe4168770957b258466c45399326206c25c853895770fe4199845313d21b9a55cca0307d12ade313862903ed0cbe197824d12422cba349c6c30d26273a55ac89d1486227a3d3c98d0dbe1e9a231c47f08c50a7e12f876d053e0a3a559c98f0d5e199a558c305184230da557ca0b1b150f7e4c7822d042a0f5c206898b03560f7a556c8131559191e2b988a282b7191c0ad405985f201641804aad89721eea22dc94f08b60c9441b826305f6352a182c94f060916464a785908673253c19c4737929e1cda150c94f054117de2d286d70bed2aae18c8992955323f446c4a7b931612e453d4aa78e9a2652446c30105fa096444643f787e60fdc0c8491f87ee092a021c98f0856247a020c041008607022b2ccdb0ac90f7e4cc878f07bd20f64c3804f107929f635786a490a321444fb4861984a183c31f88608bf311e42fc468b8d16262a4e6c95d099629f248fc98f123e2734415415d931a057450f86748c372f1430d8bc68f0333843c08ce2954b308c5f6859a82c703f40b185c88ff71fec36f898695471d3c54cc47f0861295e44b8a5711312a5654c8a94954324bc3594a9f931612c43198670953b11e430185f69537060c40787b0933f267c4c94a998c0218141e34a97873a156c14548f18c5623c2031c98d045a071403181c0952b0edc53584c507a92a4e2648514933f267c1dc4a6d88f629a23efc9930fbe29b2548c77f0e322282547c07b01b52a3600b801114312a2e5448928937f26543aa8a648583264416089bf05792a26317863303ed2a1e2aa867d0bfe161a18fc31f06292a162b885489197188c4654a8391fe0db446b42d7932a1d3416b4a81874a23944c4494f988a1b0c621426f929e09bc4f28bba84df09bc5e949e5978a2f1c4f28bb290f7262c498867090f321e452b887a87630ec444f4a7f8e86210c47f88e311b522e60a188b88c5b18b44c54191832206344d144af895e19a253ec7cf149a1f42517c8d9145e233a53dc98b12661af43178a3c94f316e4395810294ef2e841af8989179e2f444438bb3069d12364c7848d040d29d64c982ed0d7126c64ca8265136125664ac800894e724c43f748239046263a0adc15b043910f600080b30b7206944cc843d13191f9e13685f28aaf241421444438fce110a241c9890bfe155c2e44051890601444c34a718ae623fc44b4a6f807a09d2536c705093129ae1db821d0e321f62534c6df0b69299e6d685b294cb26543cb88290d0127b647288ff0851273e4c78495139e082a39ac9390db51cce39a8733182e30646088c0513da300a06ec72b07f20372092c503024a140251fc1a91231126e485849a8ec72cb4583824c8ebf113c4d2893910f9136e26d869c86cb0d943b1435186ca1d7a182c30506a10bc61788bd2929f09bc5ea4763929e1d8a1adc94f1b210d5e1ab883706b63322519c357198925861ab8cc288b7116c4b043639a9e0d8a361c6c3131527ae4f589948a431484519485f815e025c3aa89da873302c41cc40218042217a0dac1ab0369272e40d8a3e8e3702cc38d454d8a9a262a4b2c39512c923b64e58994907f23b44ca410d821a262210dc215043620fc2e44937817a24da45cc09d1171245648a899494c7085410d883f0b851ede2d287b6929718a42588668829f0a0c0a74013801a004a3a3c747129522ee05a88ba805b012401649af88f626ba3e4c7990f91270e4e1898e924f249c4c9419b8146066a12bc31704ad164e313854f0b26152219bc78d066d0d7e394835e94c3265440984d4939318844e44a5f889e133c35d850494bb08c411688f991f22632528c5750ae60724116898c949f1d543a981f694971e0c42e872b133224cc524c9510cd927c64c3823313e1291e04289a2948b266427183e4947f12e451f4a4189c61b1251fc70712861eea51ec54f0ce128ee6a68362946b12042f9404d809a1a12519c1f704da15b430f89f694571e1c5154a3188de11c41484a2d931211844a949f78aa615224a5c47b12951e16454871911351c6e05787850e3e27da29fc991103e1c6c29f45f98c0617e24a0c9410cf528ae1468a2a8a9b153433e8662945724cc4c2c623130928a645d81f68e570cec19e81f28e1f1c3c395833b03e5275e4c589d70ce1272625889c8917702c4054861f11750dae4ca881306d5288e05280a703e51d763ae875e805b027409a802c9443097414d849d110e2eca50dc395122226a2188c3110c62264a50cc9950f360dcc4c9882908e7204c26a40db930e036c4df8472941f210c47e86ec941b34e4505c9611a92116a1cec603073928262cc86b50f561a92503c1831026264c12f82f68f5718dc31a81f68f531ea43d5887a82c7058c10e43119a620c446994a0196862d040778921130d27f64ca874d105a1a0249ec93d0cf520e6694883906c527ee3a6868093ef148438086e293eb33844fe8ce28def1bdc1b049f3932a1e6c34049f1809e035a0bdc987105a14520bcc98902f626f40bc49ef8b42)))) (q (q (ReplayFast.packedGroup 6 0x2c2c3aa8753156e262a349c1ab00620df41bc837706f60db442183ab120226344cc8995102623fc4c789cf05621a4c5638217131612e44a183e70a0203ec342890f139604ac381490f807a020a342c98d1332100c1f183eb13fe1a12050cbb3014124064ca8653130d232607d850484d312e44a18268911733344c88cb70c82222a428c5a10ada214245bc72115f922ce26584ae8143028445944b5876e12d427047e588fe09d233ac4b90fc9182634181fe8af71e1c55041a78cea15ec44781a70c1122ce24e81cb06492026666899119823354480451f9b16147a3bec783121d045e6d88d9b14ce23aa082c11702091b163828ad68d0b2c3c0dbc7df133d023e0db808e8c1b1834308821c8a3f366c533451189e224dc23b8463943a147a22dca4f1052202220ccc1718410f9e1f38ad5076328445808504872f1b0435d89a4824f0e44093821c8063265401889b30eaa1d4c46489950f1e25444c5893315150226044898e8563263c108822304150a8e3a185a908c5089645988b71349059e58681f6806300c44ca87430f0625c2047c991072e285435440898422089410540319332022404782b1132a116c4c781a9131a23fc151845b131e14440d8836d06f60df40188373035226342b9895d132a262c0b383b1128621c426c43f18e021362158c08f1332116c158808885771df410e42b5932a1e0c41283bc856326544c781a9131a23fc15181a9131a25744ca878306ee0db41bd837d006216e4133816714e10a8e4c888250e4226444e6895d14e2232454c849e806300c434282a90529023e4ca88130546023c4c842a3932a204c22d898f011226644c584b903522634151851109aa0ac4169895d02ce29c43e084e08563022422d898f132a26640d88a230ca6261a151c1a9131a0ddc1bd8573132a0fc436282a3056e0ad4158878312ba059c15d43f1932a06c45118653130d059e4648914815b11fc537408f932a1e0c41284d4811b02b43d84089932a0fc422d898f06ee0df41bc8813011a022410889cf0ca6261a046c999011e02344e1820b15720fac4c586c30a22142c1fc84b90a0a14041358391083219c2044c45b131e0ddc1b6837b06f202242af898b0972059c22d837d06f2273c32989868113204c22d898f06ee0db41bd83790112291c3618217042a262c25c850115aa020a523c37908b60df44e78653130d253e392845082cf1b0c0b38217129e020e14882950106291a4a7c98b144226344eb894287e3262c4a1894f132902264cc83f106b202241f54a6187562442510c99907e2100c1f543f587e20fd44d1494f8f060de422d898b13320df44a7878310260de41b6845b131612e40d5898f06f60df447f869f09aa232441489870d26027c280850501f62b541488b170722267c587494f8ca6261c411898d0c3e18845278914906f20a41de46538f0620a4530445b932a194c3c7898b0c5624cc4d988c912a224a21b0cae115990c965708b0714410bee5728ae1160e116a131cae5160e2b844a78361106e098c19282fb1a8d245e5708b07122d190e57386428de32b9437844a5960e2b84252474595ca1d12232cae508c90d565838ae106a90a965728ae1160e253c15240a1960e02822c0cb0715c216024b1cb0715c2258a14dcb0715c20a6a12ecb0704b90936583824c893b2b8424e434d95c22c1c1a6473195c21cc2005cae100162fa4600444195ce1102228cae708a12c7e5728d00963b2b845f34b1b95c22f9240dcae51a0516fe56a85bf02e51f9640d87e4921f1d344874b1589721abc58180fb0a012c0e357866516060f9a329c6530f062652586c49f0ae2225a57fc991106211f623e84308ca72bfc4cc836d06f60de44ca8b0b10261d543a184d5162a20a44c3898b0d5e12e455b8667161a2b1c2808ad50522194c58bc2df08a52c564c6898b0c3a1abc2d286d10d4927a647f857310862ad2373c9990dce27a41f24653931612e4357894304d61f7c329867096270aa406c4b118722197a0b4c56902d22ad2587c56911562ad2586c1ab0352199a57fcaff161519fe33e867e96172654409869e961300c40154b0580f6035a581cad516030c6c14841038212040a57fc0b3016a293c4ca4afd92ba29c257dc831103d2be608b8102921f204c48748eb95ce1c9c4754007800e268a4cdc55f10fa29644cd4af791ca16644684977950223944bb898895eb20b4579c74d0d35184e309830495e315d42f94aed931200e45764aef93f20a3a576c98902120e7c0b94aeb91ca235a3c5c6d30c3a1e2a082c10502052ba61cf828e93eb332c4fa8ccc95cf37dc4af8df895cb33dc4ca879b19f11cbe5708be70e5d183e609860e9423141450885088d071a0c0ec898c8ca7194c3328501083303ec20c465f8ce2106432f476f82121dba571c9930f06204c35c4ae197b606ac5ee4947931a3014608894689d7146427582749573266455c83e2955f366c69c8aae95bf00dc16489a895bb00dc26e4adb84be1cac01282908e9f269c6cf47498e921d3c0fb4ad9818602fc3bf49c595aa0a42483c319138919164c58645120d2b5e45488828d47050c35147bb90261eea250c6170b21077e0ef871913061f6441084a095ab11c401e898895a7263c1168a230fe92b4606180bf0e32260c3bf4acf84be0a624dac74f13692b3658386591312) (q (ReplayFast.packedGroup 6 0x2c7c68b8d291a7a28ec1b284d50b0e1f0c4498da90eca1c4c220835304ee114439285851b62367c4d3835b1b0a282c69c8d251a261e042c887bb176630bc5d0870510ea15dc46b85cf16b51eee5ae898a8b0f35145a28b2f132a37944c588270c62222c58f8d171a5234f451d83650ae630142b48b19185e365c6dc84b90b0e36a445087650e321f04389857708820d4c13b84510e4a16146d88d9f134e0d6c6c28a0b128634e43dd8d2510ea344c46b87810b9e2d6c2c84b5f932a262c25c88ff10262ad41b58821104e21c25aec94315592d6e5e38bed12c52d664c7822d03521fd25abc9e70a412d56412874d0d01161e318888b163e345c6948d3d14760d9425c88131b72161c3ee887094bf2fb44b1487194be238436089408b0f12e46cb84c112861d943dd871310e211046c283530b0d2d4e4ca885f0e3e279c2904b5193ce262a2f9c47b0be52d3e4ca882909a9116e409845a95f726443a68afa95072a0454188428e371d4c38d4b4d929a2512538c95d0e3e21645384b4b8992113257dc9910e422bea5a4c98d12ba133436f8b478ae623e25a2c65313292cfe53b8b1a967b33b458f4aed9312085409c8aec8a2f169428b4b3b94f2308240fc991105a207a4e6cc37139a344259cc49d000a2b240cb40f5968603d45a04b378eaa1d4c2904b3593fa2642599c0b113612c260538b0893d32d0407bc0f713d12cc628583f91621069e4c685a50da215cc0d34b17931e06a4569811b03b529e631f8c048e2f11fc24f4315962e16420edc0a5014e288c0848a7883a307440ed8314811f1c5c04788a0965715d444f4b29982e3064304c1d50c112c9e454871711412c5609881ac8f271e4c29e40d584720352475cc0518422a9458a89ac8c2f164430b81d9982e30644d681d903aa18523b5ca0b06b6367c3b584c111d52c9660b8c1903b207541b4497b8e9a29620c6c18d12f52c8e1ad8d9e964308441074b179542185a57fc98f0266273c36185008ae3187c2b8436196322e8457f849d000a0d823c0ccb71322333432086f085773384671878105752c56431849c9193232428043df931e027c1ef4b138ec60cbc4008b188b77263c27285ba901f335456b41dd932a203c3a1869e811f07740474b0d844e1032583cc3b06712c0e30e86af0d412c065e78b1a853b0a741484a5991a629644674aff96322e844c4849d064a21542bb49678586259a573c22d07ad2b96527891495c311245e344c78962131a56bcceb163d201601c89aa853b0a7414742af855e1dfa3abc34f0939161e13b89a7100a11422b5c75713290c5648883151029131e31084c684f30b0c13c45598ad622ac2ac867d0b0d2b3624e8bf8954312742cd417d82fa233a328c65108a12a666608cd4951722d42834a6999d62c7c688480990122c7a44ec77f1139291e5e28bc7032e09043064a1d986e0c1250ac49d17f230324ffc05114d2261a475cdb10b0a23aa4fbca8111ad27a607c89a291d3210c47449cd860a26f64458b1e902b0a644de82968b0316042c846438eca269c40a86429397369c4568da892f7087c0ba45718ae227da0a7c049013a053a0d6c1ad0edd232e49988ca929700bc01549378992252a2f5c6d70bd628dc21c492f90ae25444bd46f18dde1bc2480c09f13fa261a459c61f0c4207da442c0b9076e130c23647ab8e0a2212381c99d130d139e2738afe8afb262c4a1857c8d27305c3418c1887b315bc1ec468585d628c22b6c6d900110dee4ca8a4f13650db621f892a864315b42a442ef9312163c472848280630bbc018898906da0dec4c586bd126625441904147859a087423b814688e3269436386a4864326242c7898b097223942ad8483124a210c4a9828b0a6e0edc5688a3108e20e74190812907610bbe17789948bff263c2e5cab7156515564c485ff0aaa172a32fc637116519364a689a48a2f1b4435242ef8f060bbc409869e86fb0df44c542ef8ea61d5417787831316279c29043e790861bb21bec94306f3156c4eb43779312180c234851685df1e0c17788130d3d0bbe018898911ca0de41bb898d0f06204c1b6837b119a262c25c89430d7a156c4a982b3124a14dc518812705d70b7c17786e6833b08fc527415b949e1f2c2574031932a00c43c789b30ea61d544c58a89125e1aca018c9950f0600c2046c521131500c6018898b10862654409895d13ce29c438f85210eaa1a7a018c9950f0600c41758990806300c41be837906f60db4421898b128612e44c6808d133226544098653130e208c3578b0b0b4a29fc1b788ed11861d540ad86c5156e199458a865e82b717943d880bb162502364ca8783011a2654409836d06f623fc2b988430d26263c381819d013e262c0ad86bb0d821a1426a419d932a194c4c3415b9316250c25c88130c9a0f9c28080fb02b61dfc382889d033a2ab2381c08d132a204c4c5861f0c42293c34f4693811a26544098b0b0da216943aa875309aa1eac35286b70d561a164f48821104e113a046c9950f0626544098937120226344cc8995102600c41bb836d06f60df41bc88ff0756210c34986850d2600c41bd836d108626544098b0b11861d0c046898b0972250c3578b03162a1b1432f4685931e06a404f89cf05621b0c10b898b0972250c1f3826b0a0204a407d87030d0a243a49bc9910e9a0ad2349c693132a) (ReplayFast.packedGroup 6 0x194c4ca42258cea264a0eec6e9100504462af8110835b04f4584418794be164201ec1dd00790616395808a8303263431b84cb0da210ea0bfc2251b5105d62678245089d04d636182150d3900f601e88428263132c20a40f9956a22844af8540817704d409881f2816f258c2c840ab8d6e1aac22740838f9606b201ec03d11fe169404189950e9a233a041c98b132202ec07c817f030a061c0c0803d131200e42d288ff1506233c04189ab02ea18942b58411016e02ac14a82a7055503e658580f8853b26344ae86d1168d071e368861d0d49014e0e08053038d056e4ab856c81f323fc05d803d0b4a26543a9875511ae204c47084d5104e262c33286af156e133c35285e7156902ee1828989007a1694541815b00720a7417684d5132a1a7c12788290eaa15ac4c38295055202ec24f898b0c520fb44e4807f131a0b7c4ce40bb82b6262401e85a5150600e414e82ed0d3e0d8447f803d02b6262401c829d132a03e417684d5105215ac14a82a9130e093c04f80ba86c3262c4ca82ed0d3e23b43aa85ca860b0b5c4c842df846208b41a240f9931a257407c41e99842184a0e8cb3b0c5906b63e688a0834f3474692415b82b6210a0bec987017e14420bcc4a50609056e01e85a511fe265458588d70ea61d541b5815b0f9a05e455b898a82f312bc0fb856f156a1524436415b807a265458587530eaa056c55b898a82b72c2c4ca836b104e208440988ff02b6262c25c887082b72ad4450856f02b503e62d2898d0da2212c0be81a681cb20a426a408b87f20dcc37340898efe228201ec1dd007902164c8872109cd020e47f88cf150615ac148403d8106262401e8039131e0214072822b1a8a26540998c2f035220044e18987011610844148b3505ae135412883a9030615ac0e8829d073e262c3aa875301123794544857a811319046668cb7174209c4137872f163a1d8c53b8b1b17fa1ccc15087390e8213046c28d970c6236e45f68bf70c1e30ec19c896119b233bc40d87450112272459b4089980a30346108c37060a222c58f8d170ea21d743b2871308820d4c13b84510e4a16146d88d9f134e28ec69e8d1d1a51020e4cc895110ae19b4499898a807b020c01e898b10ae254449989290c6618bc1bd403d908600f44c540839332254442b866d1266262a01ec4b91bca03944c781a9196e30bc5d0827104de1cbc58e8b19065e29dc58d8bfd0e660a8439c8b45165e261c4ca8813010a35144c481330c6236e43ba8991199a0ecc1d4864116121d040418775132203940428b4502f234743188cb7185e2e84138826f0e5e2c7458c832f14ee2c6c5fe873305421ce466686410e8226244c7813317da2fdc3078c3b0672258466c8cef10361d143a58987165e0ecc1d484211bca12f436182110c86301460680f9186e0c144458b1f1a2e34a469e8d4514760d9458484b9132a204c6cb8db909821d94389844106a609dc22887250b0a36c46cf89a706b636145058d391a4a344468384d5049e20f403e8a4b035a0ff41cf898702662c241d9836f0a0220f401e890f00fa0a7420182df01b9020e24589cf01122bfc05286c3042e2fb401e869f17ee15ac3078c3b0672258466c8cef10361d140418d850c86301460680f9186e3474182874b11161d7458f83611a2e20e2041c39f1496288404140f9865e29dc58d8ba1131218b4610832513a62d0c07c8b4082f3263c4ca881311fe07a434f88ed02f21d544ae89e702ce2d4a0bcc775132219046668cb7185e2c641978a7716362e84138826f163a2ff44a38c3b0672258466c8cef103630144ca88130d3e15ac5a28987131e0dac4138821014a26240428133161212e46f280e503522cbc6a288ff128621c455a85751a3a05e4525876f03b61eec450895f0f8613841b980dc82f332dc5d0827104de1cbc58e832f14ee2c6c5fe873305421ce466689910c821d043a286310e9613046cb898911fe36e46c2875d0eca1c4c220835304ee114439285851b62367c4d38a3b1a7a34a468b8b1f11160c1461b862d064a05fc58781790aee1c144cd47bb8f82099c1b984e08eeb265441289fa8c8726544f384b91286275c2a98a4f122903964c689950c862d440724643931a2654538885f13162d5a27fc2d307c90cae2b7832a88c7261c278846309fd02164c5808510ae254449989290c6618bc1bd45cf8eea11e43b843df84da0f5c2658a5c810b0774042438794760d866cb8d850982190a0e9c49d0b050216042884281cb216c5724085932a26644c783df0ae626340d4857513120d8401c821511fe173c04f8a3f045a022c21083d70b562a0c467856b0e9a0a541488991010a0a9c15482ed169e0e1c155836901ca100c0e981c68b0f2a4c13643df932a262c47f898906c200e44c7858712ba26342e7809f07be16ac4678a830ad61d3414a829113220a9c15480ba8b0f263c47f898906c200e417389910b0e027c3dd83df0b56233c541856b053a0a5415382a901751eee4c688ff112e1c7c42f8b568b9f2d144c340d98182221205dcb45017603622c3cb45130d0d8665b8de51a3a2ecc6178d970c622e84138826f163a1cbc47f8db916320cbc53b834f16362ff439982a10e722d7c2b48573180a251c61d89951a8a2d145aa833910262cbc4c88ccd12c20d843208cd90c5a1d046778c3710360c143a2888b0e96))) (q (ReplayFast.packedGroup 6 0x1e5c2e5494b8c560522042c09701091bfe42386fe925f03944ca4909827e2a4a1c4c27d071122e64a5898e8e8b09f44b14221863a0882098c78902610d4e30e835282b724240ad46778da61d12060c0c30181115e3c3892e87c7266422b83e28cd7266433b8a550cd50d161a2898e835f0b540d742b98ad60ae2144c2891171197e3c4865e926f1e2449b445d88ba34c2158c95b167d008e4c781a90561007652489988033007400c8196803f008c00f819691a32a044684a5f8efe087438c8982894f129c52f455d91922c420b8c17113110f161e2855c8fab1ad4464412b82561f524cdc98f0b32266a43dc98b0ab62a2435e887a850b25741424b1f8486128a58ec8e512e902860508756889723942254b1b969a228258bc2670921045e6c2811688bb34cc188845c822f362c08b4a91818602fc47f8a908a5f261c23d852e962b2b5414941179b2e130408b4b0993121af44a94b03845a06941014085932223f40424a37872a26a21a2c439146e0d12468c8d111a52bfe472803913112bd64c4839510092bae4268af6924b262435a858b124929064c785b9144620d23b0ca4103e506be03881ae85731c8c3b082b8959f0e345674ae7932a1e643ba4ae59a561d6c3ae87650e2609dc4a785851b62367c4d38a3b0aa3069c69f43b58aa20ed2570c50b12621b9a547cb010cb22cfa2d3c13f0b4e263a3abcbb313122e7c32c87568fe316644c4449190b623fc24847e98fd21fc44d2497590862a3a37fc6ff12e911ae40b846a9583242c5604add8306205c14c406b932201ac16185e4958f18c468446f99216295a2bcc6f90af1125e412849692e718ac4b94abb84a6099a00dc3950032006c56e49e9850e27a2557c11913f5075e4988aae804300840e781d713452abe3cb86b2954b1b1c36c85c494b723fc2b7889691a3296c4684aa38d8608542804a938b562a3e47f88d68ed7263c27287f5036617aa30fc4e71a5234f43a58a3b06ca34446928d390ed512164c782150909051630f8320809b0514026486197ee251c609886092d326543a189688bd7263c10a85ea950715d42b981c08e73242c39c437993161af41bc4a798972204c2824a77932220943a68721086122164ca899310261e0c57187c109a90d360a08aea83a30cbc3948bbb16022fe41a681d1131506360c689888cd318a433444ab86aa221205bcc05016d05fe0bf8da681ab261c03e80d4823f047c2554a5f897e19a20cbc1970cb22622526c9990f2e14b249ec8111279292e3518395070928fe36b8100947b20842274a1f943e262c51f86270c5228f251fc98b0d5a12e42be4a3d932a293c5854a1f8f062652507c0fd089522d6232874a87f7253445a438987120b1c2f240ed81da0fea4fdc137031e06224f4c8b903e52606121898093af1ab42ad85c88a7b204c0db416393160df42ad8943096e14f40e181628e031c044ec444b8efe2204362844a93ab058c44049d3949e0f9a4e4c6b50d49271e4ca88290cc1102625c8408933f189c51e499d899a0edc38c895d0fb5229e26487ce85eb1d3450742af914a229c15742bd8e461c8415e42e385ea0b8c1f2499b8d5a2adc34e4963872a17024adc35f0cb22c02160c3d312e901de4c380e1151d01ae0358077058116d65f68bf70b6a262a4a5c6af0d39248e6108338923b2bd44ca4539949a14e2487ccef0a9123ae3168a1c918f128431f898a807b00c401e460b8c1632da086c2110219197633f84b70cb9201640289889083263c0d980a50fe9203e5fb89d48dc326446668641101d0d4e36885a511250026413895b0dc20022146c8d911a616a4146417b908205ea13bc35304ed068600186110341224e35786a48ff7027c3fd488f8a1624cc3734455931a1b4430e8454911b27a45a1488b93221c844188922910b184c53c817889bf120426f417d817a05f21b1cd3906c517ce36b85f28cfb28cc66c45439a760d8a0d7c1af0a850886110891e88ab26342b3867d08a921c611e84e2870f1d741c3486d93221c84412842f10d916d62c181d08b47168c2da81f690db0dec0fb45b588fe1b442da485192d607fa424c0f10e3e168a1aec573111d0d261a4835c8e7315cc39c47f38e32295a382c987161e20a455a817d0fd61dfa20cc7050831115622a8a1f0fe509a64c586270d5e09a241cc24d069d206e67784e69007347437947bb80fa1a223c8c98f026624723b7c24d0ec72d1459747458c3a29f239cc95d0e42295a39bc72314ad1cbe6958d3c8e4b265441484d48e0b30144c688eb16722a9233ac7550ea617fa060c0c10172267a336cae71319194e5708bc48c872abc6d64637982e30642998687078d17ae4ee83d68b9725543f745bf978a18345e34591944609144c3457b93260c644464571812e2cca007c011001e271a1abc73706ad0a8615083568adb1cdc39c444185421ce21a9c44106a50d2622083488a93206c3a245119036345a273c81b1a290bc61788b1c84df09bc58e4339987a0ce2263cbd1163512be58b88228117022c4cc408f811e264206ec0dd133110f6057843c894b293c463448b8bd6263a228cb03131d10562f5898e882306a456343a5874a16fa1cccabb13310dee551899086c328fc4c74305812e0e62010c01f00410bb63c884c685bf0cf458a42ab909215c2153c61f10a1027604e894a848b) (q (ReplayFast.packedGroup 6 0x27cc4c5824f0eaa261c07581070eaa040c1b488430eaa040c127825f0d5e1d544c3885f06a6119c1c289c5131a0aa402a8b0481d7224c30e898d15f2100c202810306d2244403d80eb039e27c406b81c900a223fc578416d93161abc2d28353131a07843cd837302da135457c84ad0c52140456a884311fe1fdc3e687cb04be0d640418897052a2d1c2ba83690abe077a0f0c99507ca18ac0eb419d8f361dd20b6c9950f360dcc0ce869e82d7071402b805d05ed041e57c85c68207097c14c8acf11a101964ca82e505d6262c4ca881903060194540838d12e901964ca899304be0a445188065048208fc4e886b51612156c472816b0206173416e81e1156e1a940b688430db2041a1acca81071a235a0efc4ad0fee279c331807f0d060722083c1df0739019612f829906d22c24083810300ca0d621b5c3e507de18ac4af8a7285d7264c0f9837300020f941f788570f2e10fc4af89291262262a172c99305ca26241cf8109020615d416e8b47108623fc44f42e583e60dcc00083e5087e075c4c541e1909e15d45a381e085bb257c4a883ea83c31c7c44d40258132264c10081f903c226641fc899507ca01143cd82d30e4a20a44e381830d021d4c3aa82dd004a08fc0fb87c9095a262a012c1f3004a1ddc3f8402583f2080404c899303c226544cc83f907ca1e6c39289c713fa264441486810ea61d5416e864104be2784394826f0016333465b818305a6011468e8d451bca342427281f314462c640128777165a248440c896d05221e744c48b9f064a36e454089c905621b2436986dd17fa251c4c68c050e6615b4592862d0e82365c19c846512c233646778bed0b36184c65f86e10c3e34c469987e91086193a16ecab71315090e28583f90cd507c618c80390ed907864a5898a83b70e341d78384823f26543cb892e81630a6418d80b081ef29541d840b1852a2b542f285028133262c1008b4d013226340fc89b3168a261c4ca86af102612e4464861d14f20294053878311da197c3c48b0b0eaa293c515823f0a9a216c0f98a850162195413540b18f062cc427f83b881332d340fc81fd136607ac5a28987132a204c053820103b6262435a8457131612e453c897f08121f542308ad50b320b7446f88e7013212e40538201016202d411f86270b2e022c0b7836b104e17141e3893b15c502664d8826501321d4c52784d504862be455b811f043a022c352839102de24ec1e340998b32265425c8a210d6a204c4d882650e9a1d4c52784d513222adc1f681e10d4a2cc403f816f03e20f94599881d013224ec07b42dd83b626240fe8201169a07e44d981eb168a261c4ca80a7014a115c4c58409102625fc56a846109721f5435a8a7914420b740fe820103b626242cc82550aba23fc46b884285bb07cc11f8af9136209943a68753149e13544c88ab707da2cc403f83e516661f1404c84e081ef1f84571409985ca095c17582dd0f3a0b1c488836901ee073c04c455d871a00c41c2445788ae262a0edc5b513662d144c38201014e2d340ed80170116262c4ca878316161d5440988ed156e15720edc1fd132a1e0c5858755102623b41b5859103b608fc2ba81f711fe262c1f687cd0f96295a2aec9430ab916d622b898a87b3189c42d83d882f30c945f6859b065e0ac42da898b0c2605e434989ad000a065a4cfc99f131526ce4ca89991366293431e863b149d2d364ca878316992d463148a4e969b265404f898710261c9257cc10715f12d1e1fc825f115a0d6259dc75504e92ce64c386d702f52cd604b80a90e9220942184449978e2f1460b8c190d261a3c2244589872a09f456f43218b120c82077c69301dd281e12c8296912328ec50589a71b3e045a0a1c143050622424ecc95f12a22ae244ac98908de2252077c63f135a26340018acb03fd016e42189d880ab016c02a80ef140e140a1d6c4770c060eb2589c1ab03521e9a3c4c32d09621e242658668909708c4119884a8fc726644af895d07d606a44c647db898a1f8c3ed489984de0bc4138872917662c4c5cf40a38b1e2cfa026c95d0e422262017c0a3005e013246cc8590ea62362233c38d11fe119a599c999080a266421381a907d52c562c788ff11ad203e0d4898b17da203a125c2190495119e1cf8a8108ce26224eac84d162925564c481331009228e47e8b268e2b128c001845c838726242ad88e5038608dc4ea420784621b441034497876e1c543c18496887706c4081415d92be25541f140f1931a10ec262895d0ae60574078821d0efe1c644514b15926219aa03cc06f00f21a220e1c55b11ca070a22cc74d08b12c46472821a96072a0446d88429527287c3a28988870f3614695875b0aa20e1a51cc8fd119d19ce218877104ea0b2c58a401d92a2007451c86729007282c4018d3a8a37133428d4a758b4a25d2332c58f12e915764c988130d5e12e42ae8664831308e4027818894ab2b5428449179332107429640a1865e0282192c917064a262231cc6390a2d292653a82610521283e4c3882908991a9e353875e825b04b43bf47af83ee11ec3d749c584fa27124f1c6c30d5e1252178c2f1178a09bc1388ba1173e278c5e34963941e26224adc0510eaa117c2d48274895712ac4c5416382c626220bcc1d102f1116e3c1845a85372c0c4c741d185360742026c01100990b0605982c08b97) (ReplayFast.packedGroup 6 0x264c0558813132902ae0558783132902ae05589930972262a055c1b71326210c00380eb040213843f087dd132a2d1416b84d5130e264441387c11526027c46486950d561adc05588f5078d06de4c983a5132a1e0c40981b71286262a003c995108616941d280eb040207e412189e102ba0094075820103fa07e40fa81eb013e13fc0034243930e090c36b8829168a025c0598799099205f43f58993169e10dc10e836d1522257c1f142d992a20ed45488a4f094e087208bca81072a235a003ca4d1632169453f88ff131a262c5f686af03ae05242178893165e1b1c36c85011322001c2b58755149e274425684a70fee09ac0ea8390800f2ecc178800b0e522eec5478bfd0e66251c2d28a7f196e15b428089910c8233343a08c0517ee30346f28d4511fe13046cb8d8505d61bb446788db1606060c40c880d102626245d0827d11ba0e9c4a289931a120d3c1c28249129a14cc4b3891f08ca10641d580071522291c44683391a3a0b642c089610e9632fc40487810eba15942888d110de61bd43b28d290aa234ec37b8a3b141636344d38da1022d0e4626a88c90efe020a0eac07f0306204c3d98993156a03e452887190d161a0c0ea800307222492280c42f0b4a29fc47f88250eea11643a682dd15ce1c843ca89d115020bac436847f030609f433944ff8b4a29fc47f84ff104a1dd422c874d05ba2b9c390879515020bac4c5818310da2adc13e840889ff027c58c89e102ba0094075820103fa07e40f58bb305e2002c3948bbb151e2ff439989470b4a29fc65b856d199a264432087411a8a23fc2608d97180a26346c2898b17da18ac314862717ee26646f28a4f13a6303417588cf11b62c0c4c48ba103062064409827d11ba0e141d3834f132634241d5841907c6247c4b384650672257c2018961152234744468cd9148e33bc24e84e70b3634a43ad875d0eca13fc3138629149e18ac6f28d971b0a20a431b8b2f0a0216041f38ba08a03184c40487811a221bd437985511a76224227fc15b000e34f451d89a71b3e045c5058d391a4a34443708cbf01de184a204c47f0ce5001e6988d33060e001c3f442ab96a22c2a0aec15d132610242d682ab131503ce07986a889d716643524457843a19fc262867882bb15cc0fc820101d6057422b88ff14ae1c7c4ca86d11316277c196889288cf23fc4e944578c3a262a204c9951026197c52782ea87a32bbc19d43b38ad217ca1d8c799114d0e9642181e0873b34c41838d3287230da44d088148487090c4c34099932a1d0c04c436b930e1b5c58785e908c50c8e1d9832286b30b0c50342438dae090a19dca8115fe0a4217bc8f711ba235a16ec74d0f3d03ae075898a8487265447f87050ade090a055c6ab01560bda075c85d01d6189c31482dd020e293c4ca43359106289443f42f79636235a175c69b14a61a7a16ec0eb0d2e1a6431386290c5626641a0833f1446090a14ac55b0b99090e4ca8987105227ac527847b09d61a6a0cec0fd0efd05be51689ea81d72654357885d03be03ac4148a53130e027c05380a509c606743fc8295085e293a075c99503be1694449824310ba07e40fa8149130e029c05284e305ba224c0b785750da21b6442f88ff085e29d44c689eb13a223843fb84d5099e01fc2a0880d01f207244af89450f8e24e407542dd8db223fc53a8ab511c2133a14ac4ad0fee129c46487cd0f961dfc4c142438b4a265414a802503be05244c380a5014e138c04f82430d5e21740fe81eb11261b1c36c885f020e10bc53a8a4f13a22a0447288e111ba12b426a80f713121424406826105ba0e92172c9d10ee90b762af875e85b32fb42554295932a05244c3809f03be029405384e30d5e06743fc8505095a10bc52742578b5e27aa121c37f0ad6217408341df93aa2662012c02503be266419d833d1446261c1218149131501164c9825f14062b6c022803f807e0be2121c02503be266419d833d132a288c4c38b451052090c3cd879504ae0c6c34d8755156e262a12bc99304be280c17c803f0e5608d455b898a8487265441486810ea61d5455b898a83bf009442e81df008a00fc0528995130e1e5c414824509aa264c2ec89790485078647f8b0e83bf00944ca879703be26543cb8025105229944e384d5030626fc45781e1047e0cf448b41e1804a1e5c2b581e10b2207cc4c98777147e26220efc987014e1cac0ef852c83c30cec29641df8c7a18ec01280a7066a293c0cec85d020d05b62cc89c882d72b2c30a89ac820715a437c4025804a15ac0b58103132505ae4ca88130f061a7a081c0250ad605ac012856b03f2080416c810282d7264413e85a511fe2962083c5a511fe233a081c99513320fe41f2882513e502664ca881700ca294c34d40258132264c01283f91332262c3158a4d132903ae34886da804b00944cc8995149a18ac4c54065932a1d0c4b84025932a08040fc802513221d3402a82d907c901560ce8994804b265401289690e86294c4b84025804a261c4ca809f014e02644c9820103fa07e40fa816d03d6080404c899304ae00944c38995014a029c04f81fd03f207d40c185a500ca1d5402a8025130e26540fa81f903fa080404c80a7014a060c2d280650eaa264c4c5862b1126040c075899304be01641e886d1131a01ec0b540eb86d2041c1b9879706d501561f183e506e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f140f2849d199a18b466c8a1d19de26f42738d11030a0e1a00bc059002e0efc0e2401780ba015c17f4011802e004400a89990e5209bc0058bfd0e66251c6178b0706ae32dc4b0850508ca36e44c68d45132a263c1168c051bca12f41eb8bb3094a2bec1fe8291102a057c0ab82cb17422f141a7849d0c5a287465f856509ce07944de8d9702fe344406e8d8509822b920f2c8ff0e9a12043908abe82ff0f244af8017002a265441483fd09fa099c1d889ea827b266403780d1131a26540c18b451326263c40b84f7105208b40d486c3094a23fc09e806f09ee26644c68995094a03445a28d0906762c64197872904de002c08f8bfd0e66251c6178b0706ae205c65b89610a0a119440681ed0306264c4148db91a8a263c11681a9180a3794361823f027227ac4e883d715ce1a040668991199a15ac3208adf131633644b386bb165233bc5f684e717ee30346108a1d137a34446cb81e512be0f2c1df83c903ba01640bf81ff15ca2be46c241e59a1235144c6899903523794031845d1a3a187a09eca2307ae04f42d589dd143208f403e8079093e27ac4c588cf0ade1aec2b5874d102a26441b4806312be077444f87b281a326344ca880d03da13dc5a28993131e08b4361826104a6097c068898f1086265441485ab13ba0bdc11e84a5131627ac35d8553019e1d7a068c3d7144608fc42184f3132a13dc41484a513d61f244c586bb0c96192443e87b3019f255c0ee406f932a20a413289ef132a2474414896904ca0bac2b58b4513260cec45f81e7150222f403780d1019e15bc55a81e50a0e2d144c78995123a26444148969035a0bac497806f014a22f445f82650ade2ad46cb80cd03ce34243208ccd023e0cec58c832f0e5209bc5fe8947185e2c1c65b896119b233bc273800b0e660d5c3a084650f3636e46a282cb13161aec1ed895f0922077427c450793520afc56a87230922262c4a68957142e2a2a27cc7bd02e90f6e4c88d09132626341168999035230146f280dd00c607146c2836909822b244e68ae480df16f45d08999131a2d144c9899505d615ac4148969123a264454088bd03ce22fc49787950f3209b46848641199a047c19d8b19065e1ca41378bfd128e30bc5838cb712c2336467784e700161ccc1ab874108ca263c0d682650f3636e46a2822d180a379436184bd16b20f5c5d9834f09f20f6c2838ad513520b0c4c586bb1b2e15bc55a850d131e26344ca8b45132624bc175882912d224744c8856b13520b2c13281a900fa01bc031895f092207743de81748a1b277412984fd01ba361426088a915ca291c688849d11d626f227ec95f07922c5a27cca1713150f6e287850d07b50cee4c6899909fa13e44c586af131e08b404f8411132a12945a2882905d616d44c989690ad606bc2f5831904a60cea2dac995125e27bc4e8411f823e2e8435e898a841b04cc10644a58b521d54460448d827e12321c1c5b908561baa0acc935103d047e08f86bd1315047e4ca82b1065e2c6427e892f0f2a2d144c9811f133209c42da882909f2093459686c313121294054869b12d215ac01c83190b6e263c400809f17662eec5808bc5131614844c6822d035e0f5c2f58159070516de357898a8b6b26543cc824d065e2cbc58c84fd169d0f465d9865907a111ce23989948b2f255c3d9406f85aa26a4344806f06d1102e1f48a050815089e1138b20814302842cd4591956e1eb22b3c5890b4a10640558ade8aa31aac35b89a48a9b169453f454b8e3e2b1228dcb1f08b90dee4c8872112160dea284c99101962cd21d1c721132d028e59f80a31639085e10b84210746247a282c73b0e7a27d466c40e781ce261a281c26710862bf2280cbed10c113fe4ae87f308ad129e3908ac0887f2644416871d0e9210c221bc32f069d10d65798994883323fc2d289f687cf106450e43e5931e30bc4078a1c87a32eec58043c7960e0ce44078c2c876b293c24f810685070a0c48343a583521e42117c9510f0e24a2111c223045e268a1c8c8470e590db6482874d11a50dae05789870dbe1294414851a865b1c4437e8ac4856b204c15a42d9920a25ea135cc11184909964ca82eb09aa1e645274243932a0194529896884031d0c175402591c600920fec567150d07e64c386df0b6d07d642188ff113d07ae271874483ab094c3d841c3932a0944409875504ca13520dbc8ff0c8d05be0838149085e2d420aec74311d103de472843481d7203426a40ab8ad609f452c409984c203da012caff15020f42003c5a503f2080401280eb000e05bc421809912a225cc4c5409991fe26540558843000e03ac10081f907c6257c54881eb038600940db89951086041c3a9856b10be23fc0fa81f9040203ac0ae8007013205bc3ba8991131a027c4c586af156e12b435284a70fee09ac36386d903aa0e420e1c843132a06dc08381c3149d07ae4c3836b0dae1c120dbc1f9040200940758007132a05bc3ba89910e8a262447f81eb074a009400380eb040207e4055899502de1dd44c88745124a210c4c481b707c6257c548821d094e18a44c541eb93a6070e217898a836f23fc1f387550ea6210c21f82d882df265442187970f321e543cd8a5307ca262c285816f03d614044c8416f93161abc196898902de06dc0e141eb932a210c3a2842f10be27aa0dbc6270a95007600e89988157) (q (ReplayFast.packedGroup 6 0x1ccc5f68bfa80df01bc1378729049a2cbc0cd806f04de1ca41268b2d013e09c45cf821505e22ecc016898b0d7a05b444c820d133206ac4c5826b095a15fa135c26f0e5209345978995105a26d41f0840e8337263c35a858b0dae10e20b6c26f0e5209345978271173e2cb40cd899511e2266436b89b508220b7441f816d032a2ada0cdc353131901be016800b17da2fec39984410ada21846178c2d1316066c4ca825b104a1ab42c581c7180a30446128c17183214cc343826b056226640d4899508222e7c13883d100dd0ac64c38b39090228fc36b81150a32189c2778749083509ae4ca89b50b160b741b6874d15e6237c4738681101a26940ca86d9156e224a0cdcc2f13162654315819b185e262c4788b2e8337093439483d1136a1eb42f38825132a1d344c586ad0d3612ec34084f5081e267c48d859281030934394402d810200b44ca4081985a11041c3898f04de09c43948ba1049a162c59786d70d6a10e2016c081005a09c4137800b13162fb45fd87330ada21840cd82b084b72634601863f04d503860708073018d066e126819b165d05ae34980190c3605aa0cdc1490c52189c527882905d627ac080c4fb0949028e12d85e4810300b4138826f185e0e1c220402d932200b42b5808117420d344cc80a317420d344cc8301132a2e842cc81010e52066c1a7410184fa16642b583d1131602ac57b85ef0be2213c080858d156d0c064c683531315028e051837d17fa0ca42b68bed10c1028e4c6833b132a1664137872903360d3a040cc2f08820e44005873317da2fea016cba106021ca4137800b06420efc4c88321000e2e7c10a8ba1005a04cc051839509a60f0419080a3132a2e7c5d084d30c7226341918ba10b3224ac040863d149e2992191c98708220c8c4c543c1933210ac4ca85990b82138c11e81b30e1a136c4c6863511fe274a1dfc3d117fa1ccc2b6894710c22fbc30e8ba10d5a1b44275439184de22643948999049a2994597438780161ccc5f68bfa86fb09bc394824d165e1e2c4c5435580fe14ac507434f849a2cb459789950ad61dbc41489930d0206bc4e8823f07f90d3613e856b15d50cee5fe8329128e15b2194c00b17fa1cca191cb9f02660854003890d1499028e180872904de002c5f68bfb0e6615b443080a286430c04394826f001630bc220873317da2fea180c301064209345978995174216644c5819b147e189c3148322864322641904323905227aa190cc2f06421102180c99906020934596809f165e2e7c10a8ba1131623c4617844106420bc45d9890d03bd0c8600583210e650c065cf813317660bc400583011742050435a824d165e1b5c4ca86a5064618a44c543239316189c5278829135e27aa180cc2f08821ccc5f68bfa83370934597847b0eaa1342016c995005a1ca4137800b064600b4394826f001609fc180800d185a00bc0cd81ad176601445dd8a8f17fa1ccc2b6813d128d0c8e220873306432fb45fd402d84fe0034191824d165a2cbc46a802d131e30b45d984410b4a122c190432393122e7c1388bed04de1cc45fd8733088215b46168861005e0f42190c2f117de002c5fd873286031ca4137800b001a2e7c1588bfd0e6611042b68c2d0c1e00bc3ab8bf885ff215c42f42d1949e236a05bc355016d0b2e4ca881705d5048e07981228583242c54e82cd043908ee11d8329064502de46380b681ab261c02780d48517280407a86150aed09ee48585a284cf15e4328421b82421dfa104c987013e08b403b41ed816a107416041e7931209641ca885083cb00ec01c85c2838b250c1c840f381e610c20d2c98b096e0df2092c46f0249037e4c3809f01c6037a0bfc1f70a9e0c820afcad7167a27d437741578b3e29f209ec987105207e2075c82101d5034618483030321033e13e814b03b503365a58986810318ec36b89c880eb2a7451385f880df10440a5822b0856027c10789890086162c03789890bb62c42037c4111312010c2c5814b045610ac04f820f0d86262c472821b0baa10bc4e986290d49017636186ad041101664af895107c5015e062868a806f06943dd403393122394145401180221abc4c54027999a26443208740802326344cc86c3131e06a4008813f0856273a008cb451a122654037881700222a041cf8843002e2644320811f06762c64197872904de2ff44a38c2f160e32dc4b08ccd19b233bc27384c11b0a002c39983570a0a119427984f7105236e46a28c051bca27bc6cb8ae51a2226f406784a513d628743e486451316192c44086bb0f65005e3a68aa8802326644c68b451a120cec58c832f0e5209bc005811f17fa1ccc4a38c2f160e0d5c4ca806f102e32dc4b0850508ca060c4c98db91a8a263c11681a9180a379436180d1004e266403780d1131a265440b818309ee2d146848993131e08b40d4833b16320cbc08f86c3027a2a3400880cd002e00cc03184a502fe2bea019c999131a2654414806f0306205c068813d00ae00cc01b856b04f60a3c168880680af1b0c08f833b16320cbc5a289931a1213dc5468011019a263c11681a900ae07fc04088150ad609ec445405786020efc0e0857510862a3440b81830602262c1e086bb00ea09ec4c888ff1032203455a85970925009e1d28b591082273c5d98027027223fc57d88430c820ff41a68291102a2e840ab82cb069e) (ReplayFast.packedGroup 6 0x265427589990a0a143c107809b084a107c06a89930822210c47f842f132a143433383450c521b1c36c85e7149e2ad451e825080d726543c184110472013c0a78395007204dc13e83af05ae0d14035818f01c611f403d80d70a261a041b788c308b617f20eac829126e293c12840d58472013c0a7803904fa0ebc18c896f06b228dc0ea8253058e0b1408d81f313f60644039830d0041026e287820f132a13ac4cc84110a0a07ac0d78993063a265410784eb1332143c28281eb035e264c04d823d01aa093c2178a4f04a1083e4c38257132a13ac4cc820f0856145a107c6af130e14444ca84eb1332143c09b80e9041e261c414869d0c4e18a41328a4f13d613ec13a425784ae263228bc415130d14464ca88290b5a23342d789d10d01143e4ca89890d5a156c47285990b9210bc47f85d513a618a43d64505932a264407484aa88b709843b9887887ff0dcc570438b80b2065212bc99510521b4c33b89df0a0a095a18ec9370952116a141c81312fd08ee202823a82f3097c1414143897e05e2024c0490285092e1c583ff063a092a1c9c74d019e2642110c393044107ce1d78137098e046c0c441d5835e0c6414081d503e514064a186c50efe1e4a20ac5a508290d7647f835c897f2d0c29d8b408953189c2d688b88577332c4c8867d0951071e56a89a8817b16940e340b981721bc202bcc1900ae305a05cc0b9017a0aea254c81b0c160cea0efc9990c56077a068c0d10af50bf64c9819107ee063c039830d05f90f1e25f84a90cd10c8e1918501078d143635888e11279142e2ac821c83d7053c0f541f180720c6412f81f113f22ba2283c5e30be2235a27ec68d0e690fbe20183ee872325742658390841f08ac10a80070352083a0e9c1d30881057e0af8d1088172eec20540e9859603a2263c1af13d10f5660284c685cf0f54203854082a31c8447e88a102a20b9a225c3330ab90c16421844a81d303a44ca89990c562932074c30501d20b5c4c844eb8c56075a23fc1c30c7e248a18dc43f11010c1618289950bda14143ba847f13a10c1618285ed0b4a0d12182c99309d617b4283899100a217a40d4822b0856210c4ca8505000e09f41d786af0b4a23fc38288930c52293c4e9816d1606262418d85c10b12050c27e834109c60dcc03c830489d70d4c4c64305955e07fa0e1cacd09d503a62f689950a0a1abc4098b4503861e0c34f88ed049e03a45278ab7060a1a8403f80071079141e2f685070c5216944494507908617b44ca8505149e041a282c6270b5a224a0f7c1ef0c9913f613e896706b22b544b2434f95ae0d3a27cc0070d390b2e4ca8743059513ae6028c0d09d60cb227bc9310b950be64c9831900e20be227ac67d09a10c3e698830f1a6505ae558816b08810cee65f833a898f2b3426344f3959a074a10dc30b032d02264298088825b086c096435f8072295219dc33b06bd13ae5f68aa089cf0a041c242f99326097c1fc82f889b730bc0038c2c82f32cbc1268bed17ee30344c5898702f207a4269c0f503b1018e0d4806289a3190440d44c7981a110225ec9910e3a03ca25dc79b132912ae47e8a76894b23fc055432f997e0cba0edc33303b512760da8456850b20c41424497998216c221dc43b1321124e0d78948877b060c1de448d91f62562245c3171542280432941418282169c4c442bb857619044c8448785d60f445d0436d97660db21afc81b06be27d466a447d930e01f402780e30136121a017c02f03e50b0e3aa8a6e81470b0c051446f8d861ab424a445d88560ccc1c242eb85d62c0426389e5086d11065f6898b15620ca431f8c05154110fe285893107d104b64af841d025a1f4210dc21b083910ee4128122883b257c450414790ce051a20dc403080a2442207c21d0efe1eaa205cb0111e60932033caf500ce25f21edc09713221d2423e43c993ae26221e0c3b70fa50efe191894687631af444a43a5886e2a821c8c79907450e1e4ca88250f321a020e0c07f0992132c4c3898d045a06a40e04379931612e44a1837886fb242c3908770849b093458084c713ca20e21b6c0811776131c1e88ba1107108964c98707128614e4112406f80160c8c399894700dd0d7e67884e6869f33c4288434d99e2152219eca330a090cee5198cda86732584282432f92c2336a196cc2306710ca66118a1c85e30bc45fd432585e22ff2137c26f17f50c8e1378bfc801709bc0054321864a160a18bc3250b350c061928bf885d70cbc1af42dd865e1ca2126c24d06bd05be421816e82af0cb40fb40378c4e055a006c00d006d05fe459817e816b02d421f41db84fa076a0e8c1d1095503ae0758994856b1e3c46542b1856a2652150c3a5131d09fe19e843a84d7031424b41ed92a21f8a017c27f005d02be05781ec81a7014411880d30a31085e2058998841b0c5c10b419590520ec20b6c2eb132902160548084826318840984057817a015a097c73f0f2a1bfa08fc215091901be58382a0805b00b40378989174209c4137812f131605b42208c2f0ada01bc5d0827104de18745f68bfb10c22cfc1268b2f023e145a097c98d070e11042b68c2f185a262c0978ba104e209bc5f68bfa825f251c59f824d165e2cb4097841112962662097c6d70b4a265448e82dd11261d3427d89fd025e065431487ae8337169416c416d80de2e84138826f0016))) (q (ReplayFast.packedGroup 6 0x872053c4610f710126053804883b32c9459481d904b21494058425d8c0611a414a42378b3a28b20e9cd1d04c507466c284c104cd02e668e80b882e70e3c1a5817280332cbc0618bb31742262458c8019097e0dba00ccba1165e2c645d980c30032185a0a1cc0516322e841758bf7181a26344c48ab107ce08dc12e80bf09a502de5978c05163210dc5f68aa1131a050c0e84019965e261c00c80b680d72c64035835903a5035e06b8c0c87630ea40c4432b8b420caa1d2ca0d158e09aa1b7c4a10892061a035c1d30cb211245d0806a86d7215c0a8436392ba15cc368845686b7242c3908b0f0ad2217402c86f886b32d0c5a08a010a6a194a1a2c3f30806085a190c2231642268a18ec3f307dd0c5e4c786d108a10c561d8898884d71bd440141a7834e09aa05cc3630172150a186c8ff161d0c2e4c78a23104509364ca882912d1033e21580ce846f09345fb8b19181a2ac41948057046d033e19980ce801709bc005430986262b3a181c4c308990c0645885c485fb09b45364233976608ca147cb19051d030e5d98b1913122e8421b80c2859f26543c18774857712d410e41cb932a1e0c40984d481872a840e580c2851f261c5968921014108ce4c48b9f0cb20e9207ac9050b1e01d205bc0f5016d026e119809a81872c645508855062e122c0618576850b03d425f851a84932414426874d11ca10a2122c8e50b1e235a11bc577062d02e605c851a840b15cc48584810dbe105a0f1c9950f2e1dd20cbc2dd090d064e01c8a1a802f005c00e8994831b34c4699831106161fb40cb818c803b26643cb885700390636077831482c70cfc1a0816282371e0c08d4163931e1394102414f8ab62394207413790521e0c4ce411b92ba053a079c8e50cc90356372882f091901ae09b8ab080a711bc0b140439b72161200bc0f3048a005a017c74d1471005e079801700d6263c4c9899510520a144008133042a035425d82d30df600bc11581a900860a84242842708420f2c27289f30cc2135411f811b0ad61d4c0c189eb0072132423681e305fa239454088dd11c2063440289a90f46064c4888053049225742ac8236805f264c06a80f3002e01ac4c78995105212ec37d82d505a62634017823f13be27aa11bc23701d90356035898f050a08540998993002e03cc14782a1084e108415d803906320b3c2b580d500d6263c4ca80f3050a0a3c16787530352010c40082fd908620a44ba85e10a0e161a167c98f132a06a4021884310521a043cc879513b50aee4ca80f3105225a206ac8e51502201406a89a8851f2d2407942879b6216ca142c06b131e0a140d480431312210c4728b14850b2d2407941679b66059a11bc6cd0dca269204dc5b3013508ce4e5851b0c85059e533809b84720aea00bc01701e6264441889950e9a1e0c340401781e62644418806b131e264c18c89950e9a059c4c6822b0352010c1198989026600e410684851386109c4f98387010a23f4403849f13d6057400b823f150213944aa825301360b3c147423380d6263c0b3898d0352010c4c889950e9a03cc04288fd070e127c51741679322265407980850e4223f4142895d07221e540b340f380d6261c0798801131e10ac4c488e510862c520a6c8110d7e2502079c0f300d626544c78987013e08cc4008989046e01ac4c38801131205344724237885a08dc4c6414d80d6263c0a6814b12e908be4998857151208ba11bc8bb0f06277c5278914829f1c8441287da81e70c04035898f0856052c0798987013e20d40d98233079e0a1c216898d1326053c017825306e6138c28140f38602261c4c989910e4201ac4c7809f04660f3c2158835036626540a5842d131a0e440d583d71002262447e88e5029e16e41b984e3000203cc514850914c506666d88d250472283417e827681e72644412874d085616742ca88c5046e274435480f3099606643e7867f078a151a180c84300d6261c400898911ca2c5213cc27906060c244d140b981721bca17ec51f04410a16390828485f7088413b42bb84420d2213acd8b04e90a961528d3b05f50ab61ad876684ff269c3b34275934e3682135cd2b1a7d095e69487588017002c399424b9bca1c4a11ccde50e4d08866f2894e841f217444e41f38a9607da054c62309ed018e031898c814b02a41ed40378dae00da006c0a5001902d605980b483d7025c054836a83bf108c12541d5883e08820c7c4a9131d05c620a898e826f035c1904135827209fa07bc0bf04d5038e27a82ba81af0bac180408f81e6023c10e40d5858a026a068c8ff0b4a235a05ec2530049026e04d8992817711943a8409b85fa0fdc068407789562642035c2cb132a01ac1a9807713262d14035899506a601dc4c9850d1286026c01c819b132216944c689870472013c4218975085e23fc20c885f05ee03dc1da8629055a12c409a807f02e21c0c2af824f06de056c0c1880b004a09841a586a70ce101de0b78319013600e40cd89910b4a26340ef8987047206bc4218975085e129420c885f11ca00941da82530c5202ec09a86af0f4613e403b409b8b4a262447283c90bb6175446b8a59109e1d542c8406b8d5e01ac05e898c80d71414107899509d626642878395007204dc04d8425083e03544c98943143e01ac4ca88cd102605b2035c0d70d8618944b5897d085e157c0ea806a81af) (q (ReplayFast.packedGroup 6 0x18cc31782fa800303cc01f898f131a265400e81a9003208ac09889890266083401187f5011e0b7c0c2898d132a00744c48019011e0b7c098898f026600fc0e581ad095e0dcc000828b0eaa2a240eb4185832206b44208184832326341fc898905be0e7c12f8987168a00a41898183125e12ec55c86e70806101420d819113460ea41238346839726544c3882906ce26fc4f5862f03ad023e0e58b2f130e00fc04782ff199a13046c28c2f16320b745d082eb00de32dc1df8b0706722fb432081430749072e4c781310032265400e803f1312263404782ff1b2e30bc58c82dd17420bac1df8b07196e333455e84c11b0a01bc19c8c0517da1ffc0998023041a19044148311047635140e5830f1a12222440d8ab100ae0a3405d875d049628ec68e883a862326544148019007e262404782ff1b2e30bc58c82dd17420bac1df8b07196e333455e84c11b0a01bc19c88870c822b0c1ea8889061f0d3c6a281cb1a120f2a17fc99503ae18bc31982fb949e254442182ff0a62276c0f9871f10d6260a146c39d061e1c540c889a302320ec2047c995108600ba022c85d0716127a01fc28d132900a61fc804500520dcc01f8184808b01143bb808a810b02144c88721104a1d3447e8183077a1ed425d8799079a27640a8808e853f107418d424b9b0a130413f874f0087092c021822104ed0a1625d89d113b21242122c72100b2048e0a881228033006407940d791fe210c122401984020062056c18304c901ae146839f0e9a20940178ae710b6216424f826d04ca02b40c1829e803332dc6178b1905ba065c1df8b07132a26244c6836f130e210c0178ccd157a0a343208ba1165e04c403581e101ae22241a78d9700de0ce46a28bb3180a347412b82851a1218c441d8a3b06ca11b45f68018850b301458c8a69034e349451d836508a2115c50687811a6234cc188828508f904de1a7825708521d7468487650c6204da146c99100ee00bc573871680d7265403580ae8517263c0d6839f04be08b410681a910821c3c011816d07fa100c202891115b902be17f88ff03ae0cac3198a89149e02bc43a88d880d70a3465b8c2f16320b740cb83bf160e26544c6836f108600bc6668abd132219042608d8500de0ce46a28b2f17662e8421b8c0517da01ac00c88890f020d3c1f78d1d05f5035e5d98b19086e065c60283e707aa0a2c06b43a59b2e351468e841e85f7069c51d82571a4a1d741d282fa851b2654421885f11fe25440eb832b0c662a24527828d0e3e02bc435898286df09341b743fb8ad602ac23a868086df32dc6178b1905ba065c1df8b07131226542388483199a2af4037833917662e8421b8c051a3a0dbc44483e717da1ffa1b7c13115f62d1468486411036365c6a28c05185e29a41a681a714760d94228836f1a4a28345f6818c84370fc445a833b1a6234cc188821b07a9039e42181e1094e151447f80e709e2228c3bd83fa86df2d146848d4509060dbc2284483805e210a23ec21b030d00be42f802f0b420b9223ac5a113a111c64ca882905fe0d9c4f5832a88db35142288a0d1a4a29a41f78d090f020cdc3a6846c8607261c291830282bf125c0af4469908614021cbc4bd043904c609880f282ef06a44c6895d0ae606ac118884b093904c64ca884302ee217c09842cf914a0e5a0bbcbed1a0e0b3c320899511fe05dc0ae8cb7185e2c645d082eb05ba0efc583899310860d2c234898708da1d346668abd103601bc19c8d1d07e218c441d8d4514760d945978143111229a46928a0d1b2e1142236c57113b50b3e4c882cf132505de4c9822f10ae265442f8176845f204c4ca4177932612e43c3893302ee08ba17dc27f04ea0bea234cb45132511962b08a130599039e39084811062039c28e82310dd21b3c22780f88557189c155446184621b5c3fa4423931223942c78a96883f2af4444834f04ae0f2c3ae8d090eca18c421143cb94d20d340d3841e829326544148149006e0f2a214c34f14d20d340d3842888bf342453443db927e0f6a0ccca690eca1d3c0cc445b9b5a10521a6cd1d069904c64c981310696148220fc75d0eca107a214c75d147610a222bca3b04d611465918769049609dc11084c1008504de41d824b147604dc13b44298e9e09fc17dc23900860bea211c83b083f092c51d8349026f1d3c0218220818b02fc062813688170db4040840a882b36cc2d942399b6208e2207cdb1091d010e6d8804287ef36346cd424b9b72092a12bc90f04ad0d361a6825687e3119412b43ef95ae344a1b1c61d06c505ce0b9898884cf249c1334163940a058a0c2c18513310846108898e829b1bec4ca401591ce0532006c01500190026481800887b72064470867a879718a44f543c993be0f164ca8a4f0f062452108c21116190e3e3c08d9b04d6362a172c2e513290dde3a987550da22822100c995102e08021b7c78104d5026e6d8809a86b3117c23a8b3a85770aec4c9434b9326250c3c683f080d72fb458c8ba105d62fdc4c4806b13150a2e00f828a824f26244c589931286156c17781270a6d09e635e881304f10ace2d2855108e10a5646e8294854b3474152429591ee0b4212ec6bd04b909e64c984b905660ddc1dc41c793121af42ad8563062a146c25182c90906155447781c684b3096413c426794921b5211bc9890d7a08da131c07503fa) (ReplayFast.packedGroup 6 0x96452380ef0386078c6a283e31a3a100c4d1839d062602242608d8516320b745f6826f05d621840058357176610dc55087ff03d20cf40468d09116a1d743b2872108f2173c1be8cb702160cec41d8a3b0e9e08e413b8221050e36b44328a0d1a4a057c2508581185e17dc597408981121e643ca89d104da0a8c20440c38e9a20944c3830303ba039a049c093131a1ce44c840c18d820f6a049c00101260e044ca80010182024c1a0833f1322030c17a830a818726443908159130d03064c4898b0352265400080771322024c1a0833f007a12044c38ad3085e27443ba40a7904a1c844c58b27114222ac044812d043a1e6c2598ae10a6d024e0d4899513221d3442188fd008601644128721007a091424889d0811b262c000808d085600744ca408d9316023400e8994811b23fc00080a7027e26240608001014e04fc0a08043131626242ad86bd0ac62654049815502a60dcc046833307f207b425c8399111e2a7c53d83d30a6e07dc56881690e3e087409083c0818326341bc40a78002023402180a70ad609f41588990811b0004060827d0086262c000808d027e26244ca809313120de44c680010282262c4a184b90702016c421870106ea2c2413080c281830304000808d027e26241bc898d045a262c25c86bd0afa06ac4a180430ab614dc0a08563132a1e0c4c88721104a242c1ad83b709da10cc17380590242083a061c87b0d0902364c589430182265440984b90186023435e855b06f214dc4c680fb14f204a418240c3800215ac13e82b1132102364c48107018206b40218001072a262c4ca8783102612e40468001036606c42dc84e309ce094c018408d8e3602344ca8001072a262c06088130972010c07d898d01860cfc1a08a2313c62322061c00101ae0e12046c08d1086250c3c1800100620c3413083b7155902361c2833f0682138c511823d011a09a45278b0a811b0a6c06a898d011a23fc2b980c2820f26543be899081f706a446480dd8d861abc4e740c1968a261a053c00104be112a021c98b132608bc4ca89930182209c3c180eb0972250c42184e1008622143f087c311920b3c4c1404391fe264c25c8042812b1b0c35782a08127204c053409190860ddc4f64007812202540498023000e0c8206bc001056a0b8c01840d580020d0419f898f0856012452040cb867e0d041c0830a8187263c4e78203154608c406587e6811f0bb40478520816f30145f68b2f01862c640cb87ff174226245d9898b03d2112405b40d18cea2c2a064c40b06490006000898a8183204c3c184d4815f13cc22040ad86d20af2047c8ff05f9020e41d81a70c62117a02bc82702b500064218001132a015c3138629149e041a02bc057108600044ca86af020e10bc0688a4f10ee21cc256865a80af015c00086af132a0f6c421801d11fe1694083842f0cae035c1a9816f03360bdc20c885f0ad619d43a98a4f13a226244c6898713222adc56f81a9095a19a4352807f01d61b6436382b303de113c04180ad12ce260c0fa87c7011e294202bc001132a1abc4c9834b09720a0c409878314f2250c07d86b900ae237400086af132a0f6c42185a510be2a9455b86a4811f182439a406b930e16bc47f86d708f60ecc23140439086010a02bc99308d2250c06040439326250c58783b8807f0e7c0848135168e2caa000c9950002277c1538b37005d00f64c8882506f500be421895d10be276c29881f30e3e21ac0db40119086261c266882913be257406a8011141e0c0c38f82af036d006613f8275008500464c381f908f61482000c20101e6263c098898d007e265400e898900ae00bc04780011a121e0c12f803d11fe006416f81ad06e6013c4218011078a11cc11e8571049e037415c895f083a225c43785df12e9004642188ff0ade27bc4378ab4800330bc58c82dd17420bac1df8b07196e04c44ca800100ae26244c7801d00d6333455e803f0c82206c4c6802f011e365c0378339073e00646a28421084e210c0f08d1d04ae02bc41d8a3b06ca11445068d2514d222240868131132a00fc02b802f011e210c42f898916322e84175898d073e3014617882900222fb43ff8ab101922b7c0ec410d965e050a064c8ff07f502be4c481330e2a0434146408f932a02bc02b402f932a210c047802f1999023e0988995130e262401f808f1b2e32dc6178b1905ba2e8417583bf160e2d146848019110e2b0c1ea833b065e01bc19c8d450c8230144448a69069a069c51d836508a2115c3788d1d1a4a28345f6818c811f29944df87531512075a02bc0f31086265402b802f1999015e01f81851b2e30bc58c82dd17420bac0378cb7077e2c1c19c808f098236146a28641157a015c6848b45165e347409b81431111015e6178b1905ba2e8417583bf160e32dc55e803f0c82206c0c2806f067200644c48887011e13046c2898f132a00740008d450842109c098842911120f5402b8b190266210c6c28641131a06a411580c903c2347412b875d049628ec41d828d0e2a07341ee4057931e04cc6c2898d003a06a46028c2f04222fb43ff8ab100ae0a3405d875d049628ec68e883a82872fb40a14185908626540c2802f1999061665b8c2f16320b745d082eb077e2c1c4c38b451a1200644c4888715860f54197806f0672023c2608d851a8a00fc32088891b2e10a2047c99503ae)))) (q (q (ReplayFast.packedGroup 6 0x89c2a6842f0ace138c1b9823d00fa01e40068a4f04e605b40c1896703fe018c4af841b152228dc10e8a550a4614d406d402b931a0044021820d0002000c42e81e111fe26541c081a90682024c13e898710520c0c3bf821d156a1c6454885750ade10744a8802b00062174548894d12ae23fc55a8575132a261c414898b0f3203340e085290a4e25140c583348057293c0ab82350b521d1c23d82c309c60dcc51b8217058e0b141f9822301f20104297842c8017262435e855b11ca104c56a800b1446032c015842f10e2119a005c9890ab6163c01988e504ba23fc060898710520c0c005877f1486255c4a6829f088a1e6c07540118002000c42e81e111fe26541c0898b018206a405f8011132a000c000838106e206a41a0833f10ba024c13e80431316288c11680cb01ba06b42d2842f09c60dcc1ac823d00fa00344e881f70292293c06d82730e3e1b8c29d80988023261c0be882909e208c436b86e90d9e0334226820b0d8600443d980ff09aa1efc0ba4011956a03e42b785dd0e3e0d640fb4003802226544c58003009f23fc00485730182210c4ef895d14e207d43c2852104da22942678359138219fc25984c50cde13a43658442802300040018093002215cc0d489951316277c4ae827d0086210c05480c107c60d4c00488ff14e207d4290826d099e08dc1ac813f041a008c4e080dd083612cc50880d6804f22ac0fe4011932a000c4c580c10021000e00080930086262c4c681a900b2000c0a587451312156c013804f00021d144c483af04fa23fc00f858f048200cc30385d10312295c08c80ac804f010c4c580010126000c3a2898d0352265402c89871052002e181801e800702246668043131a06a402c8c0516320b745f6800b04de065c43087ff000608cc1968357004e35140468d09012619045f68c051632065c3ff82dd04de2184119832d13160c5465b8abd1036262435e8d97000209f44ca84c11b0a010c42188ff152223942c7801f04ba34740e384b3135a22d441d80fb03d21d7451d88890331007e4218a910845000e5f68c051632065c3ff82dd04de21840448ccd1b2e010c4c681a900b200040498641132a13046c2808d1a12002c4c5813f11fe210c548830d0aee000c6a280dd003e163c472825d1a3a128c10e89ad01ce12cc491882906ae009c59788b501421d740f4876501c620ec51d874f01f608e413b8221050e36b44328a0d1a4a29a44448107196d007e0218093000635144c6822d10860c340d48059152215dc5f68c051632065c3ff82dd04de21840448ccd1b2e19044ca84c11b0a0234684800b13162e8400f8bb316322e8421b80430126000c6a2898d0352000409f827d072a0e9c1c283ab000e210c1868059152215dc4ca820d05ba2fb4137819710c202246668d97180a19042608d85011a3424005886303860d5c01380651052294c59780b701c619f406a83e31a3a100c1f889a30eba0e743b2883b14761d3c11c827704420a1c6d68865141a34945348889059632da032c98b131a06a4000813f01ba024c0d6804304fa0e541d383850756001c4ca820d0112016403287230e3e02e41f184030836268c19382bf12b6030c18980010f3212b426a8817102a28dc52a853b06620b6c17486e6818707dc11f842f01860c2a032c98b131a06a4000813f01ba010c049827d072a0e9c1c283ab000e265410680590922029c1f184030836268c193806513460c4c000827d0f3212b426a87d9102e0c1c51b892d0a762952032c0650f2a2744136835880cb293c340401f894608744d6824112460d5c01380e71052294c59780b701c619f405d875d0eca0424000813f072a09f4021898b09d603541058065178a007c0b28369146d042668e883b14761d3c11c827704420a1c6d68865141a34945348889059632da083c817024903ee421898b07c215fc31982d081cf262c021898d0352016404988431522000409f827d072a0e14186821d096603741d383ab000e265410680b907c6100c20d89a3064e039c3cd86e70402268c189800104fa205451b82e914aa14d449640e78002135440b8a370256295206bc35f146d03566a28bb3000209f432084c11b0a0234684804317da262c58c893109d60cac3f78c2f048618cc0c38cb7149e2a640af86f10d3e0d340d3826b03061d7451d8275055a21944b38dad01de1054207827703a60742061c373157502e619580a792621e5c38587ef0c6627aa001c0010126210c09f827d072a0c34021898d035201645488577132a2fb46028b19032e1ffc16e826f10c202246668d970c8213046c2808d1a12002c4c58987165a0a3c41484f1065a0c0c0668357004e16fc10e800302fa11ac11884610dae32dc26d820b157a0ca436184d1111207641a68a690942069c37883510dea1d9405c874f014e2e842c788e504b9029e5d98641098236140468d0917da262c58c82a510ca36b420a840f04ee08841958a4f14c902264c680c3045a1c8402181a900b21be44ca8089136a15bc4e883a30a82242c4c5855b0d7a163c472884304ba029a061c995008626340d48059131603040614089932a20943908d97008626340d48059180a0004049827d16320b745f6826f131626245d08395027e08343a282eb11fa0e9c1c288430e9a05444518bb310c222841d582b714b615dc21b88ad000e) (q (ReplayFast.packedGroup 6 0x288400a8b9f04e20f445d9801f07aa341c1928947180a285423f833b04fa23fc68e838d01461904318802d1a8a365c0198999001226344c989950b1e06a43a68041132a1e0c21586eb1026000a020c94311ca0032019cccd0e8222d44448a690e5e349451d8365141a2c8c3b484c11286210c11c8b0f0692088422d83f70dee1bcc3c0803317da2a82019c4a1182e3064077868f017e053a00ac38d0b1e06a413e8783085600e409f84110046067c22e89c3130e0eac118882901b200a418f83ad052629ac16283f503d900364c9878304f100260198999002e001447f858f001226544c9842b001a261c04f86eb132618c46a28d1d0c82341c01f8cb7199a005c32c89950b1e266447f800d165e0db45f68c2f17662e7c00f80af111229a46928a0d05e221845838abd103620ec51d802d0e8222d41b289870ae62574215801518060d84361855b11ca07d40d2819c8067266400b800511fe00fc65b802d0c82002466687410c7e264c3188d07085635140d48b1318062fb44c38b2f013e02041b6802b1a3a0c8c19d8889116a20ec5348a3b06ca349450680159a3a18fc00b8659132618c4683803f133210ac6178d45132a2ecc6cb8b230ed2010404f80170ae6257400a858f0f0610ac10a813f106600cc032820710960eec54a85fa80832e7c00f8aa109421e0437986f707ee13040b3400d92ba1e0c36f8829018a051a004c993002e03d44828995002a00242c78995104a1e0c00b895d023615cc00680f70ffa13b41808262800b26642158995002e26444128005131204fc020800513120e5409f8039135608544be8067132226544c98783133210ac00b87fb00161bac41981b1036601a42738031010e09840298989027e05ca020c98d035210444e18987046201040bd84c90e9a14fa002c99900fa264448289950b1e26340d4842b15f601dc00289870ba6246458840059322005c54e898d035220944c987830e420b341db84070fae13b41d0807500fe25344ab822d00c62a0c20b8a350bf60144302860101be0f0c002811d058101f64ca899114e200f41c88a28804f264401e802680eb26444c38481082e15d4412803d093602d40fb81c10a29014e0888943022612640d181a1076d009e00b8205130e027c2b9890b023625742ad802712860cdc42188b3073605fc10e84cb096201d452e81bd0b560f5a024c55b11ca071442180170b1e10ac4ca8043011e16e44c3809f009e014a021c09d13fe003a01ac13f072a00e410a83190856027c4e780e1036206cc1408034807f010c4c489990856265401f81a9009100fe09f8215085600fa021c043132901e64c9899904be10ac0aa815306e60be4244876112be1cda035c9cb0135019604f842b0dd605dc419404f835a0e0a024c99514fe16842d487b713a2027c4dd8986808b23fc0ae404390862112020c987105a137a005c207001500fe4c6801711fe210c2b98b49025e25744c3809f139e004410381ab01e100ae1b68c2f005500ce10a813f0dd6081c0da402b95620f9437580068053163c47f8464803f1d8c41c40118b560f7a006c6cb088d002e0da8494800f0db45d98989173e196441c8a148007265404f8837130d0006000898b000610ac00e89948007000c4c5801d1329000e0008003001a033c005898b000e2654027400d8016262c4ca8991007a277c24f88b68017002c0018043131a00040d4814b03b626440f1805508a5002e4c68007800e010c000898900060ccc2c788ff132a0fe40f6800b02aa054c045898b13121af4472801f096603ea005c001000600341c6827d08ba010c4c580071312156c199858f0d7a100447f800b132a06a41fc81ed1612239400f8ad5048212cc4d480fb05520da422989b915f20dca006c043132a000c00081a906660fe4006400b9316001c4c4855b0d7a261c47f858f0ac611944ca88290606087438c8ad9008600040038989000606a419983f903da06542488983149e26bc02240078086000c00081a906660fe40f6808d131604fc00382df03b6264439088fd132a0e4c005800103b62644418838d11fa1c8421880e91056029404a82df04be0934022808502461e5c014400b930e0124045879706d610ea003c043041a000409f81a900060ccc1fc81ed071a002c008827d033e23fc0d6845d0756001c0158373108600fa015c00104fa0ccc26b831d0836268c1008308802300040218995000606a419983f9001b26444858721007a07b43a68285020610ea005c0010006002c4c3833300860fe40f6898b10862a44006806b029100364c3800100060ccc02183f903da210c13e8a91027e23fc58784f10352067c1c6845d0756001c106825f131626544148303043a05f4235823104161b0c058800d14422982005c98713222a9c44540039316000c0058995009d000e4c5800300020cfc1a08011144600ac0d4883506a6002a015c00b0006217400080110ae60cfc1a08a23132a262c4ef802b12ba1e1447f8b59161e225c368884906c500ae4c480010122032a008c98b00162654001885d130e20a44ae8573027a1b7c18187050f0a11dc2eb850a801b075c31780a6801726544c6800300020e040d48341067e2174049898b00160004001885d03c223fc4ca898d07020dc40d48341067e024c13e804313160834008802b144608b406580dd035a) (ReplayFast.packedGroup 6 0x24ac41489370c4e05344f54007932a0aac3524005931a0d4c001c003132a03cc4c48039042a210c47f8999001226340d480070632057442f8005130e2bec006801512ea045c05580251352094c008898715f600e410a831903f60064005401192d60da400984e5047e0042009c073132a261c414821507ae031c008852b008e08fc0698013136d0066038801306aa031a00ac9950006001c004898d13320014421885f0b4200464ca89d1130e20a449789eb09de0332006c003132a26640038009131a00144c38afb11fe05740798989041a00e410a884303520c640068003000e26544cc8009131a00144c388291086217c2d089d109aa27ac27780cc801b25d408b80ab004a26a412982c7058a004411183f308060fac1f482d5001625dc03085ba800b03cc4c482150352027c11681af081a16ac002800b90860c644ee80bd12110026001899513be265459b82a7005d001e00189991326002c0068b451326250c4c68c2f132a005c5d98987165e027c116836d000e08541eb87830b560b644c882090012265416c899113261e0c59780070072250c4728161102608943ef891504ba1c2415d856b130100265d0801f00120f52006c0151312264c4ca89430b1e2394006401593262d1410a8993132a18c4005898d1a0e000c6178999002e2ecc4c38b2f013e08b4040836d01920f5c4a3806f0b562c1c16c833d199a038c00a8993001626540018987013e08544cc898d045a0f5c2d58783128625d443a84d8802b361405d8d450eba265416c89910c8233342608045196e2224534872f147600645068d1d1a4900464e181390ed5001e602898d176626245cf8007107205aa005c993132a0a9c1e4400990aa218c29e400585b22642001cc2f133235144ca8017176610ac01f8cb7005a000c42e8333067e0d046c284e51b2e130400283190012263460281a9023e002c4c48b9f130e2cb432c855b06da032441c8007128e0f5423f833906fe0e041b887b711ca00a423781e517da03f430c89a905222a84130805b066a250c4548d0901de347410d833b09422bec251875d1076057c1648765147634943a7806a801300144cc8003067e0d04272803f085600241c0801106e20e0400b88ff0ae60c6419f834109ca0ccc215858f11ca010c27185b906e6004c24a89c300fe298c11881b911f227144af8261087e016a008c9890b76047c02781ab0f4e261a005c42b09260c2a004c739132100164cc8003067e0d04272833310ba10ac4ca8993128600144c681a9023e26242ad80090b1e0e041b888e500b611bc07e896303ca098425b85fd0f06049a004c005133210ac001833f068213944c6811f131221744ca89910b1e239422c40059332000c4c98943067e0d04272842b002e15cc00489931332000c19f8333000a23fc1c080488013262410a8039072a04fc0b185bb12fa081c4d5800f0356157c47f8051068617d4308865d0c1900164cc80030666264c0138994800700fc4cc842b000600144c48039027e08340048995133200fc0018005131204fc10a8067072a00e44d58035130e20a436f84cd11fe07ac153884312ba274458780ec801326340d4800900460f8c13e841b146d0016001803f196e00b44cc842b185e35144ca8017176619642ad8005131a06a41f18d971a3a101420180090c8200444c38b2d105200a41b680c90b1e251c5838339002a361426088e5108600ac6668abd001609f4215813f041a008c0c9400b973e20e41ea8889069e0d34041875d14761d943a782390692088422d8865006234245348d2500162832018c9950f061ea426a402b908623943a68556802b09f44cc842b03520f8c2018319071a097c0ef8179159e0e2404582c502a6088c4e1401184fa06a418c842b013e06bc11689190426208c02e8219083616ac4a4825305320a5c01d89648013000c4cc842b03520f8c4af89951322242c3908825007a06a4215835b0df215bc4e8843b0f9e1d2408784c9022a261c04f822d1232208c1e781bd02aa0ffa002c999000610ac00281a907c606ec0df8739138626440aa815304fa0dcc036894904a6140a002c63f002e196401f8cb7005a26642158c2f1a8a2ecc6018b49130e2cbc04f80c900562fb412d8b0706720cbc2c780050c8200246c2884309820de4684833b0022210c472858f08b22652008cccd111229a41a681a70eba28ec13f895d0c7e26642158c2f002e2ecc6cb835d0e9e019411c8b9f069220e41108aa108b612841c7400b84ba128a004c03f0006001413e88ff0b1e2d244c3809f0ae60c644cc842b071a097c0bc81f1138a002c0018999085600fc002827d071a097c0bc800908a60b4c16a89490ab9002e03c800908de254a004c25f04fa06c42dc83730a0500164ca803d13220e4424f88b68007266421589951326001413e8003131208541ca813f12fa0e142af88ff006209840048989027e08544be855f132a29c40058411130e07ac176849f03ee09b40a2400b931215cc4ae8a71027e08542158b49130e027c4e7801100ca002c10381ab017e13fa004c98d035210444c388290012262457682550b7500264a1887911860942001c00311ca264c4a1858f00122634002827d1332265402d8261001a26543c18411153603944c34003807e32dc00b8659001230bc4ca8999132600144c681a90856))) (q (ReplayFast.packedGroup 5 0x2acc3148675031e015c421829502da23fc4218b0f018220343d981ef1142297c38f83590bfd000e001898f000a00240018007062e2632004c9990c561e842964007932a001c001898f11fe16944218a5910be1d4c55b86af0ccd001e002800b000e000c0b889870012264c3cd80d080130a2416a82d303aa138c3bc800907560032003c0031312001c4ca400d851209f416a82d303aa292c3bc84250011002e4c88055000900261448395007209f416a831905a625bc1b98a370d460b8416d82c5058e008408284dc800b000c002898f131a18742d288b8800b265400280030f060342002c9950006263c00285a511fe19d452c4005800a2652003c98f085e0032002c003000a05c44c340059326001c13e800b131225bc1298039146e000c4c7831909d626640ea801b035e0a2426386a30ef200140048425032608a410f81e7027601ec0e7805f062e0722004c253133226241448779000a06bc27186a3058e0b140ea803904fa292c52283ab14c20ba41798008801b119c04b80b31335002e001800b131e10bc31484668017263c35686668013008410f81e6800f2654001898f13221d342d28825000e189c172843509f61f92003c003131e169445c4005868a2662001c005000626542754005801626240048003065624c442b8005132a1e5c0eb89850c662634527800d10be14c44ed81f30e360984003400d882229944c3400b80060cac49888ff10ae26542c788e505a21e9431986b28013000c4ca89910492262410a893110ae00143cb8afb03ae261448089870356263448982d9015216ac336400795560092002c01d1329000e4ca8003000a20a401b814902020992002c987000a0c640018999132a001c2d288ff001a06bc104800901e6210c2a68a750156262420c856715fe0854005896710a100260038987001a00144cc81af0352000c2d289950856002420884e313120164356855b07b2210c23388e505de2a443cc83c710d10036001835313190026025800e800f000c21780171322242c4c38005000626644ca874d007a20943908077070e274402883b5093e07dc007842b000e048c21e81af09c60162003c991104a242c4c6845503020a742b9804d0e9209ec2628ad9072d00160028993132a1e0c001800905ae26444c4803911fe169400389430a1a210c21780ab14b20bdc5528117149e099c08783ec800f000c4c989950f061abc0034005801226244cc8005132610445a289868013002407940078b4a001c4c9400980061ab44ca89930f0600240028993133226543c180030d5a23fc2d2841112860bbc4728843085e156c16880fd078e053a004c987132a) (q (ReplayFast.packedGroup 1 0x26542d286af000a000421c86c70cea063c47f8057000e210c060829505a2110c0b6880d0f6625140f784fc800f1e641e340058b4a1abc00084390d8e) (ReplayFast.packedGroup 0 0x165898b00060014000898e800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a000800000000080002400000000000040044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a000800000000080002400000000000040044020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a000800000000080002400000000000040044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 102, 154, 157, 175, 215, 229, 231, 235, 250] 0x40008a000800000000080002400000000000040044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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

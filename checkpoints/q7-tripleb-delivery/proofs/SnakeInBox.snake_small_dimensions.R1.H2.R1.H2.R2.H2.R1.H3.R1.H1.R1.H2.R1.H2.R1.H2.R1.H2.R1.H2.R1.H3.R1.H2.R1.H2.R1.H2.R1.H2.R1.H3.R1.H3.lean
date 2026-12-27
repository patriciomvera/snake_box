import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1422744a81d) (leaf 0x15587a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1035ff3fc)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xced96242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1376674cc)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11a62d26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x129822)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1546a128e)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023c440871)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x134838)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x142e7e4fa)) (leaf 0x10e1ed)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xbfd782ee)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x129e4c276)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf7de825a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x168eca29a)) (leaf 0x20238460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 41 7 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 52 6 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844e821) (leaf 0x2b9))) (.fork (.fork (leaf 0xb615429843) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd5da4346)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1418d2)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xb6d66234)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12263d272)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12b8a6)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x15eeb6294)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de39c578a7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe2dbe24e)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x15224444809) (leaf 0x149e8c516)) (leaf 0x1ee3cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc758723e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13e84c)) (leaf 0x1ca31452865))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xfe5f525e)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x1518f2)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 56 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15a29416825)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x106605262)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd259d338)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13a66d280)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xb2d5e2ba)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11e635270)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x12a8a4)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x15a6ad292)) (leaf 0x1f23dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3544e895)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11161b434)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xdfdb824c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x20220438841) (leaf 0x146685508)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xc357f2fc)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12de54278)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xfb5ef3dc)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x14f8ee)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xde1ac2784b)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10ce12266)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1428d4)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xbbd702de)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x125e44274)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf3de0258)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x13625449883) (leaf 0x1626bd578)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63cc5d8b3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x116e2626c)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe5dc4250)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x1468dc)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xcad8e240)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x134e6227c)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x130830)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x153876)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(prev h 50 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1318b2)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xd0d9a244)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1386694d0)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xb0d5a2b2)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11c63126e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea5cd252)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1576a7290)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3344e88d)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x110619430)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x12681c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683504)) (leaf 0x1de39c678af)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12be50278)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12e82c)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x14e8ec)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xea1942a845)) (.fork (leaf 0x16629451883) (leaf 0x63e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x10ae0e41a)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xd7da8248)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13e675282)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xb8d6a236)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13a8c4)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf1ddc256)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x16228448889) (leaf 0x1616bb296)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2ec578ab)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11562326a)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xe3dc037e)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14ce92522)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x120810)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x133e6027c)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xff5f73ec)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x152874)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 50 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1422744c821) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x108e0a264)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd45a1246)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13b66f280)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xb4d62234)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x139842)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xee5d5254)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x11018f) (leaf 0x14a8e4)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2d4568a5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1358ba)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe0dba24c)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x148e8a512)) (leaf 0x1f63dc7a8f3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11f80e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12fe5827a)) (leaf 0x1ca38c52865))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xfcdf225c)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x111197) (leaf 0x1508f0)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(bitC h 10 1 2 (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xbe16c2b853)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10de14266)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdbdb024a)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x141e7c4f6)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xbdd742e6)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x13b8c6)) (leaf 0x1121df))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf5de4258)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x1656c3584)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de39c678c7)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11862926c)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe6dc638a)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14785e)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x121892)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13666527e)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1025fd3f8)) (leaf 0x1ba334658c5)) (.fork (.fork (leaf 0x1422744d88d) (leaf 0x154878)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩,(bitC h 46 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(prev h 51 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xee15c1b817)) (.fork (leaf 0x13a2544681d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x103e003fe)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x122814)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x137e684ce)) (leaf 0x1ee39c63867)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3cc728e3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11b62f26e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe95cb252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1488e0)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023f44087d)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10fe18268)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xdd5b324a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x106a0b) (leaf 0x144e82286)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc0d7a2f2)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13c848)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf8dea25a)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x1696cb594)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 42 4 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(prev h 52 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc1c837)) (.fork (leaf 0x14e29451883) (leaf 0x2bd))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10a60d418)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x124818)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13de74282)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xb7d68236)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12363f272)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf0dda256)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14b866)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1622bc568ab)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe35bf24e)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14c69128a)) (leaf 0x1f63cc69873)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xc7d8830e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xfedf63ea)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x1776e72a2)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 56 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844e899) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc214427811) (leaf 0x107607262)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x123816)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13ae6e280)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x11a804)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x11f637270)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xed5d3254)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15b6af292)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee35c5b897)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x111e1c436)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xe05b924c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1448d8)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xc4581300)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13d8ca)) (leaf 0x1da39471865))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xfbdf03de)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x1706d929e)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0xb215c2a853)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x10d613266)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12589a)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14167b4f4)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xbcd722e2)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x126e46274)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf4de2258)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x14c8e8)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da394668c5)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11762744c)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe65c5388)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x15069928c)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xcbd9031e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x13f84e)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x101dfc260)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x17def42a6)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 19 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x105e04262)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xd1d9c244)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1408d0)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xb1d5c2b6)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1388c0)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xeb5cf252)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x149862)) (leaf 0x1f23dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c5788f)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x110e1a432)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xdf5b724c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x145e84506)) (leaf 0x1de39c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xc2d7e23c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12ce52278)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xfadee25c)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x16ced229c)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xee19c2b847)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1338b6)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13f677282)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb9d6c236)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x125643274)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12c828)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x161ebc576)) (leaf 0x1fe3ec798bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13683c)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x128820)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14d693524)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc9d8c240)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xffdf83ee)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x17a6ed2a4)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 50 6 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844e891) (leaf 0x2b5))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10960b414)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd55a3246)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x13be70280)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xb5d64234)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12163b272)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xeedd63aa)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x14224447889) (leaf 0x15e6b5294)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3945a8a5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x113e2026a)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12789e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x14968b514)) (leaf 0x1f63dc798e3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xc658523e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x130e5a27a)) (leaf 0x1d239452865))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12f82e)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x173ee02a0)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 55 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xda1ac32863)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10e615266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14267d4f8)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x11d88a)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x128e4a276)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12d8aa)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x165ec4586)) (leaf 0x2023e460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c6a8d3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13783e)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe7dc8250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x15369f28e)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0xcdd94242)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x136e664ca)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x102dfe3fa)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x13a26c4a81d) (leaf 0x1816fb2a8)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 34 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(prev h 51 7 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 78 [77, 74, 14] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x103e00260)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xcf597242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x137e6827e)) (leaf 0x1ee39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c728e3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x148860)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023e440879)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1348b8)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x1438d6)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc05792f0)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12a64d276)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf85e925a)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x1696cb29a)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e821) (leaf 0x2bb))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10a60d264)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd65a5348)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13d673282)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x11b806)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x122e3e272)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xf05d9256)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x14224446889) (leaf 0x15eeb656a)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee39c5b8a7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x114621440)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe2dbe37a)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1458da)) (leaf 0x1f63cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xc758730c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xfedf625e)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x176ee62a2)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 56 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x106e06262)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd2d9e33a)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13a66d4d8)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xb355f2bc)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11ee36270)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xecdd2254)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x15aeae292)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3545a895)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x111e1c268)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xdfdb836e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x144858)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13d84a)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xfbdf025c)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x16fed829e)) (leaf 0x6704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a233c2884f)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10ce12422)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x12581a)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x14167b284)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xbc5712e0)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x126645274)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf45e1258)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x16625449883) (leaf 0x14c868)) (leaf 0x2023f47d8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba354668c5)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11762726c)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe65c5250)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x14fe9828c)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xcb58f240)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134e624c2)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x1308b0)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x1538f6)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x105603262)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd159b244)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x140850)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xb155b2b4)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x138840)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xeadce252)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x157ea8290)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3345688d)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x110e1a268)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xdedb624c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x145e84286)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x11e88c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12c651278)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12e8ac)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x16c6d129c)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 0 3 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xde19c27847)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x133836)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xd85a9248)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13ee76282)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xb956b236)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x124e42274)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf25dd256)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x161ebc296)) (leaf 0x1fa3ec798bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1722dc5a8b3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x115623444)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xe45c124e)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14d69328a)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x120890)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x133e604be)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xffdf825e)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x1528f4)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 18 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822844e891) (leaf 0x2b3))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10960b264)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd4da2246)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13b66f4dc)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xb5563234)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1398c2)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xee5d53a8)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x15deb4294)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da394568a5)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe0dba372)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x14968b288)) (leaf 0x1f63d4798e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11f88e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13065927a)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xfcdf23e2)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x117197) (leaf 0x1736df2a0)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(bitC h 10 1 5 (by decide)),(inc h 55 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x20238440861)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x10de14426)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdbdb035e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14267d284)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x11d80a)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x128649276)) (leaf 0x1181df))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12d82a)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4298)) (leaf 0x2023fc60881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c668cb)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x118e2a26c)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe75c738c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1478de)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x104127) (leaf 0xcd593242)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x136e6627e)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x102dfe260)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x1ba2844e89b) (leaf 0x1548f8)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩,(bitC h 46 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 51 7 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 1 (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x131832)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x122894)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13866927e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11be3026e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x156ea6290)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023fc4087f)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110619268)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x104a07) (leaf 0x145683286)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xc157b2f4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13c8c8)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf95eb25a)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x14e86c)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x20230440841)) (.fork (leaf 0x15629451883) (leaf 0x2bf))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x10ae0e264)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x124898)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13de744e6)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13a844)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf15db256)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x14b8e6)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec568ab)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x114e22442)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe3dc024e)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14ce9228a)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc8589310)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xff5f725e)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x1776e75cc)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 50 1 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(prev h 56 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e899) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x132834)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x123896)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xb4561234)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x103163) (leaf 0x11fe38270)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xeddd4254)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x10d18f) (leaf 0x14a864)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec4e89b)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13583a)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe05b9370)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x148e8a288)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xc4d82302)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12f65727a)) (leaf 0x1ca38c62865))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xfc5f13e0)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x150870)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xba16c2a853)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x10d613424)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdb5af24a)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x141e7c284)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xbd5732e4)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13b846)) (leaf 0x3bc3f8700df1b43584f05e))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf55e3258)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x1656c3298)) (leaf 0x2023fc7d8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be35c678c7)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x117e2826c)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe6dc6250)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x150e9a28c)) (leaf 0x1fa3d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x121812)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13f8ce)) (leaf 0x1d239c71867))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x1025fd260)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x17e6f52a6)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(inc h 51 6 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xda19416825)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x105e04406)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd1d9c336)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xb255d2b8)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11de34270)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12a824)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1498e2)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d44e895)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11161b268)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdf5b736c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x146685286)) (leaf 0x1fe3bc678af)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12d653278)) (leaf 0x1e639471863))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xfb5ef25c)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x14f86e)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xda1ac2684b)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10c611266)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xd95ab248)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x142854)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xba56d236)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x125643484)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12c8a8)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x1626bd296)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1368bc)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1288a0)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14685c)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xca58d240)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x1005f93f0)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x17aeee2a4)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 50 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xd5da4246)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13be704de)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xb6565234)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x121e3c272)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12b826)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x16224447889) (leaf 0x15e6b5568)) (leaf 0x1ee3cc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2dc578a7)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x113e2043e)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe25bd24e)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x13224444809) (leaf 0x149e8c288)) (leaf 0x1f63dc798d3)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xc6d8623e)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13165b27a)) (leaf 0x1da39452865))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12f8ae)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x151872)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [121, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xde1ac33863)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x10e615428)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xdc5b1360)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x142e7e284)) (leaf 0x3d83f0780ed1d43905606c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xbf57723a)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12964b276)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf75e725a)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x14d8ea)) (leaf 0x2023c460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x153ea028e)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xce595242)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13766727e)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x1035ff260)) (leaf 0x1da374668cb)) (.fork (.fork (leaf 0x17a2744d88d) (leaf 0x181efc2a8)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩,(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨⟨(up h 78 [77, 70, 94] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x188443c86249bc71b443698d2a9bc318c43158d2e9bbf1e643ed4dd98d0637626eec22f046234a26edcdc70cc237663438d2e9baf07bc6944dd588aa1b4c2194dd38f9a134443084ca9ba302f405f8d2c9b9f18f43208d2a9b9b1f3c0c688150311372e14286cf0fad372631187d29b8f1f5432e8d0b0cc1371611282211a51370e60c8c289aeb35d45524dc19aea2a8a6dfcd75154136f66ba8a9e9b7735d454e4d5f9abe26e26dccd5f136d36de6af89b49b6b357c4d94db39abe26c26a7cd4f135536c66a789a89b5f353c4d34dad9a9e26926d5cd4f134535366a6898c9b5335344c54da79a9a26226d2cd4d130d368e6a689849b4335b44be4d9f9ab624ba6cecd5b1259366e6ad892a9b33356c4944d979ace24326b0cd6111f936566b088fa9ac7358c4774d579ac623b264ec8df193a355c4684d93993a23326c8c7c90729363e3e380f89b1b1dfc1e685309b171f643cc85db0e0d362603b82750161361e0f482f09b0b1f34268884d099d360e1158d289b03113c2674d7f8fa60c3c0ed82069afb135421f84a69af7170438c85f09af32adc55c8d778bba07743e94d75953234dc54d4d73931e111c4c84d71829e1f32626c0b1189a02da6a9c905079e241a6a6c9811a6a260a6a7c99f134235766ae845b08ba1f3c07b87d89abb1f3407980f50f9e117c3ec4d59931e20444c84d55937626f46a8c11b024e1f2c23e87cc9abf26b469e89ae9acb0fd404a87d09adf25bc4b6880d129135b66b6895d12d535b66b68d6f1ab624c46b489231aca244c6b089031abe35446aa8d591aba353c6a68c27184a224a6a6cd4d1141353e6a788ae9abb357445c4d599ab2231a6aacd5511ad35466a888e69abf357c47a4d6f9ab635a46b38d611ac625144a38933126a24bc48f8921122a243c47e88ef1ade355c6a988cf11a2232c45f8c9f117935be46f80af11b135b66ad8d691ace25644ad89491ad625044978921121a24143ff89069ad72524499880b1269327664e88bb1a6222f264ecd53117d356e4928d3b124d35a66b38d651221359e6b38d691ab6355c6a988e111c6236c46788d1119622fc64e88bc9ad3358c4784d679ac223fa6b2cd651ac6357c4794d659ac224026b1c8e91a7223aa6b0c8f71a6623e26afcd511ab623926a8cd551aa223526aacd591aaa23126accd5d1ab222da6aecd5d1abe309461188909abf353444f4d5d9a9e22b26adcd511aae234a6a8cd551aa2230a6aacd591aaa22d26accd591ab6308c610888e9ab7353444e4d599a9e22aa6abcd511aa623026a8cd551aa222ca6aacd551aae308460f888c9aaf353444d4d559a9e22a26a9cd511162354c6aa8c1d183622226aacd4d112d354e6a788a49aa335446a98c1f183a222a6a9cd4d113135464538d4f8f8e228a6a6c7c31129352e00488470015352600488450015351e00488430015351600488410015350e004883b001535060048827001534fe00287f7000d34f600287f5000d34ee00287f3000d34e600287f1000d34de00087ef000534d600087ed000534ce00087eb000534c600087e9000534be3e487c50fc534b63e387c30fc134ae3e287c90fbd34a63e187c70fb9349e00587c10011349600587bf0011348e00587bd0011348600587bb0011347e3db800a9a3b1ecc0054d1b8eaa002a68cc7530015345e35f800a9a2b1af40054d138bde001a688c5ed000d343e2f580069a1b17a40034d0b8bce001a684c5e5000d341e2f180069a0b17840034d038bbe001a680c5b3000533fe2d8800299fb16b40054cfb88e6001a67cc471000d33de237800699eb11b40034cf388d6001a678c469000d33be233800699db11940034ceb88c6001a674c461000d339e218800299cb10bc0014ce3885a000a670c42b0005337e214800299bb109c0014cdb884a000a66cc3ef000d335e1f6800699ab0fac0034cd387d2001a668c3e7000d333e1f28006999b0f8c0034ccb87c2001a664c3df000d331e1ee8006998b0ee40014cc3876e000a660c3b5000532fe1d98002997b0ec40014cbb875e000a65cc3ab000d32de1d48006996b0e9c0034cb3874a001a658c3a3000d32be1d08006995b0e7c0034cab873a001a654c39b000d329e1ba8002994b0dcc0014ca386e2000a650c36f0005327e1b68002993b0dac0014c9b800e0da40024c99800e0d9c0024c97800e0d940024c95800e0d8c0024c93800e0d840024c91800e0d7c0024c8f80060d740004c8d80060d6c0004c8b80060d640004c8980060d5c0004c8780060d540004c8580060d4c0004c8380120d440054c8180120d3c0054c7f80120d340054c7d80120d2c0054c7b864a002263cc1e3000931de0f0800498eb04140024c7382060012638c101000931be07f800498db035c0004c6b81aa0002634c0d30001319e068800098cb033c0004c6380fa0012630c07b0009317e035800098bb01a40004c5b80ca001262cc0630009315e030800498ab017c0024c5380ba0012628c05b0009313e02c8004989b015c0024c4b80aa0012624c02b0001311e0148000988b009c0004c43804a0002620c023000130fe0028021000d30f6002801f000d30ee002801d000d30e6002801b000d30de0028019000d30d60028017000d30ce0008015000530c60008013000530be0008011000530b6000800f000530ae000800d0005) (ReplayFast.packedGroup 6 0xcb43c487d69dbb076c15d4edb89461f2a76cc7d304ea01341034d519aa2120c3e84ed78126095276ac303022a0ba2769c7d102de04b40e281a69da303bc0c24ecf8f9a1f4c30e870309913b3675680510f993b2e16582cd1a593b2614982911a513b1e31c863b1a5d3b1632e87d49d871b943eb4ec18e923aca75fc41b083a1f9a75ec71b0e2e1c5438c8d2f082a3aee20b87e69d732ecc38e8bb49d6f37641228eb58d3a1a8c6974eb3898e1f32758c2ef10620ba2757c7d903aa0b2c161881305793ab602983930fa53aae0ea824b0489372e6e582e89d5329040cc8a429d4f108421187e69d4b0f0c2044c7789e613c43f34e798f9a1f4c73c83191cba081c0a78c7718e234b2751c7990f3a1f646fb87ce9d432fc41a18bf29cab2fa45f58e550f021f5274fc5950af93a76349868f1a5d3a6e3ec85d11cca3a6638f87230fcd38c666a8e31198e33242034c4784121f4a620c9f71419310e6288c431882311c13780b89d071f6422b8e829d2f16fc6974e958fa211e42c24e3b9c761f3a749c2891d230c3c1734e8f8cca1f52746c74d1cfd3a2e2ed87491c313a261448e8786220b9a66accd519a2101a742c1a90fa137ae16f87e49c671f3471988131bd53a0e3ec879b1bc63a0638588790e1d39fe173883d05d539ae1878e6a9cfb09ec3eb4e7b97ae35145ec4e77904606a2661c5d90e0d38965a9824716a9398e5d98bb50e521cac6974c55839602ea623cc47100631546218e629bfb34bc2df86649c5f1e443cb8e289c73200405a4c458ed621c43b84e63879a1f54702c83704a93156623880318aa31047028e63188631046238c4518a200c43e58803016a20043e785a900f234c471c8e2f1bfa38943ed4e3980621f2c2cc82291c71381611e8e049c4b1f6422c8e249c4f2cb459f4cdf9706350c5c24e398fb638e46218c41188e00bc01a8c51006600c440180b5100234c469c8e630fa2072466f4e7597ea39d266fce23080e10243e780791ca21f2c12a88370faa337c71385bf0b8a191c6618e310a821f5c7218d5d089a1e443cf87970fb2387c6978661082e105411e87770fce38a46a284db0e8a1d5c167827b057938de2e287d69c73310c6208c47188a00bc01a8c51006600c440180b51cc6315469c8d3100f2200471c87cb04aa20dc3ea8e230b2a10241f885a719be38bc6fe87db0fb238dc7034e39847a381266fc7cf1c42389c6ff8d2b08a6337c2a24e639882311c62a88030f9a39e473187db00621f2c6228e2f1886310401780311cc61f6c6988d39188e00d4628803310061f3471c83cd04461f52708c5450f9d38e67118e510f9602d403c81c7039e20043e887cf0b2a102420383f104461f546ff85bf1a5611fc28684a11c5a38e2731cc43188231146298d39188e00bc01a80330062200c6988c5518a21f3405a80791002071c0e787d11cf21f3473187cb1c6e381c7084e639c461f2c2ca87cf0a221f34731873d1bfa0ba417587d91b960c743cd8e0708ae11442a08cd11bc234bc2e887111a1a39dc3094e798fa60c641044e778be634ac10c83c30fa9398e3e687cb1cc639443e785110f36381c2a08e4919a239dc6974e638fb20c440aa8d5d1c6233447314e778b7e08643ea4e118fb20c447084e4d9c9a2ffa73ace4d17f939ce23b84551bdd39c63c9878d0fcd39be38687d89cdb17143ea4e6983a239a2731ce631ca234bc2e087d71cd709ec1734e698b921f5a733c7cb094633c42504e658fb21c24443870c9cc733dc679849e9c9339243e54e439c861f3a730c501086539063d18e409cbf11e42cf84d7099d39763e683191bd5396e26b84db0fcd39665d982cf1769395e3e584b10976128a72acbe9065e2faa729c627109a1892728c60d10f6182a727c6910fcd39365fc8d4717f5392e22c87069c9333a4675849e9c8f146428b8d2a9c8b378c3b34e438f36390622c853a9c6b192c71a4e3f8afe21c42c24e3d8c5e1ccc3074e3b99be38e666d85449c1333146954e379c461f3c3e585950b4610241f88255106e1f5471b87cf0a22115c3cd84511c12150271bc7d91bfa37fc695847f19b6128271ac6491a5538ce0ac87cc9c631f3c2a2886f0a7938be39a873d0fae09fc1744e2d99aa33cc6974e2b898e21942644e27880e388466a8cf31bc2389a714c62d0c5e1f9a713cd2f0b7e182a712c7cf0fb21e6c3a4853b0a2a144c6f18d2b0bae1c1a6bbcd770fb1388e35882549c431f2c2508865093d387e66b8de11a5e342c3054e1d854e20a41544dfd8e7a37f441f82e89c3729040c88a429c331f4c30f887b0c3937f639a873d1bfa1f5a70bc6ab04321f52708c59504aa0bac17382190d621cf413d828f0faa10243eb83f11c2238562e2877b0dc9384e0d587d09bb7376c3ea4e11887634ac2f985bb0c19383e3ec8de31b1538360d387d09c170afc41682c09c13095441b86b10faa102420383f119aa34ac6f085f30b72184a703c7cf0a221e6c29d4e0584161f4a701c5110fb5380613f82851b161f6a6ffc5f30b7218326fec27b05d937ee0f581e51a5137e63e98d2f1bc2173c3124df78f9a03c41888d709baf07d46eb4df586220c4c2634df38f960e0c26c84a89be31f3c3ce853a9bdf34d42848439086537b63e68455098d37ae0a987cc9bd318b431785270a5e1de43ba87e70aaa379e2a98de09bcb)) (q (ReplayFast.packedGroup 6 0x3c6454a4dbf9b7e36dc7a08a849b6f3c645494dbd9b7a36dc7a08a829b6f3c645484db59b6a36dc6d389971b5d36d678889c29e0f3c1c6da8dad1b4a2652783cf11138136666cc8f071aa636546ab8d931e35409614787d9050a1b243eb5023979e3cd45e850218d9a10f42848fb4a03f34d409180eb01b13cee5a98b551dca3cea80ec7d1023236827a9c25b1ea5406e12d87d50ef63d4a80ccd33077e0eea77dc7d50d2a3bea77bc7cd09aa3bda799c7d906663cca760cd3504fa036c06c4ef98f96136477c4ead80961f340268ead1d821f4a776cd331dd93af6049816f038a04b40d84ebf8e2a1c5c75f8ebc9d4b0fc47524e8b9d161f4a700c27b1c0135f66be87caa02f1f3c15a82b9030935ee69f8d7a9bab34d46ea50158a5e214c2964e399c7202e270ece1d0fad39ce3698e729ca7394c3e94e5f9cbe1f3271fce3f0fa1404e26587cca02313443e6500f86521f6a806c2bb0fb1402e2a187cea01314fc3e750078a821f3a802c53d0f9d35066a085aea00713343e65001899e1f327ffc4a90f9534de69b85b49a8b35143ab4ffd8dce1f5a7fdc7090fb13fe638887d89fef1c2c3ec4d479a8e1ea27facd3f0be13fce38387d89fe31c3c3ec4fef8c3a1f4a7f6c5810fa13fae2be87d09fd3198c3ea4fe78cbe1f526c7cd5d1b1d3f9603c87c907ad3f8e33087d49fc334e41d64d439a861b026f2cde50fa53f7e31387d29fbb18943e94fdb8c421f4a7ecc2a30fad3f5e69a80d89fab34f423a4fd39a6200b27e8c2ab0fad3f3e15387d69f9b0a943eb4fcb85521f5a7e4c2c30fb13f1e16087d89f8b0afc3ec4fc39a7a041a7e0c1510f993efe09e87ca9f7b04dc3e54fbb9a72019a7dcc1390f953ede09d87ca9f6b34d42194fb383121f3a7d8c1870f9d3ebe0c587ce9f5b1ba43eb4fab8dd61f5a7d4c4a50f953e9e25387ca9f4b12843e54fa38dda1f5a6a4cd490f693e8610687d29f3f081c3e94f9d8ed61f6a7cdc76f0fb5352e6a587b89f331d9c3ed4f978b061f427cac6e30fad3e4e3b887da9f231db43ed4f8f8ed21f6a7c6c1ad0fa13e2e0d787d09f1334cc1dd4f878b0a1f427c2c57b0fa13e0e6a583489e3f0b4416a87e49ac300fc1c587ca9b4f369c6b089771ade25e44ae8961129a3c7c4998d65126935864ae8d609f0307140d84e9d96a63a745aa4f7f8fa215f443485809efb04d43e54f7b83ee07f46944f798fb61e6c2888ee29dbb1f6419f87d901e23b727bbc091011a34a27bac58f079a10327b9c26104a93dc63e6812301d635c27b7c1cb009602c27b6c9f109ba27ca70ace150fad3dae1418d289ed334c42fa839106ed3d9e3e684d51b013d9634b869f0fcd3d8e62c8d2c9e373c6c46e4d619ac2259272ace5517dd3d8672a8bec9aa7354c4844f079e0e24627afc115023a360a7aec7cf00ee072c7874f5b8faa1714356865c9eb30f2c7aa4f5789921f327aac54d0a553d4e3ea82610b8a19927a8cb0b04222c327a7ca410aa2290a7a6c2fd1e6a09ec1774f4b8a9610fc2974f4996a61a245aa4f478712184a7a2c4eb02ce34bc7a1cd3f1a593d0653f8c9d14f93cfe5278a511482290c51a882514593cf6585863316193cee34c87e69e7314ec3e74f378b1a15f279ac31b0fa61d2c18987d89e67076c1614f3181e20b02797c28d06223c9a77acde11dea34ba796c09303613cae0ab87cc9e531de43ba87e69e4f0bbc41782e69e4b1a1434087e69e471f3c03b833f1e1d3c8618c810f05e5327664e81cf0b4e1f3264ec1c90fa136863e881b71d0935ae0be817b1a51356e3e684591d6535a612886890fa9359e15e87d89dbb0c7c76e4d6d9a620dda6cec52f10ba14aa6cfc77d1a9b10f42934d4f8f9e11442a5853e9abf02d440180ba9ab32c2c10b8b0c9e3b3c746ac8d5f1a9e36a44ce8d4d1b3e36746b68d671ad2356c4be897f1ad6368449a896f07ee241a6d0c90d12423684499896d015a24526d0c92f123a24b44a1895512ba259a6cecd9d127a36846b789509b3f36846b78d9f12aa25a46b6897e9ab33c444e34f1d93b6276478e89c91ab2272a78ecda9133236c46dc8d639e2227126d4cda91ac635844b48f1d1b3e255a6b1c97b1ac225744b24d619e3a254c4a88d6b1e3f366c49c4f1d9b36367449f4d9b9b363c7478f8d611ac63c6c64e4f1f9aa6242a78ecf0712353c6e46c8ecd11b53c665458d4115193c5e5628d3f158d3c565698f1515a607ec56a4f158fa617dc56a4f1396f609e45bc4edf9dbe1f5c5e48737178d3b7e5e382ff1791395672a8beb0f122fa272ac7d71caa2fac76f8be89cab39543ed4d97981235246054d559822352c6094d9f9b3a250c6cf8f071ad2247a6cecd9d1aaa354c6cb4d559e0e2472788c9bb1e2226ec6aa87d1090626f2788c7cb023e26f26bccab91af21f640ef8ab69e1f06143e74f0d8efa3c2e22285269e131f3c22c85a10a853c1e48a8079122d3c164b6896f1e07107c20c8d2e9e032c1458c8b1b16162c3457f883315e93bfe3e784590b42381a77ecd3b1a593bee2e186649df30dfc2544ef7889e133277ac5bf0c293bce35486a50fcd3bc62a6854b1bc13bbe5d982dd17693bb632283c307753bae77385551c513ba632d87d49dcf155c2ad8de09dcb2d4c5aa8e250d421f52771c7db0ece21fc3b74d83844e360a770c18d0f9d361e1878d869dbf) (ReplayFast.packedGroup 6 0x2a9c7348aa8a27b2a9c2e38aa8a2170b24885513b8b8a1bba89cccad2001444e82a907f20ae2d9c82c8d532225449e2a49126a26f16fc30a8d0f1d1d44d66978ef50b7e44ce4258612a1971f3c2a590caa2630f14695512f837606dc296843f0f9544b67da8d2aa25733d429651299aa21f2a893c54f0fcd44965a58b5aa2472d6c5b3512183f2437a88fc7d1038e44760928e0ca2370c3c17851198fa6378469785cf1fbd445e7d28cb31f4d445642c8edaa22741745c9910d22232e74887cbab176d35a66b48d2ca21b3c4c6ab8e4d1ec236e473a8da6a2170b1c3f251099ac23942883c54d1a5d441623b847b1a55440e50f8a34a203183c4398610a1ff0f147c450e18622438287ec43f0a4d43ee2a683d3200d43e61e08f88a1ef3b0c67a8fa29f1b1f4470688191f1943d63e7844d0a96402a879ccfb19de402a878c60d196a18526fec7d51bb637641e58dfca1df376469785bf1fd143b608c90eb85fa3ac2874c7d50b8a1e1c76250e7870a1cd430650e58d560e14871c3cd0b321022870c12505cd437e092831905cd437618482f505e1436e2ca90c8a1b31f3c19f80f11eb9435e04981c5016142363c5908d0fa943562938cd10a5942a63eb8ee121513f766f28fdca1a71f543c38f5aa1a3163474a50cf9e6a0baa866c17902ee4212865c4512015432623c8586a18f1f2c7de880f1f7d43160878e86a18704b40978d82a1833e144338feca17f1f343a48d5aa17b0dec6b650bb890e121469550b9a1361f3485bc48905d142d608a8d289d033a043ec50b3890211fc69550b199ae33646a050af86fa35b27eec7d901e20cfc76e8fdd1fb6077c191900ca15b1f5c3c385c51ff942ae6978de10ba23f7a854c7d71f463eac2e084431a5d429e2218528a14b1b143638d2aa1471f541e5852b19b23f8a850c125021e1f2c2c68d511f0d427e17d909aa13b38444319006a11f02248474ee18e321c6c6974e9f824a043c3e58d511d3d3ebe3e78faf100a3b8284dc2e9103a0bc27b5c2811ed542663cd87cea12f00dc043810d1fa542560708fb6a12703ac7eb509182b60574696508f838606dc08581b0a11b1e2419787d6a1171b0c6e582fb0fad422601c81291fa5421e13186ad0fa942160ff82011a51420e36586cd1a55420636585d51a6d41fe5ad8b5d1c4a41f65a38b2f166d41ee3e884790b1a3e5a6c3c2fb04f6361a83cc7d905920cc47e450778fb20cfc077900ca05f40bc5a4507596662d22839cb33168941c65888b249e2b3c5457d506f95ca2bea78bcae516013c6678c8f16a0db291c52e4f11948e298a78dcd93146140b650d8a309b77286c51b4da39b4628326d9cdb313d136de4e789e89b7b36cc4f15031939e278a817d02f20622cd2817cf41205e2c9a7a0cd791e822c4a6bccf151af22bf278acf151b7a36dc6dd8aae9e2b3c545734dbda05636f48168a74a05740a48158a5ea053409c8148a48a04f364c8138a329b27364c78d8a1c9b27368c6c98a0e9b4736ac6d189f89b5736cc6d589e49b6736cc78889d09e6f04943e8810f02563cdc3e54dfb985a30ac698804d1bf600b2835c2790d6d3d1627181651e89398624286c71a6a115421e8e609d07322c6438e82a0d316ac1ed50678f4e0f62832c7b1073139563d787409b2f0d1407e4edf868e05aa6cdc34701f536a66d48d9a9e0f36a44b08f071dbe25d26d9cda91b66365c4b14e7b9cf63952819ce7b20653c4e7899032a0c72ec45de5061975e2ef282fcbb1177541765d78bbaa0b72e545d15059972a2e8282bcb6b1b2941565a88b60a0a72d3c5b0505196a22d7a827cb4f16bd41365968b40a0972c1c58e504996122c72823cb09163d41166d28af09aeb29a46ba504394d635d2820ca3f14a540fe51e8a52a07b28fc52a503b942a289a78ecf1d140940e678e8a029b3725846d94da99b52366c49d4da9926e253a6e1cc031b85369e6008dc29b63300c6034db99802301a81bd03713d9358e81b89ea9e3b40dc78e89ee9b6b36d44e95037a06e358c6dc8db11b4e36a44cd50379b6a275a81acdb513a9370e6028dc29c9b2fdc7264e5597ce3952819cbe51ca93d865f18f609cf72f1473d4f13978639ea6abcbc11aad36565bb8d949aa72dd46a94cdf96e6337c7898b7c99bf337c5c35031964640be5878f4195f235e678a8ae29b4b2ad46d24dad956636b26d7cab11b5d3c5e5568db69e2b36ec78a8f17155635e455d4f179e2e2b2278acf1515ad35d653d8d749b8329e46e04dbf94ee36fa78cca731b7936ee8168dbb1e3229c47a08a809e333c64547502d94b640ae5229029945e409e50c8f1b9416364e4fa8da393c236ae78889cc9b6725cc7834f119dbe3c446d98dab132625c46d14f119e2226fa76fc95f1b2f24dc4a54d99919636626aac8c91b31370e6e18d551b2e303a6aacd55182d370e6e18edf1b2e303276fcd55182939ee73d8bd51dbe2f3273dce7b17b9355e6ab8bd31dbe2f2a6abce7b17b536566ca8f131701365666f8b8a9aa7354c7898b7e9aa7337c5c44da59b4a354c6bc8ac29aa73c5c5684da59e2a2b7a6d6cdad1b4a35e45604da59e2e2b3a6d6cf1515b936be6d78dad1af22afa6d6cf17159936be78a8ada9b6f36dc6d78d79157936be78b8aca9b6f3c5456c4d759aea36dc7a08a889b6f3c6454b4dc19b8236dc7a08a869b6f))) (q (q (ReplayFast.packedGroup 6 0x497e520920f14853ef63e581b71f7933fe67f84470f95492e16782e10fb234b4394924aa4bb2d6c5db8b671756354c92dd221173949661e48d2ea01b1f64188900c9f8f1f641888fc69cbb0b6438e87d898b702c440380b2988f1e743b952559912321492a87d09cf31f3473c87d30f9a012418c8c4718b6397292bc58f079a102292ac58d21663faa929cd39049634b2928c0df01b61f2c2c68505249f1dfc293524d80f201dc77f524b9a7234ba924c0791dfd491e67690029a6f176469b4e79809e39e2922d23521a943066a882eca3f31f4464e81cb23f24302921c7491b1548ee91d87d0a4833274805523f839635c291ecc5718a23ee291dc5a120f548e606e80db0a4e1df43eb52378f9633fc7dc52358b1a164c7de4e098a0a3c32630c0b518c202c267fc0e308921f5a653cca719fe3822687c7d31e7a2c52878c61521e2343c697523389fe05d43e75231817a01bc05b519f8fa202248cf522f8d5608643ea522d93e227cc0b281671a5948ae6ae84591acd48a606080c30fc9489e08b8f7c9c8b1f6c3cd8e44a05334f46975113812635947c34d738d4e1abc3f351bb8faa1dfc8dd51879cd2476c69b50238fa61d14317914aa3731f548dc8fe6a21b44348119186a21b1f5c8118bad20c647b488651d3a046474c6b98b1b16562c548895141a046450281ad0232219415e8e9905699bf474c66f4d559aaa40d278cd13d1e3136be89e8dae9b3335546cc902914c536b689e8daca08b44f48224d639aaa358a6dacd551b6936ce6cc8d551b6540de6aa90369af3355489e8d991af13c566cc8d55227a3c5278dcd551b323c6a813cd551b32409a7a0cd991aaa44f47a08b249b7b36646aa8dbca05735546cc902aa44b36646aa902914b9368e6aa8d991b4536ae6aa8d991b5536a66aa8d991b51364e6aa8d991b2628da81dd039207540be6aa913d1b3240ba789d0231e2539ee8118e7aa067408c8194d57a046355a82dcd7320b541666b990589aa7474c6a94d95a3a62db46ca52239ae62e42910cd731725487e1f883f31a5548763578d489cd3171c73487d4a4370cec1868273039a3e0a90cc0ef1fad485e6a881190f9548563ea8d2b240a16e47625213825a04bc69452119e7e285c50f520f8aba1564697520d89ee15346ce520b8f9606dc08c8f7ca4131d2c1734d7783be35da8aac5d722a9481e7f388731fc5481632186451a55480e18880ed1ae148063cd91918ef646428ffc083016d47f63e58fff10b63b6a8fdc1ed03e634a28fcc5110f9d47de3e7879b08b2402a8fac7d5166238948be51f38f9e0cfc0788fb0a3e33b843618e80a3df1b0c7708faa9f171f4409281c31f1547b65db8bb91d722e9c5d451eb8b323e928f4cbb3238e2ed28f3cd991aaa36ac6208da31eda277a8f2c3030232478e174883f05d54786181810f05d93cae0788f2aa3bf2bdc3e98b19163647767a88aff15c22ba2802d00510d63ce28edc5f30bea34aa8ecc71d05b61f628ebc1f11e3b09748e8c83904a9475613c8e04a073355481c91d513ba44fc8e88f1ca3ab358c78e513fa2e627226b9cb8d204a2e3a6aac98f1aaa263c4c88d7301c61f2a6aac7d7089226426cccd990712355289ed13d227e1f528e9cb710d622dba8e8cdb5206d43be87787d4a28f1f4404081c7228d473e08c830f05e547367b689caa3971f640ed91c9861e40328e3c72f0e5a34ba8e2c7cf0a9a3d546639006a12b056c84a51c38b6e173469b4d079a0e3fc289bd1370fa943ee87d87cea38301348dfc0371fa546f6427840aa3771f542e383cd1d8946e64288e8e9a13343c6848fe6a36f46c442790a6a36b0c4417951b38c2618541c491af1ef9429e2a590a6a363152c221852ca35f1cdc8d551ad8f961cd42228e20a3570bfc3eb51a9822e1f2a8d3c7d10b361664709810b0f9533ce2938cf30a5543f62cc90fca34b00ec7e94cb5997232d42034e2b9c561f328d1cc771fc146867658e0a9a0f341c7f9519f8fa206dc08c8e12a33b04648cdc2fd05d146661c781c70f9935ee2e88d7aa32f1f3426a844d1b0944d66f09134a2272ca459e8b4b2225465617e87d6a327378469785c10c29463e8c787cea3231b0c7ce518f8f36432a899d1330c293f6e79a8fdaa29318c48a4518d842634b26bec7cb09aa10fc6be884b1ffd462e17a87e4a23b1f440e1911ca31313546975187975a418c8869185976e2ee472c8ba51751460e4f8816313e546063ec80e7059a382a8bfc54d07963c1a8becb37168e2d5a783c52910b214aa6b7cde11fbd36a66d48d6f1e0d45ee5748afea2f327c427789f2a2ef16646c6517597661cbc5da517393e2057c4f9517196a6093c5aa516f8f9634b4848803d218d45b61c78d2ea2d71f342278ff119f240028b4c7d91ace20ac7e3516797362ea28b2c077016144e63e68d5b08b244e28b1c9f109d627ca8b0c7cd0f9e11348008cf71c21457e3e687cf089a402c67b9000a2bb071c7095159a2b238428adcb531d6a2d528accccd198e3f8a668ccd919a23f8a8abce8f19a63b128aac5b91a6d454e19187cca2a305bc0b88d28a29f06fc709514da2921f2c17e87d70b8a1cdc878514b8fa63f6c43b8dc8a2930e0c39e9100a28f1f440db810b1c2545166768cfb1cc944be2a5912ea28727c427189f2a2831f645d38e5920ba2eac5db910ca27f) (ReplayFast.packedGroup 6 0x4dbe4998d6512694db65108a35262948ce91985070fa14dae9658b02a6d31f5435583cd1dd14d9e28085031a554d964ae8da8a6c704649b0c30305d54d7e2fc85fd0811377609181291bb94d76133935b84ae09529acc11d022a3772913c7cb006e489a814c24b0d3a40a29abc7d10b1e3dfa98bc7d10a0a3dfa780cb191e022c2c586931715d218d492f93559b7e292c5304c6998d23c3a9a9c83504894d468fa9222a5a73d54969534f81b63f629a6c7d5079a4d1a9a5c0ef1d8136fe81b8dbe9e3340dc78c4dc1a06e3702821d037208535d681b8d749af340dc6bc4f15a06e3c527a0d0371e814d260ed8e52a68f1f543bf8ec4a68b3b440b787cea05340a46964fdb861e3f6a9a1c081018a02da9a0c52b0a4e101c6558e2ca67f31c46378fb6a0c72e943ec913d175644348318b9b206a2e6475c8bb6a5b30f3496c533d8fa2070c706533b8122012c7e94fb588963ed467884d29f7b00f40b38fbca4e301dc938533988a6408299bc27b266b0bf4176533381e20b12998c7d90f36115c68350ab870a1f2a8ccc7d31bca4664855532f8d560e14204532d8fb61dfc31f8f9ca65707e4994c3191cfd477e58291dea64f3d245a153259e9e293a991cef1202949067098e7724814c868b8915b1a723b2a98fc7db0a221eb43cb8f90a3b3378477a83832201334e66986570caa43c272ece5d23b234b294dc7cd071e4a6a98ec7cd089e137c800531b860604641744f8b8fa23e2c404911ca2c31f3c8b0885522bd4c664f884f513e54c5e585863716194c565268a1720594c1623c930521714a1688b92851f4d3fce3ec8ff311063fea749cba5055e2e9a8c6cbb3176a1cac9254d5996162c346ac918ca237446c40d8e92a6273ffc4258fa6a62333fc7ec530f992a3264877530d878a142c293530b8b16165c3f35309871e13648095259a4b21f52639cd3f1a5d3ece3e781c51f6631cc7875259a4b2376a983c59b0a4d47268e487d8a5d7321c64584770876114c975530586061f2a806c7d901e24032981c3d120314c062c4859f1f2d4bfe284850b1a554bf65858ec716193f5621f854b09aa3f527cfc7d3063e013c7cf52fb88ae3ed297cc22d1f314bde2df86951fd14bd620e8381080d4bce20a841b1cc540de537859b14d9416e82d903725e2279a81bd03713fd4bc64f889f313be20844ee52ef845a2c82925cbb324962ed2976c77d0a4d42f61f990bca5d7420c89652e98a0a1dfc1e68cff0b1e149a973c7d7088a1714972cf9511063b0a85bd217216e1f42971c5a101261f427d5ccb71a5d446e144911aa38304748e04ffd8fae3ff443a8faaa5c31f4c02782711f3d4b7e1e18f88a5bb04940d852db84de313296cc77f0b32142495752d78932127429352d596962eac5ad92a524b539de3e88e771c254b4e6798d2ea5a31f3c3cd84fd2196441c80552cf96ae2d647a48b4320e5393e3458e4e9b4b1f2c26a84411f4d36be3288ec2a07b02248eb52a385160a349515041a08240f45208a43147228b44128a2aa4431f5c3be8ec2999f102c6678408986730bc6198d829f271f6c7c7886f1f25314e3eb8fcf1f6e3df46298ecaa0af415c9104d959b2a488282ccd9520b136fe6df8dae9ac7358c4ff505ba06e2802910d22120b544f69108b9e9b5b36b489e8da515e54b366d68aeea59736b45764d5396d2354a951c09725454b2671287d522b613a42728f3aa2a70c843e9875122a542ae85587d2a53f324c94f526f991649ba963c21b1a5147c68f887d8a3df47bc3eb516ba2d61f6295bc6ab256d47e60e391f8a12b42543e551c180fe47028aac5f322a9480e0919202a32346443ed5201a4021f6a8d3c58f234d46a62c787d10b3616648d48e12a1a343443e850818c924202844c1f52111427e0f8909ea58b3cd41784f318fb20cd4798528f80964a3a6f5c37d1bd5492e171924aa40f481c3ea4db79aaa36da961c06d016d37366e687cea00b32740e290050f9d4b060e287cea57f1e647c952bd8efe3e4295dc28b051a34a295cc5051f1d4ade1e692b0a56b0e0430952b38ef61f6a958c5c50f0e199a957c4390a4d4ab62d0851121b54aae3ed863f0f324642954c3cd0b323c32953c2fb05d14a965b38d52a53f4a7c3eb52a3813234a2950c77f1f394a7e77084431ff94a766838d2ea53713648014dcd838a373294cc04d0171404665b8cab2021311e27e8c46a4db49b42935297838a024c13880b6a52b022c0478d28a1cf17148735293816e1fec05c5291a0ae4162947c07f021a46fa946ceb90fb14a2e6d58da3188245cc4ee5289816e1ff405d4cdf96ae488e9118b6519bd4a1e1218b42a31313648c4528599f234ba941c96f019625b28f6d1ed1aad4a065a59123a246354a93fce591cc61f6293ecf3d0fa549ee5858833161949e63e884790b423e5a93bc7d11f0a215c7cb5275a00e217c804527389f60f5487c5271838a02da937cdcf21fd49b64358524a4d707ec2fb87d2a4d31f3c5158f4f1c3728d452551eb8f960e148f551119aae488488851df9e02477a754cea91c361f92933c7cd089e1d247ab886920053d2e2cc8f4aa4cb1f3426a844d2001390672087cea4c71f3c1ea85151be13c7e06080c31e3e37428c5c2f923153cfe5288f3f145628d2930c3791ad937ae23d8f689da31f3c19f8ed09ddf2ecc5da8eef1bd5)) (q (ReplayFast.packedGroup 6 0x1f5c5d287d91686287c9348a671b824b2c5818b19277a2cec5a59055252250bc5308bb3176a36fc39582e315d2494c57f8b5b162a4a94a32547b838e06c2849c109212551e62df862b0c2551de96f8d2aa8eb1dfc3ed54739e7a50baa38d2410b3614aaa37ccb719563d5aa36cd3d1ab14bd688392f5224d51ae7a78a2c9dfb2ecc5da8e6305c60b8477e546984f250429eec19527b93bae0848eeaa8cf01dc0e58c5aa8cb3a849e1917d2445517e5168a4b262a517c92f54639482290c92f8197032a3d0aa30d13d175536467668d90a71b06cc0d854559292272ca2a8c411a7e4e32a2fd16318814f8e9f184089a1f272c3e587cd13be45cca25527ba78649ec6874da18fa202246d0545d95fe513aa2dcb5316aa092412687e4a85b1f4c57a8f3d285951665328dc0a053093c814545793f64efaa2ac94913961f2c620936f22863c12a29c113269551467a289f2a89f2c549e1544d8396362278ec1e71e3945be8b78dd1282951266da905b278228947d08a212892512e8188c40a89325746d4507da0fa2d5aa23c6a323194f2e35593ca9ebb03ac7ae51fb845647ec6c15421a8422ed2a1fd2a516ae50faa22d2a5221d50ae58c904f277a4a4459d905d169650aaa21cc41144151066ca943fa4463a82a1ecc41205950ee5a98b5522e240a63519028a8731aac6f08d2f0b7e46caa1bd02d20d950d65a39433962a4f0c59b53d38ef64f4aa18c9f113e648b469d93cea85f2d0c51c932514ca37049658a35149641245818a61163236fc9de8ae9209a50b657f92eea857497481a54299a7e3c12a13ca611b7d50966208a2114693ece03b8fb2a53b01dc7b7502ba0563c628b5d16b2539508e04680750161443e82e925b221e40d28fdd1fb274d508617082e31a594f2e6f093caa83f0e04307541d8fa6376488c8d2f1bc221dca0dc5bf1fe950663e685a1232d39765d98e5d1769505e04191d6a6134c243e64e75871e404a967cb39168e4b3c73a8b56a82b01bc9495089809601fc844528b8a5614a42cd928a9dd705dc8494ee79dce3baaa09c43f2029504603b8c5aa81f1e143c187e6a81b42bc69550efa1de502e4298dfca2b315348ac5409a0de41c2a03c3cb19a23c1aa02c687240d4d6e132935aa5731f6c3bf92b8a26f44dc6974f0b8f0e3c2aa01ca41272a290aa00c7d90ba64fc26a5c5a51a954b063e8923309fa4b0470653ff996e101a9fec59921fa4fee8518d2ea7f31f442889278a7ef20e49ef53f5838a024c70653f39fa23f3c84691c6a7e31ca47fd53ef8fa2024c88f4ee98b8a3ba29f6c50f27c14fae03c90fea7d3111493653e78f9613641bf8edaa7cb0e3469753d793ba4f5c3e653e3996210326cfc3cd1b3d35361e687871a994f861ea92dea7af36f49eb53df8d6209529dbc3cd276d4f769ca8d2ca7ab02749ea53dba2e234b49eccb5304962d529ebcc41239a4dba9eac09b1ef9494e5a98b5522e2494c8ad53d38b8a3b128f7c7d71926325c22191eea4cf1f342719266a7a316f476253cf89c613ac697524799ee491a9e6ca4114954f2e88083811de94f2669d8d2ea78f371c6688d2ea78b1aac90a53b58a12142c90a4c4398864ed278acf1520e140be6558406a3a71c8439387e6a51733fc7db51999bc24662737c4351a5d34166898d051cdd418e3948d2ea6fb06f4709514f8fa206cc8a74e759c4a2cba7b0cf611ce93b5e1378ed6a71b4e349be4ea19d42418a9b7d38d26de4a2a886cea122194bbe9778ea123a5479e9c6936f23cd45067509140a06b3a8481a5071a5de41c26ccd36f271a3662826d2ef2099389e9778e269b674dbc6d94f15a6de4e3478a4f1ba6de4e3478d5027a6de4e348134dbda6de36f2815d36f271a40aa912d36f271a48926d1d36f271a368a6d5d36f1b5536a69b78da898834e346204d93a71a4dbc6c9503ba71a40ea81cd38d207228545145037a5de4e349b79037205d39367508e4c9ceb3a8473a53c3a5de2ca29e0d38d14254efe9c68a10a77b4bbc59553bb80da3ec27b4c37b1ed14ee6355838908114ede35590e8a62336749884de78bb63fe2775ceeb1bce38a29dac0431fa5376e6798ddaa767371c9c853b19b8e4e4a9d7c1911f61441e2a591069bf700ec6fd53ad81b63f5a9d5c03b012237ea9d4cd6501263fb2988c52b202a423498853a780764cea8e3ccff0a4d3d060e080c7258535e69c692ef26de35e4838939f1e81423e8a8908e9cbb397469d91c6a74b4d9c868500d867e40329d1c43d24413c467888dbea7431f6c3be92b8a73f2bd493d8af69d433a849cf87d917e21e945f94ea19d421f3a9cfcbf106822fca7d0ca3b1e7d3b1e6f08ec70fa60c3c0fc81db04da3e829cec62b0c6237841e3939ba7224e66206884908214e5e6b282711c0944ae67d912aa72b15440cb87cea72714847ba8409196238b29c8c5271c5a14aa849c0db21254e3e3ea85bf26d14e36503923314114e2e181909aa4231f3c5168a3924214e263e985d127014e1e7b582e8a70b496c5d550b5823a42d2836d06d1e314e0e1c380410f95484e7b5921305d14e061c88dc8a6ff17446e4537da6de3db43e5922d25064a2a9bdca41032a290a70dc197142e290c50f8e1aa6f31f440e280931f194dde84880e11f714dd6138808304a94dce8d782eaa6e309fc84f511d8fa2024c88e5365a6ca) (ReplayFast.packedGroup 6 0x390c6658da114b22efc5d28bdf1686272c6da89dd13ce28ac82d9039142e1dfc7a7918f14463e447ce903f25fa28e48128dcb1b62293c758926b040251643e98af523324b2c778904b1a3e2c0c5b182191632360c59793bd18ca519490594571ac2458c8808e631a3a5202a5fd0251f3945b60ff828105d152de51594b70f9d456610c87cb22b21f4441f931b0f9645b417e93b70fad45b68ac8a5915c2272c6da905b207227744f3936520624efc51290411b622efc3e587d1023220fc11482e9276e2d8c100830f0fa63cf452c8af5107e2f7c8b68d82a2b31f3418787d322b220fc3e594bf0fae0bf411487db25d23f3c10c8b2f1d261dfc72c8b99177e2f7c5a18f3d25de1f2c17e883f03e23d7c17452ef95c24bbc35587cf0fb614442c783cd269a314c6e385b90af2487c7c98df519c2152c6c652ef94ae2d8c57a89cb1b6a27744f3936520624efc3e78a2b20b6289451c932520724104a2c90432096389c3e692cb16064bbc57f8ae9284e53c49b64c538d560f347ba92571b8e32c49c854bf84324eda8acd1590f9620fc3eb94bf233a08043e58119107e1f5c17e826f18a6360aa5fd1591456272c6da905b20721f3c7a7903f04521f2c41f8bdf13ba279c52b94bf286e40c457093bf1b6228943eb82fd177e20fca798f5f04a60ba2a79c08304de2d8c3eb82fd061e1f4c79e8af5107e0954115916d2109314e04487cb036e1f5c06d8c52a2db1f5c72c8b990f9e3d3c51580db1f9e3a4ca178a17143d4d36355934ca2b308649db531b83e24c6aa1bc1f106063d7c1744dc383e24c127cbc7ab0b223e5a726ce4d1b85525603780b8a9cf07fca73525da0ba2cdc81a8b4d24b9524e3e99493292a5372a70cde129c15116a10944498832bfc620943715d54c461e6858f262137d618787d30f9e13dc2d0848508a637d48ac916ca9e32574a2a54ef8f9e168427b8e10a9db50143e98de122960e3c6978dd9271d53ae93582e8a9d31f4c318914b1952184aa73c7d11ad636826cec58f1b3953961c890bca80b0f2ca0250f1a2ae43c47474d5396ae354aa4acdd9292951ee040947aa71707c49c554e3a59a2c0aa36d46d25f953861c78dc8a9bf0f342c78cf29c231f3c226854b1c21533ea6787cca33346643e954dd8fa6378488c838f2295536e67b8d2ea25b42ec8964fe987923fa2a6cc7cd08b244e480094c31a5d3a9e4b78ea712d9535e71393c1221d3b0e0268fd2a14b34ac852843d1d853d763e7833702ee3d72a6ac4f7220e4052a69cdbb28d5533e85d94cf1a55534667985610abe3612a67c3910b42356a6d3c4f7220e14c26f3c7d90f32379a6dccdb91b4d533691b8526a997113c7fd54c98fa213dc2d08f86a98f25746d453cd87863b12a2fd45f27993846708885521e93da69f6921f1ed234aaa62d269284d530e26f84e10fcd5306355837b24ad3536280858f1a9952fe4ae8da8a8f706dc085947aa97b36a481854bb960652e658c93c0a96f285c7a79436a96b2b849dd54b3a9562d2a7f9c7d90f46176c7f954b19d9a3d5aa57cb4d16b552b60228ecaa62b01dc9494e1b9eee3dba9ddcf17289e4f0c79e8af720dd4e569ca93bb0f9d517e51687cf28be386c98a504d992e324492c53ed87e24fb2a28d45113e136b64f893cf13e54ec63ea851d27614bde3ea86a525ed4bae647851325d5410e8218dac9aeb35d46d65045a08641126d8cd75208939367268db09b7339346dc53bda77a4132a55d3bd16794f069de8b3a9ac7358c9e0505ba0b64f026e0ca671b814efe4fe93bea9530d043ec87a506861f3a8acd1590f9d4ff66e393fca72714749c952ffa5fe1f6aa03d4070fa94a2e783928a9f0b3e143e8547da8fa1f529e9d3d30fa94f8632093e0a5831414960500da01a1f627decfbd0f9538de18191af05fa38dc728529f992e4a7a937cc8524dd461e6468c8f230d46d613d810f05fa46d278cd02505293bae1438eeaa76f4edc3ea4e0b9c161f62901d2030f994b3e96791f49bf7045c6fd548ba9163c62a53c5891c51529612d90d2a947057477e543f966e2d345ad9075287d528691491fea93f1f3c28783d50b42390298ec7cd0b3e4c72781cecd018a38e2987c407261e3c0a8e9d1d317694e9e0f993a6a93b0f5487f5225a44a3c629d3c10d274d5086a108bb2a9371c845da4d4b8f42352a7c2c5a109ee3e12a4cca4b1e21448e5a691229d772ecc5da8727176a398c97987211d7551aea35936c9b7f1b7c2934d999b3236fa796c173038a3cb2a4bc7cf08ae13e4804544596b65112a4ac3d30cfd524e318838f0c51502ea05930e99f333e47fd510fa09e2d2c9488b5b254a2e943ec87d7172e3ae488754919bb24ada7f4c6871fd1523e6208dbaa91b40b4a188c40a917285c91252ffa5fe4cb2760c0c51abd5106952944098a7314c7e79231055a067c76054898f960a7414f94879f6e1fe47dc53c3962e4f0a67dc4431f2a33ec29454859ba24a4aa41d25b22814fee574945ca8d751ac52553b59b8e4ed467993faa9032c0c58c93bd16762d2c82a92ef25222bfc82e8ae9206a36fc5db8a61175649a492d8a1f254a4efc5ad89fb259227ca70dcc411a7e386c916547f92de03344b64fd19fa21f5a7e6c38f20053f467e8880f1f9937ee0478dfaa8fb0f2c3519206a8cb412c7138a2b14721f3c7a78a4f1732)))) (q (q (q (ReplayFast.packedGroup 6 0x524e4ae8da8a8e74094a7587cf1e9e28ac4e58db520b6285c5118a39149e40e481f8ae1208a1f2c8b98db728ae287ca398bb3176a0b8439594931a760f2c2a6909125154fc63ed87d90f3614443bf8f910af215947ce86d30da253041e692e90d5634ac29593f10a6643fa8cfc95d1b51524e5a187cf1e9e28ac4e58db520b6285c5118a39149e40e481f8ae1208a2bd43e98f3d209651649658b0316324ef46db9457143e51cc9348bb51cc6509c3798ae929c2524c88654ed8f9e1f6c3bf8f351e021444a5f8311103a1f643cd81f1211608b47ce4f01a97e0c447804da18fa206dc6d0808924664902780c2291e0141c643e9368a9cf0804a734f01845a3c0268dcb1927793c063e594bf22e6272c3e893651b6e515c3e78a2b1b6a416c5128a39264a40e48208a5928b2410c18c8af50fa62efc5b187d90fb61e6c5ef8a1709fa1dfc50f91911f3a28d493487d717324094a13919d213e4b349358ae116063cf45748f01208e2bfc9de944f2956346c7a4907120a2343c94894b7281250fc10c8b2e9a3729643e5917313961f449b28db728ae1f3c5158db520b6289451c932528b2285c50f90392082410c18c8b991e9e2d8c5d287d91a3651cc0a68bb3176a1bcc395872901260f348d38f5529c24b4a936cf4f20d9443657093bb281252ac9678b4b2446415483f8b9b25224a9492d910ca4b33c6c7a7906ca85b477c5829047277a2d0ca164d1b94b21f3c51589cb1b6a416c5128a39264a516450b8a1f24d2509c96690392082410c57a8b03208e1f4c51a8ae11e024ef45748b63288252dc9b28d0ea927343ca5b54b38fa62b8479e8ae916324ef4a16544196862b84a2093bb2966414aa20cae127765024a5592cf169641fca2053079b6e515a863d0c7246e4c1aa00c59b079a149aa39caf50fa628ac3e78ae128e5458613f90eaa9c353843e94ff19e723fc480554bf845a52faa04c7d315ea3cf4a044cc38f9e1f643cd87cd08b2390c8fb91391fe3332c7f84e079ab234ec97e52e3993a4b8c7c65153943e49a2a5fc7cd0f9e1f2ca5f91530fb21e8c22c82291e6a1f6c83885a10a22381ca4f8f092556332c3eb82fd19864ba48b04cc38fb2121c85d8de3198545863e687cf0fb211643d1913922c23fc4697902528023f3a838c7db1e6a1f3c27e87cb0f9e1f4408c87d925561f5c17e80930fb611643d190710efe0f348128dcb1f2243ac98d926b0fa6176ca388ffb0a961534a4993cb0d6a1acc68e8d1b224d341e6839258a9d31f4c57b8f5128b9454ea5f9153061e53a43e782290fb614443bf879d1f3a1f343e787d327da537c1e6858f24da086467091db29d94f866ec84e91e4953a61878af50fa63cf43e5883f0fa24c6c5708a591456272c6da905b20721f3ca7487d705fa04643e694bf012646747a7903f1b62412c50b8a231472293ca2c92cb16062c649de82290fb61e743bf84fd1f3a53ac5ef8bbf16c6454c7a489dd13ce0f349f087cb0fa204643e9919f036e368464e90fb1c22317c6f0908522963194a1c53e1a6ca40c49df8a1f24d2509c9f08a59193a384c4ae859b28aa3da49f953e1a7c20f544ae8e4328aa45029f0caf50fa63cf451589cb1b6a416c81c87cf1e9e40fc6d8904b277a1e7487d8e111bc2452c4ae839128aa378c8a04f69855e4502a1cc38f287153a618794bf045220fc8a987cd0f9617143ed877b0f9e1e743e986ab29d21f6c3bd879d21e64fb436686cb21763da2a74c4fd1f3a53a471b838106f6420c9f083c307fe199c34192d2a9d31f4498d81190d561714a7594e9236e5242879c5111f39341e2df91b8a0e31f6c27e932ca2832e643eb8ae915fe513ca5590512522450492d92a516b62d3459c9071296e41ba8ccc2191d89456690f9356a97f08a4a5f87cb22b2466479a8f5f0f9a1f3c3ec84590fb61e6c2888f090f9648043eb82fd0d564ba49f84ff19fe2341c8798d2ea7e31f643ed851124021e6c3bf83cd0b1e3e7493690250da21b4c7588fcf243e1f4c9c985d127e152fe3e787cb22b208a43ed87d9297e0bf43eb84fd240152fe11487db0f9e13f48ac8229233252fc3eb8b99139636d44ee89e712924d9481893bf0f9e28ac82d8a2514724c9481c904114b2516482187cb0fa204645df87db0fb21e6c5d28bdf16861f3450b877f1e9e287c7ce9269204a509c758931b259a1f4c57a8ae11e7a2c0c574904916322bfc9de944f29562d2c829907f20b22d8ca1792a517662ed4750872b05c21ca491194311e0a4b3c4ae8d78a97f1f3c3ed87d909fa48028ccd1590fb208a43ed87cf0f96466428892010fae0bf47af938715c21f2c79a82290fb645648cc87cf0fb2144490087d705fa52fca6387ab0f5a1f3c28887d90f361f3478485a108b2381c66581190aee44e48af900122d634bc10c8cfd204a1b443698eb10fa6533c68f8e9aa98f295c4e58b630f9e1f6c28887d90f361f3478485a108b2381c6659201177e2f7c6da89dd13ce28ac82d9039142e1dfc7a7918f14463e7481f92fd204a36c47588af5298e40c49df946504322cba9c3d1d703e2021404393869a3f32ec97b54bf8fb614443cd877f1f2146663e587d10f9e08a43ed91590fb21e6c79a84fd23321dfca5f931aa3332b843e587cf0fb21f6c3e88119011213f490087d705fa2e643cd87cd08b206dc920919f193a) (ReplayFast.packedGroup 6 0x3dd49dc93931f7234fc848806f01964a4aa59ca57284e2ba4a59910d17662ed4a4d924b0e524bd49419225945a48928e9d1d3176547ee087909f050647ea6ccc9cb0f961f348b989df26ca343c9ea810f26560bf476e8ba50fb21dfc5b18bbf10e2325c64c8f05079232446da905b13ce515c5128a2114763cfc4a490392082285c9cd8f5929a6497c6b287cf145a37044ae81cb1b32410c03b902b25b64b345758efd28594f563e687cb021e0bf476e87d926561f4c3bf88710c7e1e648aa91f905de4f546488c991f6e0f241148f9d0da6487c9cd53d58f960bf43e6810f10e21dfc31f8edd0fb21e648fc82ef27aa45a27dbc7d30c7e1e642ed87cb1f6e0bf40879487028204fc3438f5907961f3c2958ccb28d219fa7dbccff21a9521ea4387caa7ab1f2c17e810f25d24f546b78fb7028204fc6af4fb79f6e029c7dc4d6f813e028c7be51698f960bf43e6810f10e21dfc31f8edd0fb21e648b487cb0f9a043c99587d310e21dfc6b782fd0c7e3b743ec91550da6487c77186ab1d4a0f0c96f83810cd6199c2df939a9dc753046f1516984523e726b7c7cb05fa1f34087863f1dba1f643cc91f905de3cd43e587cd021e0bf431f8edd0fb24cac3e985db1ade4094a758fdf29be37828fcd02504fe3e726b7c7d90fa6176c3cc8f9d1b16379c13f8cef29d635ba99ac1f126e2372c7ce533b9a52421499d4ea58d563a9276ec27b06220bbaa04cae128113fe63ad87591ff1460e1e88f88a45b27c44f9922d0f963db43e691831db935e603c80b09f6334c47b54c7598e231d47d851419e524502972c1f9272d473e17e91cea3fb0e0c8fe52ef83f24bbaa32d4650fad4bbe97792e5045235e411492ef266a08b4a185335a66a1f6411487db25ca4bbc18c90e5009e47e413a822d257a0d048b480830fb2318405a80bf1ba23b2c0e98fc8a66b09c40278d650fb208a43ed85050b1a4b949778319289a46040ed87cf041e08b495e834122424cd47578ee321823d8a680c6ab070a101a807c7db0ef6403a6bcc2811af13b8e1f885950fb208a43ed8511009e4b949778319235e0bec1c286ab1b5e3b8c1a091691d5e35fc0ed8dff041e42cc7b14daf8d560e146d785b91a0136be1f885952166487c6708fa49a033404306500fa1063e3a798c7d91e620cd414e900ea5cf378c97d4e09887e369aa2acc9d28a94b9697787d70b1a11143c392e50fb6382498692e7204a1b2c85987d70e6a1f5c97287db0a0a16347048787088a4c349778daf0d86420c3ec90df218a327c7f552e78fb614143eb8787088a1cd46d74c9f993e3e926d7cdaf1f1d4b963eb878725ca0a2497387d8a5cb1f5c2e292e49c8f391c7c754379c4e413aa78d1c11a5135262cb8d489beb45e498c8d2e9f4f16342228fa69f270f2c6d34f7183963dc2629d1891db54bbe977932b0252048c6c152ef84521f6c43892a90fad3ea626c8fa89d271dfc6fe54398d0a50e2873c6ab21cd52068d782f0a8cb1e1c9734d1f887e3e9c67b9014a2d710fca6a515f879a3c2aa63c7d70e6a111470a4d79809e409413d82830fb23ddc7bc944d0f9d4b9e3eb873525cd50c63ed85050efe51caa17c6ab070a3942799c5951e653d8e93b8feb193a35946308f6301693a8e3ce8ea303961f3a7e3c7d901e23f1a942c12505e5446e9f98eda9e67487c7f54edd82c234b26a4c6a91a9150e63408dd9070650e2a1fc4b51db54af63ed850525794cde08793369a931eac3bb8d48a5cb0c6484a858d0fae4b94a1f8787088a1f6476e8f331f2a1f3c39684f722fe446c94252e58fae50fc3c3844525c937de0e58df6a66b043c99a51419a8e1f9a957c501255d4fce8d782f0a51704a49454f69a35e0bb2a2acd5d098235c2788c04f03964f928cfcbbf1aad52de0738fc6a87331dc76d5361821e4d82a44c3031e4134de6f18d36a87f1ce417851698fb2039c1669168a7cb09d4a0850959aa20b9aa4dd49b17654fc6027944d18663dda945c1231a51534e50b8a1f29a545563689154a8e73e444438f8ea58702f4961549394963702a5dd2cb29753c060e39422a9672d0ca5954c187e65302983d365260d427684e87cea97f3a0c90254ed845208b43e78f4f1456272c6da905b142e288c51c8a4f207240fca768ae1208a52fc18c8af50fa63cf482587cb22e61f6c79a8f010a220c443ec879b0efe3e74812881d23221f5c17e94931b6e515c50f92691b824b2c5818b19277a372c1008b9916c62efc5ef94731e924a2c3e787db0a221f643cd877f1f3a40943e994eb0bb609bc8c887d71f221f2c2b285790ade4fc40498f59293a463c0db8de11bc642548b78dc91a7e4f92945ca57284e2ba457f944f29564144948928b0432360c59780db287e3f647e79409291250e4a5b54738f9e1f6c79a8f010a2253b4a5f83110fb20c643cd877f1f3a1f2c5d2881d23221f5c17e949317322d8c5df8bdf168651cc52b8f350f9652fc8b98f0129da0c6418887d9174a1f3c3ed879b0efe14447ce87d3103a46443eb82fd1b9608045cc8f9116c63d3c51589cb1b6a416c50b8a231472293c81c903f15c2411457a8f3d20962efc5ef85650ade3d648c7919f04de36dca2b8a1f24d237049658b0327e206dc0448d8301b63edc0a2813f0282343c8168f11296631849255439828a343a945c6d30da2487c9f694c11bc5)) (q (ReplayFast.packedGroup 6 0x1d1c6a5504d993241329c9c7db1f3622047c75275a4ea1f3a622cc450fb537562428dd49af332746bc4d498e7635228aac64322a947060fe91c0a7db19049f64d699ad22d4a95fd2bf0fb530ae61c8c35245930ee61f8c3b2459511619f8244a96715440c754838fae2e64a41507d83964b6a6ccc2fd05dd334e3ec833f1d5d45f621c8f3ea9a71d247a687d89ffb420c8958ffca6034c043e851df83aa03a46e852db80ee4b6a8c1c3bd2305471e173881b05e1512e3eb86c30efa42a2748c281213d51ce3ed94731f1e1f648128e909d0f1f6ca398f8f0fb240947434c6998da31a2808d0111a5d4f5e9eb944aa38b46246c24e479c8e1f6a7a3d4730fb53f16935936ca25b112c21b912c9f931f647e488151f8935a65aa91711ad14c8e08787ca9ad714143be8f9a9adb1df48db4d7183f21f4a970c7d303f24b826b0d1511f014b8618c92e0a4171f2c21c91ea98c309c40278c60a2171f5c13d910b1c39473e13d81f9239d3a0642486109eab0f1c7aa4d0d838a45447064d039a06343430a4fc19ba2064c9145455a8aa205c7e052dda1061f6a913c505223f1df47ce5295a52a447a879c7db0f3643ca884c2290fb535fe3e9826d1afd49a63e7912709ee4272a20cbb71756496c9528e2516b546ae39c91aaa6db46bc17454bf823212243e850b7a16e0ba2a25c9dd0f9a1f2c4e48f6d28954356061826b016d375628b8dd4a0f71f44282907a9b27364ca134f3f8b1a493aa5bc7d91a5a3b2ca5b4d0f96b2488aa35cc51189602caa78c0f10396063a910c44524413dee7bd94f0a69f1f5c17e934f0fad525605e94949e1b14142c68f0c9fef167c2d28f24a3c30c448f04d118f0e4c348414f718f9a0c640278f709a07340c6888ff6a64b287c9088a3b26494fa62cc93e89b274d946aa89e728ae28846c9946a9d7f1f640ec828b20194e768d78e149edf043c17e916ca7ab1f2c23c8d7c9f13140c7c44cc7998e333490351fba3f608b43eb85c504324d326dfc43d2261367e6cf9204a66b43143ec52b58c624ad28fdd1fb04522f7a8fdc7cb0f9a47ec3e693351b7e1f2c17e909b0506043c73f93d517320a64a768edd1ede45b4995877f0f5a1eac9ce87d90f9a1f4c14186ab0f961b0c2e2810f079a495c7ba93b90c063afc377843d23b634cc99d539d8f961f34087932b0fa64cd443893d517321dfc9ce87cd0f960bf46df909b04fe4cd44a493d51732043c76e932b0efe2d8c5df88710f5a1eac2bc8a571a1d3dbe6b2807704de3dbc6c14dbfa66a1f2c4a487cd021e0bf476e87d927aa2e6499587d30efe2d8c5df88710f5a1eac93581f11b7e295c79f8d0f0eca45546cf921e9e7f1f2c3e6810f26561f4c99a81f110e21dfc9ea8b9924d64e72687c95d07e61f4c4e587cb0f9a45cc4ef93651a1e1f6479f86db0dba1c6c86a93ca9e7f1f6495587d31e7a2bd46da905b13ce515c5128a2114763cfc81c904115c24114825945925962c0c58c93bd297e28b49b6942715d2510493483f912de522a934c6ab0b8a394430986df1dce3632a5fc7d9297e48026dfc1f124d61f2c087932b0fa615e49cec6ab0b8a537c9ce83cd1b7e185299ac7cd0f96043c17e8edd0fb24f545cc85c526561f4c8b6877f10e21eb43d59335270e49a452b85790aee06dc2b7808922121b7c36d922724d6080484787cf25ba1f64361879b1d02357493587cb05fa1f34087829b05ca47e490594bf1ac235c46b652dd85de53b41509487241604fc96e8d6b2402149c991864f1e8d489e3e581b7021e0bf48b6909b1cfe0a6c14c9227211e53b2884c0890f960bf408793870b8a4cac3e991090f96043c17e8edd0fb24cac3e9916d24d6080484787cf0f361f3c8e291b11bc244046b091c72415442684d91d105361ab4884920aa4d31f2c17e87cd021e4e1c570916d24d24b2c5a191df0f961f348b989cb1b6a277c4f3945729a6343c4ae8da8a3bf3b7499587d31e7a2bd45b18bbf139636d482d903922e6277c4f39457144a4104a138d7515d2412c8ef8aff277a513ca558b4b20aa41fc9528d951d42488c8be8cd30dbe3662669d26b0fb21b0c2e28cd30dde110c83e86ab0c2945f63e5810f05fa426c14d94870432056c0ae8b2f27b645f26b8cecd038e35c28e3c3cd238d36661e68526a0fb378477383cb0a55334e2e286dd0e3640542938ee719a618545aa865920f93ede664909ca66b1f2c08782fd1dba1f64361932b0fa618fc3cc85db23f24cd417794eb1e6a3edc6f386db1dc218c48808ca91b914f563e587cd021e4cac3e98f3d05fa3b745d28bbf27aa36649c38ae116862bd45b189cb1b6a416c81c87cb0f9a45cc4ef89e728ae2894820895d04de020c6d482191a1e2cbc5108a3b1e7e41148258e27282a52cc9658b0316324f045a59055252251149749486a4d31f2c3e6810f139636d482d917313be279ca2b8a25142e287c51d8f3f28b2370452b9269211e30ac6168037267551160ad815d27b65112a59d4d31b81505605e94149b331f343e591fb0f961f34087932b0fa63cf457a89cb1b6a416c8b989df13ce515c512894926ca343c5108a3b1e7e40e482094d31b82410c8258ae125962c0c58c93bd10e21dfc1e685270a56537c50b8d990d564ba49ea8b4305fa3b745d287d916c62efc3d687ab12ba52cc13783cd0d561f2c08785790126) (ReplayFast.packedGroup 6 0x10fc80a8cf71ffd49a62ce9268a9f73784a7d941ea15746bc17e90ab1ca155d620f8419226955ce2b191faa99f1f343a494cea75b42d49d64c55808a3152ab8d1551a553ba63c38ee8a6c30c449b0544d8fb618fc3ce8c449a6f323c71a8d36a4f7024c6b28e3e9fdf1f2c8c484790b1a35f469783831be64a7e76d8cff235e3f62922c2fd021e0bba91bd2372489512e3eb877d0d86512c6978875253d32be6578fee999f0e1466754e9a9d249eca2750f7a1ee43c2a8ec3112a394b863e992e1009e51340eb8f76aadf1224177506f8fb613f41169200a787513c9e1939f20dd4c2e3e6804f063e48fa691c7d1272e163c7f54d258faa18fc8dd4d279a4e34946918d2109ae4c2c6a052b58d564ad2ab6c799244d55ae846832b18894ca60879328a1d73dac87555699bc61f6a8e5c7d92576472a8ded1bd081d42b63eb843d2159559e984885f25354b7e3e58c89190a1cd41be92dea3cb07c48f2556584de02da6f7c4531bdd483e64d920eaac72d4c34c8b54aac31f6c31f92bc9f0707347c15335821e40946e582fd0fae1b0c99a555f84ba079c9ba555d8faa1dfc7f1555b823239daaacc7cd13ba3db48965557a64a5162aaaca1726493a1e092856f0ace1f6c3bf822d1d0d33466e38cd12311412676682051c3152b616582cd1ba209bc6af923129594e360df938ca7af4f5c81653a3a7461f5a823d04720924e7c581519382fe06040585031a6ca40c2a0fcde1283e464a91fc7cd01e248faa15d2cb20962c0c713942a9f471f5c2e087191f45517ea2f9426aa434ad431883812a4144b64f39456a2a751646e0915314ad3e8e7d187d69f673ecc3e74c87990e322c64785172259554e79a9128a193168486455519e3e4a4aaa7c11901264b02aa6cf3506221f3423c9012a4e309bc938500f838252827adc7db0faa1dfc7ad83c5201d552e51c8a4e9fab11347ea545d8fa62bd479e945caa9308743ed554793e227cc27384ed0fcd4d9e642858f26ce0f042218526a7934c649e45545a54654e2a6bcae12596535aaa1c3cd082536762828d9caa8338943ea54d7972e1f4c57a8f3d1606412ca6b553f863207a49b0553d83d24d8a768ced11b0554ee2ca9367088a0f0429352bfa57e1f6aa99c58f2a653e967d287ca995f32bc7ef5539861e07e4173520d8b1e4832a9bcd2f220e0f4c2a34fad8a0a14b27d1cfa310ba3eb2a6bcb1929ad3d0e9bd8f4324bd54d636885d7230d54ce1e39398aa633cd4177552f8f9642cca96c735088a47aaa95c68d1fe954a692b87d4a8534a0c8bc94292459549e3e5847f241548a66f192be9f4b0e147d25095a7724cbc7be548983d24c143e68319291242543e551ad8f9616348d64f1f9e3e0b4c16b922899db33a46764cf199e233dc29855259a56476ca72552393e627c45208a43280615747a25129a38e44a4173552190ea183a676cced0a59547e22292deaa1f41b4a01950eaa3b09ec1774df78f9a04a40258df6aa3749ac8e85157a2ae3a3c34d8d2e999732742d08d890f9d402e8058ccb1e71546608c94d2aa2f04949955515a4d60ba2705c0ed1c15544e7b5909ea7431f6c36193a0aa231f2c1c291acaa1f3d3c92f87cf1a724dec696550d992a32443e5918907063b6aa65c72b299539e673c87d2a79345e49e4922ca2a705cc50b9152aa171f5c06d827d1f9d35a674e8d391ad154263bf83cd0a55541e0e29410aa0b32742d08e12aa0746bc79a82eeaa03420c9d054f9a1f63782a48cdcf292140d63ed863f201d53f6a7e90350fb20bf408c8edc9d5f1f6413d831123023abca5b8dd1008a357a947c201251d53f6a7e94f9276e1f5aa7fc1f1250953f611494f90faa1f5c3ed86431a9a487a910c735244153e610f94f904521f6aa7dc8750c2553e611487d70af20fcc1f8908327414ae66b2826f1c0953de17e8edca53b08046e2520d878e483281ac2290fb640d436986d1243d40d66b2903504de4a74a7b83f30af2323c95c82190fa953de90f8d351b0540d63ed85710af21f3c3cd92f8a75b34a47b593aca88308b410c92010fa93e7e3e9827503b63e7a9a4cd77269146863ec827b2341415659b8b4d20aa4a4482e9441206953d62788fe0a44348843eb52bf8f324afc4368f98a9e7488c7128b56993f409436190ed0fad42be24090ae9d033a041e38de0a1bf53b41774f63a5e6474a96fc7cb21663e926bdcde11af634ba8d2cc2f185a3b347bb91a49dc7168474a5469a6c24bbc3e55169851a0b9a74bc7d51d1e331c74b542d9bba3a22795c7cd06223caa740ce810c294dbe3e580e102b6521a95cc7db240a4ae26bfc7d903b641da6b8cd711afd4f5e9b293d6a3cf479c9b787caa0570e142ca8412a5eb09e41018e18a4973b340e280b0a21b166c2c78e849ac7358c4f8905b1b6a272c4e4881f13e5364e3e687cb0222122a8d9c7d705fe1cfaa1cd4390f953cc679887da98a717ec2df85fd18a54ec629193b09a0f1f543558d06a14b42943eb5133a26646ca686cd0d0fa14b9e64392e6a6774a2c99d4da39b46364a68fcd1f0f9536be6d787ca9e673ccc3e84ea39d461f32a70cc9329c134de6468d36a2b345643e84cfb99f61f5a9cec2fd273937de6fb87cca66f0c4499b54e5890e5392a44c1e929115276320949c9fd33fa43ea5405a80a1f527cbcf970fa14d369a687d49a97))) (q (q (ReplayFast.packedGroup 6 0xf347854e8783e208a476b82591d0e1f52844cecd193a09bca11856d2112544c3eb93830b1e0f34785538384321f52844c1f104de422404881291fa6086412a93830faa1ac48714c518c8a50c271cc26f284635941f8916504321f3c3ea8c550fb238e43eb822d2a0138e617d951d044e4a2a62acde31ef137465168a350f9e524c6e094032183285ca1e50558faa2cc482a4dd785f609ec1888dd721813e967d287ca98b32ba4952958518b132a63918d2e9f4b11147d24e89a4063a228cdc27f233532ae6558ca8a71709bc9d394231d924e2a654cca92a85375e9018dd69ad71f6c3618d6aa897324c64b8c9b289530e661c8c371ba2020c62a50818be6420262bceed078619c43334c4f989e315c71c4c4b9896314471c4f3993ba1f347d58dbd1e71455e8ab8e5aa5e74bcc93f841d23a54776a5c91dd278156b651a9426a82309bca0851fda9d252d26d2c7cb0e6a36948c491fd1a5d56ae7a48b43168d492671c9249017156a692680b0986330c4616811521d53a4e74987d4a6df1f2c17e936eaa0354043ed55a78fb20c448d055a58632471aac1cae92b05550e2c795429d2b024c6b28e949c5f162471755a3880e332493a55a188320f1c203559f85fa567aa42c26f2909567e08e91e2a7ab4f543e5541988f250629eac58d27a956768d78edcab37141493652f18d62095278bcaeb1e2d392e3cd8e4a98df1f4428290d098e331c46378fb8a2bb1f44040915ca77f40b4a1e928328a14e063e9874927014cce1889332a10316ec84054bf9aa204ac3e594bf0f9949f635593d2ab2356443e852cf96864b3a6accd5924f93e7e3e981f91f3d30ce68d939f27793d069b295591395462e7b694bd28793eae4ee8faa98b32d6c5a59079a9724f049cfd39f15fd313603b8c4c9b1301346c44eb1a93245ea86bc7d5079a1dfc1c0837b27694f363ea8645279935fe6bf90d721863ac286bc28321ae360a65acd2f23120dfc65a841f1fc1435e1368077009a435a942c1f906324a126bfc093218609b40fc8e052b2609b403b90d7009a49c417e87cb22121f54116877f258209b40fc82550452089c7a38d831a1a3af42bc80a121c9564e3ec81db04f6564c6bf8ecb061e41e413a804700ee07e41078c59042a02cc0e081cd23153ade75b8ff49aff01c43ec830f03b609ec83c8d7f03f209b490d8f4104da032494c8d829e83462c7a08c331eed462e8c582f0a533024494c4f39a88647346db4fa58f961cd47d25339890a4ce2744d0851d1132ee842919c9e67322c64685191e65418e10c8227045608b40fc8319251639fc9db87d6a9971f647fd94cb20c532fe65f8cbb1e714d969b29457277e4bc481855998fa2024c0e38e0ca84f285c9aa94271e9e28b4a1e5235a46a533273cc7cb060a431a91dc4f7247531863e987cd18c239e2acbd457227e36a295fce35257d56561e083f10811564e3ec830f1f9144ee39a913a9fcf1f543c38fe6ab23165474a53e18d0a530c9f0551f8f961cd4a8f4fa79f4e1f2aac7cf652311381eabf92109a8f351c348868d1a5d30ee61d8e06aa231664a88558da06250f27c1c2771f05547e1be951ea75f1f3c0e093ae9e731f3c2d08f38a7d30f343c393e8ab174db41589372ab1328d4a4953c5a78a1f52ac3c6df0dc239426d4cda928ae4efc97894bc9f573d0c4f393bf2ab2555e4e594bca0e341c43ea53078f9627247b69306a0e317143c39071276d40ee81d95569aeb36ecabf9041242235d267bccf71f5536ce7a18db2a7832c6c9e054ab963652aa9decb1b2779411e58c94aaa59b4b348235585a59a2c12965d2cb208d560e9658b049b8329346e05427949a509a6b1cd63144556066b18a24a073358c81c505ba0b6288aabfd05b144936ee82d9038a3cf479c6dd502da3ce40b26dbd1e714414d969b28db69aab4d946aa4da99b5236daabed1af1e6a0bc2abbc7352aed314e62987caa76314849d84cefa04a33ba914d2290fb554ee642953aa34b07cc8d25157a2ae1f529d2d3a50fa1495692a87d0aaf711e42cf858b0b0d350e3538d42a5f71b4c97d50ab85f642aa8bec51722f93ba677487d49bdf11dc6f74dcd8f9e01dc6e65567aace1f329b3cc8d26cd55e611487da9ad735ac3ed544184525102910d2210fad532ea6587d8a487490c3ec5227a44e1f6aa70cc9129c14c0e32093029a6f322469b4c43811e07d40978c42a0933cd48244c878d9a321a97acf3525e953962fa94e4a93b13eca4e520f9926483aabbc4451dc217143c386ee9f5b0f34815525587e649527e5c6c321e5547e3e5858d2a3d519e1379466a4e7192c93954838106475a742d20521e5555e8209556aab706dcaad4d75a8b235d2aabd5571ae93d0e6d48d54aa971f3c5158f4f2a95500ea018c2b26323d0a973c4f7191611fc21c92e6a6474bbc9915401a8023a12936c3cd249d409e813926ca5032e6482892912502520a6a1c62d082e350a989d3130f953eae6808cd51f5533be13d8cef1c014a6e3e68749253533be6778de6a5f7115492154978f9e525c29192fa9fbf1f4c71487e70e863f7a817cca9205d51563e68c9d1aba515263ccc791f95349e2cf8d26a4a3163467f92511f5a146c80a541f84ba07c412a52259e6a1d2492287cc9ecf1f343a493091ece34ba904d2090e924a2c3e6526da4da48927ffc7cb0b1a) (ReplayFast.packedGroup 6 0x483c5204c3f987e30f46ac520d9922324c97e4c559932326c97e4c35986a30dc6ac4e158e6a38543ec4ff184f6427a651c7d51bb2550a70ad13b1c2a0b3c13d8fc69deb3cf4a5c4fcb9f961f6a998c31104f64912887cb97168638948874fa385ce4dcc73f90251f4531ce639922ca70f50f49c34ca59d1235e46a752cfa446502496750ada59e488a9c3d06d28114976713907920a24a4492e546983d251a284ecdbd2b5933269358f729f6f16242ce85491a81369e1e295430d06369aaa1c3c50c82481a655d48b281138266498c9b1c11428695a8ffb8b72487a889d11307e20fcc6b28ffb0fb23b3411487db0efe378c8b287cf0c8e43ca6b5c7db0f324cb2ad2d26b0be6476c84d90b3087246bc17e91ea9c2f4c8c9955113a2263fec70b858f2b4a08a46b58ffb04521f6c13791130f9e13dc3ec8e17231e1dfc85086ab19560f342c78ecd2a8632647db854d1992369c041909d0f9633fc03c82fd1ade02e2aa1d1130f9e1f6411487db0f3613dc70b918f1ff656943bf90a10d5632ac1e6858f1a5e16fc85595430b7e1dfc35590e5070a4b9c9c39479043242b2aa1c7cb2a861f643cd926b194a185ca758dcb23f24cc49025543aa863bd4a3c8389299a328c8128ff11ef1328e9b682ef194605148fd85869ad71f3c3ec87db0f3613dc3eb94651ad61b0c7f84c5198a231527f8cff123f5550e84f82832a8542b69e691da9dc33b8485650a9838e024c6af55a58fa6444c3e784f71ff61aac65587d91c2e4284977831903f24cac3e595a526e61f5c8128787215248343e74d918efe18fc333511384523fec3ed85051c2e163c766916528ce4ea488990e5097e47ea856c7d70d8e42b2858d0b11ec93fc63ec84c30e920e3c7f8556d8fb61b0c71a956c994749ac3ec879b04de3b3465184bf1b220e5c8328e55091a364c69a8ce719c63a0c998908523e234646818f0123661eac7f6502184da42960fc8e049ff708643ea4fb78f9e13dc2a68fb72a6533a6a479426a2cb09bc8b24fa5a97e043c7d24cc98f9e441c697909d078e332481553c3a7862cda67accf519d23fea764c9e72b2d3bae775908523353a263e787a3219533e63998eda99d733ac67c4cdd8a0a1f6aaa1d3a71b0554063ed877f0a0a18fc3cc92ab188a1f5c812909ea2cb072c8b255ad945a56b2a15ce071aea5164a155579a1823d3ca4950c1a886430270bce170a0a55e2760c7db1bc64b9c95f54919a9a537ca484f2183f23c826e0d44f295548762c787ab0ef248726a1c6b31a853a4e3ea863f1d253fae6b280931fd543065168a35218237028eed4e323b9500e9aa9403284d41e65749078a853510ca148db6ab5b510cad64c61a886523aa34c31928d1525e78292589d7749fc75d9532a0f3561483c538785f64e1a99bce352451544e3ed92052861385e262858f1d9a385c6529513266e1f5ca4b8c6104521f6c76091fb04321f52630cc611d9a131470b8ca52a264cdc3eb94970b1e49aca8080931fd602440878c9d04de508caa18cdd1d123b2485287d898c308643ea550184de131464e858f1d9a35e411487db2a0209bc70255018faa550c8fd87db0fae3bb43239500a92f043c935826f193a35941f88569292e08a463091db0fb21f6c810831128a94cdea89810f1c2e32949358ecd193a09bca1184c505fa4cdc3ec9497245e3dbc84d82831ed63ddc99d90971c0a0e24a945497a4d609bc64e8d6507e215b42b491651af208a463087cf0fb6476c3cd8de3292e3e6aa89ce17194a3b343e58c9d0b1e544c93587cb193a480c64e826f284635941f8856d25164594114822d06221f3c72287d8a517089c9458e7ea407550c10c87d4aa271f5c7d285692a8608643ea4e17898a163c70b856d04521f6c76091fb04321f52760cc9d1d9a550c10c87d4aa870e1435590e52a86020c7604e178452385c1148ecd2a26480c3e5810f0b1e0bf4a8e87d92416024c7f58ca321ce08643ea4e178fae1f6c70b83cd0d56086411693d29c2f08643ea4cdd99461f6c3eb877d0b1e0f343558cab1b2241942468d9319ba149a873c7db0b1e50c49028cdd24d9482e3ec87cb05fa043c1378c9d1d9a357c8b287cf241608643ea520b8fb631449748c551ade5302852cca30fae1aac65585c50f0e3644832848d1b26322c6478d35214a42149b64eb1a87a3ac2901cc9d04de35941f983f122ca480c3e5810f05fa54743ec87cf07e20fcc11487db18aa08643ea52038fae08a41169500aa27131464e8ecd04de508ca89908524061f64114920b04321f52a89d51321ce544c7668229098a385c79b8f690fb2482c10c87d4a1cf1f5c87382190fa9482e11694309ed30c4473f4e17993a09bc6b2856922ca1f3c70b82190fa9385e70b83f107e61f6c1c292ef18aa1f4c3ec93370622480c13d8dff1ed204a46c14dff9bfe482c90f55139d9a3274a8987cb2716478410c87d5098a1f6c2c791faa3c33b3464e826f284607c4a8987cb274e47843ec938b2742544c3e58c9d1d9a4e9c13794231ed6427a9d0c7d7045a4e828f0d2bb23c1544ea898e872112495411493830b1e3b3464e9255045238e47f584c504de508c6eb87d92a7609bca11916501223dac84f553b8f9e54ec62882190fa954ee3cd8de325f14e0e3eb877d27063234a9d5383845a5402a89c58f0fb6088c9b887d50fae)) (q (ReplayFast.packedGroup 6 0x4dc475f913b051a489aaa8d28f1b05489e70d8d82a2771f2c9f88cf718ca4dc478fc33f039601dc04195652436043c1888fc705de0c0478f51f3839652b29b8d37123e611147cf86c30efa319410c87d5045a44ec11486fb244d47ce3e5937118ca33dc7cf850527e2519c0e58077009647cc1468d82a3e747cc03b81cb01065594137921b021e0cfc18882ef06020bdcaa88fc103aa4cca8f9d44123e54dc69b88f9f2b2e4bbc3e9915523fd4dc610c87d4a3ff33dc7cf93f1039601dc13791ff018a0f3435592d9243e40aaacbd5970fad30e613d833f03aa0b2c99955978f964cc46325281a072410450b8d6298cb4fc4a0b821918ca2e6411693b698cb25749f88f9f0fb2319467b80770396020cab280c504de08643ea8f110fa64554940959728ca08a45ef8c39282a50845df8d491e7a2b8459794671d9a2d8c57a8f43174a295c5a193711dca33dc9f88f110fa6319403b81cb0106559406282190faa3e7c3ec915525ce468a772c7ad1dca50aa940c95d1e86279c4ef8e7323471aac90f8fac9dcb3b94ab1943b070618c48d153718fb208647d787d498cb3e7c63282190faa1714116934c98cb1f2c3eb82fd27e2043c67b9467251e08ac6c18f6b212631941778141290d52ee57087d315ea3cf4a5d4cf799ee08643ea4cf7843233dc11693b699ef4fc47cf8219165e295c3e78f4f145625747a18dbb207e505c5708db119ee4bbc57a87d31e7a412c7138bbf16c61dfc9b883110fae09ec99889c91b5255fcaa5945926d652e41148bdf2502399c09181291b05399e67b92ef0fa64dc418887d71f3e39fc93593f1282e54748a4959d04524cc410c822d0fa645543e792e70f361dfc2c685051f3a399c1e28e09240e0e14355921f1c3e40aa733c70122aa1f3c3cd877f0b1a14146f190b306fa399c8808ef11d8e331c80452818fae1f3c2c68b4323024a0492983cd1c1133de9b887cb021e53dc1168cf6a55f16842af91faa6e31f649b887d70f9e3e7c282944099ef1f5c10c93b6a6e31f3c9f88f9f0fb2086413780830faa1dfc70b87d326e24b9c116822921e63fc63ec91550a0a0f3490f86ab2056031494980791dda42cc6f191db222642f29b8cf9f04321f543ec8505045a1aac3e587d50efe1f3c3cd91f9248a46eca764fcb95d251727cfc2290fb54b8631585cb1b914fc610c93f125c235363ea87d7276e53046a69204a5c34b847cf831127e214142c7827b1f964dc47f89245070a08643ea83cd0efe530475290e50d564f14ad28573087251e46c68cf726254dc69b883f11f964fc428292550b1e08643ea83cd0efe1aac9579214a6e33f2c87282190fa93f2e97093310f954b8697082190fa94b869f892e11f961dfc3ec85050b1e4dc43eb915f1e421f5a9b8d09f26e23a4481282831b0608b470d90f30f9d3f2e7e582190fa93f2e7d787d8a5c34b843ec8fcb28ca08643ea4fcb8b1e4b843eb8fa50fb24fc47e58ae116c625246aa8a5716861f2c4e5917326ca381c6ba945919c62efc79087d516623894a6b8d5526ca35d470394592596389c5df895d0fae1df43e787d906323d740fc93731f462f7c8f78f05221e36acad69078a9af535c1148bde99c7338c7d787d899c708643ea4f218b1e0f34a6091fb1cc2481410c927ca5c34b843ec93f11e42385c8be87d29e4308643ea517d870a163c1e694c122aa3a948be8d2aa5c3295c7e589491aaa272c9b28d7515c2381ca2c92cb2afe1f2c8b98a2d0f9e4fc45b18b4312ba4b8479e8f2115ea4dac68d8ce3177e339c3d587ad0f964b840e5826f05fa043c88987d90a0a163c1e6877f0d5653048aa91fb29a63a0c863838927723a942038d650ada15cc90f8de3262a11547da84190842108c20f8e9b1a5d339e3ea8b311c4a0874a5c904f17be2d2c6738b5b1b56285c952947f1caa287c6ca8ea128c628d4911935527f5338e7e587cf0f964b8479e8a57129235544e593651aea2b84703945925964fc47908af526d6346c4ae9173174a14145b1858f1686338c3ea8b311c4a52e48278b4b16b64a946ca8bbf043a2f7c750922323ea513c57f8ae92b5a40c46d589df12de4a0ca3f931707ee0fec1fc942128562e64ac392eca7f74fec8fa4e8384de0bf40878145028639fc177942304023daa671cfaf0fb13c86087932aa5c30bf43e992e105063c827e5cfcb04321f52673c7d51c4a2cc45b194431f4251649b594b916962d6c9528d951d42488c8fa944f15fe2ba450b8ce89b2735148934fcb8fb24fc42c7877f298208a46288fcb27e21f64a60822918a21dfc3cd8e170fa645546c983f11bc608b48794fcb8fae51947e591fb1cc248126c9c77f079a14142c790e527721f2c8fd810f05fa532485d90c70c8a05148fc9244a7e308a43ed537fa6fe1f4a639d3551b7a51fc72a9462a63345e498c8c729ebb3d749f8507f968641fc9cf8b4aa9572d0c829904f169638945979078a73f411c9cf94aa9ab33b94ab18d589cab25bc20f896ca1431aac85093e29c3701dc1378e1aa0cb543ca04537f9bc24dfc69750a9808a03348544d59a9864b228b5c58d1926326c8b54f1595ea1f4c79e8f149c6701147194ef595ea1f4ca718ef49f5f08a41169430a7bb4f747d7548581065212705c7d904fa382aa74caeb15fe53a2a50c075294130f679e8f14a2674ba4899520f9486) (ReplayFast.packedGroup 6 0x1acc336867b2a8634ac1be91010e66540c8938d2122961f9c8a0838d195132be0f887d324d6176c3558caeab4b08a43ed4caf8fa6476489a9503195d52762b9949d216546ae10c87d4ab4f04a40918d82a46b3d846dc4e7b9cf652b6830925b1cb22e92a2bccdf1aae2e6c8c24ddd97363b72798cdd91a5e21cc7fa542da85a1f6c3ec8f311bb9460692e87d70fb20c4413d918128ad334e57a87d31e7a412a798c7d9062209ec3ed90cd1e6150b63ec942d0fb546068c08cd2a8af49743eb87d904f6515ca568a56a8af086492e87d70fb24cc43e587d525de27246da895d1b5209ec84f87cf250a2efca2b863f0efe501491a925d0fae1f6494282190faa4cc43e592ef139236d44ae8da904f6427c5df94570c7e1dfca0287cf2b4e46acad255a78246020c92e87d70fb209ec84d908504de01d4a0a9293017e569c0a38149284548d6ace95a5a5de1f4c94283cd27da569470493caa51f41749528f13270a3934910cbb71ffd39b68928d4da5224a9489dd05d270a55267898bb720bf36e47ffcd571ec1347e3e58d1f10963ffa89ed13d20bd536e89e8baca4b7496c82f4edda4b62eb2a42cb4d16b9414e5a59052a07f2d2c5ae4dbb9b7640fa81cd039207d41066dd9040a3cf40e48204f1397be3c4a819cbdf20653d865ef8f609c372f84789526997c23d82690cd2124d13e4e6488f92aa03540494253e18d024f8286bc84921ad4afe95f87daa4df140c9374ee39dc61f42617cc2f1c354b8697087d2a9ef043ca7b54299b5250a2704c58d1c11550eaa187d4a4fb49f43ea551f990a547a9fad3f50fa13cce79987d09c97392c3ec526187e64982a0cd4190f993e0e19e8f82a47748ec3e84db79b6e479a97dd2fb0fb147768ee8ef49b6f4d946db545795ea1f4c79e8ae11b761f3c7a78a2b207e36c4825957f15c2552ca2c94569abf02fc0228d5e99a701dc6699484994b1f3c3d18ca4a8af1f645b1945d298a285c50f5557aaae56b26d9cdb328ad4e8e71390509f972b847e55083a1064e8a6eecddd1db9445e989911729b54976942821920e141563ed879d2ac153e63e787a31d1253e27c9cc991f2535163988d44a5e74beca925269a4d21f3aac4c7cf14563d3cac4526f87e249ba7b1cf63082e4bcaa2ec7d31e7a2bd49b58d1b174e1f5c72c8b9917c22ba4a2e939f20aa3d2492e9549165d4a16942913b05121f6c13d87d7204a353410c8e6d244135363e5928522760a346a6928f1b053536942913b05121f6c13d82191a9944ee89d92350fb208643ea939928ca1f2c942947b18da55429ccd28505060a049cc826f29fa45f43e99165250a08643ea913b04521f648128e851ef234c42fa85791ed642bc7668f00a7331f3c70d8d82a9fb4a1491a87cb0506554291ad16504321f541e692350fae3c343ec9235043244ec8b287cb29fa1f5c3ea83cd0b1e5304355939924fa3ba49f1920519ae3b82742c77f25ce3a128bed13b024a4caa91ad16504321f543ec923525de45f43e9523584de44ec0e39285107a024c10c87d5079a163c8b2877f0a0a04943e594fd0d564ee49cc93e3246a33dc8488d3f27213afe3bf94dea2cb08a43ed5285a50a086411693b6a7370bd418582eea50b44ec3eb92852736024c8b2539ba2764e6c2bc82191f5e1f529cdd13b27361f6475f820121c13afe89d87d7250a4e6c3ec8ebf296e46d43e5833f01e240340e1937722a208646c1823d0faa3b4480f94b324a146d68da8201211d52de9cd94b721ca08643ea54b7a2761f5c3ec812529ee1f2a8b2c7d9067e334c75f907d24e2459403b94b70096318c8a894f0a7374ddc10c87d522761f5c049939b250a35fc3e9927128ce3b340258c790b1a089c6c191511a6a407c75e8cff014242a4a8d90ae98f3519c02587cb044e423a854c77f22aa4c34695539b8b1e44ec3eb93770a0a049410c87d50efe43941e686ab1eea1f2c9dc93e305fa4e6c69f90a8a3d746bc17e91eaa4c312049305285a50a08643ea52858f9e44ec9428c79295a4ddc942913b0fae024c3e78c7923ae352497787d30b1a08a43bf8505024a1e6c97391551c165674870926b22d645fc6f091d922021a941be822d1a564c7c7ce83c5261a1bf437b8f070926364a705c7cf26ee44ec049928518f209bc28292e70f364bbc3e982290efe191c7f88f9ca95b1f5c09287d90622024c0e3826f295a50547058eaf06620ce4a8e90e105f20bd4a50908498f34bbc3e9913b26ee1f5c0928c790fb20c44a7f90e5070a1aacace94fd0aea37fa63cd2e721ca455490f52858fae1f2c3e7924529da39a489d812505fa4a143e9809318f2475ca7581b726de09bc8b792b529a931e689d87cb0fae049463c93770fae1f2c97483cd0b1e44ec17e94fd0f9e08a43bf8505024a53049dc909518a248d40cd8e8323f531e6a7b87d8a9ff0beca7f537784521f6a854c7cb012642a40e3826f19ee4ddc69654d5879a163c27b8d3f29aa4b4c8838cff211a31e49884cf780de032c05b513ba27608643ea513ba27633dc9b88c65067e3e7c3bf8fc7204a09ec3eb84451c293f1e7cf913b1f8e11149b88cf718ca0cfc78f877f0b1a4b7c6888e149f8f4dc467b8c65067e3f1c9f887d7010647ca78fcf9f0efe44ec9b88cf718ca0cfc78f902504f61f5c2228e149e3f4dc467b8c651e3e4fc289dccf718ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e499450a584e242926c4c08f1b11330e3e785110f9a1f3c2d08cc2a81b416c820536f92de25b4782842126dd38c60fc93beaaa755f4aa98edb194a38c48c44e4b9c9634aa6d3cb99254a4e1494887d71a9a35a464b918ca53f4a7c9894ca5aafa12cc76d52af83f24efe04982711c09333e1388f771c093fee59b94469d4f3a9c6de4e4b8bb2392a7f4c5950faa3fa47fd8ccea293430c9fa4cf99cb633e43f3554184f60c3c0fc91c6a7574eac6c154578b4a167c79d4ceb93ba33ac3e651cd93ba1f343e589cb20624732a36c96f12da4a0c20c946c9b031f348ad8d591b0139b6a5c8e6ca91b30fca46518597321f5c5d292a5270a36548308f131b723d846ab918517361f64a2b954119bd411e8239148a4d32e943ec8b43173249a43eb51cda87a47349df542fa832272a912c7cb0d561f34912913518a63f14a175439a4d644d26a5c6b51a955276840952499d71f2c4e48f6d2b193bb61e18eed0cea5572657d08523c549a683f8b37168e515a70dce1b166d3cc677a8219165d45265a1907f20a63532ab8c11923ca548635583812a4238dc93591e29bdb1f343a48ded2ae154c63e6874908b238aa8f6ce5528fe40a28b4c12d22d1515e94892a5270a41846a68f1317662ed46dc82e30e563d849299456a0bf2d0ca5590732522343c82f5447a0a62e643eb8b47290a4fac6a68b5316aa45c4a2352db838a024c96d53eba54a2e648288cdf20b239ea683cdd91a0d536e5cd94db27d63c4c6dc91ed1ec15696a3f90269ca30e247284d438b8a1cd4a1753bf929250f48a1902d277e32647824e4f9c9e350a854d4991fe352ec7e58b371abd30f657a8c3d0fa54fae92d90611d722e9a946ce59251938a63ec8de30fb21d2472551d3a3a63d8c353840a9cf72e643eb8b9b29b646146ab8f611cf636e2a08d0b72acd45163ce87490bb611646f1871299eb0a0c842826f1c0955ce3e985db0e920e3ca708e8b24d647529b7c4231d31527e3e787d908b21d24a4f8e0ea44b1f2c3e693092a064f9a7eed05119be4a4482f4d5f9c4a3c427a0cd551e813ffe9528d95227a51847898bb71ffe36e2824c7db0f3a4cb268fd5812421482659b95ad1f9538ce0ae81c71c65519e59794baa3572d0c71291aaa2772e9c3ec87d71732396489d52c395ea2b849b58fcb244154067b08db89c9b4144a2792911c99505613794149c9b417459b8f13295e393270dd4e91f9535a683095491e262ecc5da8db905c635a47b0537d836a4df299ec7d102de4cf2910cae9295641fc6a651aba09e46aa726ce4d254a4882947cae116861f4c7e58ae9208e30cc83f9053251d36de6db9354a8bb2bd49b587d31e7a346c3ec87d71cb22e645d3945d1c3544fe89f9364a4bb50ec8924e1ba9c62ba4a558aff2522513c82e907f1c35504e2a59412a08f3cf482351119e7a346a8d5d291235535a66b49456a30310e4989528fa0b24a3a788d051295e353289fd13f225948365a3920d286536ce6d4913f1b65569ead38f1104524a148c087db0f32444492e950101064b0c7b9863f0efe0864a028505265a4cd43e5858d204a426c8d786d30da21f4c2ed95a728ce08ac1138ecd2412386433695432166476c68f91d8a58708ec9425549a0c25522888c2190fa94976942918104521f6c3cc85050fa6176cad381cb010649743eb926b0402444413c92c320924cb4ab0863f0efe40946af8fdd0f964cc4087922526de34b469f934f280a55cc67a82290fb649743eb8fdd0f964cc48c092850fa6176c282879920924cb481292250106569c0e5926b222209e4ab0863f2586357c087936f1a5a34fc3bf8201269e5014ab991450f561acc35a90150b1250443cc862f1e4a38a43929140a82337247669410aae714143e98de11a5e37241c694e11d9a378cab993eb01613f7692e87d70106444413c9181250a1f4c11487db0f324124282932d0da63f749988ff09fbb1634ad39181250a1f4c11487db0f32412431f8505265a1b4c3bf8219280a3f7421f90a89fbb072c3e985db03e208049358de11fba56946f090250bb654c4a8186f122923cc48ec55a59b923b34a08534f846a08dc9a78dc49fbb048c6c150a99a3e1204854504984321f5282fcb9b227a3b748c28f1320bd4446942918104521f6c3cc85052b4e444499695610c7e1dfc81287ad0f5641242c68219280a49ac3e994671d9a3f7477394131bc1412611487db250a46043cc91110a0a4cb481287d30bb6569c0e5925d0fae1f2c92290492821444610c87d4a4434e149104e1b9c364a948888db8ab4f1f3c94295a72b4a08a482a5111a22249a2ad2c2190fa946ae892928eab4f020c8c092850f9e1e8c27b925d0fae569c99587d30bb646acad28e7f1e6a0c44657863f0efe1eb43d591f9213e426c9b682fd19d645543e5949d0b1a4b9ca1c821923a25014aa186ad1bc2476c8a68e92995f08a43ed4ceb8f9616343e784f7087e432c675856b2625569694291ab230249743eb95a726561f4c3e787a309ee49acad287cb266232bc31f877f255e47e4a7c92252226452a657c2290fb5569693591ab24ba1f5cad3932b0fa6020c8c092850f9e1e8c27b858d043256943bf87ad0f564554973949d04de32bc649843f219632946d3856d1d9a5032657c1f10c7e1dfca0287cf09ee1e8c8fc92e70fa645549358de1195e) (ReplayFast.packedGroup 6 0x41046d8951117321f2c7b683850b3227243e88bbf198a2d8c9bb82290fb61f3c515954b09fa5164965913b2a5a491411487db0f9e13f43e585990fa2331481293772a2e07e491780931c621f5411690c3079a1dfc68094731b8e54e41738e0d0eba1f6479a8c9d21ea401c22c946ea2771f4c57a8f3d26d6346c04993ef04de27748189443298a2ba47e58f31295641fc94892a5227639ec44390ad26a22574a0486ab24b2568c941947f1caa4634a1d8fdd25862d1c5d28b370dee2cbc7ea94391c0949163e88bbf2a5a33148128b6326ee296411487db15c23554876924502320bf43e98af51e8253ac79e95192afe41046d8904b01264de4aa78f8d221a1f3caa58a17193a5164985936b298a346c5748fcb273e50043ce8e1121f637848a5838f07223a749d68d2f20a251ec5988b3727324a946ca8e410db21b5c36a8e8125d9390689d8e4107aa378aa00c7d126ee331481290ed26f2296408c82fd142e4c2ca628fcb15c22ba43e98f3d15ea3554a9692451e8255fc8208db12096552ca2c936b1a361f3c7a780931456443411487db2a9e53ac5df8b63168652ac83f92a51b2a50043618e7b12ba45f2a00d2a51b2a1f4408c87db0fb22e9c89d8e591ffe1df436c940126a151ee3558d90a2cb25245a98b5522e250ec351945122c931ce4a48c7319d136de6db947b19d146ae3ea8b31297246aaa96d3ef0f994abead6917a998b1f4466290c327e9331666292af0fa63cf457a8a5915c23554a969059260e55fc8208db120961f2c7b689c9177e35445cc8b6304521f6c3e78a2b2a963d3c27e945920924fbc9b587d51662277468d94bb2062508ca219291298a3f2c59b9399254a39eca79940920da285c6754cc58fa2331486193f4998b2d0c95787d31e7a2bd452c8ae112923554a969059260e55fc8208db120961f2c2cc89c9177e35445cc8b6304521f6c3e7954b09fa37bca2c936b1a3625749f789dd206250a4a628ae91f9652ac83f9291254a39ec89d93510f361dfc8aa90e51f3a331465391051afa3b8282cd37920b24ddc17e87d102324abc3e9952d2a322efc79e8af51aa22e645b18a5904521f6c5708d550f9e28ac7a784fd0f3a4b8c6dd8e1120923c049f78db10faa2cc46f08f41142e412c7138d8b2afe4c2c9928e5904f65314a2c95151f963bd4a6e8b371abe2e9c33d8e40a0b34de45a18bbf255e1f4c79e8af51aa22e645b18a5904521f6c5708d550f9e28ac7a784fd1b7636c482593ef1e82285cabf930b264a5314a2c8ae91f963cc49b58c3320fe414c95290591cf644ec9a8879b0efe191c7ce517d942e2d0c3e99351215a49b4a04917d20d94abe9bb87d11afe1f4495782290fb61f3c7aa87d90f3613f43ea877f0c8e3e727aad3770fa207e48618e6aaa5b4fbc3e652cfa54a4b3c73d51ab8fb22e9c72c91aa9aa3354435582190fa935466a8952c98771f5490293b6aa5b54b4a8887d1187608a43ed877d0f9e13f408c809304de44348da8f55236e49aca7d837b0432367aa96c7d10f9a54b4acc5093a12632ea6cfc7d51b3e4eda61dc7d326ee1f448108099012e3daca8b87cd21da54429bbd3771aa21f5aa27d44f187647f29bbd3770fae086483853778fae4ddca8887cf0fa204645df8a5915c23d3c6aa8a2b1b7636c411487db09fa2d8c3be8b971da21f4c57a8f3d2096024c9f7910d1e82285c7aa957f26164c94ac494c526d63f2c888900d2ae247a49109441174d55c6ab882190fa93b463e887d7012640829bbd3ef0f9954b6093810b2a593936a5c8e4ca36b38148da500d972e1f5c3ec8ba51d724b0a810d021236b08b49db4d51a6f24fd43e58d512a5952de2c790e523f542462d090f4a15f1f549d683cd0d564f8a68ec381205e101c65b8dd2a81f1f54792940e99731f2c1c285990faa4d349d69405079a1aac6808cb9083640bc9f38c53240e347485750078f9e34bc8838cc7200d36461e68dd91b2136de6748f6d2a46272c6db4e29824a5672a97cea525b2485285ed27325ce42cc69591db217946063e5858f0faa4eb41e686ab29821dfc6809215196e4602840d0812a5d3fce28287cf0b42463a7fed3671ff9362e3e987d90e921f3c22c8d8b204a3fcc3eb85db0fa2046497182fd24c653ac9c08e289dc30e142cc87cf0f36116427e86ab28f2568c69793cb2536123c9364ee98fa61d245da927f0de65382780c7cf07a6153493a50af8fa638f48a5874f1e494eb63ea86ab1d2549163e892451ede46740a6814b04023e3404b93ac9c931f2c64b8c9323e21cd4724542fa85e40c27bcc7a308b21684a9b4e85aa06452aa7ec11929f9459672a8da2a2fb1aac4a493d7239a25bc4b6843f2ae938ce0858e32a617287c9f78f40a8cb1f2c3eb94652a2254b43ec8d51261553f6a5f92769b2316fc6c8540fa81e3f8aaa8c9491e823ce4a21947b92de25b4941841928a151b675c87d6ab471f3c1e3854d2b455446a8887caaa5b54b43e551fd9292513c8fe946d29154a369468b96a9e741d4a7953999c4a52baa11ce2520a132a697789ca9a0f341c3ea4e6da2b6413c5cc87d724fe4bf47365047a7c63762a74caeb29d2411a776c63f0a320fc47764d218a32192c7cc4fdd97323f743eb50e1a4d643827dccb31166e2d8c78854a387120e141c094a31f71449e0fc8e04986b2d1c61a9432a653)) (q (ReplayFast.packedGroup 6 0x1f4c11487db26561f6497392f9243e455410c87d4a5f31f2c87282190fa94cae11487db208e54b43e692851ba21e743e583851aaa277c89f957f20823dc43e98f3d15ea14142c787d715c209ec99587ad0f562efc97c83f107e615b42b9857929ea295c7d08db128b2412c9b58d1b21f61f34a9692f9265615cc6e88df71b5e08643ea50fba1f653147048ba70bb64b9c6f194f91d12487c8ed8e3521e6461c8e1908d0eea4a7c6978cad18ee1acc6f24e0995c23dc457a936b15d23f2ca9683f1208e1f5c72c87cb250a08a43ed8b991ad21dfc1e68e09043246026b4d39f0faa38947dc4dafaa5a0fc482387d70f964a1411487db0a0a1dfc1e690491c1236bc8c0959d0246371297cc7cb21ca08643ea54f593be25244e490310f962574a14532baa5a08a46e887cd250a415410c87d49ba33dc43e98f3d15ea2b844a48d550f9a277c89f957f2082347c822904b139240c482387cb12ba50a46e8936b1a3628b451a87cf2a5a4a1411487db0a0a2e643eb8b6326561f645d28bbf29ea0fc41f98de31ad61f5459894bb28464a4497c87ad0f5615e452b94031f962cdc9cc8d5f254a2ecc5da8f63270a0b84395872912de35a49e48cab20e94be63ec87db1bc61e6497c54f58f96439410c87d4aa670e142c78bb3176a3d8c8e9872b0e5254cc6f094f51a5d4cae86c87cca173467485c8e3ea5eb4bd473f4f7184521f6ca9690470a0a163c3eb81f91ee209c499585a11c460bf4aa08c310fb21e6c93d87d50efe191c7af91f905d149ee1388e05199e49ec244916c9c4716840fc85050b1e1f2c9ea838508f23a547028e230faa08b43bf83cd29824bbc75292071b8e34049e28cd708a64042995c7cd045254b4823858f26461f543eb90a5265602340488123258d3dc60fc952d208e163c3eb82290fb61f3c1388f710d561dfc1e694c126463a8c17e90eb265230c472887d91afe01dc98193b91d86191c6c18f5f1d8a371c02692990b72332c7e98e3f1a3a0e2490f95a11cde3752875c7cf0fae3ebcac94f71a08e1f5c3ea8f71214a30c40468091258d3b0e0488d82a77330c43558573090a12249dc921522da34cc7bb8ec321d54c0e0fc821b199d4b163ec87db0fae4ba417e94c1079a1aac282858f0c7e35ac3cc90250da61b446f18dcb258a487c9379303023a4f8c9a790af2aba46ec227866f29963f3a751c58f264653041e687db0efe1f2c1c290e51d4a359485293c51ce6564a991c7db0f9a4a1499192ef009e18fc75191fb25793dc67b881f904e21f549f78a57166208a43ed952d208e14145cc87d716c62b846aa87cb13924c1c1c28f6d08f2381c6ba94592596389c5df8f230fb22e94a4089dd206256b483c94231a462cc44a48d5503f209c43ea93ef14ae3dc49838d7515c2381ca2c92cb1c4e1f2c7b689c9045254b482387d7070a3c8c3ec948113ba40c4ad6907915d21f6c7398ba5177e257423c93d5145a1f3c282858f17322d8c3cc92550f5a1eac85292e5011a024474a8f6b193a167c65291d31abe2cdca5a944f29162bfc4b7896d28fe3954782936f15ee108c69f85d31ff23a6c67c8d5d27ba351a691cb431c4a449469187ad0f564b949178d4d1ec646f2691c1f904e24fbc69154818fb61f2c23c81f90a0a163c18c90a5011a024474a8f6b096a520476d52558fb6495479993369e4708a43ed952d208e07e43ea8f710f9614142c787d7044242946678e6b1d2a319c64e8f229ee31f3c7b887d503f2086c6674e51861e09ec8e353cd8faa1dec35585c5279a4a141e694c10f9a4ce49e2537383b60c3c0fc91c705160a347bb8d831ebe013476c93731ca23f4a9c3d3872159401e4e589dd20621f343e5895d2aa14fbe0498e04a08f086411693b69f070c547c152b18efa163c355863f079a4ac4a6f9046aadb3984ab654b78fb618fca5b92bc9c631f6c3cc86c30ef618fc62250819e1a0f048405245910a3e42862c27b21d94a8e95190c4aa934a946ca94612a91392e6f18e4aa7eb3d049fa55a592ba30acad24db7929236da7ffd2a51b2a3ffc75c8e7aa7eb285c50f552d8fa254b486193f4aa5b29645708d552a5a4914983957f208236c4a888b990f963db44e48bbf16c608a43e78a2b2a963d3ca2c92cb1c621f4c57a8f3d26d64fbc68d89dd2062510ca628ae91f964e7c8038ae114b254b492287cb1eda4c1c4e487cf227638c43e993ef13ba40c4a2194c515d23554abf954b28b22bd49b58fcb273e3cf48208db12596346c11487db0f3a13f47a78a2b0b3254445df8cc526ee3d24a3986d11c1a353c6be83d5220938363e7952d04524ddc6628bbf248a54443e58f6d14563d3c71887d122761f4c0498f3d14b22b846aa93072afe41046d8954b28b24b2c57a936b1a3627249f789dd2062510ca628fcb15d24e7c7a4947308b21f6c36986ab09fa1e747808ee123b60f548028e0d242e4a6c87a50078faa2cc4a118b3725224e649528e7b29e650248368a1719d543d66c88d2ea8e72d8c5cc93ef14b21f645d38e591e222ce4a04906d142e33aa718d52d248a08a43ed87cf09fa44ec3ce8f010f960e142cc87d1198a4094718822d0faa4d341e6877f0b7e481c8c4911b0fb211643e88093218619d48028e0ca23707e4a9c830f242e446a89dc7d12276430c9fa513b9686296457089491aaa54b492293072afe) (ReplayFast.packedGroup 6 0x394aa37c381227251bc2b991bca487176c3a4844f248639943ad912a9d77163c7b18ebb07020e3c3188fe109ca474a6b9c3850b1e2ecc5da949b1ec649fc39383c7080e35cc2aa8d26a8a71f3c13d82fd0232514c0e282ef197601cc80b5573a18237447b887d32a5a163c11487db0f960e147398cb904321f5274ac7d329ca1f2c7398e3527aa14142c785a11d2a55cc7bc8def24e6378c8e195249bdf0fc490f8de32387476c8e14cb9a2aa3a94a9250c184521f6ca968e9f177e1eac3d68f710fa63744823858f17321f5c5b187d9174e396486082190faa1aac65c93311bde1f541e687db0efe1aac2d094e50a0a163c9f690490c7e4854903848508a633846c28cfd1b1937be77689cb22ca15e492b822d21ad32e63ea83cd04521f6c3bf86ab2a5a16843e994e50a0a163c3e58cb9070a11e49428deea2cb27744a49031168635547a0957f20822cbc3ea87d31e7a2bd41148ae114ae36c44ae904b1c4e55447d0945929764b0c8298d4d224a2d4c5aa917122ca1a8ca28947f1b453bb63ea83cd0efe1aac2d094e50a0a163c1c284791bdd334613d919d28a608046c14cfd99fa4f826f7cea5242a114c6f784391b0a1d8c6688d8ca183411c3eb87d91cb22e9c114952d177e3dc43e98f3d15ea2e645b18ae112921f3c10c87d5165e430482382190faa0f3411487db0efe1aac59787d70fb239645d3952d1d3e2efc7b887d31ba2539479e8af50a0a163c5cc8b6315c23d2431f8dc7280a36b465c933113ba3d0468f9281208a412c7138eed0af2376a776ca5728b252ec7888b371f9656b47769031242a4b644e550c196864a1486089dd1e82442c68f928114ae4114a2c895d209652ec7139053258635348928b5316aa45c49ec922d2b5a47b46de4ddba7c6376a65cc7d504521f6c31f877f2a5a1f2c9ea8479197143067b887d31e7a2bd457090472a5a4a144ee92811e82347c822904b0f9e1f643eb8e59174e37445cc8b630452272481890c09d3f3a7ca9682191f5e1f526a5d4e51a9655ea74fc9491aaa3a7c7a0957f208254b47b887d31ba2539479e8af504521f6c82385050b1e2e643eb8b6315c21f645d38e5904f6527c17e9055168609bc9ab87cf2a96168482293a929fa412c10c87d5165e3fac355877f079a389ca8c94eb12ba2efc17790f919e21f543e783f10c8a4ab48dd94ec99e34f1424284531d663614766838f19e202e48ad904f1a9a4494a5d95891e72401caba896ea1f31f541e6877f0d56141403c8075197634d490a920507e243e29abc7d704321f541e687db0efe1f4ca7285050b1e442c9ab83f1278a323c7234feb8faa0f343bf850526ae49dc1f884852789391e2938ce1045a391a885d4531b060804acf53f5945a4fd451a93552a46442a82ac2292a5a4154a4f8d551d3e3d04abf904113ba37447b887d31e7a2bd4114904715c23fac4e590311c9a1f6482387d7293e0bf413d952d1ee21f4c6e8822902325464a2994eb2ac2089465d55618fb614143ea86ab0efe0f34ab0863f29be5574826866929b9393652b8db112ba412caa88fa128b24dac68d8e4d142e36da82ac7cf20aa08643ea4e4d95c22bd49b587d70fb239645d387d31e7a2e645b18ae915fe08643ea8b2f1e922efc7264feba08e527c3ec952d1ee21f4c6e894e504521f6c282858f08f23fac9c6907b26023ccc10c85a508f20e142c787d50d561dfc1e6863f1a92557490a8ff727c210e439984aaa21728b49fa8a3513ba285c639538d870a486c3eb82fd0b1e04649c681c528a606c40dc813322161f54355877f079a54ba885d10b04d24a749f7549fa93e3dc43e98f3d15ea2b844a48d551d3e3d04abf90411ba21f2c7b689dd139240c4a218fa1208a412c11487db2a5a411c4ae847927aa1f5c3ec827b1cb22e9c2c78b9916c64fe4a4f8f710fa63cf457a8ae11aaa3a7c7a0957f208237443e58f6d13ba272481894431f42411482582290fb654b482385050fae1f6472c8ba729ca163c5cc8b63218243241f882190faa1aac3bf83cd25b248529fcc7cf145656247a785a127f228d49b58bbf1a364a3c8d59499079a3c6c680896d0832430c91250c1867e01dc13787cb1eda1f4c79e8af50fb62b84860936b1a365474049927125b637347d9821918c634b43ea8eab0d561dfc1e6822d1fc554763e58f6d14ae56b45df92c2a93f374411487db0f9654b4a4f93d508f208648c0549f84521f6ca9693d50b1e0fc410c90ae9d3f54b47b887d31ba2539411487db208e14143eb92851d3e1e646a5957b293e043c3eb82fd2a39527e97d949f257e1b446f18d2122b13a7e82387d70fb24cc411487db1ba254b43e58479070a411c9ea87d70fb209ec9428f710fa614142c78e9f21b20fc43ce85a125c24fe286cd0d90fb155ee3ed85050b1e1f2c1c284791ce64afc71a86d11bc63d1c90f83c10ef21dd4abd84090d4e33e2970d0e11c52549c9f38edb2a4a12bc25b84b925c254da74fc7cb08f20e1474f90db2b3a50fa6e8c2290fb654b482385050fae1f349428dd126560fc41f993310fb21e646f1932d04321f5283ec7d726622e945df8b9915c22ba47e58d6920fa5082995c2292a5a1f3494287db26561f643cc94b704321f5285ec7db24e63b0464490bc9a431f6c6998d21204a424a995c7cd1ba2411c99887d69ba337443e5952d1ee2))) (q (q (ReplayFast.packedGroup 6 0x3ffc5cc87d71c461f443e68125248a1f4c79e8af514b22b846aa89df227e55fc8208db12096552ca2c936b1a361f3c3ed92b10efe0f34355952d24660bf45b18bbf29ee2e9404981c704de469c50b924f1eb2287c67f94c52586528c8c68cf7080d4c663e589c921ca1664680903112ba35940e3942916c6531450b917f04de2ba47e594ab177e33dc83f929126324a949c38e7a9fff388c3e692450fa63cf457a8a5915c235544ef913f2afe41046d8904b2a9651649b58d1b0f9e3d3c51592b11a861f2c4e58b6322e640c4a2194c515d23f2ca55907f1ffe42b4a04906d142e50f27ffd2a51b2a2efc7ff94db174a53dc5cb4e238f9e1f343ed92b10efe0f3435587d1248a1f4ca9692330fb2388c3e687d922421f348b98ba70fb21f4409292450fa63cf457a8a5915c235544ef913f2afe41046d8904b2a9651649b58d1b2562350c4e59031288653147e58b63177e53dca908b97244238cc72e5121a9ee1f5a711c7cb1a861f5c13d8e291e9645fc87091d8aa93536c9469548a64705bc0b8908504de4fbaa32c7cf246635b2810d365142e287a958c2190fa94916114924525624084a328ea3204254b43e888231b12089c8a85021a48a1f6c95887cb0b321f3c810932304e2388a810d2b10fb654b491987cf248a4084824902522421f343ce8f010efe18fc3e887cb0b3243941c283cd0d5607e49df8dc71d8a46242dc911b0fb2116473995532b0a0f548828e4b1942400aac2c7db2a5a48cc3e792452042412481291210f9a4ac43e583850b321f443ce8f01079a18fc3bf86ab2a2243949df8dc72312446c3ec8459174a25244e493651aaa55fcaa58a5928b22b844ae89dd206250a4a628b2f20f22d8c5749585208241149658c331eda2efc5158d65200a353c782930f24b24a24a5a92871ff5448689087d0a043491495887cb04ea2b844a48d5513924d94abf90412a96411452c945925961f445df8a2b0f9e1f6c3bf90e51aca25742cc8385079a1aaca96923303f2191c83187cd13ba54447b690310fae50a4a628ae92b0a30cca5590210f3647e45b1912721862cbc6e3953926da49a471093bb087e525a810d2b12a5a1f440fc90630f9a54443eb87d91cd631ac0978d82a5634ac4810935922c1408681092452a8a53042c783cd0d5654b491987d720e24b949f1878729214ac692290212a8a4ac470b81f90f9a39443ec8e3125894ac692290210fb65514a9692330fae41c497292b0a04308a492287db0efe07e4aa292852982163c1e686ab2042473cac9822d24ae50c42b9856d272e34749da5257aa8a1f6c8e78c31045a49142c786ab24ae4c0c86b51cfa48a1f6caa292850f9a53043eb91cf248a1f5c2e286ab26e5473e3ec8e61043230ea810d2450fb61dfc0fc90212a8a4a143e694c10d5654b491987cf0b42473c6678e510fb23fcc8fb90ed07e208b46f190f2a39f1f6c3eb8219279943b63bf858f079a4f8ca6493c7090a4812810d2452a8a54b40d282290fb61dfc81090ed1afe431481287cf0fb208b48795021a0421f5aaa2d52d0fa25514411816f1b12360aa07c41d281d35e613880931af1551611492452a5a48ccaa287d90fa21f3c3ed879b0efe327c3238f9caa8b1f44a969545239e40843eb4c5796863894892524584321f529dfc1f9277d333e3e8826d0f9e388c10d81f91862333aaa2c1a12a8956368b9958ca06b1f6c355863f0ef6171481a924507e2315a922c7db248a3e62a96d52d04521f6c5b190470fae2e642828f710fa6374474f87ad0f562efc86087492ae60bf410c87d50d561dfc937826f249a4a14a298eed0f36168422c89cb28de4e3c7ee82290fb654b48238f710fa6374474f90c10432514c3cd85a108b21d2493792850faa1aaca37938f2ae61f5c3bf94e519a20fc46f1822d21e533462c785a105fa09ec85c820125d23344a6484892432360a7eecba51fba45942d08577249642fa8b2d16524fe3bf46258c4f1ebe48da9c7c7d5079a1dfc35587490a0a3fcc78492d1278e17449c787631a261c4aa29d0472a5a08a47b88dd12182086493792851e8227745a187db0fa61f548aa83cd0d562cbcab987491d3e2efc3d587ad1e7a2bd42c78b6315c228b4a298d1f250241148258e271d7615b42b98579243e257468e8d8114ae39cc8279459139652ec81891252aa246f48c24ebb96c6411c3eb8b991ee23744a968e9f04521f6c3d687ab177e4304ab9821928a62e947ee87cf24de4a14926826f0faa0f343bf86ab0fa65394282858f1d7643949f18f75139645942b7857724964ecc3228dec9fbb54b4114926f250a1f543e98d6501263aec87289cb22c9514e51682292a5a411c7b88dd1218208649378b430fb61f4c3ea9155079a1aac59795730e923a7c5df87ab0f5a3cf457a858f0fae2d8c6aa8e592662514c4ee8f4114ae347c6ba945912ba412ca5d8e2720be15b42b9921f1a3a3604739912513964a948188fdd2aa246f65a38a35166e517c7e5505f8fa63cf457a89491aaa3d046ba904b1c4e277468f945929762b849b58a2d16860f343558b990fae43949f189cb2062554451a945f15d23f2c83f8b37254a2d1c82f8fdd28122d4c5aa917128761a8ca28947f291549be3ed87d30faa45541e6877f0d565394282858f0bb635ac31f86d31bc63b14903921f197249bc9af86050cd6) (ReplayFast.packedGroup 6 0x428473652b1a8521f64a9681a30fb64ac41008d82a1cb1f3c0b78171210a478c17e87d704de46d295bd08525613ffe93591e305fa1f5c13791b4a56350a48f182fd0fae08649e6558d8f9a277cac65429845250a261ccc391a5950a63e8952d28524ac43ed8fff0efe0f3491992b70f9643942cc8d0121fa3c1c6b2924f1b22107c9384d918d56364471652b7aa5a1f44a14817102de4ac43ed8fff0c7e1dfc92287d32466046495b8dcb2a5a48cc92287d325621f6c3bf8fff0c7e1f44a1492b7023205c40b7908523c5372e3ec8d6b210a372a95bc3cd0d5646bc71b82fd07021f5c2e292b719f637628cad19523c550a67ff94290fb64ac43bf83cd0d561f4492287d32a5a48cc3e78ceb0e9251c43e5859928264084a5f81252ace388a810d4710f96166495887cf2a5a48cc92287d30fb650a47ff879d1e0233ac8728d652826285c5708af514b225246aa93072afe552ca2c936b13923db43bf9021298a2ba47e5939f1e7a3d3c5158dbb1b62412c68d8b63070a257495587d720921b4c22c9025177e3d241e686ab0fa24d0493591db29d63f1466092632156401472b85bf18a63a2c1378cb51e0a12f48ea80b713ba2cbc9438c3d166e449483a93eaa8e34ac4a9692331ffe33ac95587d728521f3c22c92450fa61d242ed9049204a1f6c3ce877f079a1aac3e8811905fa53ac04994e128e2152c6c8910699d749143e98f3d15ea296457087cf1e9e35545158dbb1b62412ca9692331ffe50a43ed879d1e024ac48249025177e3d243e887d9174e33ac5d387d9248a1f4c79e8af514b22b843e78f4f1aaa28ac6dd8db1209654b47ff92b1177e1f6c7a487d102322d8c50b905b2a9651649b58d1b1e2218fca3295209e231f5c5cc8e5929ee3d0450f94c515d23f2c9cf8f11166e08645974ceb8f962724a8893070b321f5c5cc957f2a963964a2c936b1a362d8c81094c515d23f2c9cf8f11167250248368a17282638a46755521a56e54846ec4fffa8521f6c958877f079a1aac3e8952d24663ffc3e5838521ca16646b2931902de05c403b90fd1e0e33541379271210a492c32393ef1b8e32d298cd2450fa63cf457a8a5915c225246aa94291ffe4c1cabf90411b62412c95887cb21ca2574a888b990b320f3468089c9177e1f6c3bf86ab0fa254b491987cf1456552c7a7945926d6346c98c8e7316c609bc81094c515d23f2ca55907f25224a9473d90ad281241b450b90fd205a25b472a957524d617d465393ef27694c6692287d31e7a2bd452c8ae11aaa50a47ff93072afe41046d8904b2a9651649b58d1b2a222e643eb89c9177e1f645d38e5916c6408498c4fff8fb64ac43bf83cd0d561f44a9681191ffe208c0b78171214e1f5c17e8077012609bc842916d1cee191c9f792130b3634c486b93b5080e107cab250a7aa5a1f447ff817102de024c137908523693ffe3e88119177e50a43ed92b10efe0f3452c952d24661f3c7ff84590f36429c3eb82fd16c6024ca38854b0a9a4f2c3e787db25621dfc3e894291ffe429c52c81190fae2e64a9692330f3611641e6809328e2152c5b192450fa63cf457a8ae11e9e35545158dbb1b62412c50b905b2a9651649b58d1b05fa2efc8f194f724d63d047708a1f12ba53148e68ae91f9652ac836907f25224b3a9e5d3cb2a9253aa9e5cba5248a1f4c79e8af515c21f3c7a78d55145636ec6d8904b142e416caa5945926d6346c5cc87d70fb61e6c3bf83cd2a5a48cc9e592d713964d9450f94c515d23f2ca5592c324d23ba47318b2f1f3a194c95a55498c8e47e2853c7cf0fb63ffc958952d2466191c9004fffa48a1f4c79e8af514b22b843e78f4f1aaa28ac6dd8db120962efc3ec8ba7142e416caa5945926d6346c7ff8ae1248a2bd452c8d55142e416caa5945926d64ac43e98d4313964d9450f94c515d23f2c83f8f3d0f9e3d3c5158dbb1b62412c68d8b430fb21f4408c9521079a1f6c3bf952d2466429c8ad904f174e2efc5b1954919be2d1c59b8219165d3ffe3eb8b9929ee39647a08a1f298a2d8c96150d784de191c9f790d69e570bf41508f7ca85354b43e8942902e205bc95886ab1e561f2c2cc92330fb61dfc1e690e51aca1f3492287d31ffe34040928d430fae421473f83110fb235ac6e590ab0b7e4e4420f9270a85349143e9952d24661f6c958877f079a3cac3e590e51aca1f343e886ab1ffe0e142cc8d0121fa3c1c66a8a17024a2efc79e8af514b22b844a48d5513be44fcabf90411b62412c4ae89c9206250a47d0945926d6346c6a187d70f9e28aca628f4f20922ba47e59025273e38a43ec8ba5268253ac85585bf27223c146fa841f1e2a2ce45b1826f25264a1ca235341a48a1f4c6f083cd0d5654b4919947927964d047424e299a861f5c71490e127953cae9588fff0fa254b49198f2b25621f6c7ff952d246641243e6933524d640943e8810b0efe0f3435592450fa654b491981c70126469c679852b1eb23bc49e59503229640bc7114f2b8f9e208c0b781710f9a1f4408587db210a4cd46b587d91e56478c95181311ced388e6c892d29fff1f343e8952d1ffe05bc1138c2f22a155269528d952a914c66a6292c29fff49143e98f3d15ea296457089491aaa1f344ef913f2afe41046d8904b2a9651649b58d1b0f9e3d3c51587db25621dfc1e687d12a5a48cc7ff8b992632)) (q (ReplayFast.packedGroup 6 0x379c2568a2d1a6e16dc3d587ad16624dbc4f98a351a5e497ca5d93d718e634ec7e58da69ef349143e98f3d15ea25246aa8e9d1e8255fc8208ae12a5a4f3482490b325fe50a490a932314ae36c48259233177e2e942ed874929c227744ae914b26fe18ac69d8f791e0a497c50b8a2d1a3e3ce46de8db727ae51645748fcb26d64e7c68d8da7a846285c9e69429248a1f4c3ed8b6325fe42cca72956d17321f5c4ae8f3d15ea2b844a4906d28122ce49cc8d5f1b4e508483a8c2b166240dc96c89caa42b1f4ca72956d0fae0bf43ed827b242a080470e82af05de31ac6e24e1d8fae0bf43cc8e1d19fe036c6ea90851c6a34cc6f18fd11a5548563eb959f05d231ac6e24e9da8524bfc85993cd248a1f4ca72956d0fae3a7493592152226475274ec10f2092491485993cd25fe072ca1487d329ca55b43eb82fd0fb62d8c5cc895d0e92176c2c78f3d15ea54b49198ae112923554a708e9d177e4cc47b78ba522263a2c8ea914b04de4dfc35a82010c6618ac69d83c722a23de4782925f142e37a452b8a2d1b6636ec82d8a1f264a33fc6d88a3528b2412c9aa936b15d23f2c68d939f1f72272c816906d28122ce46af9421249a0574022923d28d63eea97fd3cd25fe41c43eb9429248a1f4c3ea94c10d5642bc3ed87cd2092163ca9690cd04fe426c85787db279a4bfc83887d72a5a41240bc87cd021e3baa84dc7cb070a426c75291af27da549c8ec8dcf1fd14bfe857821d0fb542be85993cd2852163c92287d30f3208643ea90af298245541f882291bc64bfa85ed0bd07e23b027dcd2451f962b84574939f17321f5ca1487d320924b6424c8bbf1f724874a998d6520f9475692287d3279a42cc2ed952d021e0bf48678e1923aa31740488f6b21354856188952d1cfe31ac0948dc4ab2b50a42c79594a16741249e69429248a1f4c79e8af52a5a2b846aa87d9177e42cc0b9828914ae285c82d940d1b62412c90a9071285a1f344ee8f41143e4c948a9924f28ba54b49e690b32092485486690710fae4d648cd545d8f9627247b6903116c633a4a2e524f8faa0f3435590710b1e48cc19393ad249e34946488c95070233fc7f78e371fb150b6a969049216650a49e69215219a41c43eb87d90512163c188942d266244a485783f12301485610e90b38fb24f34a14858f248a1f4ca9692330fb642cca7282190faa41c49d690af0d560f343bf87d707020fc42039215196e12148c09331249e338466d93930ada361296cc3852852163c92287d32a5a48cc35583cd0efe4b64680947921424e4265dc16f02e232ea859d3cd28521f6c3ec858f0f9a08643ea9071215e18fc3eb83f1269a4cc42dc90b30f95420684087caa7db49ac8ed909b235e549a824c229209142ce8599180a0931f3c9e694290b1e54b491987db04321f5435583cd209253049f6877f242a3384acd4fd1aa6a55ac7e853cd845250a494287cd279a1f2c23c838527aa49143e994e50b1e54b491987db04321f5435583cd0efe3a9490a84391df245dc11693c6a79b08a49e6505f886a37529e6d3cd0fb650a42c7952d246608643ea83cd0efe33ca7fecffd0fad4f36a1492850f9a49143e994e50fb64f3410c905f298a43947f58f3d15ea35547a0957f20822b8452b8db120962cbc71387d522aa2d8c4ee952d1efe35941f8921f217639ccad489cb200e28b468f9031146a5164a2f936b15d23f2ca558bbf24d13dfe4ae92450fa650a494287cd0fb64394a7293cd0432417c3eb87d50d562cbc5b18a570b1e54b49198f7f1eea1eb43d58bbf1ec6425282fce611875531692287d328521f6ca9693cd043253143eb87d505fa455482f921f1a6a317c7af908523c5417ea9692450fa650a43ed90e5250a08643e694c50fae396459787d516c6295c2c78bbf12ba4252ad4c17f2b51425684a905e9fd71f5435587cd248a1f4c3a4942929ca1f3c2d084590f363faca37938ea79b2e9c3ec92450fa63cf457a89491aaa50a49428f412afe410457090e514ae36c482587db16c627745a1952d279a08643ea8b2f1c4e53143eb8b991cb209bc961952d248a1f4ca1487d9298a1f5c3ea877f079a4a143e694e50b423fac75994290faa1aac92287d329ca163ca9692331aca43b2759d09507e215cc8c993c51d9a114c7598f5f1e994b0e68f94592976414c4ae8bbf25863534892917122b64f649168e55213942563ea86ab285249143e994e50b1e54b491990eda1da5422a62d2850f9a53942c792331b3d4f365d387d9248a1f4c79e8af51aaa50a49428f412afe410457090e514ae36c482587db0f9a2d8ca7287cf2a961684a2c8bbf26d6346c10c93cd1fd61f5c5cc8eed1cb24b0c80394c4a1cb1f6c872909528524a143e692450fa64394a96819f034a1f6ca7295a90aee1214a8982190fa942563e7952d2852068c0ce858f212a54b40b78171210a50a40d2826f236942563eb82fd212a54b40b78171210a50a40d2826f1c0942563ea83cd25d242542bc8faeab531f3422c85a10e9209bc7598ecd2b514396a14952d034606943ec90e50fb250a4a9681a3034a1f6c7ff92b102de05c495b52b1a48a1f4c79e8af515c23554a1492851e8255fc820954b208a412c5d38bbf2a5a1f6c5a1858f24664ac469a8a17143e56249b58d1b1eb250a43ed821927993d665b182190faa2cbc1e6877f1eb2) (ReplayFast.packedGroup 6 0x4794859511f8fb613f488f4d7d8f9616643bf863f0d5635f46fe93e7216618249a655098a6e5422ac7c4d709b6563a94ac22722a141268248a570fa2086459792951e5e2d0c5d387d9216625246aa952d0fae2e6472c928516c627747a0895d177e361c3e98af529d21f64859952d0fae3cbc82487db03e209ec3e88dc31b0e1f4c282928504321684a1492771dda1f2aa74ca2d1a3e35d492294590f9627246698f6d2062389cad68ef529c653a4829948b1a9a3954a3f925caa5b1f643ed9295209242cc3e88505248a4aa43e5524583e20c0c7af91e2a8530c0c8f193cd823a04546c15049a52a1f643ed90b3012647943e583cd0efe166482487d7088a149c86192c0a09307c417d90c323c54fa685991e527d21f2a94ac2190fa93cbe3e692850fa21f343ec90b31e5e1f5c793c311024a09ec7934f2f8fa21f343ec90b3062204947978f2705164a5482487d90fa242cc9e6923325521f6a9e6d1e50f95412610c87d4a16708a48599049279a50a42c792450fa654b491987db1f4a512ca5b94e50e924f54227926f19de32ec70787db0fa6512c9ea82fd0e9233bcab68e1d18d604746e24e1da3c60bbc1578e1c9c1f383c92183f1262d52de3ed93cd1f4a1e64a1492450fa654b491994b728521f3469e9113174a54b492287d3279a41248598fa5177e35544ef913f2afe41043ed87992896324c64b8e630bb62d8c907858f1e7a2bd457091730f9627241c2917920623924a218b991f424114825948f0fb64f34a14858f2a5a48cca608d6b1d4a378aa47cb311c4e285ca4794932976357c59b8fcb19d2295c0d1816f02e2421497a93eea96f1f546b59155296e1b4c90f5173a8521f3469e9113174a54b491992450fa64f3482490b31f4a2efc6aa89df227e55fc82087db0f32512c6498c971cc6163c79e8af515c20bf408791731ede433c935820122a2295c50b8db1143e4c94825945926d635a464b8c930efa33b48f84d69973235a450b87db279a42cc9078c9b192650a42c792450fa654b4919894919d24d548188a35139628b421f9261220e3d2c22890bd0a5a0f04707895d0f561eb43ba87431d4d35a668d8ae91f963afc6b450cfa19e33bc1744d3daa5a49143e99429279a41248598fa5177e25246aa87cd13be44fcabf90410fb6512c6498c971cc62d8c69e8f3d15ea2b8413d831126621f2c4e49081087e45e48188b992252510c935820103fe3e848a8904514ae285c96c904b28b233a43ea8b311c4e52ec7e59423166e4a449cc92a524b63c4c6dc8f611aae2edc76e8b9b29e650244ae95a5204e4a0c61c4fa58fb642cca14952d24663e94a1490b30fb654b491991eb16621dfca6f51eba85242cc8f593d51ffa49143e993cd0fb61f6413d8c97192649fc5d38b6320923cf457a952d1aaa2efc9988cbb13ba3d0452b8a172afe40ec4ae8a1f264a412ca2c8e2729764fd43be8c8726ce52729facb991abe2cdc7e593f5285e36da7d2c7d50efe537a7fed0b323d650a492287d329ca1f6c2c7952d24661f5c221877d1ff947aea1487db216654b491991eb248a1f4ca1487db2166163ca9692331f4a1f643e694290fb642cc2c7952d246653dc3e5843f1bee49b45984df7a48a1f4c9e694290fb61f643e6831104f642cca7b87cb087e44a40ff8f3d15ea2b846aa89df227e55fc8209179139240c4a218fa1208a412ca96904921022e6464b8c9324fe2efc5d38b631c4e37dc8a88a57142e51646748ff09f4b1f5c7d284430efa17d47fe4fa58fb64f34a14858f248a1f4ca9692330fae3e9459894c11a8647ec81a4fa5a852163c3e687d71f4a54b492287d3279a41243ec87db21021df4859844322ea2e5c5df8d5513be44fcabf904106222e9c5b1920f1e7a2bd49198ae1247e3b3450b8d6d1ffa287c9928a2d24c2411451a89cb2096524cac68e27215147ae3ea877f29bd44a6178912923d542ce9229429279a42cc97f8e9d045249ba74ec21d0fb650a492287d325fe53949e690b30bb6163ca9692331d3a1f2c6a5838508f239cc3d587ad1c6a4c1c2f9887b23b6487c1e091832b2a4d7c35385ff27ce3b6c69784d71cb63a64a955307a48a1f4c79e8af515c225246aa92ff1d3a4c1cabf9041285242cc9e694e52ada1f5c3ed8e951c0e4114825858f0f9639cc1c28cb91662389c71a8bbf1a961eb43d58f6d13922d8c5cc895d0e92176c824952d246653849918d7314ae5164a5d956b248a1f4c9e690b30bb64bfc3a494e10f960e14a1494e50b1e54b49198c8d07e20f047c491832b2a4e946f094dd26fe34bc353859f1cae19ac74c86071fe955ae695956b1a6e16dc13d8f05174a36ac9048d5eaad753943ed87cb1ce638d423c83852ada1f5c3cc858f1bc634ac7ce956b1a6e54d42db8775253e3fbc26b84db1c9e396a74ed42925fe42cc9e692450fa65394ab687d70fb654b474e85f3242a4bcc69992fb18da0a047bb8cf4a5f750a492287d31d3a4bfc9e6952d21665394ab687d705fa53ac635811d1b89485693587d705fa567c8f18c6b1b893a764a48d551d3a3d04abf904113ba42cc9e687db248a1f4ca1492ff29ca25743a485db20923cf457a952d24662b84a709215174a4bec71a8bbf2646295c6d8904b1ef2285c50f932528b24dac68d8e4b07e20f047c491830cf65372725cde31c1e392c97992291ad6)))) (q (q (q (ReplayFast.packedGroup 6 0x25749aa8da922054a161c18fe09dab449476a52c184324b027eac71b1fa94af62b792bca58308a43ea90b303e2024c960812f025a360a960c7db1ea24124859908b258235aa7a8c2191ea24a143e88ea31b121f3a7a8c7d504521f6c82487cd1ea245243cd911f0a22168494a8f411e4e4eac3e94f418f96564432383f307e2378c3bf8c44a23f452475187d0a52b4524751c2290fb61f54824879b0efe13f48598f270fa607a411487db2092430c323908b1f39452679387d30f9e3d446c482290faa45247514d899e4e1f4c3e88d892529452679393ab0fa54a5694a91489ea341247a882290fb61e6c3ea87d70d86191c88f4f519e4e2bdc85987d31ea23d046aa87cd27ee295c6ba904b13ba44fc90894590fa228b43e78b6320921f5c75c8b97165e1f5411487db1686285c75f83cd22063c343e589cb248a40c45d2945f23ba389c948905d1e2636e47b09053270a4a94892903f16a62d548b89253168e1a8ca28937b188250ca9fbc7d527ee3c9caa787d2a7ef3c9c9fb87d2a4b74e1492d9032a52f191432194cea75730c47af93ab216548d6952943324693b5682e8ed49aa7389c5a391252522337c6a98ddc9877539461d53f78faa0f3485981e90f96166411487db0f9e418c76b864700ee4fdc3e686ad252e324464a902e9bbb377489e53f784521f6c3ea877f079a42cc0f4809321864fdc96093fc9e4f086479390990f961f4494287cd04521f6c8248e730b321f5482483851971426610c90989dab3c4c9528ed51b7140ce82990332a0144f6a30913d174a3964a3650998faa42643e68c2d04521f6c3bf84fd20921e6c09290b303e2422c3238f9c985b42643e69285185a1f3a84cc2290fb61f543bf83cd1e4e1f2c2cc9049216607c476b86470126430c3568dc72582422ca0393fd1f3a40bc9389098a46b2d1c66f8d9528c152368298f609c37386ca19948d20d93c9e79382190fa944f689e92349e4f08a43ed8f27298248043eb84fd20921e6c3bf83cd043236743e88ebf250a163cacd852b279a46926ced0b303e20c0c3ed81190c8e37f47ce520184521f6c27e9049045a4802a60c2290fb63c9ca608d9d186242cca9f877f079a08649e88dfb1b054f463e88ebf0b1e1414acd852b1ebe46926cec7d7209208a43ed90b3298254fc3e683cd0432553c3e8858f2b3639846ce86ab079a08b49e8921f2761553e85982290fb6491410c87d72a7e07a43bf83cd2a9e024c98d86472a7a4aa49fb8c68a9831f3c85994c118f64a1488e93a71d2245443e84c7ba98208a43ed8f270efe0f3463d94c104de1f3c03b8f270126492c11487db21660c0c0f881191bfa553c3bf86471f3a52a410c83cd01264fdc7628dc726360a0c597936323ca1f3c0e28a17145a3d048818d5520b64c943e68b631b06310c01d91a919e6149c29590a30dc24f1c5cc93e327fe15e452c914f2076516473c8cb524e131ee3e88ebf0432163c282959b0a563d7c8d2c58f216607c41e6830320920ba48b682831eee360c11693f7234a4ec49e3856d0ae64ffc6e94e79974a3d044ee87cd0f9e01dc11487db0efe0f348598303168641244e58e79206231ec63a816928be494c0b68ef5286e44946cb9291254a31c49c29395295a463491a54c18f9e42cca6092851f4153063eb82290fb6530411487db0fae42cc0f8877f079a553c10c809326364794323936325524fdc63454c18fa208642c785052982367a634c7cf038a01dc82482290fb61f5c3618f9d295231a46e381190f9a42cc18182271b063c64621803b23520a5ca66852b2146366c76f8c7b279e31d463893af02d15186a3090611e2636e47b09053233e4a348b34f27a0923c9c11487db0efe35f2793cfaf0fa13b566c78f609afb1f6c824954f0c8e3d1a91acf1320a648d2982c53528ed4b5696a9052a9971164a655361a54a363e9c2905298e331c46c7528da51a2e628f3cd6323cd547eac091e6a27f44fcac04c2f9d925602a13cc61284d3ac6892903f16a62d548b88b470d4651447589432a05f324c8178cb4ab33285ca064d89838a3622a65c54d220e1744a6553bd9456440a9e1cf1727854abe9579432a0a3414499393bc985b1f44616959902de360aaccc7d1185a56640908d829f431f440858093274e089c686550faa8e1a7c6d64e1b95ea386a61fcc3f18aa543a9f0cdd909ca4f8275fc5051d7d44fe6aa913f1e813b267d58f431d91467e5dc919ea0672edc8195053976e467a789cbbf1e25346e68d9052a77b4ef48294e279c4e414a827cd1b209d41469de9050a887510c7d04dfda04a0ba2937d26f1bf93cae79587ca985b30b46174c899912547a9f4d04319a540ee81d8cd2a7a31f543c393d0a09308a46fe53ff99664ffaa3bd21f28ed37f66fe87db20921f6485981f104321f549f493610fae09ec9828d7d21661f649b087d704f607c4acf8ed51b054d8610c907120914fa63ec90b30f9a4fa43eb87db1bfa141410c87d50fb242cc0f887cd26c24aa43e553e984f6427a6fecdfd0fb641243ec90b327d23c9c6e281f105f609ec85b82191af937169f487d10fb242cc3ea81f105f6478c097812d1b893c9e85987d90fa24fa479387cca7d31f4404987db27d23b4c9f392c1025e360a9f3cdfd0fae1f2c3ed92a904321f529f4c7d70fa21f643e793e904321f526fec7d10fb2) (ReplayFast.packedGroup 6 0x1f343e590730fa61f6c10c87d50efe4d0ca0c8479289a18fc8128cd31a0d54465a18e272a222d4c5aa915b0d461a746698da51cf95446a7b87cd224a4a94a8890de98c3285c6304cd38f961f3466995669d2727744e494bd1b6a1f343e58f6d225a285c6304cd3aa0644529a1d0730fb613f4a7b89dd139236d43e687cb1eda44b4a8f8af50fa6022452c934328b2410c6698e930f3611644ae94bd284e538c5b190c31e62475c10c8ae10faa2cbc79e917b20de1dfc8289433173252c4948920d0112089c73b92711a1a02841008ed6a41b28ac90687cb0faa41bc5cc8b2f13ba27244ae94bd14b21f347b68f4f1e9252bc9528ddd19be41d4a04906d142e50f2906cb43168e48349528ddd1a1e285ca1e5435a86a1f52749d4f713ba27243e687cb1eda4d0c6da912d2a3e2964a2c904319a62bd43e990731e9e02243ec8ba71d2609ec72c90c3254e2b8479e936b16c608641138f810402343450b8a2b22064d548bd94b92a222e627c0c7cb0fb23a4c861827b254e2964a7b89dd13921f347b6934328b208641378b6315ea2b849b587d31e7a39645d38db5225a547c8218cd301122574a13917b297246d45cc542793ba2724a5e8a591b6a1f343e58f6d225a285ca1351318faa4bac89890e8a68736d48969581142e4c92953c1f1254d3a4ea7b87cd2a221f5a839c22920e6086411687cf1afe4edc3eb5073a0e61f6c3e7808929ee1f343e982190faa1dfc7499343036e04641378077044e3e0492591511a6200dc11686ab1f5e15942b785771ba637b41e2930d276a33fc24a84eb1f7d4d0e83987db04321f5474987d322aa53dc3e787cd0f9639cc0e2826f00ee4d0c8d14e938f9e02243ec8e93036e046465d82190faa17147498119036e1f643ed877f0fa61f3c044826f1d7a3e040b890850c8e478c7b98e37080a466265dc7d704f632ec7c054a5a10e1f542e2877f294a43c41e290829d271f3c74987d90fa64aac79e8ae115ea53dc4ee9281145a02243e687cb13923db46da912d1a3e4114825934529ee54443e653458fae2e640e2826f00ee4d144ae92db24e243549188e63297a3b2cabc830726d6486c0978d82a437285ca1e921b0402360a90dc7d924363cf457091e305f23aa4a4c8b631f154aae04491d69d271f6c10c87d50efe1f4c83985050f9e0224a7b863f1d261e649558d6b1e8e4af43eb90250af215dc98481b7023232ec7c053098f9a1d243ea877f0f964f549848deb25093a4e10c87db0f9e02243ec8e93036e04647ed82190faa1f6c31f93b69fb71f5c13d8cbb1f014a166518de29d271f3c3ec87d320e63a4c10081c500ee4d146c14e938faa18fc3bf940529ee1f349ea8de10f960224938826f00ee03147b9924b1d26136494253498fb24d247ed9076a10717d484191da9a1f337c6878b5327b22d52839c7cf0112430c83981ff04023432839c0890f9e430c73b80ab23a14f669ec90730d3a4192916d143281530d69068c93186940fe5a19125207e45c49ec8b47245a4aba86fd0df0fb137063398b42a9732cbca5c87d520a250cc6e0925b1e92448a86fcba721bd3b563ec94f70f9a11643a481b702324904a8294b10a9a38ac1c78ed4a3171f2c4e4918a9e1f319c7875403945a1f3c4ee87cb1392398ca5e940298ab50cc62a8e1a986b2d0c59787d5224a40fc61a943a9faf060c7eb4ecb8fb23b2c13d91a123be3f226f8c67b1be1494e3ec87cd22e2494c8ad92c9186e0e3c6c2954d1aba4682862cb990fb239645d38ae12b064314709520d965e41e48bd8b2f0faa449481f920d22b544563e5838309b244547d487caa0b7285ca1350df8fae2e6472c925a9c272b843e98af51e7a384a795c7cb05fa3cac86f4e13a2f637027d4c3831f5148ae167922a9f171f645d395931cb2370457a917aa86b13f43bf917e9f9b1f346ac8fcd22b5502e8b1940b1b5937065a18dc11a36496c9528c57207e2cbca1a50cb8f9e53dc3e6845901025414a9890cb20160e3c89a54b18a9644bc9204c3fa86630fc9e14e639f5627743e687cb13923db4a5e9424a31b1f348c68e632462525426c8c9d29614cf66da912d142e440aa7bd4f70f9e569c0928089267a3e2c0b890850386384c05591d0a4b74a4492d54f7845a53dc10c93b6a9ef53dc04491d6a9ef569ca7b80890fae08a43ed905b09fa08643ea877f04f60a0cad3812516c6285c8bf94151f1639dc0b8908501564742a0ad5a7282a451c4e454f7a28e1f2a82dd5a720b653dc09287d72736569c044937d16c6545c5cc8a1704521f6c27e82190faa1dfc8bf8ea324d653ac8e8935b1cfe467417c83171392516c777940d015639da751d5a71d46451c4e44ea396c61f5ca8b87d3011208a43ed84fd04321f543bf81252b4e50547c58e77267a05c4897908523a24db484391d8a0b7451c3e5540d95ea1f4c79e8ae12b4e29646da940d1b62412c82d8ba51e9e086459782291456552ca2c94bb27464a4492d92a5295e50cc751917aa82b1f5ca8b8af50fa63cf457095a714b236d4a068db12096416c5d287d901122e647a78219165e1f541148a2b2a965164a5d936b12ba50546d4918d22064d548bd905128664a4492d92a52b5752bcad594849dab2e943ec8e6322b63b52a7bc7d72a2e53dc3e582192b4e08a43ed87d50efe13f48bf87d3024a45748978e289d47)) (q (ReplayFast.packedGroup 6 0x35fe6bf82290fb535fe6bf910904321f549a1907309fa1e6c64f822d0efe08a47ce4d7f9afe53dc3e687cb20e64d0c8b48fd50fae152c88482190faa11640fc808909fa1e6c3bf912f24ca11e490b9240a4cb4994746812f025a360a932c7cb22d241cc9a1879b09fa4424a7b92651dee327476693e51af2353a6bfc2290fb545a68b482290fb545a61149168a26f445489b51698f96442410c87d50efe07e4116907326861e6c27e826d29ee1f3422c808923221f5c8b48e8d1ee635fca1a85a11dfe544c6a4931f1e12402c80091390a9e462472d86951d2d50d6a7b910903f21f349a182190faa08b483984fd0f3646443eb91691d1a11643e5808904da1dfc7ce908b286a463497e89dd139236d4aac95811eda2574a5e94431e9e3184a498ae1284e560c52c8d7f1456547c82192cb1cd62e945cc8a17287a41b45b18f17297145a6097812d1b054d0e9a1910903f21f64187916923ca39fc0978d82a3cb08643ea822d0fae17149a6534384521f6a884d10904de4d0c08c91e505fa45b48398dfd0a9653dc3e6955b08b202240db950509fa1e6c8c78da11e5a0864a838d610faa544c75651e59bfa556ca2582290fb537f66fe822923c937f611487daa3cb53dc3e6907309fa02249a181b70232479417e916d1bfa08046b0955b24d640f43cd950508b2402c8fb85511c0209bc3e987491c863bc4a2092d10efe41cc9a1811929ee1f3404481b72a0a13f4aad91f70a921e6c22c900b0fa61d247158d491ce6432c23c8391240a1a947b3931f1d354b46a899139217e400496894cb1d9a3ef469f94951a5a3d14070933f1f85510604490730fa6556ca7b87cd23ca40f427e8e011bfa49ac9a18119036e541417e916d040235843cd826f1c863bc4a208b9904322cbc5b1877f174a3cf457a8ae113ba3d3c515903912ba30bc7d59555208a412c5a18a5928b2285c9b594bb1d62346c4e592911da9544e2bb8485090e544a778c2190fa9390e27e8e4300f21f4c8fb8ef10f360bf43a4845904f60bbc15b82b5055e4d4c3ea822d2882360c3bf950b1f3a39a437f86f729c23adc9684dfda0e6556c3cd84fd2686479417e8119233608646fe87d50c8e4a82700d0732ab61e6c27e93430232479417e916d29ee1f343e9874908b202240db95050bb6380417494eb040253846b0953723ee390c805926329f24e242a49119228a378c35986b50cee1c7c7948e99188e3e743d594e6a3cb479411487daa3cb1f5c839955b09fa5102aadc22920e6556c3e993430fb2479479e8ae1023253dc3e68089036e2bd47a789dd2466450ca0c89cb1b6a44b4ac0951f2a320bf413d919d22da08044ae95551ac252f48228a2b29de3184825949316c643143ed821929ee1f34aad90730fa64ce461d50c5a18a526450b943caa330864a7b87cd2ab641cc3e987db0fae4ce461d52338fb6556c9a187d923ca04640db87d320e60224a7b87cd04321f5491982fd2a3209ec8ce916d2a2a0bbc10093691bc2358489987d30f9a11e4ab386ab226944cea768e690d5644ca9b4d3430fb248cc13d919d0402046417e82ef23ca54548b687db04321f543bf90732ab613dca7b87cd011206dca8287d30a9a35849b487d507961f6c3bf858d1a9255347c983910872125424b8499240a440498f92070c5e42c29b4d4ed1cd2163ca72934d26d236349028ccd1c7555362c6954d092a3e4a919c2190fb6556c3e9907329ee1f343eb933918754076222858d1f25556e11487d326861f648f28f3d15ea296457094f713ba41cc7a780892ab628ac81c8db1209640749198ba702321f340db95051a86272c10c87d5165e465c13d8a171ac6552ca2c94dd1926450c708933d16864d548bd8b63218a48d48b88f2aa9bb086459793430fb2479452c80892ab653dc4ee91971a86285c6b1954b28b21f543ed89cb20e63d3c5158ba729ba2d0c5b1895d1d6145c601e943aa8c31a94aa34eb18fa63cf4a5d8ae115ea4dac4ee90391b62412c68d87cd1f5652f48818eb126aa4a948bd8d9528c248d4a198b5316aa45c45a386a328a250f468754dd84f64d0c08c82fd2a2a1f4ca7b87cd2a32022480e92332ab641cc0db95050f3a3c04a6e519784321f5c11693b69a8702249a1901d246641cc08c94f70f9a06dca8287d304321f546a1843f0a96465c24890149a8708643ea87db26861f6408c87d320e60224a7b87cd04de350c93585f50be6478c3238f7305fa44c43eb4d438fb608643ea877f0fa64d0c3ec91e51e7a2bd452c8ae129ee27748398f4f0112556c51590391b62412c80e9233174e04643e681b72a0a350ca8c827b1cb2285c8bf8d6316c63784aa5945926d653747858b991c264d54881895d1f55350e10c87d50fa64d0c3ec91e51a861f5a785c7352202126c2028f0aa9bb1f4c6f0914b29ba0e3c6f88241047e48aca0e50c3a4d6474266fd17b246b1f4c79e94372976449491a4d0f9a1e4c9c66f534384521f2c3e9907329ee1f343ed84fd2686168423c90c325ce1e6c22c87492a6244e472f8d851d9a136c13782192a0e1f5478492d1252e1dfc8aa8d490a9e4c7ca6787e7078a4bda861c7cb20e653dc3e99343283216343e6847913ba27246da8f6d225a547cac08af51e9e02243ec8b632186475c5708f3d04321f545979555208a412c4ae8e93292652eca8890c329ee) (ReplayFast.packedGroup 6 0xf14903895d1e863eac703945929764dac682826f01062d8c766838f249246fc05f8f6b0fae2e5c9488e5c9a0b341422787031c32345483586b920ce3264ac78fb119223f9487f85731ba53ec66bf87d304321f543ec915528ea1f4466e8d2f198e51da6c7c7d90fa608643ea91551b1e35fc3e895a70f9a417ca258fb11a55363e5978d7f14ae569c4ee87d11b1e347ca2c94bb0f9a42ec79e8af515c24a046d8904b19ba40946b58b430e922d8c9b08dc71cc211545cc8fcd1aa6285ca2f4dc79afe569c3e987d12a4a1f326e9c56d1ba5326610c87d50fa6569c3e68749192a32646e38d090b7e4dfc30085ff199134166bf87d127a6356c3ec8cdd04321f546b58b430fa6569c3e68749174a34147ab958f9afe295cad38fab1e86381ca2c87cd04321f5491d8ae113ba4a046d88b2f0fa63cf46ac958f2aae337a7abcd7f0fa2569c7ab856b20054d864ae8d7f0fa2569c4ee87cd297a272c73995249b1f27744ae8ec89cb32e643eb87d9174e39646c7517f939245fa96ad2d51ec1315e57a8ae126d6315c94893609b1f41746c75361a0ba4d826c7cd8f1ec14d869b08f60a167414c7b04cc9999242ca916d22d0fa931fe63f8c7d19053eb63558faca80735fcad39402a8af569ca2b4f619ec208a47894eb59bb23ad41224db9846619343ed53ada75a1f6a8dfc201237d531ea6387da98df35fc637507b9afe41ec3ed54c99afe53229a6d34d0fb543466bf90d0a897512c3ed5483a9064cba80cd0191a553d867b08db89aff35fc9974f6184523d8277dc7db09b21ac43bd8efb1ea54bae97587daa09341243ed5279a4f21f6a75fcebf0fb5417e82f87daa17342e43ed4ff39fe61f6a661ccc30fb5492692487daa4fb49f43ed4c6f98de1f6a9e2d3c50fb54e769ce87daa49b49343ed5141a2821f6a6a4cd490fb545568aa87daa5d34ba43ed5347a68e1f6a91cd2390fb5406e80d87da9dff3bfc3ed4e739ce61f6a738ce710fb538fe71f87daa09f1e3c3ed500f8da21f6a640c6470fb532f63ca87daa3b31b0c3ed53d38f561f6a6adc7ad0fb53a3e43887da9a271b4c3ed4e998faa16fc74c8d130d4a3a3a650cca11ab54bae3e692eb04ba1ac49e991d9197a476a8e2d1c50f99320e6418c81201d313664e8c4ca37f047404391bea6d71f4c79e8af515c22d0c9b5904f1a363894a33523ba476543c34d9546aa1f48eca8752c19afe4b02685cd131a163e5277dd58f0faa170c77d915699934404664860aa3b344d464a87cd23b234bc8d7957d2821569ead3932ea09352a43cd87d920921f4c0ed822b061e07e46b88ed92576472c1738c671892360a87bd0f70fa941263cd90491afe479a87bc7d70b8a43da8f3c79b2092479cad387cc99bf2bd466f4e5da8763974a054cdf95c2412c66f52798fa21eac2cb9278aa074aec85a9502a4771a5434b8dac9c5f25747d551e784321e6c8248f3d142e569c4ee91e714ae1e74717923b0fa216846378d6523ae2b846d8941908f21d7c3ac875d1ee62bd482587ab0b1a2d8c6b18f4f04522d0c5d3879710de1f5459794c724a62574764932528b248d48bd935522065424515517f92ba52f27b9c79b2092475cad387d910de52a40ed821904da0c3c0fc87d51ee645fca63827b1ca247249f991371aba186430d8e2a9c5f08643e88e2f090a481461d87d6a40b1f447178485090e1f54902877f0f961e6c3ec886f05fa09ecab7934d079a163c73485b90a564c14a764e2f94ae21bc50b879b2092569c71794590fa216847cb89cb1b6a2d8c4ee91e71e7a3d3c114879d16862e9c3cb879104321f545978f8503f207c457a8ae11b62412c9de94bb1c4e56ac9528d9520ba523410c87d117324ce461d4e2f93ba358c992895d1f554ef63cd87d10fb239643eb9339187556ae4ee91252b56558c6ac94332a8e36148bd912d0a724ef49aa4ef584322cbc0418ef520f23c7678e8ae09f0b1e6c82482190faa09bc04187cb1f0a1f442d0886f1f2e47447b986470f36412412e87d50efe1f644378f5f23c646bc17e87d70b8a529430a8e2f23613e163cd90490fb249ac2fa85f31f0a1d7c3ae8083043247443ea90871ebe478c17e939d0fae36fc9e94f858f3641242fa926b045221bc0418f8523a24ae43ea8f8f204a1d847ad87d705fa3d7ca754f8f8efe08a443786471f1d569e6bf95a70fa14cbe99782190faa08a43ed86470efe4d648248f510fb61e641f883f31bc54d6696087d09bc7378c622532fa65e4b043e8532f9ea2412499787db26b238c43eb863f21661e64282877f23f2427c964821924de1f329acc2190fa94cbe85981f1265e4d641118f5120e21f5a997c2230faa0f342c7932f0f954b2611490491ea21f6c85981e904ea4b242c7850504321f5431f877f079a38c46b587d7204a1b4c368946921164eaca44921f0f9a4b043e594c91c7e493464e8f3f0a56089c12093b127be3ddc6358f0ea5934b043e851ad8f960e0c8d6545792ba3eaaa01ca5712ba500a79dcd7f0fa2569c3e68f3b28ae356496485890aa6404c7818d40a6271f2c9898e5b0d36563a8c5c9dd23161f329acd3592335517e5168af52206517c8bd8c3ea03b1e1c80e4c3f987e3154a91943c98af315c61a540ba24a4174952948d9e264e14a468db8986b45ec5a18c34a8c31f54a30940aa5931f348ad92c91ce9))) (q (q (ReplayFast.packedGroup 6 0x4d843e982191f5e35fc3e887d528624f841e687d304323ebc77390192b4e1f346bf87d11dfe2cbc79e8af515c21f54a3a94311ab64f4c62291431d9254948bd943314ae2774a8f8db12096560499780830e922d0c137924d067e285c99294592976434c5b18b2f0faa32548ad8eb51aa60acc15b8f5f1b322e5a869cd2f29c249ac86190d31ebe46529b0d207078a4d84a219459297639846b58d132ad2476c9c04e619f5e35fc3e882190faa51d4622932f240e0f14730827b16aa020c3e995a70f9a1d245b18b2f168609bc6a9939d173253846bd539d8faa45542fa956927394f866bf87d127a6356cad387cd0e9233746b58dd927c21c041c78f56a94b1f5ca5287daa033569c3e68d7f0fa23bfc10c87d528ea3ebc62294310fa6455466e940528fa0f2c903826f249a3364a22822b05660adc8e3926b210a14ac9c08d350ac64062773cd7f0fa21f54a1893d31ab651d466e862f1bc23b9c1e592071eca16242954ec9ab4e27744ae8ec8a2871f54ad387cd13e227cc8a1923b09ce481c1e58dad1bc23a64a0d55259afe1f4410c87d528ea3374a9283cb240e33642c7852aaa4b08643ea94752a4a0f1490382190fa63214a3b82190faa0f146bf87d128ea3ebc622932f010650c46ad8a572b4e27743e68079198238647d7827b05fa08643ea83c51a6635fc3e894310fa6569c3e6874919ba52fc23c8561216e421491c8d6e9c33257470c8ecd1f0e32742d080bb2b5a0314a5e902b139538666bf87d10fa6569c3e687491c3219ac68a906b0d72419c7f285a1217d51de9db87d6990b1f546428c8b1afe1f448aa8cdd28ed54963e982190faa4554a3a8d7f14ae1f44a928d1326c243ccad655258fa608643ea91552b4e1f346bf95250fa139863e982190faa45546bf87d12b4e1f343eb944b1cc237848ed93811a5540ae355902a9f0f35fc3e88cdd0b1e3e1a622c7050dfe31127d7c2190faa51d46bf87d119ba2d8c52b95a713ba1f343e987d9174a1d248aa8faf1b1e50c46ad93d3198652fc23c856b1b8642ec2b98561139634cc1e290ff1b6a481c663923b225a547ca24945927d239c48ec87d717320bf485c94eb210a3ba491c8d6f04322cbca5d867518ad39c6ad389dd1afe1f443e68cc308f2272c6da87d904321f546c794311ab64f4ca3a87d322aa42ec1e29207247644b4a8f8a57289251647d78dc315c236c466e857321fe331c699856b297e4cbc0418749174a2d8c5978f3d1ad631148798b430f9e09bc9ce8e711fca4db46df95ad20d2421417e80db19be1aeca4395631ab241ac6278ecf071e50ea9b6d2f105d24db417e90f69adf4cbca4395a713ba272c6da87cd1afe1f443ea94311ab64f4ca3a83c5240e48ec8968cc70106295c4ae94bd2b5a11649a68d6f04de16fc92493cf1d9a3d5a661cd7f0fa21f6410c87d51b1e50c49e98d5b1f5e4cbc04187d322aa569c3e68749174a51d466e8b63165e295c79e89dd15ea330c61787d923b21f5c17e8d131f5e1f4ca7591db1a66089c85a4c2f8fb235fc3e882190faa363ca1893d31ab630bc6bf95a704321f5468987d322aa51d43e887cd1fbe5492617d5a713ba25747d5951f185e1f648ec8b990fae344c6bf87d104321f546c78faf265e020c3e991550f9a1d245d28b63165e295c79e8af51686505c1378227249a2b846d8904b286e1f4c79e8af51afe295cad389dd12ba3eaca8f8ae11b62412c5a191d917321f5c3e882190faa50c49e98d5b0f9a1d24a3a8b2f28fa3ba4a5683c5240e48ec35086990d3a536468f945929764dac62b929120ba4b54ad3895d1f5635fc52b89dd265e1f3cad68f3b297a272c35583851c7952b63e98d7f2b4e344c10c87d522aa1f44a9287cca86f2d4ca1b9291295a1684a6790bf227234cc76690b5249246fc62d80bf1a523bf406d905d1ec2414c9c292a5224a52eca2c954b23263f5aa56d1d91732086459787d31e7a2bd46bf8a572b4e27747d5951f15c236c4825943725221f5c3e887d528624f4c6ad94750f9a1f3c68f9459297644949529385295a3d848298bb3176a3ba439486f505c60b8469d83cb1a5a481c626958f1b09330e6b58cc3188a43cc5a194a92502505c137924d15c236c4825939d293635dc2e886f9048a2ed4a3e895d1b5a3d0c7d58e0728b252ec73895ad19be315c6ac8f3b173218bc6a2549b8fa63cf457a8d7f14ae569c4ee928115c236c482582190faa1f443ec826f28624f4c6ad932f010645543e68749174a51d4597895d1e863eac703945926d652eca70949b04324edaa4dcb992522526c3eb8d17207e56b49528c2b270a42caa4dc219165e52ec3e98f3d15ea412c5a195a70f9a1d243ea932f19be315ca4d8f3a9ce335fc3e887d528624f4c8aa94751a2f4d841e2920712ba45546bf87d12b4e27743e69361297a322c4e586ab243e0e14637902b1c7a167c68b8e70a1673bf4a5690b29b7f08649db87d6a73b1f5493585f525e23d7ca7582fd273a1f5c6df90e89fbf569c3e687d30e92176ca7082190faa35fc3e89543194619b43408685263a3f7aa6ccd7f0fa2569c3e685a129b1363e10c8c810fa93ebe99782190faa35fc3e887d919ba40946b5941715c2569c3e6808304de2d0c3e98749174a51d45b18b2f14ae3cf44ee8af5045a08ac7d78c4521e6356c9e992811b62412c6c78c8b190a) (ReplayFast.packedGroup 6 0x49e293ec22924f94f1611493c49a9308a46a452e984524ba29a3c229268d464611491909ce708a47394e3f845238fa807c229201d51d61149474990308a46404ca98452380a959c22925653e761148f9c9f573eac6548da8a4a750648ad92530e9e559a7b6d5a71e9e1f349aa8f6d2849361e3ec87d71732361c9488ae118b23962868c7cf09ee16843e590d11aca53bc6dc92f10f9e13dc88a8f0121dd33761168cdd08f239cc2c69475299243cc807921e99bb51d466e822d1e8e4cbc83189dd25021f3c11582272582295c0fc937504be1ab4a0b8ae101064d747c1924d145a0864597822d04da3a3c4ae8c7f1e863eac70394592596285ca3a93b718621f2ca01918b251231bc73994071dea4764a2d90dd1ed6029494c545b97321f3c5b18e8f28b63aa483693c31aa62d0c6b5900f243d4ede10c822d276e1f5a8ecc7cb23b246b4abb4c3198623dea944d2ef0f9a07e49978c9d010649349ba80a525114b2e82192cb1e3a4fa2713ce27264e4e8a6d8cd7f14ae36c4a418ae09e7b08b410c87d5079a3cf43e582291ab608643ea8d7f0fa23524a3a8cdd2b4e1f343e98c8b240e10e4a7293c4a40f481c6bf87d10f961634ad387cd08f24f543ea8df30a624c4c35293c6991708643ea8f3d0f9635fc3e895a70f9a4cbc6458c8d010641ec64e85a10f9e09bc03b80b7018a3eb283dc2291afe1f4479e87cb2b4e1f3466e83f121a13eb66bf87d1243e3eb26adcd7f0fa2569c3e68d5b0b4a41eaa63c7d528ea35fc3e88cdd0f961634ad387cd08f21f5ca638c890b8a08b439a844525ba0f147f385311a16336488b4f3d845208b499794171e7a35fc10c87d51d7e1f42848cd7f0fa23374ad387cd0f9e41248484f3d84321f5479e85bf26993cf610c8f3d265e3ebca0290c30fa6020c9358ecd0fa608643ea8d7f0fa209bc7d794751a5e51f482491072b4e1f3466e8cc724ea01dca228d770796481c34f8f5f1f224f4c98f932f01060bf4a698caf26964b4ca538dc89d9b4edc3eb4dc99b923b348c9534d84324d3279ec219165e50145a187d52186456c3e98f3d1afe295c57095a713ba4a046d88a2d16c631145d3951f24be3b2468f945919be4d5450b9102aa3f08643ea85bf2699430e8618219276d430e5cc8faf16c63114a0287d304321f546bf932f010649ac86182fd1e7a2bd452b8ae12b4e27743e68ec92a3e36c48258631071e34e45a18b2f2976569c4ee9581142e4c92a5dd45929764dac9488e59254a44945a9932127b6359c657cf5f045632ba6b3c27b2b4e1f343e9811501ca534c6e48d770472359a861c219276e1f5a935d32f24d6430c7af91e3235e5292a02cc451f5e08643ea94750fa6569c3e6940520be37849d687d31afe1f44ad394e50f994eb69d68d331946550c1c7914b04321f54a3a940525760804acf93b70fad4aeead387cd0fa61d143a78f351afe08643ea8685071e37843e892bb238e49ac0ff90852a0642d488082ef196632c48a68ef31f6e1f3c3369348a297452c93591db04324eda8edc7d705fa478c11390b4a75b417c10c87d50fa635fc3e89475280a569c3e693ad0be6476c85d9457297a272c2c684391bb20e0c26c84ab0bf64d32a2bd5a713ba515cac08d7f14ae3d24a2c8a1726493d266bf93ad20be4cbc10c87d50fa2020c6228cdd16c63d24996902525ba1f5c17e91429bb31f546978dd90b7e46e27a4c219165e1f4c79e8af51afe295c57095a713ba515ca8f8db120961f547a494bb274649aca3a9405174e4cbc8248cbd209e5184ad6917b19be50cc6e094af23a24a9480d90571cb151863ea95a70f9a5184354922ca75b417c9d6867928954eb63e995a70f9a4eb44268f3520be08643ea9475280a37847a48d7f0fa231145708cdd16c62cbc52b8f3d13ba2bd49968f91204a4b749e987d717320bf4ab78df904321f54a3a866d079a481a6fccdf91ca6458c2ea8ec91a56547cac08ce51b62412ca218c952b4e1f3442687450e9e1f54a3a94051afe1f4499794bd13960e0c26c91c51fc2167c2018401281d510ea21945929764e8c9488e5920b64a92a25c7d32b4e08643ea9475280a37843e6867d1ca54eb682f82190faa51d4a0287d31bc2569c3e6914b071e4eb282fc2191afe1f4475f87d4a97b569c4ee895d2979416ea57943320b645ea622cfaf1afe1f443e995a70f9a311482f944b05fa09ec7f98ddf23b653ac699822721693fce7d7944b04f60bf46bf87d12b4e1f347f9905f192608643ea9475265e020ca1887d322aa09bc926833f1ebe478c1778201056e09146c180db19363b341c892491a5602fc1e29029240d326ead387cd089e326c64b87491afe1f449978f5724ce4624a434c4584323ebc99780830fa6311493590c31ebe478cac594a4988b35fc3e882190faa51d47d78c450fa63b9c66395a70f9a1d24a708d2f0b7e4d326efcd7f0fa2337410c87d51ad61bdcad387cd089e51d4622943127a6356c3e98ddf0faa35fc3e895a70f9a0f14aa186810d0a530ca684ddf9afe1f4466e82190faa35ac6ef87d322aa569c3e68749217655a498e83912702408c923862d1e4a45028a1cf5f29d5529617e94a49dcf1f4c10c8faf1dce35fc3e887d528ea31145978f3d15ea2b84a188d5b27a6450c764952522f650cc52b95a713ba547c6d8904b2b02455466e87cd2032)) (q (ReplayFast.packedGroup 4 0x3eae7d5932f04321f447a787d30faa320497787cd0f9e32a42d0959107fa49f43eb8227045630c27d5c7d104321f547a787d325de27744ae8fab1e861f3c52b8a2b22fe3db27a7d5a70fa23d0c10c87d514ae1f3c7a7932f0f9a020c4ae8a2b1cc63cf482481f904e21f648da8e510fad3d3e7a793549e871f3c3e88ca91e861f5c6d482190faa531cacc8c8123221f649598f9d204a471c1878f3cab3307e479e54c79e860864a634f4384322cbc3ea895d1e8656643e887cf1952295c6d887d315ee3eac977957f2a961f34a2c904324f24b348ee8e27265e1f5497787cd04e207e49ba8c8119ba4cbc3e78ca90faa51d46d491f92122356c2c692ef0f9a11e40fc8b2f16c61f641878e5127e65434868915b1686361c77d8fa69b634cbc10c8b2f0faa25747a195990fa2020c5b187cf1952295c6d495a71e7a16348488db128ea1f344ee8e2f1a9207e41388ee30b4211e4ac0954b19020954aaf945923f22b8496690791c4e41243ec830f1ca24fcc86892531686361c80e92ea9c7f1f442ca84791c7d4126114874903f24bbc23c932f0f9e4124701956708b21684a98941904da402c30d8083283e4bc489a4cdd8452337277dc2291df5356e1148d5a9a2708a4689509184524242975c22925d5531e11494c69b5308a482452798452) (ReplayFast.packedGroup 3 0x79e90a51afe1f42852c219214a4cbcab28c9d07e20fcc1fe81cb0f9a47048da8e730faa51d49e251b5a14a46d4ac987d6a3834cbc3e591c11a6a4cbc3ea83fd07e60fc4a3a93c49a6b34d46c14c9d8faa429499791b50fae559464e81c503961f3471f87cb05fa4ba40fc9375015202ac7af8f7ca36b4cbc0fc8271010646d2ab2d32f214a020c0fc80772aca02949ba50a59afe429410c87d4a14b4cbc79e8083214a4cbc79e87d104e2020ca3a81f90f9e569c3e685a11f561f2c6548da919024bc47ce9025238e3cd418794ed0fb239a47848459201e344c9a38cbf217634ac28f8ca12991))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004002000002000006000000004000800088800000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004002000002000006000000004000800088800000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004002000002000006000000004000800088800000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 83, 87, 91, 107, 122, 157, 158, 181, 205, 218, 234] 0x40004002000002000006000000004000800088800000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ false
    have hv : Q7.OrbitH7.ext p d 41 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

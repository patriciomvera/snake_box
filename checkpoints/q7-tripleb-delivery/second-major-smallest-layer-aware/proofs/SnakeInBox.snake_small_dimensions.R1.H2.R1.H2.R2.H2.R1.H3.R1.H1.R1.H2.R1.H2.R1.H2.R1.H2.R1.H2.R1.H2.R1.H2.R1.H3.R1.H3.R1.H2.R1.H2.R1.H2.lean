import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xb6565234)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12163b272)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xeddd4254)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x15eeb656a)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xd5da4246)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13be70280)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x10960b264)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x16224447889) (leaf 0x2b5)) (leaf 0x7a0ec1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xc6d8623e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x130e5a27a)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xfcdf225c)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1736df2a0)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x12789e)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x149e8c516)) (leaf 0x1f63ac7186b))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x113e2026a)) (leaf 0x1a233448851)) (.fork (leaf 0x1b22644a889) (leaf 0x1ee35c5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 32 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(start h 2 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 55 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 43 7 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xbf57723a)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x128e4a276)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xf55e3258)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x168eca29a)) (leaf 0x1f63ac6d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xdc5b1360)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x142e7e4fa)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10de14426)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1aa2744a815) (leaf 0xee1cc33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xce595242)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x136e6627e)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x102dfe260)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1548f8)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xe6dc638a)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148860)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1422744d895) (leaf 0x1ba36c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 52 6 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 26 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 8 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xba56d236)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x125643274)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xf15db256)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x14c8e8)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xd95ab248)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x142854)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x133836)) (leaf 0x1a233c4784f)) (.fork (leaf 0x1a62cc49883) (leaf 0xda19426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xca58d240)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x133e604be)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xffdf825e)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x13623445883) (leaf 0x1528f4)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xe45c124e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14fe9828c)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x13683c)) (leaf 0x1b635c698c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x1ba354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xc357f23c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12ce52278)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xf95eb25a)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x14f86e)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0xdf5b736c)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x146685508)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x110e1a268)) (leaf 0x1a233c48851)) (.fork (leaf 0x1ae27c4b817) (leaf 0x17e2bc4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xd1d9c336)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x10415f) (leaf 0x140850)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x105e04262)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1887092ac)) (leaf 0x7e0ec0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe9dcc252)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x15aeae292)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x1388c0)) (leaf 0x1b235c63897)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(bitC h 46 0 1 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xb8569236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12363f272)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x12b826)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x161ebc576)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x124898)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13de74282)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10a60d264)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x16228448889) (leaf 0x2bd)) (leaf 0x1622bc1882f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xc8589310)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xba15429815) (leaf 0x132e5e27c)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xfedf625e)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x15226444809) (leaf 0x176ee65ca)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xe35bf24e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x14d69328a)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x114e2226a)) (leaf 0x1ae35469853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x17e2dc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(start h 6 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 56 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0xc157b2f4)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13c848)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xf75e725a)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x104a07) (leaf 0x14e8ec)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xdd5b3364)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x145683504)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1348b8)) (leaf 0x1c2344678c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x2023f44087d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x122894)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x137e6827e)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x103e00260)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x184f022aa)) (leaf 0xea1541a815)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe7dc838e)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x157ea8290)) (leaf 0x2023c4768e9))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x11b62f26e)) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1de3ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 47 7 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xbd5732e4)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x126e46274)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12c8a8)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x165ec4298)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xdb5af24a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x141e7c4f6)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x10ce12422)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x16a2744c895) (leaf 0xea1cc2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x121812)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x134e624c2)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1308b0)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x1538f6)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xe5dc4250)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1478de)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x11762744c)) (leaf 0x1ba35462855)) (.fork (leaf 0x1b627c4d893) (leaf 0x1ee39c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 51 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 12 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 41 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 26 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 37 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xc4d82302)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13d8ca)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xfb5ef3dc)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1706d929e)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe05b9370)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x148e8a512)) (leaf 0x1f63b4758ab))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x111e1c268)) (leaf 0x1c234466891)) (.fork (leaf 0x1722644b889) (leaf 0x1ba3544e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x123896)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13ae6e280)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x107607262)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x18bf102ae)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12a824)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x15deb4294)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11f637270)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14227c4d897) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 43 5 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 39 5 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 31 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x11b806)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12263d272)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xee5d53a8)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x1616bb296)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xd65a5348)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x141852)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x109e0c264)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x14224446889) (leaf 0x2b9)) (leaf 0xf61ac1d82b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xc758730c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x13e84c)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12f82e)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1518f2)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xe2dbe24e)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14c69128a)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x11462126a)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1b22844c889) (leaf 0x1f636c5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 32 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(start h 4 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 56 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 44 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xc05792f0)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x129e4c276)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x12d82a)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x1696cb594)) (leaf 0x2023f47a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xdcdb2362)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x144e82286)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10e615428)) (leaf 0x1a233c66891)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2023c440871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xcf597242)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13766727e)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1035ff260)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x181efc2a8)) (leaf 0x7a0d40e815)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe75c738c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x156ea6290)) (leaf 0x1de3ac678af))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13a26c4681d) (leaf 0x1f63cc6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 52 7 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x125e44274)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf25dd256)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x108177) (leaf 0x1656c3298)) (leaf 0x2023e4748b9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x12581a)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14167b284)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x10c611266)) (leaf 0x1be33c4784f)) (.fork (leaf 0x16a2744a893) (leaf 0xa213c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xcb58f240)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1346614c0)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1005f93f0)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x17aeee2a4)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x128820)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x150e9a28c)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x116e2626c)) (leaf 0x1b635c69893)) (.fork (leaf 0x1b62744d88b) (leaf 0x1ea3946a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 18 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 51 6 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xc3d802fe)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12de54278)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xfadee25c)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x16f6d729e)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xdfdb836e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1448d8)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x11161b268)) (leaf 0x1e2344668c9)) (.fork (leaf 0x13225c4a889) (leaf 0x1de33c5788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xd2d9e33a)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13a66d280)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x106605262)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x15787e)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xeadce252)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x14a864)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x11e635270)) (leaf 0x1ae34c63897)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 39 4 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xb956b236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13a8c4)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xf05d9256)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1626bd578)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xd85a9248)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13ee76282)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10ae0e264)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x63e)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x120890)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13365f4bc)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xff5f725e)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1776e75cc)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xe3dc024e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14685c)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x11562326a)) (leaf 0x1b635469893)) (.fork (leaf 0x17627c4e89b) (leaf 0x1ee39c5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(finish h)⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x11e88c)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xc214426849) (leaf 0x12be50278)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf85e925a)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x16c6d129c)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xdedb624c)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x145e84506)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x110619268)) (leaf 0x1a233c64851)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17a2b44e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xd159b244)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13866927e)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x131832)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x15687c)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1298a2)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1498e2)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x11c63126e)) (leaf 0x1b235c69897)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 53 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11d80a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13b8c6)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf45e1258)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x14d86a)) (leaf 0x1f63cc758db)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xdbdb035e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x14267d4f8)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x10d613424)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1aa2d44c895) (leaf 0xd219c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xcd593242)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13f8ce)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1025fd260)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x17e6f52a6)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xe65c5388)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x153ea028e)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x11862926c)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1f63ac6d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(prev h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 26 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 23 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 46 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x11f88e)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xe615429843) (leaf 0x12fe5827a)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xfbdf03de)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1508f0)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xe0dba372)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14968b514)) (leaf 0x1f63bc7586b))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1358ba)) (leaf 0x1e234466891)) (.fork (leaf 0x1422644a889) (leaf 0x17e2dc4f897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13b66f280)) (leaf 0x1ea3b472865))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1328b4)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x18ff1862e)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xecdd2254)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x15e6b5568)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x10114b) (leaf 0x139842)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x17e2844f81f) (leaf 0xb5563234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 43 6 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 39 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(bitC h 36 0 0 (by decide)),(pinD h 32 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xb6d66234)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x121e3c272)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xee5d5254)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14b866)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xd5da4346)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13be704de)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10960b414)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x2b7)) (leaf 0x7e0ec1782b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xc758723e)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x10c153) (leaf 0x13165b27a)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xfcdf23e2)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x13224444809) (leaf 0x173ee02a0)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xe25bd24e)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x14585a)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x113e2043e)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1722844c889) (leaf 0x14227c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 32 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(start h 3 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(bitC h 40 0 5 (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 55 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xbfd782ee)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12964b276)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xf5de4258)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x1696cb29a)) (leaf 0x2023f47d8bd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xdcdb224a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x143856)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x10e615266)) (leaf 0x1a233c668c9)) (.fork (leaf 0x16e27c4c897) (leaf 0xf61cc35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xced96242)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x136e664ca)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x102dfe3fa)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1816fb2a8)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xe75c7250)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1488e0)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1378be)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1be36c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 52 7 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xbbd702de)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x125643484)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf1ddc256)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x164ec2298)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xd9dac248)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1428d4)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1338b6)) (leaf 0x19e31c4784f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xde19c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xcad8e240)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13466127c)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xffdf83ee)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x17a6ed2a4)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xe45c1380)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x15069928c)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1368bc)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1b62744d893) (leaf 0x1da394668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 51 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xc357f2fc)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xc214426811) (leaf 0x12d653278)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12e8ac)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x14f8ee)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xdfdb824c)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x144858)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x110e1a432)) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1be33c4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xd259d338)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1408d0)) (leaf 0x1ea3b4748e5))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x105e04406)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x188f0a2ac)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xea5cd252)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x15b6af292)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11de34270)) (leaf 0x1be35c698c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a844)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x12b8a6)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1626bd296)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd7da8248)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13e675282)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10a60d418)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x2bf)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x120810)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x13365f27c)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xfedf63ea)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1776e72a2)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x14d693524)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x114e22442)) (leaf 0x1b6354698c3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1de39c578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(start h 7 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 56 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x11e80c)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13c8c8)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf7de825a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x16bed029c)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12681c)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x145e84286)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10fe18268)) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2023fc4087f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0xd0d9a244)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x137e684ce)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x103e003fe)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x1857032aa)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x129822)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x149862)) (leaf 0x2023c4748d1))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x11be3026e)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 53 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xbdd742e6)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13b846)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf3de0258)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x165ec4586)) (leaf 0x1fe3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xdbdb024a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14267d284)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10d613266)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1aa2744c895) (leaf 0x20238440861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x121892)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13f84e)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x101dfc260)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x17def42a6)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xe65c5250)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x10c16f) (leaf 0x15369f28e)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1a233c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(prev h 51 7 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 26 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11f80e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12f65727a)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xfbdf025c)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x150870)) (leaf 0x6d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xe0dba24c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x14968b288)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x111e1c436)) (leaf 0x1c234466851)) (.fork (leaf 0x1b22644b889) (leaf 0x1ea3545a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xd45a1246)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13ae6e4da)) (leaf 0x1d239462865))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x10760740c)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x18c7112ae)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12a8a4)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x15e6b5294)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x11fe38270)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x14227c4781f) (leaf 0xb4d62234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xb7d68236)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x122e3e272)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xeedd63aa)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x161ebc296)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x124818)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1418d2)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x109e0c416)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x2bb)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xc7d8830e)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xb215429845) (leaf 0x13e8cc)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xfe5f525e)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x19224444809) (leaf 0x176ee62a2)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xe2dbe37a)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x14ce9228a)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x114621440)) (leaf 0x1ae35469893)) (.fork (leaf 0x1b22e44c889) (leaf 0x1ea3945a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(start h 5 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 56 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0xc0d7a2f2)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12a64d276)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x12d8aa)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x102a03) (leaf 0x14e86c)) (leaf 0x2023f460881)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xdd5b324a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x145683286)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x134838)) (leaf 0x1a233c66851)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2023e440879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x122814)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1376674cc)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1035ff3fc)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x15587a)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe7dc8250)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1576a7290)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11ae2e26e)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x17a2844e81d) (leaf 0x1d239c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 47 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xbcd722e2)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x126645274)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12c828)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x1656c3584)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x12589a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x141e7c284)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x10ce12266)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1a233c2884f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xcbd9031e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x134e6227c)) (leaf 0x2023846f8d1))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x130830)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x153876)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1288a0)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x10716f) (leaf 0x14785e)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x11762726c)) (leaf 0x1b635c69853)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1be35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(prev h 51 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 26 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 37 7 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xc4581300)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe214426811) (leaf 0x13d84a)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xfb5ef25c)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x16fed829e)) (leaf 0x6704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe05b924c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x148e8a288)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11161b434)) (leaf 0x1a233464851)) (.fork (leaf 0x1422644b889) (leaf 0x17a2d44e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x123816)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13a66d4d8)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x106e06262)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1578fe)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xeb5cf252)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14a8e4)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11ee36270)) (leaf 0x1be35c63897)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 39 4 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xb9d6c236)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x124e42274)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xf0dda256)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14c868)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xd8daa248)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13f677282)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x16625c49883) (leaf 0xba15426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xc9d8c240)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x133e6027c)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xff5f73ec)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x152874)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1468dc)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x115623444)) (leaf 0x1b635469853)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xc2d7e23c)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xe214426849) (leaf 0x12c651278)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf8dea25a)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x16ced229c)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xdf5b724c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x146685286)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x110619430)) (leaf 0x1c234467891)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1ba3344e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xd1d9c244)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x1386694d0)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x105603262)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x1568fc)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe95cb252)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x15a6ad292)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x138840)) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 53 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11d88a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x128649276)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xf4de2258)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x1686c929a)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xdc5b124a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x142e7e284)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x10de14266)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1aa2d44e895) (leaf 0xea1cc32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xcdd94242)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13666527e)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1025fd3f8)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x154878)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xe6dc6250)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1546a128e)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x118e2a26c)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1b235c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 19 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 52 5 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 26 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 46 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xc658523e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13065927a)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xfc5f13e0)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x172ede2a0)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x12781e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x149e8c288)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x11361f26a)) (leaf 0x1e234466851)) (.fork (leaf 0x1722644a889) (leaf 0x1be35c4f897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xd55a3246)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13b66f4dc)) (leaf 0x1da39462865))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x108e0a264)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x14224447889) (leaf 0x2b3)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xed5d3254)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x15eeb6294)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x10314b) (leaf 0x1398c2)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13e26c4b88f) (leaf 0xb5d64234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 43 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 39 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(start h 1 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(bitC h 36 0 1 (by decide)),(pinD h 32 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19bc330873f0e7a0bdc1724d378c8619243a54d3586221c4c3994d318c1234c2699cc690bc234c63068c8a9a5f12743e584969a5b02f405f8c889a571c1437982ea9a5317142e38c869a4f1ccc0b2877f02c534962ce873698d31ce42ee8c690bc1348e11f823d1909348610d82211911347e5be8b8c99ab33545044d1d99aa281a68dccd51409346666a8a029a2f33545004cbb9976248a68accbb1241344e65d891e9a2332ec48e4d0f9976246a65accb51229343665a89129a1732d44884d09996a243a683ccb5121932e665c88f69a0b32e447a4d03997223ca680ccb911e133fe65c88ee99fb333c4734cfb996e224267cccb7111d33de65b888c99eb32dc4454cf3998621ba65eccbd10bd33c665e885c997f32fc4284cb3997e213a664c841199232cc4194cef999220ba676c72d00e133ae394806899d318dc39d4ce783ba14d439e4ce58a8a1a42671c49d0f6a126a670c4490935337e21284270e95337639e852b0d461a1266dc52b0d46157266cc0b50e61335e50d8547143933564fe8c9313fd334e26a84d709b2136c64585b90b7a1d2a668c7330372114c2654caf80b201525d8c73504062ec41054ca990ce21a4655c3a100ce1ce265cc8eb192223b265ac90908aa242a658c8f90efa23ea656c92501f2249a65dc91719322462666c8d711aa1dd44554cc7917e029c4604ccf999e234445f88c11982333c6628cb711a2331c44088911146333c65b8cc311a2331c46988b7117222ac44f888f199a21fa660c8950ee6225a663c8c1117e21dc3b58878999f333c6638cb7112633144428cc110ea32f44328cbb195a32c465a8cb9195632a45c58b890fe932a66548802995732ac4084cb99972206a65accb5105132c66588838995b32b44244cbb9976215a663ccb7198a330c65e8cbf114e22a444a889711222204441887710f221c442f8851198e32cc6578831106620b44108c19103d331e420883b107a02ac6634ccf996e331466188bb117a22ac66588a31122220c666c86f10ce1d9c4344ccb915622543b788969993332440e8c8d103d33266578820998f0ffc3984cb7910e325c4444cc5998633044394cc39986331465b8cb3195e210c422883d106220cc4168821182e207a662ccbf10a5330e65e88609983330465f8cbb10a9330665e8862997f212c64a884c997b2164647885a997732b465b8846995b32c46568836996332d46588826996b32e465a8818997332e465d8b89170e1fca65dcca9100132e6655880e996f32b46598834995b32c46568824996332d46588816996b32d465b8b87170a1fc265bcca90ffd32d6655880c996732b46578822995b32c46568814996332c46598b8517061fba659cca90ff932c6655880a995f32b44098caf19622e045bf87ea996332a43fc4caf9956201a656ccad195e2e0c5c087ec995f32a43fd4cad901232ae396880499531ca43fb4ca780121eac0054ca580121ea40054ca380121e9c0054ca180121e940054c9f80121e6c0054c9d80121e340054c9b800a1d6c0034c99800a1d640034c97800a1d5c0034c95800a1d540034c9380021d4c0014c9180021d440014c8f80021d3c0014c8d80021d340014c8b8e5e1cac3a34c898e5a1ca43a24c878e561cbc3a14c858e521cb43a04c8380161c9c0044c818e4a002a63fc723001531f638a800a98f71bb40054c798dd6002a63bc6e9001531d632c800a98e7195c0054c718ab6001a637c559000d31b62ab800698d715540034c698aa6001a633c551000d31962a7800698c715340034c618a96001a62fc549000d317628e800298b7146c0014c598a32002a62bc5170015315628a800a98a7144c0054c5188be001a627c45d000d313622d8006989711640034c4988ae001a623c439000531161e3800698870f140034c418786001a61fc3c1000d30f61df800698770ef40034c398776001a61bc3b9000d30d61db800698670ed40034c318722000a617c38f000530b61c6800698570e2c0034c298712001a613c387000d30961c2800698470e0c0034c218702001a60fc37f000d30761aa800298370d4c0014c1986a2000a60bc34f00053056003834d0009304e003834b0009304600383490009303e00383470009303600383450009302e00383430009302600183410001301e001833f00013016001833d0001300e001833b00013006001833900012ffe001833700012ff619a800897f70ccc0044bf9866200225fbc32f00112fd6196800897e70c640044bf1862e00225f7c2df00112fb616e800897d707c40024be983de00125f3c1ed00092f960f5800497c707a40024be1839200025efc1c700012f760e2800097b7070c0004bd9838200025ebc1bf00112f560de800897a703ac0024bd181d200125e7c0e700092f3607280049797038c0024bc981c200125e3c0df00092f160408004978701fc0024bc180fa00125dfc07b00092ef603c8004977701dc0024bb980ea00125dbc05300012ed602880009767013c0004bb1809600125d7c04900092eb60158000975700a40004ba9804e00025d3c02500012e960028023000d2e8e0028021000d2e86002801f000d2e7e002801d000d2e76002801b000d2e6e0028019000d2e66000801700052e5e000801500052e56000801300052e4e000801100052e46000800f00052e3e000800d0005) (q (ReplayFast.packedGroup 6 0x82439a4e7d840a1cd273dc6850e7939e6343873c9cef1a2439e4e758b0a1cd2739c5890e6939c610c87369cdf084439b4e6d81661cc2735c2e50e7d39a620787309ccf323c1c94e6588261cc2731c4090e61330620887309c57102c3984e59881a1cc2681cd031cb2237c66688d511ae238420f8731118223144578e2b112a024c44b4cbd912a225c1ef873a9cb3396465e88c1117e330465e88bf1cb2398c71588b1113233d470e8ca919e232cc7138cef10561d7c4164cc1915622bc6608e2a9cc7225404488969b6f2acc6db8ab499d732ac6754e6192ae12a44ac4e5f816e1cc2670c4a119c137f66978dfd094a322a72ec61d0c3e1d2a713ce27107d32f665e88c89ad335a45aa4e5b9ad22d4a72cccbd119532a6654886a9c3b387443d4e578b0e1cd272acb310dc62cca5e9c0d517a6051a729ca71044629ca728c9a709ba26a2727cab30c1e2ad2726c9a709c226a2725ce2d0c9a101c0594e49896e04dc6458e4799363222722c9e31c5a2782721c9b5136e269c4d4899b0f16264a720ca710b4e29ca71fc4c90e6538f610387349c771cd4105875d040d38e639e81d906020a4271bc60b0c0e1d2a71ac73d03b20bdc1484e3381ee06540c54e318ade0d842c24e2f88ce11a46434e2d836206e4399850f0e6133260cd818499fb066c0c24cc7875e1022665c453092532de07b8184998b1b846a04cc384b6183c39c4ccf842a1cda67ccc8d06ad33ee237846b190d32e639a85630d9e163265ac7330896135c2664cbb8b9a172c6434cb194e208ac5394e299c5232c465d8cb51a0a241c65c8cfb19f2333c6618cc5196e239c46a88e9112a332c663889711ae0f844344cc790de220c6638897112a235c46a887710f2028c1fc8730998f224443f888f114a22dc66388cc99f333e444f8cfd199a22ca67dccfd199a33ec45b88cf199e23a2658ccad126138a64a189411c5232c44994e299a0a240c6868d15197f32b44974d059a0a32fc65e88cf1c5233ec45c4cbf91ca32f446488bf1182238c46b877711a932f671488b51166332c715ccf7113538a667b8cf9114133de67b8e291c5632f465f8e27199138ae654886c9c53387443e4e279c4e1cc441e837b1075389e41d8dbf107932764f78c9d13e138965148c9b145533ce39d8a370afe28e26f6c73b15b2193456b4df79bee37b439e8b290db22c9a6fbc735164e0b1c5944ded964e370c5944d699ad22d446f68b4e9ad31cf46b48b511bee2d3a6b4cd690e7d388e5b68ca516dd329e5ba8ca716ed33ee67c88a519f63874662888099f333e47118ca919e5388e70e887e9c4305ac0a280610c6a1ce270fc15f0e65387643b8d5110f1386e46a88d7086610b46454e19992e322270bc449093138562d485af1915384e36886c49c230f2c1ae83569c1f11546a884c702bd38362b186cf0d89382e11c85a70e6938266a08c869c0f125c6fe8c2d1915381639e86850faa1a1a701c7311872310c2054e018bb61ce26ffc1390e9137f62498c49092d37ee11d8231191137e60b287329bef0bec6facded0e7937ce174873e9aab1cdc6908c89007e35526f8c6630cca321a6f7c5cf0e7537b637882ff0e7d37ae398840d186a2fa620c8c8a97631cd41058bb10e7a0a641488be9179a32226f4c5450c05379e3b481469bcb05a406981489bc715cc2bc8c869bc30a841518c889bbf022c0468c849bbb0a1c1428c849bb716dc2e08c8a97e7326c5f98bf103e5376639c85e10faa178a61ac731081a30d42044dd79a4208126eac5dd0e71374e340873c9ab7180c6ad85f89ba305ac6444dcf885e10c43a54dcd8d4a1a8434f86a3191610a4215874a9b972c3c3538b109b931cec3e286289b8f12c43a54dc582861d940a34dc385861b5c39a4dc1836603bc0c64dbf808e0df439b4dbd886a10dc3a54dbb8ace321a6b4cb4f16a235a437a87389b73126c3d884989b6f186c30a8c8a9b6b1aa4357874a9b6719ac3348c869b63084c39b4daf92ba25c26d6c9a702de26a26d5c6030f7e17f26d4c0b90e61369e2f287389b4b09e46ab4d598a8a1b9c6ac4da38c061f043004da18e6206cc05d4d9f889e1a426cecb3b19422cf26bfc73b0c7235fa6adcc391ab5366e2b086289b332c3c58886b50d6e322a6cbc0bb0e61365664585290bc9364e3258d3a9b23141c2858cd89b1f09d439e4d8d88ca1b126a8cd5107621cc26c5ca8f153d36265708c9f15c535f65ad8d7c9b0f1cc40d980b49b0b1e641754d8389a21cca6c0c27905c935fe39d83cf0ac21f943144d659aca2d926becd6516c535ee350869f0e9535e62b585849ae309d46b84d77881e1ec42084d7583be14cc39e4d7385fa0ba26b8c73f061e355a6b1c70f1ac535be251849a9adb299453c4d6b961e0a945884d69969e0c0c5a84d678c2e1d2a6b2cb5f19462d826b0cd610e61358e22984c89ac310243e1840a9abf0f4c1f64d5d9886322a6abcd570e7d356e6388c8a9ab31cdc2cc87db0b2d34ce69987389aaf0be41754d558e6e354c3c982129aa7085c39b4d5180de0ecc3994d4f836606326a6c2e70e7d352e291858499db1ccc1d98cec9a9307e40fa8c849a8f1cf41488299179a0a846444d458bf2318c2ff4d43832e06226a0c44f092534fe648843f08ce10ea69ec5430bf134ee30087d90bfd34e62d285a31915317662e8c870ce2) (ReplayFast.packedGroup 6 0x32e639a8d39191614ac65c4f7b8e6219447bd4f7d9a62322c29c86029ef71cc41d783791cc53de61ca8e66989b374c6268e769eef060c3c081889eeb0d6c67c4c279cea309c7584d958e7234cc698839d1b293dce1b1841907e53dc66988c8b0a523ae27b7c73d0d9e19747a54f6d8e62105c1d28e689ed71cfc7b4c2fd1cd53d9e39c852f0e0637527b2c2c905613d8e31e8367073e13e41f64f6188e23322614c36d092e30a472c4df5860a37d27afc41707320fc27a5c73d1e923d2a7aecce703b61ce27adc44b1d953d6608b877b02353d5e1d1841708293d561af8cf89ea703cc6424f519d7a3aac6308e069e9f0d8467c4c41819a036c7534f4d8e720e5c3818f4c986f30dc6208e689e9b1ce42978f349e971cf473b8e790a5611146454edf8cbe3b7a7a4c6a30d4a322a76fc5271dbd3d1e39e80d70582076471c879d1d213d1639f82fd1be535ce6b9873e9e871cd40198f3c9e830a0c1408c849e7f04a40958c889e7b1cd40ec82c11d393cee0d080cd02293ce629f8ec29e6f3cdc31b82670e713cde31d873499cf339c29887349e6b1ce43188dd49e6716dc11187349e632a545544f2f952a2a92796ca7515113cae5258a609c4b292c5334c9d993a3892794c9ad13813b9e4d689c69ddf389c4cb4d199302265a68bc981133933fe67f8970995b32b44a74d13926e253a776ccad1291335e49b89489c8b33cc7228a7699e733cc66b8a6299e733cc7768d131a2e284a679ccf314993bb67768d191dde2762776ceeb1dda270a775cee91dd626ba774ce271dd22662713ce271dce260a713ccff1c4e25ca67fcd0719fe257a683ccad1a0e252a657cc8f172a348c6574cad9a1e32b449c4f2797222e3c64680411a9200b2792cc8f0116016402a4e49895e04cc7244f23837601ca6b4c1bb00d5388e16c82d69bef0ca41384cf7864e05fa686cd0d19ed387668688c51c3a37dc46e4d0f9a1a343c71188c69b3b36746b44ded9bda35a2779cded1de53c865868b1a9e3f2c2c58d4f1d961a2c6278dcb0b16313c665798b009e2f2bcc57f4f15959233c2789cab115813c465578ac09e1f2ac455f4f0d955e2afa785ca8f15413c265368a809e0f29bc5404f0594de2a0a781cd0114ad33564e68cd49e03273c66a4eff934a26e277ec9a313713bee4d289ba9df325e44c64d0592f6263a714ce2912d5340e714896899ef23146874d0d9a1a33dc44e4d0d913222c268fcb671a3d34565b38b6a9def3bdc4a94cbf9dee2542714cef71c522552688cd1112753bde77b8cbf1a2a34346818d0512093bde688893e9deb344449e4d1f96d2347a6b2cb5d1ac935a65a68d689de72d2c6b44e5b9692396a778cb471cb536765928d9c9bdb2c8c6ce4cef964233ba659cb1f196533c656a8cf099532b4c6544d8995a236246f68ada9b1336245724e4594be335e6798a489a0328646804d09942e3422685ca151a1538965088d1299e7345c6798e25141e335c50f4e259c4a28b2679ccf3147533564ef8cd49a3b277468e4d1b93b6346a64ec9d71a31345e7778d17193a275472289e4993b32744f94eef937e3bb64d58eeb932a3ba64bf8ee792de389e4ad8cff928e341e65689349a1f236c70e4cad9bee32b46878d0711fa236467f4cad995a24a26fbc8c31c4722644564cf5905a33d2653c82b19e9347e68f8ca71c462dca653cca716f5347e68f8df71c462dc26fbcca716f136766ce8b391bee2cba6cecd9d168533be6778b371bee2cb2677cd9d168132ce6598b351bee2caa659cd9d167d33c66788ded15bd33c66c48ae8995332a46f68adc995336245734d019a0232a466b8a269953389451a4d0199e6290a684cd091a02335c5124d019c4a28ca684ccf31481342e6858d0919ae288a684ce251461342e6798a3e9a27344c6858cd71441342e7128a2e9a2733cc51e4cd599aa344c72289ec9a2732744fd4d1d9a3a344c72289ea9a2732744fc4d1b9a36344c72289e89a2732744fb4d199a32344c72289e69a2732744fa4d119a22344c68189011a153446656892c9c3b38746888d091a0223fa70eccad125533d667a8e1d195233c46598cef1c4d3b9632a873104da194c39b4dd782121cd40858bcf1bad371e30586071b8e34c262cc7310a02103462c84949dc7323c03680549dc3065406b81469dbf324c2b885410a3d373607b8cc89c2f128470b4de5992209dc06780ca9bcf05a40698de71bc938466468e109b9f1a7c3508dcf1b993b7664880fd01b6032a6accd590e6d3b6e36586db0d8933460d68cd09db3065c0c64cdb9936336a76bc8d7083e235276ac1850f060622769c2e70e7d3b4664b80829d9f0bac39f4ecd85c61cfa765c4cf0e653b2626687329d8f132c3994ec5849a1ce2761cc930a3d3b06341873c9947328c38b4ebf9936157275ec5970e6d3296652832a9d77325c1e44eb98bc61ce275bc5df0e713ad664981ca9d67178439c4c9f993e196a758c58d0e693abe2c587349d5b167c39b4eab8b361cda754c2910e793a9e64880ca9d4b093c39c4ea384a21ce2750c2530e713a7e64c84609d3b080c39a4e9b991a00b274cc2010e693a5e314873a9d2b326c0f94e9385321cf2748c28f0e793a3e14a873c9d1b0a4c39e4e8b852e1cf2650cca105c13a2664a804c9d0f324421d4e8582c21cca741c1630e653a0610587349cff))) (q (ReplayFast.packedGroup 6 0x1e5c5394e0b9c1608a439b4dbb8ada36ea755c7370c9e0de4755507f8e62193c731507d82361d8408c4f79897a0eb47bc4ce58dbe3392733c3d3072a12f4733507b81e203d4642507982822efc0a350778e662644728899b136141d658a8ceea0e7193c3984feb9fd61ce26e8c1691ba1358e6b18732a0e317442ea8c869ccf17541d68e669c9b269c4d48e4d09d21d2a837c23d039e07d475a4e43936e390c4c8899a985b395c7ef8c2d191541b60c5876d030541ae7a486989aef35dc398506986ee118c833c35d19f141962318e10a0c7066c08b50618e6a38f43c78e7ca0bf3b946d8504f854e322435a904ea0bb09843a4505b9aea2bea82cc09f013a050282bc78f1d4541561cd8c8aa0a735442fc4ce78c8e17e27aecf5d19ce1cd2828c69b0f961a52827cc9519152ec639a873d03b22ec2826c5431d85412e0228730a0930334823c1a1028131b60688ea89bd3191c6f44c279d62309c6368c8a9fa714047e94f6585663d92822c95712b204cc09b8c8897d3105c5f44bc9822a2f2408b50438e6239643de8cc0a08305045e58144a07f0de472c4beb97d632226c0c73f05ee3602775c1d71d213d1606b803301ea045277ac73f1dea0a1c7a24ef58e7e0bf47674f459a463d127c6c13f02763aa270ec2fd1d89395664c8c8a9f5f339c7d78ec29fd31ce47f48eb6a02f405c72a8e1ca02f1cf472a8b091e42405c7c64f159caa3e326f6ce551bd9400e8018f14996739546594d89a006362267accf51de932767d68c9c9a173eb46854fa199ea3e8477589c69a133eb46844f039f5a3c0a65fccf5197d344667a8d10995b3e8467a8cac9def33d477b4cf399ea3eb47d08cf29ddf33d47d08eee9dd333d47d08ee89c8b3e8467a8fad1c8a2a22776cfa119ea3bb278ccfa119ea3bac4e04cff99ea3e8467f4d0799ea3e846834d0f99ea3e846874d0d99ea3e846864e2799ea3e84713899c9df3340c77c4d059a063412779ce551de5367672a8d9c99df39546774ca7994e3c6278bcca71e2d32a68018ca899e3400c5658cf0a07b329c5774d75994e2bc2673cce71aea1ce281dc0dd1d4d40e60d68ed8975f04545d78118a06f03f407f8c84a06b0f2c2378f54a067040c0828c84a06336b44da502f8d8e1b343a5502d8e62303c1b68deaa05715d439b50299d6e1f447594feb8c6a3faa813c73706f21b9c75e5025934e05ec4d45023874e17f2810c1971da9407e0788cc8a03b235c20f88d4a037040480cc1ab0315405e6e58b14a02b06b40438188a0273cdc74b5011843a087c3a4500f80c601946ea500d81ae4032619c3011865403601d82c10239402e52e873714fa29fc804ce5314ca2914527500794f229ec7298a451e55401617c8dc49c7f3b1c3e78e3e9f5f157c2b28c869c53158c3624d0399ea340c7148fcb128938a665f8e28994f2bac3368aec99eb23e406c88fa9f433e8467a8369194d3e8639a8ca7007a33d27d6cfad0e723e847d78734a0072b3c7ee8acc9ee33dc439c500187b20ea47334fb3810e06cc7d94e318e6a0d847188c671cad3ffe07b8ffd859a0ac27a7c3db06e63d3a7fdce6112653fe601782b701ae04527fbc447095e126a6e0c0871b813fd66438cfb07b60dcc67c4fd99fb21a627f9c3d907b6321a69fcc871b66114469f4c1798da31843014c199832305c7314c1f9cd2307c7314f7f98ca3dfa7b9c41906c63dcc7f8c7b707dd3fbe20d841d0e953fb639c8ce71fd70e7c6ea4fe98f72369a7f3c73119160dbc6f54f518e6e1b941bc8cfb1ea13f963988417074639a27dfc6cf1f7d3f8e2a2869c9b871b646e1873c98f31b6c63c869a9fc31cdc37283791d793f7e72b8c671ce93ad60f28eb49fbb3f7432082670e693f7631f87389fb71cc41d78d609fb331943484e03884610843a54c3b9876380a5e8cbd11911338e250844719c53f5e1128c889f3f06ac7cf4fd58942322a7cdc5f91f36180c61c8c8a9fa7128c24b4fd1875e17e270ecb091e423e34715cb15162e35ac5818b049867018c7dc4c3b987630cc7154ccd934e138c4d44d0d9a1a333470e4fcf94f23f365278a649f97255c09689589f233e4439b4fc9993e1d2a7e3cd311b5634ec29e83a519153f162248699189e126a7e1caf916093f062738c8a9f7f1cf46e18fb49f4f332c2298fa69f7b255c25b89589f7725f44c24fb981ae05027dbc9a709ce26a261ecc45187a3aca7dac0d71d1530fe6d38c3f1ba93ece0cd80ef030d3ec64ab84af12b13ebe5058d7514193eb65058ce714193eae3018c390bf13ea622986e119963e9e610849a9f4b13547d24c7f86f21cc26b4cd6905b5380e7018eb298ab315463f874a994304c46504fa589b61d2a7d1caab157530b66168c230939381e6078c0b1846381a7d0ca0b1eba28327cfc10103053e760f38eb49f371cdc29c860318da3ab27becf7d1a6217fa7ccc1ad03053df63e083a71ef93e5e36586d30e953e067c087369f2b1b846654f93960e2c527c8c5450dbe3ab27c7ccc319113e367798cef1aca3bc468a8d7d1a3d37060cd8dc09f1714fc29286631d853e2626c8c8a9f0f136475d4f85835a1cc27c1c98513353e067c087d71f0539ce39a83651ce53e0e39b83710dca3492739c6d51cae1f447394f818e6e0dc43728eaa9eff31c43004d5986f235626aec731075e17fc6a28d5d1cd1) (q (ReplayFast.packedGroup 6 0x1e5474c5183819e46061608114a2ff034488b517d8da244e28bdc52f227545e639a82c11d3145de06b9116a103296c8408a5ca2eb2d5c3888b58a2e72a1439d85d7150d34164b689771a09390e4d08e42a2e30fc43d783f4a2df05ec0bb8c88a2db1ce42e186351d6540c63998993133e40c2799ca711e6629ca8b5c0391cf944fe39f913f1d9945a601c822120c1459e24184891fb1459682d8b06a2c715c42bb8c869b1b1b546c65161835a382c0c44f5381f63d4a8afc465227130be29e8c2ea2bb18d42f3515b9e5232728abc73d03b2455a8acc1ad1c163dda8abc2f71d2541a61ea857720d145566308c6f20a1454e65e9045211242428a8c2f9028d453e0d680f70336021c190818e98e309e417c8fb498c7318c6389050a29b17f43f185fa9d87321c8388ec29a0f32f439888bf203a341a8a5cdd11bf1343e6878cbd912a225c65e80930e6131ae4c3899b2221317e62f8c6b20a145261bc86510b41451e32785a0a28b42f45344e018e7218f41cf8e00a287175c6c04fb58e7a0adc7da4c2f986230bc2fe51418ad215bc64350df81ae437a89fc79f1be544f6690817320213ade39c8e010fc23ada687cd0f1a1a4074460513b8e7218c46d34f4f8ada3d3a89cc7dd0d8944de370865d0d8944d634b87d90d3144ce06c80d71ba532de0ca8cb6a2630fcc1f8908d007a068c08a512f86ee44b61ea8f549bf729c46fd8a72a2573bdc4d889c49cab29c472a8a72a25306540c6512788a61a72775c1950e7a035c7708baf023241e45e78de11dd63222892c0cf1d51346e06e8de49def3bdc68d4c9d9dee327268ecef71a393c0677b8f0099ab3bdc66a4cf39dee33ca722cef71c89448e39e82f704ea3a4a6e1cdc3058e1cd2790c2650e71405e5818fad160e405c7908af91e2a2bdc6e58b14a24334d4672511f832e3bea88ec2f3194935fe39d864f1afd446e06b819500b60502850c6652141446639e80d505463a2a7ddc9b51c8639447dd51178602050284ec3712139445638783ad21b53e7e22484ab0935406e80d876d1f3d444e53885b114e544466d689b09ef73dec2838730a21f0bd4652510d8aee0ddc75e510b8d221f9c34951098e7618c42b08dc8a20f141c22984d2a1c32c3c58886b721c13f5e5388a7319623f5a882c087202a06243998e2d08a6126a881cc0f18263dc2880c73b0c62366a87fc371094a125a82ad0550e7143f664d8c8a9c3f01740504bc78e6606b47418bc71c3d43ee69890c3074e34ea87cc0870e6143de0b48146979b2f3474950f5834638b40c55055a0aa34ca665c3731995431639c8609218943ce7a490f18a7a1a6a877c19520f1366e39d86471b3543b60b681670e9143ae23881951df5376e5388ddb14e53e0671685031a85381e7038f80a0bb09a482e50e988a23a1a7c2cf851eed439e38e873ea1cb10a42178d989def274c0d189d0994f329c77b90e312993bde77b8964a1c7255c4ac878912894386587904f1621437e03181a1028143761d78c1e9eeb15b47ba4f698e7e348c7b44da59b4a1cfa86dc5f90fbe17ea768cc891ba201845decbbd17822ee476850d9a1263a9a86bc9331a2625844b18fcb128a335a86accfb0925434e1bc8ccaa1a3065c6ef81849acf18446b350cf8dc23f54232849ea19b051c83c8bcf1a4136fe1bd8dbf0e61432e22986e10d21432639883af2192373c6bd86452085432639884ff08363992863c063028143162968fe8a18734c4645853d0c0538466018e109997141c6654fdb8e6219447ed4e119c5e3842860c9a702ee26a277dc1850ee2062a77fceff1df6269c4d4899f13261e2c4c84d01832e063a76ec0d11db9342e39888bf197a34326baca7114e6394c2df87349d831cf46bd874b0df23b02678ccf11ae93c5e6788f169a37346c6854cbf997e2592653cef712cd35d66ba8ca69f5b35d457e4d099a123eb46808a58a17f342452a50bd9a12294a85dc09307a21cc285cc09307be1cc2852cdf121493ad65cb8eb4a16f065c0c45087980e421a7a7c4631e9d40b6606902ca01b06848064f8b8ad23e2a7b0c46d1ec131060768c40995f2e3c65750358ade40d269fcc091a7d41be140906ea0cb0dcc8324e558b5a37ec2d88e54a09f0aa48275029a0521ce276fc5cb1dbd344e67a8d12a16b35ec6e784f707e142ce71681ad1c7f38fc39950b18afa15ec6434e6da1261c7439f4da98e6236a43b88e6ca15f1b547ef50ad857a0aec3a450ab8e7e0c847354eaf86c63aba654cac7195142a633686671cd53a6e0218e9aa14f06640c88748a14b321c67d844d0976428275acf411d69428e39a86d506ce39d2850c4411d0d40d61b99034a13f3f646455087980617142a190869ea31cdc7f0853f1ea142762528498a13714f47d48c8aa13338b47bb5097832e051284acd3f190d424e13d827d190934fe6028c01097634fa705c08f01223212801d0031e2d42168428e0b0e9142466838cff1b5e3f2c4a2508f85724044830508ba116393c39c4bbb819a348a72fc7311cbe1d8c6cb4bb997722eec0a24d89956e40f681e8ac51b11361e39880451b0d2f065e08bc502892ef65de8bc3028942361f887ad07e53f562528fd4a1172acc12e8ab4a113235c46a80c7203a1cc2705ca711c1629ca843cdf10a4e3b0a842ca7314e2089c11a90838e6e390439a508194e2) (ReplayFast.packedGroup 6 0x39367ec9135148e24cc6888ca71a0a46944558d0f21ae468c4c58eff19aa3c0c52e87350e6e394c7848cd72486261c72189c91a3a42f45348a7d23423c2c7868b450e7e1ccc4c89187138a3bdc7e791a7153a2aac55d8ca919e245d481e8ab7154e2a648f58c9d1c9a1ccc71f84fd1af6480a726c97d240634648ca8e1b1c9949f67278ac3163a2d148ba903d156e2a9c54b8a910e7618d493986490c861cd438c927ca4ff45d481e8ab7154e2a5c54c8a9123d6327493e91cb92fa36b48e5527d8c6a1cfc1cf90b50e7a0b0493e515d8736457293ece6d05ee38d4735927b819e348a93cd1ab0e61306e71690b3075a306a7f9c73b0c963fcc93952778e6e15d48c650878af6421a939d2730e7549d638785430cd2432a939c7dd1d2d49c61d58d769d7f14f42968ebea31b1cdc2a2918ca4df1ccc38783af0a0e114c71f51aba3561cea936d0d7234549ae53d91a6a307066c0789182a4bb49744d84d0b9a16343c7d988aa9fc31cdc3278fe09ccb0db4732526991ae032446a5267a0f63bea932c73d1d261dec7464f2781223c9a931c1b3031d306e6438c1b21a94986716849aa4bf32647eb525d9ca2264a92dc6cf24b3197489c5153a2a6327270ccb0f1622366415482a71c31495e3679136a1b3033c86c4c6f8a7631bc34d5255a0f60612929c6a30a761a6a928d02d1915493e0198e3ca223444439951af898613147594fad9f5a2c1a8a9ce5b1e513a3e747879f1d21490e4558933248636bc64d9152a3d7291c39a873714ba394c8f5511394e229cc88991aea0870dbc821524d8d563fba612cc2507d9492e6858d0f1b8222aa924cddf199144a60d6912898cb461c6d689b0a30300ec8c04c6f98de3192923c9c91a3930ee3118c3aa33b0c8c77d4de184ea37848ce515181ae4542922c961234548c69188e9ca48722ac4998daf197a3ec470d524181e2346a91fc73d04ea47ba81dc0cd207548f67248958a4770b048ce5001872e400291cca79234d48de01d9062a46b0174690523389ce3b1a918c20f1d31337e66f8f48a45f08b4876522d8afe1cea915d213043638f2800c4bd200140e604390389d2b086c74a51fda3fa2c42914c6c71fdd489e22586a5088a135c74f5225827a37ca911c1430ef20512910c0cd20f935f66d789869bab19fc33e8dd49cb736bc68c4cb39966396c6be521f94a22992704ccfb1c11487681e8a4f156e299490dcaa7243329e48d38a96a42f29c41128a72a00f401c8d352159f4e427a83ec19501de41f2726c9331e523c64726895709722562909c95712b2411464b91c4a4233d148495187930e461a7a2c1951e89461e4c890771336461a907caa71b1148364e28ef6a41736bc4c3899aa41337440a55205a40a1cd2903cfcf234d481674087611cfd480e39e82f901ae0b048498ea8a13f3f1484f52018cda19748ffc73d058247ba7c9cf1b20b63e4c78a51fd854e0aa464451fb86c6395a8fccb0f0d4e2c428fbc44b0d6e1a4a8fac7070d35372632385751b913dd61b58f7498db1cf417c8c6ca3e71c0437d874aa3b30db41ff840123b147c67298a44a3df463c39e4d958f7636528f6c2ef1d9d47ae7959172a3d3148c82651e78a7a190c6da8692a3cb1c3c84d90caa3c712ec25e8c86a3c3302c69883a51b2546666f19198a3b714f48ed51df99362fa28b3d1671fa93a1e2268e86a3bb3384645836d1bf9476e35a8692a3b334c469d4dab8a7a36aa811c60d2045475e22486b72269475627e85091f2d429e10e90a6a3a71ad475f51cfa39e1cec155871f196d47461eb83cf1f321cc28e7c2ab2326473c3b88e32a39f1cec8d587309a4b251469251cd8c9e3a5a612cc2507e1472e68c8f289f9f297439b8735148e394c7e750a188d6113485051c98a8a4642692ceed1a493766698839b1bb1471e852837721a93ce62938f389ecf0e7c7b34d259b5e3fec65e500794ba1cdc5288a65200d41567b68c8a9fcf3f947f350c5a18a4152632cc651a49471625784b71915470e4d3916f135147065f4902d06da1efc73251bf8e1e33928dec4fb09ee1d2a846d08d07e60da408a51bb8326069c0c551b98ad611bc89751b78d5a1acc3a5519ba336321a8dac3d506be0fb27bcc3d31ef1349639b8d250f663ab27aac3751ea946ce2938feaa3631ad464551af8b5a322a8d6c73b0b86191c74b50db8a8a19441d7870f21b53bc67788d7ca3571f748d4c6350b864242796c73f05da0c247675091879e405e3258e96a2a725b48a95175a2ea405a65ec96d197a424278ad1751e2945ce8b98f2c9f4332f44b68fa09e1745cc7854d8ba2e6362a656ccbd19593bbe65e896d1ddd3ba665e896d1dd13bb665e8eec9e3332f44b68f1899ff32f44b68cfe9a1b32f46864daf92da36ba713c96d197a389a77cc96d1df1340e4b68d0312f2263a6b2d1751ac935f68ba8d7ca34f45cc54551a592da25da8d1c96d12e946868b98a8ca33f00f423d81149ecf18f47b3519d81ae0be414d519b9b66114434851998e6e19441ba8ebca32f1c3c32e85450d35465622486a522693e2626b8f88a3271c7c39d4f2780663c9a753c0cf1d4d464638790caa31f035c17c8ea8a31b19447f04e458e3e1cea679c96d22e632f46798f2d210239128c5cdad13214626069907d179e051a8c3c9b312fa3462773cee71ded460e01d9182a30b)))) (q (q (ReplayFast.packedGroup 6 0x18c48bac64b24e5435e17b8d231cd53b26399845109763b22711c2f91a6b424c73551998e6e15148cc4bfb8e620ebc3878fe51cd2307c7a491350d36112c29e8be897db379c17e8ed099a303640a5515187a60f546434d538e6e348464481e11aa535a639d871d1ad1307660e8c869ad335a48d58731036603bc8a8918c98370e9c302515186461cfa8c6c195031547967e291e4a31f09ec39e4d699ad21c7439d4d699ad2066c8c7865d0e7a19a4335866d231a1cfc370873b0c623fcc398808722a2463c8c68d690e7e1b8460d83230e7d306e0cd866b0cd21cec3188ff30e62405439984530e1e021c80f8f6119923ddc07a8e2d183648c47d4927319a230546ca4cd18e66114c3878e3f09360e9c2fb8cd1191545468f782f922a22fb49328bf1064640546a18ecf17f634d47114d058b4a0dc42d04e239c460c4a881ccfb031a0eb48594e23862a388c16a4d959b2a440a6b4d18f0cba1cf4336873f0dc20c8c6b489bd126634446538d05234a22ac68790d72346262c77f8cd5128a335c8c6863d231e19ac3348ff31182490c4c38e4313923474684873b0dc21c6439f8323158645d432e8af70e7a19b45a28aa31606393c58e839f225e3f3c79690bb012244049398a5d2016190c1918fcf012242ec1cf87190e361afc2b5863d0cba1cf4336870f08a63de46d9835f225a46d47ba83f31b7e068c27b8efb23ce03c47c49231187a121c72582f924ca47dc35b85ef235e3a7a725cc8b1a6610b4695815d1c95402e4c98c6b138a3bdc85f8a691e0a402c8d08f0b1e1a400c8728f1b1e2a2c54583905b19522aec5558a9b153a2a448d382f724f648c476782c1057e03c45fa8a452376293c8428d6ca25f0e7c35f873f064615ac31e865d15ee19b45a28aa3137a2c0c7278b1d0e66461c3878f79138a36cc77b8c8d225e44b48da90bf14ba0dac0d18a691e0a402c8d08f0b1e1a400c6cc8f1b1e2a2c54583905b19522aec5558a9b1522408c8ce4d69832a47bc17c80d717da42a4767814120f22ed45fa824b05aa35a46754c3d9f12126c61e8c4f095a315471b8ca2987b3e246458d33074e13042694ca38df6328a811c0f11ed136665888d990d16408a918c65d0e7a0bdc69190a899a3313c3495175a3561cc27dcc2f91f7148ce1d39232a31f463439f86e10e7646ac1918731231e3f3c0d68091011e06540c5847124b645d489c504f99522c0c39e8af51b963e4a8a0d14123d2321a814d0931cd545d639e8dc32197424c8f750e5961e2c4435686b31a6e13dc8729170a4f71cfc17b8e6b24f63aa28c7d1ab0e620c8c39d87330e1e114c89a918f0e66114c89a870f21961cec2b591e923561cc438c83231ef233ec92d913922ea1b247bb873d073e1ccc229870f23561cc439d863d217602440479273212617dc2f78e3f09fa34dc37d86b320520bdc932518f832a467423880f524b644e439e8dc305f2035c8a8918f1d2241e484991d7209e023c1d384e719a23dda882cdaf1a2d49e668c92131b5d463639f873524021cfc8c684530e6649e40cd910506464052882d1ab0e61463639d86e1226a1cd493c803b03364634043910506461cfa882d0151ec23ddc3999139220a38b438791bf1b8631dc6278fa70e6e479487d9231074e33a41328cd1187a31f462b8c811a6d463639f86e1226a1cd493c803b0e62192c8f083230fba1c6c38c918d23b21cc485c808d011649cc901862b1e9235ec1b68c58a3b33d847bb91391c5a370c249849b2462313c8ec90129c9b41ec67e51e19822478293cc73f15461b8493c8e4d2396114c39983231f9d472e39d86e1154649e472691cb06461cfa8e5cfcf0e661c3c39f8fcf0e6644d48e58fcf0e661a442a18f7919f645d47bb51cb832a06140c484711c5a44e47d48fc5213e43ec1d386430c92334463e84df09ce40bc8a8873ca2eb1a4471690b31f523f141d385f721853f3e0d68f769e533bbc6d68f289c9b291c4de89331a22329c68291a51156343c86b91a313163bfc66a8f03128a335c39a873f1c9e42ec048808f0e762b0c8d58635118249cc9218647130e1cdc52e8e431ca627247848d1d217a29a453e91a11e163c34726845508a61ccc4c98c6b138a3bdc7e791a7153a2aac55d8ca919e20c8c39d863524e6191c5618b45137a393c58e9175207a2adc5538a9923d632748e58e4f15862c745a29175207a2adc5538a9715221cec39f8b0324fa2c4478d8f15162a2c1c82d8af51cda0bdc7358d2301e24362726ce4f148e26f44998d11194e34148d288ab1a1e435c8d1898b1dfe3354781873b217618d4939864714ba1cd439b8e531e12251466b91ab1182490c4c38e431392347485e8a6914fa46847858f0d0c92190c561808f01222d1439f8b1d226a39343878733132631ac4e28ef71f9e469c54e8aab157632a467883230e3249fa726d1351c9e291c4de89331a22329c68291a51156343c86b91a313163bfc66a8f030e7642ec31a92730c8e297439a87371ca63c244a28cd72356230492189871c86272468e90bd14d229f48d08f0b1e1a19243218ac3011e02445a2873f163a1a442fb85ef06461c6472692810e761c6439f9135217618d493986490c86023c0488735032a46749018471232a35ec89c84fd0cea19cc8ae91e4a503264c63589c51dee3f3c8d38a9d15562aec6548cf124fd) (q (ReplayFast.packedGroup 6 0x4a5493652c9973e2e6c82252c7974a2e8482252c588ca384a79dc03b1e7542361f881a3211944ee89d873897a33a2c5e88118a5873d24645853d20a138e639e80d7058238e2842d0850e6947ee8fd87389fa31c3c7e852c18dee1bf43a54be397c6333a95fc05b028130766238c1c9f1f2ad48458f8ea57b411491752bb8be617d466050f39826303c37090f299731cc45f48c8b074a3302768c19522d23b425e8cbaf17a147ee0e78ec49a731cd469c856323f632e28ccc7370dbe466295cc6cf00761cd28a5d14b0e654ade69092a12447018491152b59dee2af2959c1951bcd431e0cb82fd218d4ac6191871d1cd5367e33586e11b3d4abe30986190e95497632e925ca09b149482652ad8c723dca8a4c6e722914aae7278a929b2f1b9c8854d478e7a32240eb8d469c4f389c9064da38c8e368a829d0531b2d34f63258d3c97df2fbc3a450ed82d205ac876822f046e32225e2c061178a488a954c10d20c1334e0d090c69d6f484c7945125a24a1cf272ece5d1d6d44f689e873e9af31cd429787350d9e35e27d2cfa50b66334a8e1c1a303360fb2632c47124bb1b8489c4bbf9bbe3dda82bc4bb1d0d3a6e81b8e9a978b1ce45e29057177d3eee4c2903113423eea68ac19b1a29472e37391ca9d4b1cdc32385750a8a3af25dfcbc5177e3a928bec0f922f945d61e791749c4f343c67a894d248a261c713925d18c932c639f82f904ea39aa884d1090e753abe2d28eae9e33264c78c51b7a36e2c3a90bc057208d3d3639c85cd1e994576325915c9dcf1c7439f4ff983423fe28c5c73f06423daa7d0c197202931966878cf5129a491466b8daf18ca25f47748fa123163b9a7ffc2b91ffd3e967d285b519a544f61878d4c977b03541518e8c9b8b37145de504781ae411a8a0ccab1d7134a66949140979b2f3475451098b86442291ac0d524693afe6c58f0c9fdf1c1c7f74e838e660c240b68e82a543086c11092a09abb307c6ae4c1b8e1e34c460d8ebea5434a8489e50e5a472439490b8cb12386456a93ec65f24f94a9e31a90c49b5734c46d58c8a977b37445de8c88a54b2f64642521ba07a486c55b52a39aa232ba950c17902ea322294fc3af1a6214f43878604977b01745de529d8a8e333a94dcc4b18a23b1a94cc3ab0bf1337e34f86a119bd4a5e2a38545199d4a566898e612489340619080871a0137160b480d51b89340608081b31a01327664e9120a2df26c468e50fd89c643f48b750cba1961cf2949c69b0f9a1a5a700c7df1c014a4653e91a0a51f456c728922e9ddf48bc777928e9c833904523528f9ca2456a946c52f23dd4a2e297858ea513023c7bb52879f6e409491e52859fae325c6ed524f8e6a07e4927528385f239aa8aec3af0bfd4a0601d80f11e7549fe69884b51c6d43661529122a0ff065477d4c7f98fe41fa7bdd0b9010e3dea8e0ce2d1c65356639b86511ab1409e39b85450ca2409a6d3c379186930fe61f8c271b4d303660691c0999b42fc534525fa4be376a6c1c7c11b053e9e2298fa709363204645524393221ccc4be8945126622ac6878cd7248536f646b8dbd11a9413e801904ea487490c68c8ccca1cb297439b8a5121ca29945228e532471374e2208dd29cdb03dc65b8771231947361e791cca0e742e470590731d2d49f6293904c9a3f114c7ec4d659aca347a8e5c45317e931662248692a4c706547059262a3b31cc48ca864b226a47047b68f4897f71cc43258bfaa0ef41dc9064c81895612b43a54f0b8f4239aa666d15b199a409478588d711aa386c0648c9b23853ce63318f3898fb343466b4ca394fa4692797caa31e5d4066077901898ab3434675d1ab1181408e7a48fe29b330bf40318144a3db0c1c8f64fdb8e620de42838fda9adb03bc8c65109a2121cea842ca4521c94426323910897eb1c3c2a2910aa01f403c0a04e89807e3a22632c97d130a345c63251a7955a2aea78ac957026a2562872ce25247249ac7208a5d1e5548be4be8ee922b6462c78c513b8c6244ec3dd8eb8a1db43b4119922ea27b44f40b89010a35f1cf413a91fe9e1724cc8ad8f191f6e48f691e8956a07703c481d4d15a0f60632684c957238a256274fc4451d3d3d562b283cb1ea93b7613b8edc9e033c046844cd599aa3422781ccd51e0535966b28d14a34346847854db1a3422a728d2d1a1153532fe65f91a4994f329c8d24d1d939634728d1c963234549ee93d873ca1af435c39f4c6f98de1cda7fad0b11fe93ce62e28f389b93372439d5091a1221cea8e8d0b923a145a68b48734a33f0b1c8cf5121861e4482825c6470e6e3b94325904b1b61443688687369c232ffc7084eb597263ad27d7cc0718123eba8c3d22d03f540062e69000a14312ec85051a9a3521cea7b3cf670e7144b62b6912c98e331c439e525da4ba461a64ecc05180236ca635cc6b230d3c9e07a8f269e533ca464e51419b6645028fbd09321ad3a3e747873c9c971ccc25f83ad0a06358a61ec36d1cb1479e02b8140a3cb1c3c8f251b7a36e2c428b9cf2b22e62a6264fcdcf193e35ea7bac2f91cd535a66b4871f0e753b8e02d8ee29ef311448df4e0fa26a1a6c3888e0e9e333c6464e4df99d0637e422a9120a3fb47f4587500b93623b9a92ed25d18d548be9178dd09def2a8c5534ebf9a623d2475f8c8aa3831cc460791c09f433e8477b512f8e76) (ReplayFast.packedGroup 6 0x1cec23891391b861f7481381ad251241ec05680af01621c6c38c83cf267e35240e7918f193e1b3c6628c7725520de42a2914707e6088c01e906098ef1ccc8d5873920de073c370873b08e244e46e191750bae192c1e781a3089e331489a8c7717da068c2c1925b07e61cf465587b722ed2fb69548bed07e6379c5e3803d09ee1c448308d9f04463e725f6d06f039e068c8b492a91aa60fcc5d1803d17da418427b82231f3a367c38385eb1f91327e399873f03460c8c77d8fcf175203c48d58739246211c439d81ad25121b8489c8dc320f6073c8c792f70fba409c8378d49015a1c6c38c91750baa17443258ff5190e160c01e835922d24184111821b17da13dc64f913508aa452a62ac73524b61cf40e9918e993f327c6b38f48a31f1cfc39e909324f53e762f48f9d193e463a954d1690e6a068c65587b717da0bf410d92a9028133161fe83fb1989375e6eb8112a67f1ccc39f84ef06463e8297cc26525f14bae39d871d25d624cc99f933919ea343c4558d0d117e13d427c81a30e7e0c8c77d810f218e315439c533f8e764bac499847512b2491427a901d034603bc99f873f249633d499e92eb126613d499f873f03460c8c80c533d8e660ebc8ce933ca67f1c7439d533d917e389c65683e711554cee01a80a09f6703bc6a74e1f817a387a7abc5071ead3f8607b81849eaf0de43278f56a05740ac7f04c618e6e15d463052eba52a343c45583eb25d61cfc191873b252a343c45583eb23561ce497581a30e3e1cfc94a8d0f1156343445f8d111f6640544a2894d248a255c93790c7020e447a99cc9451cc24cb299bcfbb248d49560ca92549a9b170c2eb873905fa37cc3d18d4c9797034c5e581469a4b349468c51c5982a30448e253358a863b0a886c7370a8a1b9c88652afa55e2aca673c54519cd44760ce831b058a4472620c28318813c1e17c82751d9d3c167828f07210229a281fd03f0e613ad675a8f9d0cba46428a4c54522914cce39b864f0a82458c75e50d38dce434a998cd0f19ad30ae39e852b0d4639da888d11124193abe75785a506c630aa997d0711d59318639b8fe10dca3184755532d929a491273bce770e794146336827f20a14cae2808d6ea653069c0d78748a64f065c0c453258d2a1fa434950af8e6a0d9c8574e798c8e14fc2fc4ffd83ee3ff2628c73d088a314427684eb205e39e260ccc030e62141c7fa864b18314c8e29b85211d854c8631a91aca63f267c4da531d9ace3f528c2c6cf23094c6e2ea8cfa9efb191c7be4cc78e62141c66351018e7642e42e19100a633255c4ac84b309721d2a98bc65d0dc21a6298ac635073e0fda989ccbb24e5449e37091269907320c2108cdea6234c2c79d530f8c5e49ca61ec7311e92337c61e530d8d461a947f353098b864c2439c4cdb8a7a318c8aa8cda979f1c7c39d5185a572370c8c2873497972f2c5e78118a617370c15c9138a613174c2eb8f6aa60f1c7c39d4ead8e7618e46cd4c2398463ab2982c3af0c963512981cc8b1f120e9c26952fb8e7e3da417e80cd028d46168c292faa533175494c53018e7e0c3c6c24f2f990e36ec79752ff9566095c55a507d8922123c89a4ba1974a2e840698f3f20f94bf6095907c9e473c8c1214e7f843639fa97dcdc325723a7297cc73900c60bf48fd52f78dba1b1c89c4e7b8e6e29747eb8f089cef39dc3e38e7aa5eb141460652afa55e2ad2979c6e1232943de06a90f6a4230b043cf911b24212f865f08bab1909460606b9180a5e31c7c39d52ef98b211246cb8e929a9718f46a551438e7646a431c8739228642427fec2b51ff93cf639a826500763cf2976c2b505a20ac2975c73b0ba645d2974ce811fba1cd471e803d1c760fba973c7110e163b3a846cc13181e30543878daa9eb71ccc2718f5aa3bf477c6445131a262423439a52e5a0f22f4271ac2f71c6a0764353829a99f315f467c504f84fe413a615c7d31cad396661a8e591856322a73fc1d51cfd4b8e06882f920f139b61908e6ca5c31c44384913ea5bf322c7ea8c23093134be1b684a51a5d316635b8c58a5bb1cec3188ff2a3d319a48f452db9c5a06cc7d452d9812e025476252d78e223b3a96ac3a70c1a1812969cca7197e33d492589449d3702340188e9a9a7b0ebc3878d3c9c5f38bc6d99138a5a31cfc186873f063e3b3a967c4650dc244e439d4ca5833e329291bc0ef246d494e36f9252a59b36dc64a8f8e9b4734c429c85c31b45413e15c904e9e5f41c4826504f83ee3ff289ec73f05ee09d489e4e859aa20ebc74252b58dc23382664d07b19913c4e57a8aad1e264ad4827503da07a3cbc55c4c19875e306281ccfa10f0a40e279cc5731e713c2e39f8f0b1be54b2e04c88aa9873119492e4da58e223692946cf5d251930ce0d08c32977b1cf488c879117793dd67ba873e988b311461c8ec6a4db0be47704e278e620f3c3258d769da34acc7684cbf997e255c6538d1112661e1c4ac4df98e721724120526381de498a839d0730e75349e6938df89d372e4c74d4cff99fe389a872d0e50e6d388e711873ea3332ffc8cc4ecb84f219b43708d8ca2bf1b948af504d8cbe4132757ceaf0e6945d68ba873a98cb03dc6324bbd977a1cf28e6d1cd0e7547b68f6873ea3d317148f4517ba2f61ce26c2c73f1b0a3b326c1c7331b063b2a87ec4e721f93e3e7c78ab2a52b))) (q (ReplayFast.packedGroup 6 0x465e36f91969e271c3c1d68f12a20b44149ac532fa65e1cea9b4d26b152d2f1e4a68bc6a6cf1c7c39d535b93264d6c3994c4b8a8a1b7c34d8c4b19c94d0e9a09342a6cb2a4c6514ff9a47236c2799c7372472401c7998ff8a0531cfc17b90289d8b1ce413280591d89469666691a4a6c7293c9a4535b9afa4d6a9b0cd7d22094d7e12d9044a3631af489a4ff99c363bba9a4cc292691374e39e87030b9a32ec6f88dd2a24b09f48924ea18e72076417b8ea09d8b1ce40ec82f71d893d4e6428f531ff13bb64a291471dda46c276bd147128a22fc455901d1dda3b5a8a9c733132636b48a94dc585f237129aed3531b354696651900923494d6e4cd93599b5a44aa9abc30b060e1d229aac1d9041938760318e1ca6a7175c39d4ea58dbe3a929a8d29512fa3eea99dca4f2675379e6df8de69fa319447e8534f94a238927cdcf9b0e6d4d3615b91eea1073cdc74b4e7f9cfe1cd26fdcd191cb6422491e5113831a1e140c44ed78e6222fc76b91b09bb7376c88987351ca61cda7ebcfd71bf6420a9a5d291268e468299ccd0f267224ca911c16b2445451e4a29146a693328c8d29347a10229929a2ce9b190938ee39a821b1c75384e39a90111c7936ee39a8dbb1a96321a871c639212146c66be8ffb1a2531663498c592361343e68792452346438c9985173a2e62a9a766d13f1d9a1cf43368e12a68737d43778df29f37191c7cd53418e220c3c34d533d86120c34808524ba20a44ac906914b9b5a31aa7e4ced919ea22fc45581a11f653e7639888bf203a3bb25e3cfcb2489379e0228492a4ff182c640927e97db182c6405061a66640c2954c73f06424c02758c52f0c623ac263bc6470baa1812789c5d519cd31ae4c88e5a97d71cd41b386391cad3a3674587911d19455e8ab8bcd17d536be39989931b5a266c8b74d0d9a1a49148d190e318f9451e76c894d23464ce44998c7c9c03380439c4f679a2635f473089329c0314bc3818e011ecd4cde77c9336a0a7345c9998eff2062414a656ced91959469653f91a49b6329fc6d851a194fe4682782ca7d1b6142fe85f8f04985342fc53550bda17a3c1299dd0bd14d534764d98d1ca41b26cc9064cbf997e2622903ccbf1315340e65f8d02994f329c4c45333994e262a68bcca71a0532f665e8d169a3332f468c4d13997a261a687cd0f1a2533d66878cf49a1b34346894f1998223c62991d323190d346e83d8d1a9a9b353439f4c0998124cca7abc3cf1ead4c3e987873aa4b31b7c92c5321a6421cea73cc5d11cf13c1e783873e9a97352c39a4ea784fa3a9a6d1cc151b454b5e38492d69d3707e474d50e5a1ca481a6f2c0ed1bc948c65c99230a23b098c88e52998c964a628f4c56923d146666009198a4fb171493e504d8ace17448264f199faa110c23e52d38e3a1cea755c7370dca3aaa99bceff266d3f860cd8fe09a17342c4de92d3131633549238fa12529414e9238cd4a66f4cdc66a4e0d8dca3832708c5791c213b666868cf49c230dd47085327a64e1cea98fc733132636b498f53278e3e4c9a94ac7331322394498f4c21817a017c0505107875e1c3c8834e3b83ae38ea993d3271a22329c4de8f0325a6308494a873b1a1a22fc3908fa0a64f4c9c38f873a9aa3354420f8e26a5a7340c4c58efea64f4c9c67a8ca71a06066c49989bd1e06308477f898b26724064390873aa64f4c9c68688bf25a61c7c39d52d3a5a626f476c8f02a19f0db48674ed9810e30840d68ed8a64f343445f808701de251465f93270e3e1cea993c9bd1e0630840d693270e421cea610c9910e66340c77e8eff1ca225f44c4528f832a06126f2c0db1bc93ba6774928e9a833504227849b1842427a7cdcc231f3543fe37390ff19c2322a824c06305fa412266cccd91dca414a636c27d18d94a3e9478f1899a7334c0d080d3191234b499d4e47a11249a47238e1a97a32f445f38ea8a3f71cfc6918f6a987f40cc8364c83990635ea662ccc50e7d3af61d7864b0bf1308e6118ebc989b313461f4f2ba1720f5c0c14dc98b863722935d23924d6420479552f9a5f21ce2790cf2123f53f163988fc51852322a66bc73107b20ea463f517d8e62192c66352318e7a2e5c0e89202a61f190c987518f8cba384a685cca7197e33d46858944a5db07dc08092eca4e349c43984d1b9a3632127f8cff107e5427687f87c921393b8e0478ee297531c443848d849cab235c46a9089085a395264fc4e302de1cca62acc550e3e1cea662c27f260147c652e87371e0a3c248f890bca5d7075c6444c558e7e068c62a80f706423bea99fc405080e124a62ac73f0e76315431c873503464cfc6e182c10e7a197463283231df54cfe39f873323562a4c99f88ab1a1e33d46538d0325d6262c77f9031137a491c780873b18aa18e452390bd1e0a362c39a8f370e722c7456181ad13262d140d18cc5193e0c8c39f4c9fa0323f3c9448efb193e25145d480f10dc249dc8c792311ca63524837917d1d3a481449981090446335c4ab91471b5e29746358a69241a29f490391a5152e47dc78951478dc215d41bc8545228d3316399873b0c721cd48d58739035a068c0e78323193f4a249334c558e7e1ccc8d587390e7606b40d183231f9e4a2477d8ba920f603c423886e1246244e46e18c550e661cfc0d18323203246ac39c8fcf0dc23bec5d480f12462) (q (ReplayFast.packedGroup 6 0x4afc39987350e7e1cec714c1ad2462065438f918d01e245826b8cd710e7d49e667d8cca9a4b22ac6924cf3915633ca927c03926a933ce39888bf19e54afe38e873aa2a725f468c91531182478491e50f78e6a1cf487b80d720f234840ec92bf249e480a9c2d3850e7941d64608d189f3b22ac7ce526188ee49847bb4f478e7a0c047a34c1995ee1cf439c8a91234a2a5c7888aa720063bf46548c1922ca362478f8ab3156a422c779862120ea35929bfc97d267226144a2893326624dfa872d0e524f248e265ed3810e7e0c8c65e8e2923561cc26eccdd9191538a665e8e291c8a499c39b86e5032a3bec238873b0aea170c32386351e7249cc85c83d307aa3ddc6f88c871c5a113470385c326d61c3c81152679c5232f439b87330e76191c8824e458e7632f472287350c7a1cdc2b085c30c8e3a5c1ea83d32202499c7ed93811c52308c39f873d04ea1cd417c87371cda4a3c2388fbea4cf32f471487371e3a1cca722ccbd0e76170c39b86470c6a39149c0873f0e7a38a493990b907aa308c658873d2462065492a8bb51f71308e8e48f131b65391665e8e290e6e1ccc78ec73b0c8e441639d85c30c6a46ac939873121723f3a93ccba522f249e268ecba522f2484a692c731117e40746924e298e3e1cea7dfc6e50e1e15146d991271f7e38a28a5d16f22963472925c8c124964e2446b88d5211210b491e4dfb8e62322c65c83a5217642646b04fb7847a08fc8194fbf854a3efa65eccbd0e3e1cea812d16f204a45bc68e8fb7247a396a679d01d19e534663998dad132625f4455915322b63ec468c8dfb1826386a65ec7370e7615d465e91050e764e0439c8a93115633d44be8ca7267226f499b8fbb248e3c746c58e45130a308c9c0873f06464e0439f873905fa3c2c11e823f24cd308e0ca865d1b962c0c39b85750dca2c7439f89bd1546191c8e591950a8a1ccc4c98c231b5a266c6db912b17460c8c39f8ac3035a3e4c77d928915ea03d47fd4cbda04e1cc27fdc0f123ed499e0ca9266a20b1cdc39d9105270239b439f51058e620de47525389a6fe4e248828ffb19793916722871f0e7539169c0873f1c8a1ce439e83010e6e035c93681952236445c75686e50e7630c49c3857503b238e4160911d2462480c9be90731d22484483d8bab00663d0c5f88465031638f412f82491d9a2f545fc8bee98631ce439e8e4527021cec39a872120e71cec31c87372372158c37283012236065439f937d21764d747b58e2304fa09ec07a809120e6062c3988c311c5a0de46048e089d5b1cfc39e8ead06424df2722ce4527161cfc191873927064e2c756873f21761cf418087370e76318439a81d901ae065488d8e39058248c48bb92032402449483d8be1242232ac7a1915f233e3cdc23c83ec98c31cfc39d90bb06021cdc31c935d1eea44fc13e827b0e22382c88d926d0e6241ec1bc864f18c24634716814f1eb637aa756c73f21761cf4180873704f242ac39d823d26a61514756873503b20ad46368e0b20561cc29c5c71d0e754e269ac937ea7074e0439f832327061ce49c0937d0e794e1e191873ea70b484471c53838e3e1cea9c0c71d0e7536d621b8db4a6ff26444cd873322564a1c925537d8e7e0c04947911b01ea03c48498f68a67333d499c508f8e6a00ec847537b81861cc27ebcfd70e7e1c7439d53798e3a1cfa9bac285050e4dd29bbc5c326d538ae8b28b1d1c554dd66ef8cfc994b0bc465250dd8c9643728b9caf71f263e8c70c8ca925922e7460c8e5b247245ca94fc64b0b864a7a9b5c70f26d530e63688c389b3b119492b4d4f810e353a897c5c3225d33be58e8cee9a7b174469e4d3585ee34d27ebcfd71b3a0c8c0cd901924dd4dce17b827b25614dc627f850d0e954dbe2e985d722794db61e78eaca59f1a3c967536b8a8a191c96a5173a2b645cc6c44e95952e32a45538d891831497e92f8e949faf1cec3908d9d0e6206cc0438d42a4bf095412c874898332bdc60c4eef952248626cec71f0e753f462a28fd0a0eb3bc48709074995b3f2c6564c1995f230627c9cf0d1f46400c7c94e2b9de62c546b28cef1de1306657b873d183238ac6778ef11aca36749a3cf1f20b635ac5814dd395f2306278eca5b0e6e3c2472090bca34725348d1505ba0b63c7260cd05b16113bf65568abc9e232aac7884d179a2e3bf2681cd031df93bfe68b8efe9df33be477f4ef3968a3bca778cb451de14cd699a8c86a4ff181c93f4f19982a3c6262ed35318b93abe7578734a51715ac945534da69a1cf270ece1d0e7135362e98d4c9813301c6044c0197fe300460c4ffd84e63ff276bced70e6131b6636873c9d1b3a3439e4cbd9a2632f2922c71f0e753a9e0788ea69b47303c6d14e9b971e3a6a8d2d1a51745344e6878d1298df308c6378c8aa4130be49044cad995a49128facd8b1e1d4d5616093549d4b3a9439b4f8ba0e23e2c6435125a24a1cf26dec8d71b7a373c8fa4f4d8e6a1cf47a687390a5e1c0c31886cf1be2374c6264f059e0a4d1c6d84f3393221ccc80392391e663bbc608925e9747296c39b8ccd24e12ef617c8bbca2331cf417c9118974b2e945d18fd6a2f3304c60a8dda973b2e6c5ce8fd6a4e3328c72093629d633ac439a4e039c0649c292fd08924bd3e4e6548b451f254a2e367863125153cf639a803b04ca076479e879522f1) (ReplayFast.packedGroup 6 0x1cc439f873d04ea0be439d871f06462ed49584c238e761c7c61192bf0e6606ac9c0873f064635b2926cbe90d624932637cdb3237d308e7468c230e75378e6258f791bc631ba926d24d17d1438684590e097a71cf45e98d7f1d1a3b7439a90e50e7e09d47ba935326da1cea6bfc7351d1a35fc76ed3670e621cd474692bf1dba44047d94edda57e1cc439e8bd30e724e0439f827506463b72821c41920852f4e39a8e8d257e1cf439d85610c722f4c32791cd1afe0f3c2eb873f05f20c8c92287350e7618e4746856117a635fc39f83230e7a0be48e685d704f239aa922d2451cd642a46f9827b04fa1c4485180d7032a03bc6b690191f72498c0c290791c5a1ccc5d98e23174e4a1479f8c9b18963f9a851c7350e7618e42b091cd0dbe428c70886d518b617547174bd397a61cfc95f873103660c8c07792f123192f4e38e873a99430a7c15d8ca097d71cd42b586d517d54a160ca80ef02353b7676e81b3250a47ea746ce8d0e7e1c7439d50cf88a6141c8674e8d9d1a46ac5e94e8d9d1a1cf439c81d906460be439b92bf0e761c7c06b819501de0b048c69167006641e408e8e91008607e4866811f17c63cfa8efd07917962ebc8ef91309d1b2f4c8d58e8d17a61ce439e873f257e0c8c9b3873f05f2446c93680ef032a1cd4925918d251e406471690bb0e661cec86e870f075e18e4325856b21c639a42eb85d10baa388c6468ba7190e11447638c9f21fa2fa409590af1eb1352e39a85691a953a3638e873aa50b024407f8182983329945818a5d0e6e2bdc39e8f9318322c3c588923905524a127d9c1951f652f4e9b392bf0e6206cc5e9873f064635b2976c32125d92f4e38e873aa407065439e80d705f2424c901907925d74bac39e80d517a63a32976c27925d94afe95f92d306461cfa8b3c73d05820be40ec911b219535062278d410f62459c24c4f05994e3bfa6dac8d711aa386c21a8db4a49f088492750e586461cfa812c97d19ea329c99c8fbb132226144cd8733128a24cc998902514ba45149bf8a4f14ca4394782512988e211b489452858d6e4a1295fc73d197a4afc7228c5f04e63ff473a873a9ffb1cd47fe8103020a47ec38e873a9ceb317c73a86390e3a1cf465885d722e939d639d8e450e621cf438e93672495317e39e8e4506024afc65e873b18be1cfc13c8f6b261208fc11e90331cea4d349688f2d1eca4afc39e8c5f0e7639d432583cf0e7e09e4984863924e53d9639a81f703b20ad47b291751fba2ec474090a71c414d3673a92bf18be1cfc722873d04f21cec984830125ae4d3439984530a0e4c148ae8c450dc211948ee4e7598be1cf473a8e450e624d9c7fd4e75a57e317c39f8e450e7a09e473a8e390e6939d695f8c5f0e7e4d341b3873b0c721ccc398873d04f21b542b593671ce9317e38e873a98c7318c62f915498e30e946bb4e458e7246ac722534d8e7a09e49a68c7117ce0adc06b82f901ee06549724e459c8a1cfc95f873b0e621c7c73651558a7a45548e94e458e3a1cea95fc73d257e39148058daf19623c1c9a9873b0c7245d492587309e0f3c1c39c91ab0e613c1e95f8daf1c8a3c1a5dac73d032a3bec7dc80f101ea04445da92a5247d3c1e39e873f1e0e32c413a82f9032a3bec7dc80f101ea2ed46428bd9053a49926d7d00b1c8a4afc6d7873d24664df49198e45257e492c39e537d8e6240d428386e124ea4df439d90bb0c72192c8ba8fe50baa31748feccfb23c9492e39f82f926fa446c0ca80911df634d411e907aa4671ce491991ab0e6148ce80587390c7a36bc72292bf0e7e1cf439d856b24661b541b38ecb1ce948ce39c873b0b86391495f873f21d6393c5488b03115633d44be8ca726723eec4de9247266e36bc39e82f9163a2bdc4c289451266035c0ca9233266241e45228ac3235642f4460924b1b16293c9b18aa31f2647f487092c924d24dac7748a5d210939d6875873d032a49b49198efb1f7239d40888f5d1f1942168428c18a0171cd48058f471a4a1cc48d58738a01736bc6928731075e141c39a92bf0e7e114c387900b270a1cec2328c01079e192c71392b51fca2fa484d8d9f264a41c47bf500b9a4a1ce48d58730984741a46114d258e7a4afc722873f21d6349417c82751e0e1cd414e80d71d1934967228735257e1cfc6d792338e1e114c370873d05f2035c918819524da050477d80f120f645645da9289215238b491992149c8b1c7c39d4daf8e7a4afc39f8b1d15ee25f44559339130a33d46538fbb1dfe251439989931b5e36b44cd8f011ae22c0c72287311f3a349480590bf21ee40d478e8aa326ce26f48ad8a5118524d2c8d58a9326923c4439d8ac30c7215ac801917526a64c242ea8c5d20e235cc9708ecb089e367c90891210bea17a45228a5d1c4e2ad4712841922e53c76722873123561ce287bc733257e1cfc65e90f71c8a1cc48d587389c8b1cf495f87331c8a4d9c7fd4e459c8a1cf495f87330e7e1ce478e93670e7615ac765856b035a0d9c36a863d1c52463473a811125193fee0d6873f1f9e463494480911ff53c7654887390e7a4afc3998d71160622ac67a897d194e4ce47dd8eff130a36bc780899313361cfc6d682f9163a251449980d726624d9c4de8f1d032a44ac39d8ac314ba47c483c85c31b16454c5519007183143de39a873d05f20b040ca90f69c8b))))) (q (q (q (ReplayFast.packedGroup 6 0x192c7008ec9198a1cf439886bb0d824bcc6158f730f6232e2764c73b0e621cf439a93670e66399c1d7904d0e1e1ccc39e8735079e4ab431c865d0d9e15ac6158f891d92321c1af8ff11cae105c20e8be91e96489c62486f90dfe31ec9b88e3ea60f4c1c191873524b23abc39d86390c8e34a439d930726ce1cd4733919b26ce1cec73393070c8e1cd431c8eaf24b2158c19182750dbe151438792d505ee3d346c28f0b2176189c1ea829d047a3ddc6d98de51c5a3f042298d05224e49946ad8c4f1f5e33ec24d519b8dbe151438791b924ea466a694c7331f9e441485d8091011e1ce49ae9028a5ab1c3c2a286df1cce191c31c85630e720e7c2e192d523d233ec8dc8d051a5236cc8f18f71087a3a1a795c0ef03663cac8d64eafa4b21cd4983856306464d9c39e86cf1c021cec31c87190e363abc6cd93670e761cd49838fc10e79366e3998fcf21760244047935d1b363bf42ea86df0a8a197492d8f6f18ca0e6477d91c303460d7c8b88f8b1b9e311c89a5259a60e0c8c9b387350e62194439d8639079e4ab492c90f50dbe151486d87331ef20bdc9ae913f25c242a4890934118963d546ad844f20e13de639a87310e760f3c31c93070ac646b439c50dba1ea49649b387350e621cec1e792ad0c724c1c191870f21b60bdc9ae90a91ef2312c9978f558e62194439a856306be3d541ba86b91fbe37ea86dd0db0e7143d692c87310e761cd498383230ac618e41e78f4d235a1ce27a6c2f726ba3c2a92cd3670e6a1cc439d83cf255a1c6c38c8639260e0c8c39e86cf26ba49649b3873b0e6a4c1c2b18f4d064618e439883cf26ba0bf478552598dbe1514826865d24b2319487a86df0e620f3c733919717ea307486450f58e6643d47b7c73d0cba3dbc7a49342a1eb43d47b6530786464c1c8ef8d391ff64c1c69c82f71dae1cec38d87190e6a18e4191873122ea175c85492e10dc240d4838844f1b3e3f6489a85f5249a389a69cd1df0e761cd4191873d0d9e19746328d39035a463269cc73b0e6a1cf482687dd0c721cc48ba85d519f6495a76bc323260e1cd439d86391dad477e983873b06464d9c39991df1cce34e47b18eed26ce0c8c7b181b31ad93bb693a8cfb1dda08fc11e907b032a3bea776c4530dc21c3c17b832321524dcc735827d1c163ddc878ce2d21e13d8e93787309a734c1c39d87350c720c8c76b4de59bca35e28efc7330e764d9c39a873d1cce3cbe8508f2ea60f1cec3ee873515862c744de832326ce29144558cf50e722a447a6930723be34e44a2933926663bfc7818f6323be1cec9b387dd1e9a0c8c6b84f63a356393c882873111823b943128fcf035a4a247b180911266424c9988eed1c86491c85e8d8b154630646ab8d17035a4a247e7809121263d8c8f485c31cce33ec0ad8ea722b22fac17c80d71eea2f745ec8bdf1ad23aa47378dc31b7e31948968db297d706b48c64d179326415269cd1df064606ac6b651dfa3be1ccc39d930726ce1ce41cf8a910e361c6439a863915862c744de83231a7223047338e4f1546345c49984f906ce1b545f58f63236a36ec6a58fa523c611346c190bb2131345e57b8a45132222ac67a87331ca2345c781933926664a5492390bd1b163c34801894514ba1cdc39a93311dda41dc527936314ca3e8c7998e949a7346ac39c51df8646477c8d58738a3bf1cc40d98d6ca60f4d9c7008734a1e342cc1d391e498332a4452e8a450e6a293c9b18c189e5f1b3c797846f24b9316662c8e8a98471b9c2a29195089219b45d48d969af3382c0d98f769e9b1cd431c873d0e723d341af8d789f83428473391b91f153cce91c917911563ccc91c8ba5242547ce8f98eb29ddb22ac99c8eed1afa235c46a9089085a48f282ac99b222143d687a8f5e9ee73dcc82a4d5f872a357a77ecf4126014d9e1919366a07b3cc481e4ef79dee3bf264fcc9f1f814d9e9b38c229fcb3f948354c23832a1cd495f873b0c7215ac61190f1260e3b5c39c91ab0e623bec23892569daf1cec0ca82fd1e16175c11e823f20f63bec8ba8730a60f1cd439d92bf0d9e065432e8c651df64a3c39890bb260e44bc39c5307a57e197497987350e7618e48788195257e1b3c32e8c651df61cc498382fd115633d44be8f05148a26f47818ca71dae390c92390bd231a38b494790bb1b962c0c6118b1d1586477c57a8aa3225e45d43258f6d152634e46ed8d8b14ba45146518f93156a36dc2f68c1e9daf1cc480e88bf115626146568ed6a3bf1cd42b58639257e035c7dc82891956477c89890af17d14c1e39d93071ed543c638e873a98471cd439d86391cda32dc39890bb184643c413f8f45225e1ce2878d2bf0cba43c43528449236143c695f8e6d196e38cc71687350cba42ec398873b0c7245d47b68c0d0d7a35347a48c8b0e2243c27a2c73b23164c1e2eb917498471c7439d4bd39266344c4be93889edb1cc43258f6c9f330a1414390331c163e62746c71d0e754c3634f86a126e24c3295fd2bf1d1a2f4c9c0873f18464c1c39e82c101ae0be47a28ba1032a03bc97e920320f23ee477592eb17663224336818d03ae1b7c0d58e8f0a8a1ccc1539292a5d71cf406b82f920f24bac8ff4c23a702308c39e8bb50e661cfc1918d70976b2ed461193810e7e0c8c39d83af1d1a1cf49c0873f05f209d465892e70bae339a5dad3811846) (q (ReplayFast.packedGroup 6 0x113c23592e1226a427c6cf8fd9249a1ec495d4fad8e761b8439e87dd1f5a413492d931b21c53eb639d871b0e321f74390873d0cba372c57a91ab15262b0c4de88ab19ea4ce48299061248e40744999055217e0f3c3258c7123664c1c93b8e5326f24e04523933b26c63eb480e89bd126641544558cf52672418492391ab1526291c9b1873b0e421cf46e58af51586414c85f88bf23664c1c93b8e53128a264c39993811546362c8018ec115ea2b0c80e89bd126641544558cf52672418492391ab1526291c9b19053217e2a8c6c590030e661cec9bc830f0e361c643ee87210e7a19746e583cf0c9631c48d9927727024c1c8a4822319a24d3c9b4920503f245aa902d3811dee2a9c654905b1de635947788f111ba636245598d73048a091c9024ec194ba3f3490c8ef7154e32a482d8ef31aca3bc47888dd3207a36248f58ab3156a422c7604fad96064a7c7e6934f14ba33448a4503fa3562a4c56183cf0c9631c498392771ca6291c99d9363227a2c0c9a79369175e3bdc6548cf10e421f7438c871b15462a9c8708dcb1e3640fc77991eb1aca40f47d6503f8cba4bcc8a48e15207d438657b8cef253e43846c4503f8dc240fc5f492530b563fba904c0d7241144f6983913d26de41bc920823f22ea352479b8d1a9d834d7c7944cd1917e1ccc4a2899311563ca44ab89591f62342491e84b909663854633806105fa06540b58cd11d8133862359070a3671c7439d4c718e62105c6384e19a69e4da25cecfa3195238aa9a3cfcd1f4632a467791651b124d1c5538ef3243235945ce8ef11c323c429c0d3810e7e0c8c98391b319c21cc49c0873f20fe31447bb92311c15314639d87390b864c1c8d9873d0582338439893810e7e3144370839f1c5a06b40d9873308a61c3c733871b21660e9c7598df50e021bec7618f5d1b1e49d467d92150cda19ac749915123b64c3c7d34eb399c21cc40d6873308a61c3c85983a70e761c6c73381b31c5a1ce42e18c510dc20e7c7598c690c0e182c81787390e76170c9c0873f18a23fb48d991af260d40be93a8cfb0e323e9a6c7cdf50e7a363c13a829d1d253b0e1d3871b0e72170c3708eb90c12181c2f88fa708de11ac6d990b11d8541fe6708731172a2e6483f521da25648728d9c73b0e7231441cf865d0e0646cc8178453214245442e18e670e3645b4303860b1fd633ec6b5925d25ee1c6433a91bd19023094699502fa7021cfc1918ce10e621ccc0d687390e06197439d8c510dc20e7c7c291050b8645b4987860b0c9243ac6b6925d25ee40bc8de8c2507e243146298f9e99df1cf457b8cee98a318d439d4c818e7a32046288e9e9f872ad46c44e65883239926b5cdd524b9415e21e905699df374c9a38ef31aca3bc47888cef1ad62c0c7e14ce1a3561ce270bce170f623382715c73d15ea372c715503f8a8a0de4328903f198238b428885011af6383a6c7c7031b1e34aa68ecebf1a3a400c7d18ca922ca3c7c7798d651de247e47884bc7a28a3f347fc9291253e400c5498f1b1c9e2f1a94fd219175e3bdc94f5271985249c45d790031e363bcc6b28ef11e2245946548ef7243239049b451a19ff248e477b8ca922ca3c448d08aa720063c6c6f68d6519662c4c9558fc297e7078c5f9516b861e35cc11f8efca1db3744876916a9987362481e8ab3211647ac66192bc9bc33e24645844709a52ebe55191a09f5b3bc47d68f1097970b0417c80d717962ebc83c8de119114a7e801929e9c573c6c715529f9e364a7a943d16f250e452a7b3c97d1ecd2f1e7d1929f9de632a46b291651e223bc27abcf570e6d30566078c15253d3b668a38ed9178d33be58b8cee9e232c546774c2994a230a2659cb1d19653bce58e8ef29bdb2c746f65291a5223c428d0d1a11e21362e6c58f109e1b4a447864db1a3423c32787d2911e1d390e8d08f0e9a27344c7214d7d9afa390a935d26b1b6148e691c8a98a647458c991530da61a1cc27b3cf672711498623992609dfb3bf439f53758f464dd28fbd1f70e7d34d669a873e9fff0c847ff4f8587ae3e126d2c7091b4943ae23690eaa25f44bc39d50dda1ba1cc27b3ccad1ecd3d2e7718bcf20fd39e639e8f2705824494642507fa0f641fa81dcf2720763212820c1952312410402d907a9eaf15d43238f570a0e3d42643c2fd24aa08fc7855323a646321c64583a71cf1395e39e81d905ee0b048928f271a454ade95092b701a6051a771c23f1dc5419e1ea906699f30d641b58cf89fe3065483d919c9bb3376439c4fff84fe3ffa8d9c7390e06172c8d94ca1859608dc65051c7a58e391a79cc6e51e72471a85dd0bb0e7615d49904de183ae37826ffc95712b23c546ff4f739a424d5292fc1d524bd38368d2936314ba38345234d1b9e86346a656ccad26713ffe0fb8ffe9abf13e41b386391abd3b26225870f22871a9436f865d1fc53a361bb84989acf13fc2868d669f0f0e8c7c34f1986ce13e436a84651e314c1e9838e8d0e7d347667a8d0f2666344c721924726c6328c68e8cfea0ab264c45588bf1a2641529b3cd1313353e1685d83cf1f09410e8218730a5573624955903c9f0f0e6420b8f86a60f4c1c38f873aa3e71ce471b91f2a60f1cec38e9306a1c7438c39d5307a60e39b439a873b260e0c8c39893670ad6450a9b3d3670e6a1cc439d83cf255a18e498383230e7a) (ReplayFast.packedGroup 6 0x76417b82c1224a4dcc73c8d7921e1436639e84530dc21c3c8e490d91fc5466638e873a998f114c3709275226a33ec33b925ca21b1cdc323910c9c83296c39b8db11e1a39047e64e79a51239e2821c73123661cec9bc9381260e410c0ec82f70582331c892871d0fba1c648cc90832246347a841c64b079e4c1c11f93531a46352487190831e85466698381d926f21cc439b91991fa24d4c891c2f704ea448c14e8ed2a3331cc43258e670e1e0f3c39b91991f22378c2a28db318f23db46b38f869a3f1cc41d7864b1cce1c3c1e786e11802141c638902d24ea36cc8f18d1f1bc1331e8d9873b0e32331a821d1b30e761cf438c8cc69d93362482d514d8e1e1cc41d78545229a3b241e7864b20861b7c32e91991f224c8c63a930c998f197439883af0c96399c387871b079e331c7138c710a86337c893530d88a24c347f1505ba0b6374c9b74de38e6e151436f91990e1e36cc6f18736998f1cc46638373214938ae5818e2aa3671cec39091b298c72a8c5e351d7a3ae318c64551b3a3661ccc0d58d6c973b400c5ce4d5f8e7a2bd46e5905b22ca4dbe7798f111de21c846b251b3a7024c1c37091b308ca1cec61c93790e7a0bdc9b786d506ce18e46af8323227219ac33490a91fea45449ae87311cae1cda9b7c73b0e661c847c293810e764de48d98c390e7a1c8417b871b0e321f74983936f0cda42a45d493531d9a4e04399873b26f246cc61c873d22224dbc33682f70e4242a49a98ba91ebe1f7498381d90dc241a42a28ce71b660eac398906505824bba832ce571f353b3639b8ecd08ca1b8432590651b660eac94c8d931a8a1a349958db9094e4c72766ce570e614dbe9c087330e764de48d98c390e7a1c849b982f7260e0764160936f137a22ac99c8ecd14ba4c1c39b91b30e7630e439e82c127021ccc9bc91110e423d7c581937305ee2a8c0ec8e61128a192c8d59159148e22ac67a9061248e451482990bd1f3a31c49ad8fcd21c14dbe8ac8730a1c34c1c7298ff925221c8439e8af71526486477b8aa71e2e2b0c65490e09d9b46cc39d8c390e7a4c1c3ee82c11d9a4e049bc873326e61c6c38c87212222076417b89bd26de30e439e93070dc20b042328edb22721ccc0ec8af71cc222ac99c894524ee385c1bc91491fa6088c9578e8103f24c845498e15238632442278d231939470e23286e106f23f4c2a2864720d2470c838862f1f2e1c1c7d58ce7182e100c6fe4e15958622ac67a905320c2491c52390bd0e662a8c75f900324ee191c7ce8c7126b638549b191b71f4632a482d8ef31aca3bc4788913d22c94dbe8ac87309ebf09d4980513da27a2c0a766d1b30e7630e439e938126f20bdc39093071e6e3b343358669215245449a991c322ea1cdc72b87309d9b1ccc39d87211f0a46cc399873b18724de439e938105ee4c1c0ec872126e61f7437082c108ca3b3479b84f9212241947af935326de41c49708d409d9b45643984c9d993a3b328e1d0690c8e41c49395159a24a45629b9c23d26e5444638e873aa3671b843999381260e1cec9bc91b30e6206b4888871d0e423e147e7928901223bf48e181d90582424c93d51118e6646cc39881ad0e764de43709381260e44440ec82c10e3a1c847e792890122424c77e927aa3871c6c38c87210c721b84983873d0cba413492d86cf08de11ac2388cfb20e23bec1ca930f238642d42c08e76a4f749ec32e9307058206b4944909323ee3a9c0678e34a22326f44558cf52672414c8309247148e42f4399873b26f246cc3988ac3035a23049839381223a24cc370894513261cf457a8dcb0cba1c7439087dd0e321c6c7c28fcf2512024477e8b0325e6444499d8ba51ca6415452e93210a8a2a4c8458ff121d608f497b8aa31ae636f468e8309061a3ca497f8dfe974b1ccc7e78091035a4a2477e8b031b9626f44558cf52672414c8309247217a2b0c4a28993260e1cdc52d93211f9a41545498ba522f2395475b9270a223251445593312672264c888935b238e4d9a82acb0315862a8c5e351b38e661cec9c0930724ee46cc82a81ad1e4e3eb481a856b21c61c849a992891a6940d69838fad05821cec93b90551e4e1ccc9bc81ad23661b849c0913d0e424a2469a91f72126395c75380cf0cba38d622a8e3522693eb639d86e10e7a3eb481a856b21c6338492d4fad8e7a372c57a87330e764de482a91ab15262b0c98392771e4e06b48d98e53270244744a288ab12664cc44de8cf5267241849239053148e42f43908fcf25123eb40568b031d061cf432e93810e661cec9bc91b320aa4c1c93b8f270e423eb49798b031f9e02b43ee89bd115633d499c905320c2491c52390bd15ea46ac5498ac318aa06b41e7894512664cc48a48d2704462a8c6c590031c5632a46f98733035a4a244559339137a4c1c9ad8957259237447f8918d193607540fa810b17d24ba26f9d3631f4605a49664e8394ba4514651929f1f9a4d6c4ab8f1505fa3fc48c68e83047a073c0fa8109021637cc1868e12a1174d3c9384d8b9b163afc9b18ab3156a422c9af935a9f5b06b49448efca0ab46cc39d864b079e40743999379126626f44558cf52672418492390530dc24e0482a8c71217e3eb495688bf128a264c39988ab1e524b24684923d193601840ca9208a55b40fc81a856b255a438c39087190e3641c49a9936f0cd6))) (q (ReplayFast.packedGroup 6 0x47d47d18a5d200632a47e6921b20b533965818ce521e6297470d8ccd234a48bc787921f2432469c6548cf11abe0be46b5847123112f2e73c92bf1872065439c8635260e2f2c2388d6aa1cf46ac39c4bd38e6246ac39c52238e76488c73c8c39257d3b9e31a85c324e5488e39d871f0e76488c0ca8ee701de3eca773c73b1dce1b84911930717a61cdc7938e53115633d473c897d194e24cc6878fbb137a491c99b91f114ba0654873873b257e197417e8ac30e421c743ee8fb3249643ac0788af524ae4c2c6918a4722d23c2c8a28f8f16064bcc7238f67118246ac5498ca322453d9e52393070e6e2b0c49988ab128a4cc47298cf51cf225f46538d0f1f76491c99b91f114ba4afc6e58f6718c52f1617e8bc5177643ba5e9c19521ce1cec911919101de3eca8c8c5451cf206548d992bf0cba4c1c65e91911e4e1c8438e8fb30e7e03c417e8d231e153ece38e919d0e7d439e73c92bf0e7630e48735359a6c24d62873c73b0e3e488c39d90e7032a3ecc077919c9f671cec3908e79257e1cec8d9873921ce18d42e1922321d635ac57a88ab19ea25f465389331a1e3eec4de9247266e1b8492d8a47217a46ac4608e4f08a62b0c9838fb31ca62a446e5871d15463afc801914314ba45146518fa319522f4a8a1c5c323661c3c73c92bf0cba191c8a185451fc642ec6ad92db1eed2f4e82d8d89154e48647e6937f17a63b948824bd3832a3bec07889331156251499889bd260e4dfc5e98fcf22c223548449269014a354a6b5c1951f7232ac6b54c1b8e1e16442ca85932286306a7d9c71f1cf232f439c873721763eca9acd35918d64832911ce79257e488c61c873aa447488c773873aa4471cec38f92231f861ce4398873b260e45348d9870f1fca2c0c73c901d258a0c8c620501d915633d473c897d194e22fc398901d195a3eec4de92471e0a33544998d0717a642fc9838739158641bc17e8a930c960f3c72991b30e1e4afc32e89451fb6141c6068c7114ba3d2466691a5224e14f4684922f243e48645d78ef7195233c45518aa71d7a39e40ca89bd158624cc80e92bf1b964c1c455823f26a641ec8ba8bcb0c722bd4661905a9d7b0c8c7854c4198820b4c88e819505fa3c2c6b693531a4606d475e8043256e4a72962c2fd0e6246cc7e8832326a63c2a911c71d0e753f0e8d58730a29b46cc73c92bf0e6e1cec2ba8f130e324532661ccc31f853f967f28e79257e30e439d4fe59fca3b9c39d4fe58e761c7c1918fe4a3331c7c39d4fe5915633d473c897d194e22fc398901d195a3eec4de92471e0a33544998d0717a642fc7f2873b0c960f3c8d9870f23321c7439d5199a3323f6c8d951998e6e2974666902d260e394c73c819515861cec17e92bf1b9641bc785823f26a641ec8ba8bcb15ea46627f2c73123561ce293cc6e124f140b639891b31cf24afc32e86e108a6141c8168fe4a1231c7c850c3231ad946ce39d91b30e3a1cfa8d9c73b0e3e1ccc8d981ab064635b28d9d1b30e3e1cea8d9d1b321424244969873ea12339e495f925708de11ac2388195233a1cc439d863920e24242850d0a10e7e1c7439d50a1864639e485092230e764b1438e924aa58b39e439986e1257e19748d992c52142488c39d8945115624cc9988dad19ea25f4653931f13264ce47c1916f1e0a3c044de912b217e1cc445f8d190e3a40fa911c3230e6646cc8508af50e762b0c73c86e1257e197496282fd24464acc5238945115624cc9988dad19ea25f4653931f13264ce47c1916f1e0a3c044de912b217e32f49838f851b161ccc73c92bf23661cec7c290a1148e36b44558cf512fa329c98f899326723e0c8b78f051e0226f489590bf260e32f47298dcb23524c8438e873114ba40ec82a4d8b95264d8c38e8aa31b16400c679903b16064bcc9668b9c99e739e43998dad12fa264c45593391f0626f48958a4719ea329c98f916f26c6251437092bf0cba46cc962893326624c1c65e8e531b961cc445f864b1a3231c49a7923d243233cc77b903d2701428685087391cf24afc32e91b3032a41d47dc8cab0e76170c31a8dd518ca46748488730a0eb4c1c73c8cbd1ca61ccc6d6897d132622ac99c8f83137a44ac67a8ca7263e45bc523933b1e0a3c0485f87391c9e2a449b18f0f23664afc4a286e10cba4b1449993311b962bd439d85c30c6a2b0c84890030e622304191871d1f9e346485d907523d6410a850c73f0e3a1cea821d1a71e623b266548ec8a3671f7439d5075948e39e43998dad12fa264c45593391f0644ac52e8fcd128a4cc49838cbd1ca6486491c8a9323d646ac83a503b9dc63c9c8378f41207539e673c871f0e75448e5518b9d95ea47d45ce51998c6a18e45498a4719463f3494f53819952416a73cce792702466489153818e764de49c082fd23661c6c22986e11cce1c3c82189bd115633d49838dcb0cba1c7461c90a11e5e24cc52381951a1e1c8438c8efb266643ac07780f101ea3bfc4a28d231e063c2c58192f324ea472489a8fd9198e42948a8873714ba1a846e78db515ea332c67c8e531e1223047a48f891586344c1cc83a71d76491c3088aa3263233fc5e34e798e7646cc7338db3260e4de49c09043221a197439e82f70cda395c95851238e764de49c0873d260e07648d984530dc2399c38790430582436439b8e57224649d467d87210e7a) (q (ReplayFast.packedGroup 6 0x405c7e791ab0e6146b623286e11c2d4b4e19192d30e7d30fe39d85c30c6230fc38f873a987f3f842b590169b031cfc13c8d811b0a08fc11e8159187d376e39a873b0ad6376c9518631235a170c80b87331a0a111c38f926f0e1e47a4398819b2206399c8dc91511b66478c21e90e89a0b376c39d92a30c8e170c37287350ad61ccc38785451a0a43ea675cceb18f9376e7eb87331bb6111c7d88a45128a39444c88d030e7638c438f89bd1e061cd42b592a30b86438c9039351248e42f431890171c9e066c52e87370e3a1c6c38c872115ee2b0c370926f0e1e47a4398910315463c64399873b0e3e1c7439f8735254618c42b585c3202e376c223870f24de1cc4390933f0e793c665488ebf20063c644999001241644ac7e693631f4632a46778d891a860e7c5538e2d24323e7c5388a731aea16ec8f94ddb8dc21cec39a92a30c6238c42b585c3202e393c0cd8a5d148a3f5c4a287331ca22644681871f137a3c0c38e872115ee2b0c229926f0e1e47a439888c1228e3b649a89247217a45147bb8ddb22062a8c786900325be1cec38f926f25461c8439a86310ad6170c80b87330e3a1cfc229870f0e624cfc39e52df95224b7c6ca8ca312663e8c63e8ca92416487467750e3a1c6451a99fd28f203e03d46918d349a6f34dc87d510388e2440a6cacfbd1b2a342296fc4530e6a1b5469f92de9eef49bc39887330e1e114c1d390b31eed3c6678c8734a003111c39d894518fa230445f8ccb20024cfc1e79057262540068008ccb1b6538c639d8735254618c4192856b0e3e170c80b8dcca5bf1cd42b5863125be14a47188cbb184d4b7e64592df1ce5309e39a8c27227535be27e8d6e996b32d469852a38e7a1cec39c87210e3e1c7439f82f725464dcc89f808b011a377c849907b1d4e3b3c0a9906ca27f1cfc7bb8cc9195e08fc0aa913e9ebf1cfc0cd90150e62192c7af92750e1e0ebc2838c0123c6441c26b9201011642e40468d5d0bae40a2900cf771992055c65752a3a4de1cc439d871f0e66114c39e87390e3a1cfc390870f254603d40788d231a694a8e39d926f0e621c7c390911e9a6b021c39f8f771a6a4a8c8595341864a1c7c38e873f1b020bdc13c823d047e3b3c819906d02a63a9c9244fb79f6e0612871d0e3118148ee88f810502063da280bc73b010e42e480b8730a6f339e439d93790e3e48ec9a08e6d0e6148ee39d93791cf21c7c39c8e6d23561cc29a0d34124dd303673c8bcf23394d0673c937906421c7466283cf0dc24c1c6878e2d035a4d047b68c0d03b209e46d2923b2402475a9a0c64b079e31c439e87190dc2197473c937906421c746629195260e447415c927703ee38b40d78c0d23b23d246458455193614f487993410e1a1c1c77a8d4d006649cc31c8f3721da3a747428f5d1c4e48a473b4d0f979e38ca977c73704f20bdc6c08f5f0bae4bbc7cd519d832a03dc77d4cf5a06606127edd0eb1f513b6676c92069cf31cec73c871d0e7d39e673c873b257e30e439d871f1fb6065467a80ef233933d64558cf51cf225f465389331a1e3eec4de9247266e4c1c84882fd244646640fa9041232607e45e28fdb1586394c39d92bf1b9646443708a5d1cf61c8438e8ff11e9643ac925823f26fe496c57a8f0b1546291c5818bc6a33339e40ca8fdb197a03bc8cc919ca32739e439d92bf18723f6c0ca9193205a22ac67a8e7912fa329c4998d0f1f76488c916873b260e42447ed8f2b232626f492393372352230456181f51ca60bf495f8dcb23221b8452e91f10e421c747f88f4b21d6492c11f924326fe496c57a8f0b154630a490f91eb16064682795c73b0c6a39e47ed9223245a1cdc65e83231e55424639d8e79257e30e47ed8195232640b44558cf51cf225f465389331a1e3eec39c9223245a1cec2e193072122464c4de9247266e2b0c0fa90e711824afc93e8e4f0c6a2a447ed91b31b961b8422987210e3a3fc48759289191e496c6b58e2d035a4b6c86a8a4715ea490c9bf8c1b204a42f49a791eb26d247d479891a720063b22816c0ef2339424673c8cbd1fb606cc848873a9fb739e439d81950e3a1c8498392231fb61cdc0fc873121ce0bf432591b3075e1c3c1e784530a0e40b47328f0b22d608fc9a98ec7260a3d0464f92fa9fb73f6c8d950e7a3561ce2911d2230e7e1c7439d52238e761c7c73c873b24464afc98390e718722e82873d0e71cf226f464c82fd0e76488c86092c723664afc4558cf512fa329c9838945267232f43708c391f764cdc72989332082491c561819525664cc411e81cf20de3ad413d918913224dfc5818af508e2396c85f925b22b6291c614934f24d62ebc801919123d648e477b8ca90e3a357a873ce790e76488c95f930721ce30e45d050e79cf21cc439d83cf19320bf491191b3257e19749838cbd0dc230e4283904120de2fea64cc73b0e3e1cec9118e79257e4c1c64c8c391741326673c89bd0e761ce431a8a9124464b1c64c91b3257e19744558cf512fa329c9838945267232f461c84531f764cdc7298933248e06549989359217e1c7438785c31c9e439c4608ac319ca488c39d873917a639e495f8c390e3a170c5618e4f137a22ac67a897d194e4ce499b8fbb248e4b1c4a2893326624d6485f9307197a394c8d984530dc22a4432e8dcb17962bd439090eb24b638345519143148e) (ReplayFast.packedGroup 6 0x2bdc85f8ebf268d4a0e941873ea24b449438e873aa54735241065125a24a1c7c39d52758e3e1cea652c269057a0c6c6525125a24a1cfc93a8733254642c41328fe10e761b8461c865d03364b4c80a873124ee468c7eb92d3224a3f8439d8719187242c493a87330e3630ac52392a3264e26f44a2819b202a22fc76c91472062491c85e873124ee394c4998c7d0c961f749b98af50cba372c3708ac308e211bc2358f610d7241b4838808b2172023480b8e2d1dfa2c0c8ca8e770bb22a4c8a48a5d228a328c94f8fcd26b6256423f91d89cef1cc43258e77266a1a8434f8e031879468e92e9185039e468c65781812622377a657c7310076066c1328caf19914526398914906f2319c72c4caf80b232bc6a880a0a6e730e48c19372a24b49d495190b1224a1cca8f0c5c323c1449639f873d05ee076439d82c1224a4dce39f92d326e6377c89f5275a4ea3ddc7eb8fe125a61cec7338f57079e141c858873f25461b8432e926f1f9e2fec980906f0506377c9004f778e7e3f8485892750e623f3e39d8087254600ec0cd82650dc219749698fcf1eee33f489c9185039e393469f92889eef114c3878f771d4934fe02c8caf0152028293ad2750e764a8c858873d1a7e460c93792d31ebe022c04691f69a7f3f5c93a873b08ca141c37084530e1e34fc69e91ad1a5e332c8f19071260a4c0a93ad27521621cfc39e82f7254607641328731010e43648c1819b00760b04610910d1e4e395c7628ea11a92424c9279156a21b4a8c858873b221a1cfa86cc73f254642c493a87310e76436439e8f3d0ad6021c39e82f703b209940cd803b0582449479e8e5718423b2c7628bcd1a923dca86cc73b254642c439f910d8e6e1cf40ec910d1e2636cc16090d8a4eb49d4969873f0e7a4a8c8588f471cae3c9c38784531a693d1e95190b103364b4c80a873b1e8e472293ad1ab0e61468e83680f1177d42c639c91ab21624b4c3998fa10e6142c639c91ab25a61cc47eb8945216224cc688873919d6468c39d85c324ea1c0c0cd8e51137a40544c8912b25463f5c39d8fe124ea114c3878731010e42c40cd90151eee3a9472987390e061c6c2e190872206497432e92f71bb61b3432e870f0dc21ce433b867f224e3fa429e8e369bb72bd46ed8a47128a24cc6888ceb2346342c4de9207252a491c85e86cd1b96393c5488ac326c647d48018aa31f4632a482d8d89154e48647e68a5d1e26421c852870f08a61b842e1871b1e720ddc6f484fd187544ae895920b1f623ef49534ea58cba1b8439b8ea51fc60dc47a44e378c0e182c71b84fd1f4d30ee93f849899fb11c467e4da79b4e189c61d5275a4ea46ac39c5275a5a61cfc0cd87312546021c39e82c1007649d413a82f9246246bc06b8d4324aa47b488c81d71d1606a40db80571a5a0a7c82e80a0a4eb1ce43988fd70e7e42c40cd901525461cec2e180870e7a0b0401d92750dc2114c3878f7722060be406b8d43022638b496d90b323ca3fdc86185f70cda31628e4c70f24ea1cdc8868ea5239215146d991e306e20eb465a8c76a1631ce485891ab0e613a2605f8e88a1634b4c7eb8453010e3f8439d90b10dc211943349261227142c639d8d3f1cce42c439c839f0c6a13e423286e108a635bc2e1871b0e32454484a8ee7261e419c1ae8ee523e636fc98a84a7018a364424d5347a0064d1a726c0871c994d1e57b873d234a4d1a944d2891a293f8639f83211fc20a1414382af21a13f867f092a326ea1cfc190923b0e6636141868309255207dc19080f7223a46ec84752a99fc21cfc1908d850e224aa4951873b0e6e308c39e857525dd308e39b86e70a8a191c88683211846365c22790711f3617e48b183ab0e62065c80a4e89806e0884744523b8e7e4a8c7f0832124764aa46c08d850e7a05640ae91cb20da1cdc082810303ee348c7929033039e3ad291dcfe10e7e0c84937923b0e613f8639f832125461ce47f081f7057203dc8e782b09fc31cfc190873b1fae1cdc32380f71fc21cdc39d873f06423dec65b4fe18e663f848a7906d21721cc47168da718fe0eac2ba8f50a6f736fc1bc937b1b514dd639d856b0e7e03dc9ba92a3187e373439f81f70e72447407b803b04ca0c8439d918b2376361499e935526821cf26e6c73f1b9a453c6ac87309b9b373439e87370e763f043994dcda54630fc39c873f0e763734977c7370dce1cfc19082b504f207646c287110a8a4bba61fc73f064230fa5e8c73d056e035c5e88fb49ebf1cfc7af901f172609ec86b4dcda4de1cc404383211b99462e9378731010e0c846e64c878e7e3c2c11e8c869f6f1cfc19081971f6e462a954c73f04fe4aa2951c7352546380439d871f25a6341438e871b0e324a8c39a93411857066c80a87310e76192c367856b0dc21974826925718ca33ec2358f6120da323c2ea83ab07b202347168ff31aee398c77e862d0916320c89a534183364b4c38f871d0e7e4054398864b0e361c643678fd70d7a1b0c360934101ee3f84662906d217238b49ba8c2b17523f141d28c351aee0dcc62184231a76320c838844f262d369e398864f1b4d376e367819b0cba31946ed4d058e6a4a8c39d86cf1a0a11c407b925c9e171cfc17e8f0a9a0b1cec38f819b25a6376e9378efb0e6143e628390f89d573aac39852a3a5a61cd439d92a30c62376c2e1856b0e3e)))) (q (q (ReplayFast.packedGroup 6 0xec5cc9049177e1c7c39d4bbf977e377c83d873b1a7e32ba8b2d11d0e753c5e78b91649fc71124352865d1fc5372673c8dc91cda46ac3984dc98e7618d46e44ed1a0f23b425cccb9317324be2601cc0317fe49e25cacb951f8d449689293789a7f021469f4d479a8e4afa7e5d0451f953ede9608fb6a21f09a48874e1f832e387a607cc0f18153fc69698ff0a01340247204dc99b921cea773cee70e753ece38f8fb2a3f74b048fd52b1a56244728bfd04522fd4a0e96092829e174b047855097a08a425a855d2c12155401682290049dc34114770526da08a49b2863d045218d3f26822897d194e32fc7e48944a21f0af40d2910ea2cb459478d8ef31e223bc46b25045a24a4de283cd12526f13bc69608ef09d473a8c39f4e2ba58238aa75fd2c11d7d321e9608c869de74b04779505ba582416a6b8d2c11ae13da69608f68998b4b046624e23a582388a8f6d2c123d93ef69608f689deb4b0477a4ecfa5823b3a735ce6b25831c7439d520f9546393c9074d47817a02fc6a3500f9eba0a348074bd19cf2065c8c0ce7908e211948c052e38e7a0be413c92e301e64afc0d08bd0989b44949bc5081a22641b40818dde99eb065c67a52f587ae4afc97a90809f97065c145828d03a2479c6424fb18e761c7c7d887351f96065c89292d30e3a1cfc62692c10cba3ef2626c73d18661ce46268fcb224a1cf406b819705f241e4822921712ae03d408590cf039a432a626cfb31fe244bc39852c19f621b3c39a4fbd9f621c7439f8fbd05fa1ce496082f90b8631327ded2c112b2255c25984b91f621cd47e58197224a1b3c38d87191f7a1ce42979133028241e46558e5d1c914b064ac8957096612e47d887350d9e15ac38d8fbd0e7218c49608eb10b6631cc6848fb10e6a15ac7e5819725a6256463286e11f664a3c8c68ff11d2e1b14716848118693ef67d887350d9e1c7439f8fbd1f96065c89292d312ae41248638d99186603640838fb3231a4924398823d19ba4894684909d17c93a8e38e873a9f631cec7e58197224a4b4c38f871d0e7e3ec47518fcb224a065c38e873f197a1c7c3ee92d31e76407c31a90169e773ec47e59125032e3cec38e873f197a1c6438f871b25a625644ab8f150272471425c803b1b8e39847de8dd91792015c7e3873d020e042c86381411bea45ec7f48f5d0a5a322c7ca87951d3233a48624f95992e1c7439f8fcb032e449402b814105de0bd46fa8149218e4b4c0458f950e3e2e3c5cb90b71f7a4b1c39b91870c8e07f40ff8cf71bee3df40d681af265205346d3937b1dca09ba751c73904ca3a8c5ef90131a462eb486850138e3a1cfc7e59125209137666a48d2f1bb13ec67e59125032e1c7439f8cbd0fba3ec4043808d21721cc4325901323561ce475190491a454be639c8d2325f13ec679d871d0e7e1c7c38d8fcb032e4494969895912ae06147308fbd1f6212e4259803b020e042c86387391a62170c752871d0e7e3f2c892819725a61c7c0c28957020e431c39c810b0076256409c8d4317ae1f745e491e70e7a37d4177917b1fd23d742968e3d1d3a484c82e821b046206dc7554ea59bb23a949158df525821f540a0862b228148ae39c917b1fd23d74296922a9e771cec38f8e610e763cec9698cb69e7703dc7e582b91e7637746ef4cbd8b86175c39c82651d453f2e73c86c125a63f2c9838e7926f232f43708fbd12b2255c8e2906b181a343c716873b1f0a3db491e816b25863ffc88e52c39eda1cc432592bf258647643888455090a3a146b0511d8e3a1cfa835c7330e761c743878fcb08a64b4c9838e7926f232f43708fbd01ee4afc39f904f1a1e1cec835911d1821304e5e48dd98e7a48c46ec511da60e4afc73c81f70e7e19743708fff223a3c544ac895702723ec47de92c72586325c60990451a42442c39f873b1cf20c8422984850e6630348e88cb8a217442c89a85470a8a1a9c92f8bfd059e39c25f2c7111c5a053c399845307463b1a751c73905fa018c70e8ea317ca2f048224d4f832e353a87cd2d321f23e526eecb93172e1c7439f8ddd01ee4b4c5cc91fb0e72065438f8fb323561cc2928cf6d24a13f1e5cb90d09d2f4b4c045808d1d2e1f9439f8ddd26113c8685c83dd03093fc685c84f3030934be7528d2f1cda1c7c39d501ba1720f748104bcf979e406a70bc5d71fa13a9673c8ea50e72018c17e873b25a6385c39b86df1a5e43ac7f8925b047a3c8439a4d2f8e761cdc2ba90270e613a9673c873b25a6385c39b85751d4a3e8481387309d4b1cec39984530e6e4ddc3878ea49c2f1c7c39d4d3b8c0e191469d52d78dc24b5c70b8d2f1f8d433e892921720f53df602b91e702920bbc0be909d82de327c3994f959c5a13c46a14c4d8e6a15ac6264f819f023e525decbbd0e79338e3728ce3213a3df2605cc0b219d3c2685c83dd222539f66e186cf0da24ae473e53278e6a291c72993271e1137660cb907b2301387e0438e1e989b1ce4318873d0e6a14bc6264dd79c5a140c8894bc985f2485a73ec7351cfa34840698bc91bae052295fd379257d304639c85c30c6a4de495f8c1118263762840d081258547461eb82fd079e1cc473c91d11dc63e6408281031a4642aa7ccc3211f3132e6398864b1971420639885051ed94bd639883cd25e946968d290811945402678690091b6135969698d649d7f) (q (ReplayFast.packedGroup 6 0xeb46478f130e6e1cd401d8dc305fa018c8638d9904ca412406c8d491cfe46147028c83010e387c6694dc39d46370c548910f187239e439a8ea3189a3c4c39b8e5314ba4c9c52389bd08a61c3c2e3819718662bd44be89331a22329c5618fb11b960eb472780871b8244a44a2899119d64cb47c193591afa4a1c6668fcd234a390c80193629b8746ac398525da4ba496c6e192b90e6a291c99392811ca635246bb8dc1128a33ac9968aa326b24d846be9287228a40248019363152246146cc4d779cf23a8c1d685c7180e301439883d90c963fcc1f48d7699073a8c2e38c07180a1cc41ec864b1fe635dc319862b190530ce73c928318663ee498b8cab0cf619e433b8f3524ba460439a510f9d46443c398873b07b2192c773510f8e76443c751871b231e1cf41d6870f08a61b8473c92d30e3243e48758fa11ac63b1c7d4849b18ae49fc9368c2f2139463e39e8c8f1e261cdc7518e790e76463c7258c15008a33246a7808703661cd409380fd1a86352418f92a120964a5c88a4c15a31e1cf439d82f9075a3a8c38784530e62141c1ec864b182a3b1c60f909d1dc1463e751918f1cf21cec38f83231f41463e8d587309e271cec9698f1308ca15d48c7873d250639e40cb8465237e49d47bd8ed49e273a8c62684531cf24b4c38f8f131cf21c7c87c92d31d461b8476f90d321d6335c67d50d3a1a6497492d8d6d1b861cd409092369e271cf46098f130e6a11bc880902121a7434c3988ea308a61b8473c92d3010e43e47c08fa906ee3c4c39e8da30e1e3f8c9bb8c8a9e274a0c7898c6ea37f114c3708ea31e26368c8df93771b663f5474652318e7a411417c81972462304c867900d0952126c71685030319423638d8ea30dc2114c283849b0e7a49743668fa90b864784846870f075e322c8ae8d3b17d9300e6018db30dc2141c7518d3d23c247f28c2ce7904ca018c8c28e7d039e2f0c6ef9290a21f1c7c39d5283a5061cec13a910f177a0be473c9005243232846a380c1018642b439091ec99433a8c8d58ca10e7631348ba8b9f250648645e88e79010e443c609819704ea2ef49b28ea30b860be43998c89221e39e439d8c4d2506304c90c9365007e2e6c7448b9f1a5a021c13a8bbd1d46170c17c863519c63ae49398ee51b5235540fa92b1176e33b47918df89913322464b8bb91cbe38b438786e108a64ad496d8de721863b946d44eb99cf20f8c75c8f5d235d3a268ba8c4d250648645e88e79010e443c6098ea30c12183430586071faa3a248ea92d31ae1475639d8ea30b861ccc38786e108a6126c24c8e2d23aa36fc9678cd899c71c7c1918ce299434b4c6b84e89a3563a8a8bacea323564a0c6268275221e2ef45cf82f924324d940229175191239e4744812f1942021c6528d8704d64d5c9698ecea2eb39e404381971d461cec2e18bb90c6a45d46d04b9fa5062e7c6268275221e39e40cb92ea9a5b313494192191cf2021c9b2827505f24014950910f194a065c5de81d91b3234b4948803106463da2696cd470182030c69682bb17e61d2290ccea323561cc29b1cea31c9e1cec2e18aa315864d8c7d18ca920b6483c90c8fcd19ce2972887c73b0fba443a802c31f06163b3a950cca505f24a848029235212d3da613a806322fe3da2887c73b1d4618d496992831cf2443c751873b0b86065c62682f923020b048c1900f0cfa44da8c1ce790e76313413a82f91d9e0c2c9b29283187232948c18bc924da00ec6a492a11c79443e751873b0b8639e431892d30e3e405c887873b0e3e3a8c2e186311cf2405c62692d32506065c17c936522ea0f94398928b01ae088c8f3814120b2026c793510fa25e09d462691ed05f23b3c1859365250639e4887819703121cc40d49011208e39e402b809d01363c9e793901f05823f2c95152839d461cec2e187350ad618c473c901725064b4c7b0925699933a8c39d86310ad6170c73c871f032e405c9698ed4a5073a8c39d85c30e6a15ac3188e7925a61c7c80b8c4d04ea0be476792831cf22f246648bd9053a49928f7c197030a4a0c5e48cc902222f648f7536585f23a8c73c82750e6e4d94880910925a641e4941928f219e3b3c5ec829d24c94d9639d87370aea3a8c9b290b926414d969b28e790e76313439a907918261cdc9698ce39d46170c73c819705f209d46b88ecf1a86061476a87330e2238b407c8ce2a0f339e46268bc91a5d4d9638f873aa523018c13280a0979f0c845e74f0d9e1a4a447279364a2ff065c8bf518f8dbe463a751ce790e723a8c83c873b0ad631346328c330e7a437c3998ff1128a4b4c92b8d9d21d624cc45f8d0d266d3fc67f8873a98cb1c7c39d50df9f623a8c83c87390e76313417e8e7921be1cf436781a10ad619746ce8c6525a624cc7d990191a2222fc4a2932d266f26f483c873b189a25f465f8fbb248e4cdc7518e790e7230cc39e86cf15ea3ec417e90490ad62b0c5498dcb0cba495c6ce8c651ec224cc924808d18fa2e6411e91fb26b229147858bdb217e4d8c99d8b031c3a4b6470c92cb11aa48ba7f8ce7921f24b4c6268c330e7a0684824856b1b8203bc3988ff12492324c92b8cfb091a0ea43258e629c332a4c70c934f1dee2ebc6548f16a0f3447439d4ea39d464b4c73c90790e72412439a8b9922ca434438f873aa2cb45949698e7920f2068439c873504ca) (ReplayFast.packedGroup 5 0x447c83687311c5a192c96b5039a3c21cc481c80870e663e048898dd71fb636fc5fc92b521f64a8482f51e1a02e1cf4976873b189a0c846d281f7056a09e48bf87390b863b3c17c92bf0c9647848d690ab1b5638b42838c951e121ccc8978e3b1b8947be38f873aa02f1cf480b90870e6a09e419091eea157119496b50178e3e1cea8f7d17f0e721cec2e18631257e1cf462691ef0ad6405a8bfc73b0e3e421c39e92bf00c645fc17c827921563edc11e8dde9d9f065c95f4bf9863a2fe47675087a10e1cc48d58ea2a10f421c38f873aa10f421c73c8733032e4b4c80a5087a10e447439d5087a10e291439a910f1e2629747518e79266a496c5518e4f23d233ec7d8871f0e753ec64de8fb1208a25f439d8ac3250615ac31885c31606405c7e48ef91e064b4c87c90211f5225148718c0318723eec39888c11266491c63e91252582492a63ecc7d15224d6475f525ba10e1cd488786e11d4647a467d925b0e754cd6843910f1d461cd439e852f0cba1b8439d856b24b611ac237933498733a8c84387350e7618c488784530dc239e42328c390646363436a873d0e3243e43368db305f24ac47678f4f06c237bc388873119923e8424d92b51ade30b42538d37074e139476350879cf21cec8438cbf25a61c7c5ca4cbf9cf2065c843808b0e7632fc09192d30e3e0622843ce79210e1cf417c8f130e6e32fc74d873b2126304c093812501fa40dc6a48ccf21260be418f8e231d9e2f745fb8e6e999f4a846678bdd2561304e39d871f1e261cdc73c8cbf1d36421c39e9093208a0be439d92831826443c7518d4f0e62141c60792d32036388c8368ecf23c237bc0d5871118020ebc325917d218636cc94d907ca10f1cec75190871cf24d140458cbf0e7630e4077803b0cba065c88786e119f64c2c831812125a6063a9a2ccbf221e3c4c39b873b187203bc73c803b0cba1b8438f9345244204848505345a68a324c67d930b25a6418c0908d6c997f411439d8e79032e443c22986e11d461c3c2e18cbf250646046198c030e62021c9184cbf954641144be8945197e2b0c39d8fb11e261cdc729910f14ba1b847518e790e7a2bd46e58c39210e24cc67d8d1119d6496c99693611afa452c5239327211a45143988f0d010e400c57a8ea31c9e2a8c561873b208a25f47d892d30e3e26f49ac8fcd1ff23e8c654905b1c56483c6438eeea21f1cec38f84530e1e3a8c2e3910f189a39e40cb8c3315ea25f461c89331a22329c3708ac31f62372c1d68e4f191e3c4c52e8737137a497473c81971d46171c6038c0508e2370c96e8fb30e61370e229870f1d46171c8878c4d1cf2065c619871b0cba))) (q (ReplayFast.packedGroup 4 0x326c928522da45a07dc8134ba998e21ce466292d3175239b4398873b0c96421c95f865d25e643cc97a91c124a1331684392d3198931c639d8e6d1d9e1cc463890870e6a1ccc6e4850721ba114c38787371ffe4afc7a493169cdb421c39d871f1cd9372639d8dc90e720bf484392bf0e66472c1908e1704fe39aa767cecf1ab24c1c39d8c4d210e0c848ce80f7196e1cc45ca808d1bba321482490b90e7135669698ecf1ab21cc473690869ab335645c88c8d0e76192c7678195257e421c32e86e11c66467407b904f1dea38b479091950e22336c9284b91a3561ce2646c73b1d9e065495f8b8f191a2e445c980f51a5e49248c68efb1e4239e47168639209a1974370904f23b2113c8388ff2a1731cec85c912e9b3331340cb8d99210e3bd40a7906d2102040c1428fbc98e31cc43258c709d9f1c7c39d52bf8e76313439e92bf1d9e405c5e4908725c637747a95017a10e405c2a2873b0c8e45fc39c85c31d9e4afc39e8d0108ca369438f873a9b4b0c846d28de91f56182487f8e2d2226021c39891e124ed340680b873b210e45fc39c85c3257e34045e787311fa21cca80bd0870e6e45fc39c873b0b86405c767873d05f24afc13c81f723de0c849768da508ca40e439e901704f21cdc8f7832125da11948bf87390e76170c17c92bf055a) (q (ReplayFast.packedGroup 2 0xc840cb909721023664716908706421cec73687310c964afc1d790dd08a61c3c0a88ec7186e327c7a493050a7a41449844d998e6636645c7808d19e948b67368731210e3b3c39a922d25a61ce46388cc51cda1cc439d82fd0c96421c7678735257e2ea433682b924ee4bcc719871f0e7538ce7198ed11c5a) (ReplayFast.packedGroup 1 0x39d911d1d9e39b48d587309d9f39b4398873b079e1ce47678735245a2e64843871f0e75421e03182fd210e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000800000000080002000000000000000044000000824200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000800000000080002000000000000000044000000824200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000800000000080002000000000000000044000000824200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 59, 86, 90, 157, 175, 215, 231, 235, 251] 0x800088000800000000080002000000000000000044000000824200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x11c63126e)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1d21c434849) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x165ec4298)) (leaf 0x1fa3ec6e8bd)) (.fork (leaf 0x1ba2744681d) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x134e6227c)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19226444885) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1c628c31823)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x12964b494)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xf21dc33837) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x2b5)) (leaf 0xf3)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x149e8c288)) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13a25442815) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ca354668c5) (leaf 0x10e615266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 51 7 (by decide))⟩,(up h 126 [125, 110, 94] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 34 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(start h 2 (by decide))⟩,(forced h 56 1 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x13a844)) (leaf 0x1f236464859)) (.fork (leaf 0x1e21c428831) (leaf 0xc3d8023c))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x17aeee2a4)) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x16a2b4548a5) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x13ee764ea)) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1622b4548a5)) (.fork (leaf 0x1fe3045f8bb) (leaf 0x108609264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x12fe5827a)) (leaf 0x1c236468861)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11e22c0780b)) (.fork (leaf 0x1622b454831) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1546a128e)) (leaf 0x2023e474879)) (.fork (leaf 0x1422644a819) (leaf 0x128820))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xb8569236)) (.fork (leaf 0x1a233c6588f) (leaf 0x114e2226a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 57 7 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 40 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 95 [96, 93, 127] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 36 4 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 46 7 (by decide))⟩,(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 103 [104, 101, 71] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x11fe38270)) (leaf 0x1b235464899)) (.fork (leaf 0x1da1c43684d) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x14f8ee)) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1822844c821) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x140850)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19623c45883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1f23643c859)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x104e02262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x12ce52278)) (leaf 0x116a2b)) (.fork (leaf 0x1f21e434859) (leaf 0xce595242))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1d62ec568ab) (leaf 0xf85e925a)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x14fe9828c)) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1422644b895) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb55632c4)) (.fork (leaf 0x19a32c4584b) (leaf 0x111e1c268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 35 5 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 101 [102, 69, 37] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x126e46274)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1ea1e43a835) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1857032aa)) (leaf 0x5b036)) (.fork (leaf 0x15229c51827) (leaf 0xf35df258)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1438d6)) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1a62cc4b893) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1822fc50841) (leaf 0x10be10266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13e84c)) (leaf 0x1d2394718c5)) (.fork (leaf 0x113183) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1322540c815)) (.fork (leaf 0x1141b3) (leaf 0xfddf425e)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x14a864)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbad6e238)) (.fork (leaf 0x1e2384688c9) (leaf 0x118e2a26c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 60 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 96 [95, 80, 32] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 3 1 (by decide))⟩,⟨(up h 104 [100, 112, 120] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x11de34466)) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b43584d) (leaf 0xbed7623a))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14e86c)) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1422744c821) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x136e6627e)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1922a44c889) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x19a32c2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x13c8c8)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x106a0b) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x2bd)) (leaf 0x670ae13c24045086)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0xf75e725a)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x14ce9228a)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb3d60234)) (.fork (leaf 0x1d633c668cb) (leaf 0x10fe18268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 31 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(start h 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 101 [102, 103, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x124e42482)) (leaf 0x1fa3846e8db)) (.fork (leaf 0xfa1e43a835) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1548f8)) (leaf 0x4c018)) (.fork (leaf 0x1ca2a452885) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x141e7c284)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a625c4a893) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x130e5a27a)) (leaf 0x1ca38c51863)) (.fork (leaf 0xfe1ec3783f) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x15e23c1780f)) (.fork (leaf 0x1762d459833) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1576a754c)) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xb9d6c2d6)) (.fork (leaf 0x1e2344668c9) (leaf 0x116e2626c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 33 3 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 59 1 (by decide))⟩,(filled h 11 (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 47 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 104 [102, 100, 120] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x121e3c272)) (leaf 0x1f23846c899)) (.fork (leaf 0x1de1c437867) (leaf 0xc1d7c23c))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x151872)) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1c629c51883) (leaf 0x12b826)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x13b66f280)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x19a2b44888d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x15229444885)) (.fork (leaf 0x1fa3045e8ad) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x12de544a6)) (leaf 0x1c237c68861)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x122894))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x9a11406805)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12e82c)))) (.fork (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x1478de)) (leaf 0x2023e47b879)) (.fork (leaf 0x1422644b819) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11b806)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x11361f43c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 94 [96, 86, 126] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 35 7 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x128649490)) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1e43b867) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x18c7112ae)) (leaf 0xc3)) (.fork (leaf 0x16e2a453827) (leaf 0xf4de2258)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x144858)) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x12689c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb0d5a2b2)) (.fork (leaf 0x19a32462845) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x133e6027c)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x14226410819)) (.fork (leaf 0x1ee2dc53897) (leaf 0xffdf825e)))) (.fork (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x14b8e6)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1422744d895) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xbc571238)) (.fork (leaf 0x1ba3646a8d3) (leaf 0x11a62d26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 34 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 62 7 (by decide))⟩,(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 98 [100, 102, 34] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 3 4 (by decide))⟩,⟨(up h 106 [105, 108, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x11d633270)) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf61ac3182b) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x14d8ea)) (leaf 0x2023f45e87d)) (.fork (leaf 0x1c22844f899) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x13f84e)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1922a444885) (leaf 0x124818))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x820fc1e83b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x12a64d498)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1ee1e43b837) (leaf 0xcbd90240))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x2b9)) (leaf 0x7f07e)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x12d8aa)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1458da)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16e27c4c897) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11a804)) (.fork (leaf 0x1ca33462885) (leaf 0x1348b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 31 2 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 126 [128, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 34 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(start h 4 (by decide))⟩,(filled h 62 (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 98 [102, 114, 66] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x124641274)) (leaf 0x1f23644c859)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xc458123c))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1538f6)) (leaf 0x2023f4708c1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xf15db256)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x142854)) (leaf 0x1fa3b46686d)) (.fork (leaf 0x12223c4380f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1822f4588ad)) (.fork (leaf 0x1fe3045f8b7) (leaf 0x108e0a412))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x13065927a)) (leaf 0x1c234450861)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd259d244))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12223c0880f)) (.fork (leaf 0x1e2304588a9) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1488e0)) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x14226444819) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1c2344678cd) (leaf 0x13683c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 33 2 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 71 [72, 67, 7] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 95 [96, 91, 127] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 36 5 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 104 [103, 102, 112] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x120e3a272)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1de1c43786b) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1508f0)) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c62ac538a3) (leaf 0xee5d5254)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x13a66d280)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x15a23445885) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1ce38c33863)) (.fork (leaf 0x1fa2f45d83d) (leaf 0x105603404))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x12d653278)) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xcf597242))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x9211404805)) (.fork (leaf 0x1d62b45588b) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x150e9a28c)) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13225c4a819) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xb65652c8)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0x112e1e26a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 32 2 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 94 [93, 126, 30] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 35 6 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(inc h 45 7 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 1 6 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x13b8c6)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d42a835) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x188f0a2ac)) (leaf 0x60040)) (.fork (leaf 0x16e2a453887) (leaf 0xf3de03be)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x145e84286)) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a62cc49883) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x119882)) (.fork (leaf 0x1aa334648c5) (leaf 0x10c611420))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x13365f27c)) (leaf 0x1de39c718a7)) (.fork (leaf 0x3105209411021441004) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2cc53897) (leaf 0xfedf625e)))) (.fork (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x15eeb6294)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xbbd70238)) (.fork (leaf 0x3a03c0700d119c32048050) (leaf 0x1378be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 61 7 (by decide))⟩,(filled h 31 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 42 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 3 3 (by decide))⟩,⟨(low h 104 [103, 100, 112, 120, 72, 40] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x11ee36270)) (leaf 0x1f23846c8d5)) (.fork (leaf 0xe21b43284d) (leaf 0xbfd7823a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x16ced229c)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844c891) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x137e6827e)) (leaf 0x1f23a454869)) (.fork (leaf 0x1922a444809) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1822f45d89d) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x12c651278)) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1f21e43a869) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x63e)) (leaf 0x790da1ac35061092)) (.fork (leaf 0x15a2ac5188b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x14685c)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e25c49817) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb45612c0)) (.fork (leaf 0x1d63346588b) (leaf 0x110e1a268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 53 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(finish h)⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 101 [102, 117, 69] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x125e44274)) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d432835) (leaf 0xc6585308))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x15587a)) (leaf 0x5602c)) (.fork (leaf 0x15a29442825) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x142e7e284)) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a62cc4a893) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1a2334648c5)) (.fork (leaf 0x1fe2fc5b83f) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x13165b27a)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x123816))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x3a06c0a813)) (.fork (leaf 0x16e2cc51893) (leaf 0x12f82e)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x157ea854e)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11c808)) (.fork (leaf 0x1c234466891) (leaf 0x117e2826c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 60 0 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 95 [91, 127, 31] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 47 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 3 0 (by decide))⟩,⟨(up h 104 [102, 112, 72] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x122e3e272)) (leaf 0x1c23644c859)) (.fork (leaf 0xe21a428831) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x152874)) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a2a4528a3) (leaf 0xefdd8256)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x13be704de)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x19a2b446885) (leaf 0x12581a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1422744c895)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x13d8ca)) (leaf 0x1c23746c8a1)) (.fork (leaf 0xfe1f43d83b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb21240c809)) (.fork (leaf 0x1822c4568a9) (leaf 0xfadee25c)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x153ea028e)) (leaf 0x1f23d474879)) (.fork (leaf 0x13225c44819) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xb7567236)) (.fork (leaf 0x370680cd1943104604c) (leaf 0x11462126a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 46 6 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 2 1 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 70, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x128e4a492)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x18ff182b0)) (leaf 0x6604c)) (.fork (leaf 0x1d22a453889) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x148e8a288)) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1aa2644a885) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1ca32462885) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x13466127c)) (leaf 0x1d239c648a9)) (.fork (leaf 0x15226444887) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc21741081d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x130830)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x14c868)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13a26c4a88d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xbcd722e2)) (.fork (leaf 0x1ea35469895) (leaf 0x11b62f26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(prev h 34 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 63 7 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 43 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 98 [100, 114, 66] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 106 [105, 122, 74] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1388c0)) (leaf 0x1c23646b899)) (.fork (leaf 0xde1ac3184b) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x14d86a)) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x134e624c2)) (leaf 0x1d2394648a9)) (.fork (leaf 0x13222442809) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x15229c14827)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x129e4c496)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x2b7)) (leaf 0x7c078)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x12d82a)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x14585a)) (leaf 0x1fa3d45a875)) (.fork (leaf 0x16e2644b893) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb355f2bc)) (.fork (leaf 0x1aa33462885) (leaf 0x10e615428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 126 [125, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 34 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(start h 3 (by decide))⟩,(filled h 59 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 98 [102, 106, 66] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x13a8c4)) (leaf 0x1b23244c859)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x153876)) (leaf 0x2023f47c8c1)) (.fork (leaf 0x15a2a452885) (leaf 0xf0dda256)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x13f6774ec)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15a2744680d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb215424819) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822fc5d83f) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x12fe584ae)) (leaf 0x20238468861)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1822c456831) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1546a1540)) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1b22644a819) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xb85692d0)) (.fork (leaf 0x1de33c6588f) (leaf 0x11562326a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 40 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 36 4 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 46 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 103 [101, 119, 71] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x139842)) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1c43786b) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1706d929e)) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1c629c528a3) (leaf 0xeddd4254)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1408d0)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1962ac4788b) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ca38c32863)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x12ce524a2)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xced96242))) (.fork (.fork (leaf 0xce12423807) (leaf 0x10a20c02803)) (.fork (leaf 0x1762b45582b) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x15069928c)) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x13225c4a889) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb5d642c6)) (.fork (leaf 0x1a23346284d) (leaf 0x1358ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 54 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 35 5 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 102 [104, 98, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13b846)) (leaf 0x1fa3846e89d)) (.fork (leaf 0xfa1d432835) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x15687c)) (leaf 0x5d03a)) (.fork (leaf 0x16e2bc548a7) (leaf 0xf3de0258)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x145683286)) (leaf 0x114a27)) (.fork (leaf 0x1a62cc4d893) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x119802)) (.fork (leaf 0x400608be1702c050040) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x13e8cc)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3105209411822042804) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x7a0d40e815)) (.fork (leaf 0x1161b3) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14a8e4)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xbb56f238)) (.fork (leaf 0x1e234464851) (leaf 0x13783e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 61 0 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 42 5 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 96 [95, 92, 88, 80, 128, 32] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 3 2 (by decide))⟩,⟨(up h 104 [100, 120, 40] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x11e635270)) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1c436865) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14e8ec)) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1822844e821) (leaf 0xec5d1254)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13766727e)) (leaf 0x1f23a464869)) (.fork (leaf 0x15226444809) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1822f45d8ad) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x12be50278)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xf21d434859) (leaf 0xccd92242))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x2bf)) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762b4558a3) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x14d69328a)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e2644b817) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xb4561234)) (.fork (leaf 0x19e3346584b) (leaf 0x110619268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(start h 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 101 [102, 103, 37] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x125643274)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ea1f43c875) (leaf 0xc5d84306))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x181efc2a8)) (leaf 0x4e01c)) (.fork (leaf 0x16a2b452825) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x14267d284)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1a625449883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1fe2fc5d83f) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x130e5a4b2)) (leaf 0x1d638c51863)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762dc59833) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x157ea8290)) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xba56d2d8)) (.fork (leaf 0x1a233464891) (leaf 0x11762726c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 59 7 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 95 [93, 127, 31] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 36 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 47 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 2 7 (by decide))⟩,⟨(up h 104 [102, 100, 72] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x12263d272)) (leaf 0x1f23846c859)) (.fork (leaf 0x1e21c436831) (leaf 0xc257d23c))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1776e72a2)) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1c62ac51883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x13be70280)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x15a27446885) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1d232454889)) (.fork (leaf 0x1822f45683d) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x13d84a)) (leaf 0x1c237c50861)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd0599244))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x11e21c07807)) (.fork (leaf 0x1622bc568a9) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x15369f28e)) (leaf 0x1f23dc74879)) (.fork (leaf 0x1b22644b889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11b886)) (.fork (leaf 0x3b0680cd1943104604c) (leaf 0x113e2026a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 56 7 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 94 [96, 86, 30] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 46 5 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(low h 102 [101, 104, 98, 118, 70, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x128e4a276)) (leaf 0x1fa3746685d)) (.fork (leaf 0xfe1e43b857) (leaf 0xc958b240))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x158880)) (leaf 0x64048)) (.fork (leaf 0x1ce2a453827) (leaf 0xf55e3258)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1448d8)) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13a2644a815) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb155b2b4)) (.fork (leaf 0x1aa32462885) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x133e604be)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12e23c44887) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1005f925e)))) (.fork (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1626bd296)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1422744d88d) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xbc5712e0)) (.fork (leaf 0x1ea354698c5) (leaf 0x11ae2e26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 63 0 (by decide))⟩,(filled h 35 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 98 [100, 106, 66] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 106 [105, 98, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x11de34270)) (leaf 0x1b235c64899)) (.fork (leaf 0xfa1c43686b) (leaf 0xbe57523a))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1696cb29a)) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1c22844e899) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x13f8ce)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15222442809) (leaf 0x124898))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x19231c24847)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x13c848)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x2bb)) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0xf6de625a)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x14c69128a)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16e2644b887) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11a884)) (.fork (leaf 0x19a31442845) (leaf 0x10f617268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 52 7 (by decide))⟩,(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(start h 5 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 44 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 98 [102, 66, 34] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x124e42274)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x17e6f52a6)) (leaf 0x42004)) (.fork (leaf 0x15a2a452825) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1428d4)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x340580a012223044010) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x1822fc5b83f) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1306594b0)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xd259d338))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13e23c0f80f)) (.fork (leaf 0x16e2d459833) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1576a7290)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b226444819) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xb956b2d4)) (.fork (leaf 0x1c2344668c9) (leaf 0x11662526c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 58 7 (by decide))⟩,(filled h 1 (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 36 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 47 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 104 [102, 100, 112] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x12163b272)) (leaf 0x1c236464899)) (.fork (leaf 0xfe1c437867) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x173ee02a0)) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1c62cc538a3) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13ae6e280)) (leaf 0x1d638c658ab)) (.fork (leaf 0x19a2b44688b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1d638c35863)) (.fork (leaf 0x1822f45689d) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x12d6534a4)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x122814))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11221404805)) (.fork (leaf 0x1d62b45582b) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x14785e)) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1422644b889) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xb6d662ca)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x11361f26a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 94] (by decide)),(inc h 55 7 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 35 6 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x128649276)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ea1f43a835) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x15787e)) (leaf 0x43)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xf45e1258)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x146685286)) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x13225449885) (leaf 0x12681c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb0559232)) (.fork (leaf 0x19a32462885) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x13365f4bc)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3105208c11021441004) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x13225c0c817)) (.fork (leaf 0x17e2dc53897) (leaf 0xff5f725e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x14b866)) (leaf 0x1fa3ec758db)) (.fork (leaf 0x11519b) (leaf 0x129822))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xbbd702de)) (.fork (leaf 0x1131d1) (leaf 0x119e2c26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 62 0 (by decide))⟩,(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 42 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 98 [100, 102, 66] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 3 3 (by decide))⟩,⟨(bitC h 39 1 3 (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x11f637270)) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1c43684d) (leaf 0xc057923a))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x14f86e)) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c230450899) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13866927e)) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19623c4688b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1b634c2d853)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x12c6514a0)) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x1f21e43a859) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x15a2ac5182b) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1468dc)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb4d622c2)) (.fork (leaf 0x1d63346584b) (leaf 0x11161b268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 38 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 35 4 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 101 [102, 117, 37] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x126645274)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xf21d42a835) (leaf 0xc6d8630a))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1558fa)) (leaf 0x5a034)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12c828)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x143856)) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1a625c49883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf216424819) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1822fc5e841) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x13165b4b4)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3043085109211421841802) (leaf 0x123896))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1a624c29813)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x12f8ae)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x15b6af55c)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xea19431825) (leaf 0x11c888)) (.fork (leaf 0x1c234466851) (leaf 0x11862926c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 60 1 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 96 [95, 94, 32] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 36 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 48 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 3 1 (by decide))⟩,⟨(up h 104 [102, 112, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x12363f272)) (leaf 0x1f236464899)) (.fork (leaf 0x1e21c434831) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1528f4)) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x15229451885) (leaf 0xf05d9256)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x13e6754e8)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2344280d) (leaf 0x12589a))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1c236450899)) (.fork (leaf 0x1fa2f45689d) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x12f65727a)) (leaf 0x1c237468861)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c4568a9) (leaf 0xfadee3da)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x153ea053e)) (leaf 0x1f23d46c879)) (.fork (leaf 0x1b22644b819) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xb7d68236)) (.fork (leaf 0x3b06e0d019a3286204c) (leaf 0x114621440))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 40 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 36 3 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 46 6 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 2 2 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x12964b276)) (leaf 0x1fe3846f8db)) (.fork (leaf 0xf21dc33857) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2b3)) (leaf 0x73)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0xf5de4258)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x14968b288)) (leaf 0x1f23d45a875)) (.fork (leaf 0x13225442815) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb255d2b8)) (.fork (leaf 0x19231442845) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1346614c0)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15226444885) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1422741081d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1308b0)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x14c8e8)) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x17a2844e81d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xbd5732e4)) (.fork (leaf 0x3d06e0d81aa3104a054) (leaf 0x11be3026e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(start h 1 (by decide))⟩,(forced h 56 0 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 98 [100, 66, 34] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 3 6 (by decide))⟩,⟨(low h 106 [108, 110, 98, 122, 74, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x28a433b4a6b945219d2521ca430cb929a6521865a9447288c3264a679446192a4acc9590c7929964ac863a944b28943164a3d947a186a531ca3d0c3127e64fc860894c327e430349f793ee177a52fc9f70bb9288651085cc94bb28842e54a5b927e16da52cc54106dd295e29c826e94ab03d42974a5381fe14c2528ca4100be0ba41408526949f150c526c4c709c9292e29a811b0275260e0f2898303d12926198833b13e9291e0a28154948b12ec25e80f092a7085410c89f294032214500888693ff1db44ff876e946328b43588a3112a528fe035806d0a6227bc1678a0713e128b65148a2d147d28c65168a310cfd28a65218a290cbd28b65148a2d0cc5290e32b86591483290429582bb058214a402d85269483018402b8527057e14a251fc67b0d221a4c4d48674945328a4511864e945328a44ac863e94532894514862e944b28f4512861c947b185430b8a37946e14ac151852c946f00e4293829f0a5928ce51a8a330e0928d637b8a050df128ce5198a31145a1bcc37086e3147628d434a867d0cfe19b433786610cae196403782d10a5128d65158a33144a28a44ac8a2d14461bcc51d86f50dba28e436486af146a18743178a370c7e193c3314a3b8dc61b8434285790d0d28e637186e10d6e15fc35c4a37944a28a44ac8a230dc61b8435786b10d3a1a7c348867b146a1874317863f0c9e197c32b865901120be42954a358d3e1a7437186e10c2a185c04582fb0a5528ce5158a330dbd28ae36889fd0da528ce5198a2d14621b3436786b70d7228ac330867f12a61abc517c69d0af61a7a4a9c9530d2928ae35c86b70cae15d432c4a31945a28c43334a2d945a288c3284a2d945a25643204a2d945228b43184a33944a28ca514ca251452187a512ca2513f2182a512ca2513ee28842fa85f70bda17bc2ef85cb0b8a155c2e34a33946628a45168a311446256435a89530d2a1acc34f869d0c3e18c432086510cce19fc33086630cae1964327863f0c5e187430a8617011a0bf42954953946228944fc8a29145a256451189a912a6289c33285f50cfa182c34b861f0cf218c433086410ca128c65188a230ca528c651889590c8528c65168a310c6528b65148a2d0c4528a651489f90c1928a65128a290bf528964fb8a250bc127de2ec89f70bb5289e3438a270d0928ce5198a2312b228c451689f914521a6434d86850d0e26a433e89530cca194c32186330c4618342fc8a278bda157c2f749538d0e1a1432b85710cb126a634386850cda15dc3374a33946628b45188a2312b227e451286810d0619b433789a90c1a188c31986430ca6199433386570cb2194432086310c3e182c4a985e10bea17b42f7807105a614a24a9c5d912a6176a4d4ca29144a17e42fd85ef0bc226a42ed4a339466288c4ac8a31145a27e45148a25144219a433586570ca6190c31986210c46185430685f90bf617b42f1800d0b8a172a516c9f9145a183a4fcc60313f21812519ca2314661952511c64714061922519c959146619124acc63713f618e2519ca31146618d2518ca31145a189431386150c1e180c4ac8604946728cc5188628946728cc5118612946728cc5138600946728cc51585ea946728cc51785d69467252c4a485c29463288c51686109447289c51185fe944f28ac51385e8945728bc51585d4945f25244a385c0945b288c51485fc9447289c51185e6944f28ac51385d29457251c4a285be9453288c51285e49447289c51185d0944f25144a185bc944b288c51085ce9447250c4a085ba9443250449f85b8943f246c29f89189427284c40f4a1d9426207250dca13103528665098818942f284c40b4a15902a284e29b8812942300242cb800a941f00242ca800a941b00242c9800a941700142c78006941300142c68006940f00142c58006940b00242c0800a940700142b78006940300042b5800293ff00042b4800293fb00042b3800293f700042b2800293f300042b0800293ef00042ad800293eb150429c855093e714fc29b854e93e314e42a0854c93df14dc29f854a93db125c00549eb892a002a4f4c4930015279e248800a93cb123c00549e388ee002a4f0c4750015277e238800a93bb11bc00549db88da002a4ecc00b08d600224ebc00b08d200224eac427000d274e1fe800693a30fec00349cf87f2001a4e6c3e30005272e1f0800293930c6c00549c78632002a4e2c3170015270e18a800a93830c4c00549bf856a001a4dec2b3000d26ee158800693730abc00349b7855a001a4dac2ab000d26ce15480069363000c1528000935f0a4c00149ad8522000a4d5c28f000526a613d8002934f081400449a5840600224d1c1f5001126860f98008933f07bc004499d837a00124cdc1bb000926660dc8004932f06dc0024995836a00124c9c191000926460c78004931f0634002498d831600124c5c189000926260c38004930f06140024985830600124c1c181000926060be800492ff05ec002497d800a05e4003497b800a05dc0034979800a05d4003497782d200024bac167000125ce069800092e302d4004496f816600224b6c0b1001125ae04e800092d3026c0004967809600124b2c0490009258e023800492c30114002495f808600124aec0410009256e01f800092b300cc0004957806200024aac02f0001254e00e800092a3006c000494f8032) (q (ReplayFast.packedGroup 6 0x840168ae30a4d2f8e2a1841909d12a4e549822909c52f8629581c3010a02525efc52f01da2bdc54984e297bb14bc0318a9897b7095c2a14bd98a520a14146852700a62c624e0c34113820cfa5ebc2530a852f5621181ad0a512d5e2958a37053a2d5a5e9c27f0a4d2f4602e89ee979f08fc12d4bcd824604f25e5c123024e151429884c70a212f2619f834908f6270e4e189f4978f126c29e4bc5815a0792566c0a915992f0e2018aea97830284537c05500e928c657b896f1531297602889ee944309d429349a982560eb42984a3b8a6227d4560836d070d28ae193832115f927e6294830705d22cf415c8b60947b03740728531098e28e65608386944f289c3464a33946628d651a8a391452290c5118959144a28f44fc89f70be617bc2f68a2b051614a2515ca391452290c5118959144a28f44fc89f70be617b451586ef0dc229ac039866c947328e45168a2b0dde28ec3464a3994561bc453b86ef14721b12513ca27135229ac3474a27944e27dc2f989f9147a28944ac8a23148626a433949f793ee288452d85b50b6629742e285530b8d28ae5158a3114da1a7c34e8a6f0d6e15ec35c4bbf8a5a1dfc1b0877c977b2ef429983950fc92ef65b587e497772eec2998bbd0a6a1fd409387f297772eec2a287f507561fca5dec7f516821fca5ddc7f5167e1fca5dcc8a5140e229a5dbcbb70a56233c0e688cc976f233c21e88cc976b23c450688f2976723fc5c688fc9763240c508890495c324b44978ae1175f13f42994ae1925e2ccc4964b9f923a2e7c2a18ae1123d2e7e48e84bd123d2e764918925173a2cbe5978544973b2e745cf8542975b03740784bab856e27c254fcaf9153d2ea62958093011e15b44c0c1e503d2260c4c0899b13dd25e655884c7152d25ee41083b910452c46588835d0a6925f6295897d12f625e408c8b6c974f0e142984ba5827214d25d1c52b146e0a7458d80530a4d2e5e29a80d7172d2e861b380e70a612e7e491823d12492e764918ab112492e6e08685329733259c4f74b5f85da14a25c1c52900aa2e0a4dcc52704f20bb44dc8b5e972f04d429a4b9582a6151a5becb7d0a892e4e33682cb0cdd2e4638c83390e352e3e19a8548971b07fc1008543091614ea5c5c53d07b216b41eb4b89837e07144f74b8783b62da25c2c549066a09f41a44b8380522c625c0c2730a4d2dfe0928123024e15142988b7d898e2dca5bdc545165e2dca5bcc1570aaa2a525bbc9f914792dd62a181ab04ad2dce289854496e3069c0f24ad787862b5a5b7c821078e208a5b6c52b168e27bc028809496d7045c296839b0a692da60c981e696cf07a40f2819d169d2d960288063169d2d8e2958b1b0126018c5a34b6185862d7e16489f096bb00dc02f8b1a96b714542a24b5987b214f25abcb1b16ab017c2934b3d85d614a25a0cb4116792d4e29e815f0ab205925a8c3a1074a14cc06e8530969f07540ec89ee969b0e1c2984b4b81e614ba5a4c28909120cfa556c1fb155a14ea5a3c081010a27ba5a2c54308322ac42744b4387920f342a44b41825e0e8c2994b3f825a04c429a8b3d874e14c259dc407082227c259cc5350152046c09a4b2f965e134c2984b378a5600dc0484b35818a27ca599c4f504ca1512598c4eb0a852cbe55882450a852cb604b852a96570bc42944b2989c6150a593c0fd0a612c9612a854296470c842964b21821614ca58fc4a30a592c7613f833e952708ac54985429637023c2954b1980ea14a258bc1550a752c5625484a713e92c4e25784b113e92b061978ac09623036c1ae8134961f0454586c12502752c2e2108b09836614ea527c5430a3a293a526c5430a3e2932581cb0311652c1e58188b4960b2c0c45b4a0f941e23ea581c8af141222c2507c8f7141e23e2569c35115a52b9e57388c696032b9c4644aff95ce232a57ec0ed0a5d2bee50681f095f3085c10989f295ef14bc11480ec95eb1224246853b02d62bce0ad853a95e3122424681590a752bbe0d1819913dd2bb619c80c30a612bae214842f13e12ba629780dd14a92b9e4618a0b11892b9613f8ae3863e0d22570c23115bf130c2974add8a6a02b409a4adb89d2150a56cc42d086e27c256bc4b9086a0ffa56ac5110a892b4e1a589f495a3139c2d884e2959f107c212853b159b05bc0f24acb80460a1c2934abb8802151428b840d15752b2625282110a792b1e05583090a552b161ce852c958710fc4f84ac1866e27d255fc0550a552af62a2850b08a6144255dc9f1087e2ae62788510956f11ec24089f4956b0d341aa89f4956714d406b80ad026e161409a4ab1899e132429882470a892abe02a80ec955b07f40ff8289067d2aae0e581c70a560a8429e4aa98a52007c553c05900e92a96192831d13e92a8e1a0833f13820c944fa4aa184be13fc2a24a9f84da151254eca0f13e52a6e0cf819513dd2a66078852e952f09ac2a24a9582ba14ea549c4bf046e14ba548c93d12992806500888e951f28044464a8d9402222a545ca01111127fe4ff877a951327fc3bc4a8793fe1dda542c9ff0ee92a0e4ff8772950327fc3b84a3394661c5a51aca350e0529fe51a870094fb28d437f4a7b946a1bf253cca350df528ae51586dc94ef28ac36d4a7594561b62539ca2b0dad29c651586d4946328c43654a6f94621b22516ca2d0d5929b651686aa9453) (ReplayFast.packedGroup 6 0x106c2a14bef8a7a10c41f78c24976f14a41448b3c95ff212c4314b019096217a583c827106d2856413883c9817302c50a4c158f463052609c7a318252efe5df879296071ccc3a44a0f941e1d3a532c7330e9d29e6386871e94e329c453c4a17942e29945818b0716022bfc5db8bef176b2ed4507ca0f176629ec5138b9e959f10645674a27944e2dda5e6cbcd0a6927de4fb8a2494d727dc5354a2993ee28a2604c9f71811285e4fb8a1694cb27dc5324b0393ee2c0a583c9f7160d2c064fb8b0095ff27dc57f4bb793ee2eda5f7c9f717dd2ed64fb8bb4941f27dc5074bb393ee2eca53dc9f714f52e7e4fb8b9e96ef27dc5bb4a2793ee289a511c45105ed29a625983f6948712cc1384a2d849202fa514ca291459302651486a694d729ac6044a25944a1a8a604ca250d51289e5128a2695c32b8449a4b9d92262e725d8cbb11219303e607890c97e72fcc6044bbb97763022540cbf311c1306e5dd88e0940321bc5004c0d90de303260cc86d18192fee42288589427284c4184c0198022fea582cb0517f5287e3ce87ac93ff1d5c4ff4a3394661d0253bca330e7d29b65368a76945b28b450f4a25944a1a2a5f6c9371271297e2e28a5e97eb2fd45f64c0997ea238a603cbf511b92ee65dc88da97db2ee446f4a25944a19ca514ca2514512b864958ae0973b245c5ce4bb191da2ec2607c8eb17612fce44e8bf29777226c5f94a0191062802606c88114012a3e43f8a8e97f321f45474a8d90f62a325fbc87915192a2e43b8a8a97d721d45454a17942e20e2532ca651051285e5328824942720445094a1d901e287250dc80d143528664058a1896072c0c50b4a15900e285a532ca6514292c0e532880897f71f8c5fd4bfd8fc22ff25ffc7df17fd2ef63ee8bfe98231f6c6084b07960e2ef2605c7d7177929965328c0a960f29943ec4c018f863002582c7c11801300e3df8c0295cf1ef46014c058f76301260ac7b91829305e3db8c1496032c0460b4c138f66305a532ca6518252c063da8a6594ca1e8257fc7a514cb29943c84bb794ca1e524ffc76b13fd2a263b48a8897e31d9c5444a878eca2a1a541c763150d2a163b08a8497df2fbc5414bbf8eba2a0a532ca65177d2fbe3af8a6594ca1d1a5dac74b14cb29943984a0f8e6a2996532871c97671c84532ca650e1529ee532870e94ff1bb453f4a7d8dd629f25cfcb9f14f529e63738a7a94cb299453c4b9f94ca1ba253bc6c714ed287e3628a7694eb1b0c53a4a738d8229d25bbcb7714e529c635e8a7294cb29945384b778d7e299653286a0944f29943524a299452289a535ca6b144d29963448a650ce127de4fb8b76952324ec5484a5f8b66297a5cecb9d143e2e7a5d8cbb11766283c4778bb497e72fcc5f74bf597ea2fc25dccbb9176d2fce5f98afe97eb2fd45804bb997722b9a5f9cbf311812fd65fa88be97732ee445e4bf397e62c125facbf5160d2ee65dc8b0297e7228c5f94bf591422fd25dcc89f177128564028a1497f72fec5f54bfd97fa2fda5ffcbff17f130466088c0c977b2ef45dd4c0b98161f546074c138f62304a4ffc9ff17d92a265448c06950f2a1c6044a85950a3062541ca8318352efe5df875b150129e63728a7894e31aec5384a25944a290a532ca6514d128965128a2294cb29945334a25944a2562532ca650c56298c2f88a6094bf297c52d85c8975f2ccc5d74ad7835226065ea853a96d72dac1ca8532937326e42944ae380522b8a4afc95f1301294602a8a5097470a845d14b5785422d5a5e6c11117992f2e0928bca97b30a245ec4a07940e2b5a63fca3700752c3e587853498fb280c0264c7b821e14ca63cc3590a5931de1d9853493fb27f41814c7582c214f2639c1570a7531c6129854298df143c2a24c6d8a1a1512635c3810a6131a6272854298cf0dfc2984c65871214c2631c3870a6131861c1853098bf0f7429e4c5d87ae14f251fc067147d316e084853298b30f6c29e4c5787be14f262aca0d08e5314e03c852898a303bc2974c4f84b2150a568cad10a85313609a8534989704ec29a4c4984f2149a623c2770a4d3116049852a988701dc2944c4180f614a261fc2e90a5130f604a852a9877057c29e4c39940e05fa61bc1650a7930d60b1853c986702442954c3185de14a2617c0170a4d30b600a852693f727ec15349e193d22782615c0df06d614c2614c02b050614a2613c52900ce013c03c4c2587aa14f2611c52900b2008403a4aa196662a842994c21890611f44fa4c1f80ca01a44f74b2f940e0ffa523c53b035e05ac0108a469387048c094853309e615124f0c9e113852ac65588b2e983b05b40f249f793ee17ca5dfcbbf0f01306e5df878298332efc3c24c178f8a1f2260ac7c50f95304e3e287c6977b2ef43f44c11977a1faa607cbbd0fcd2eee5dd87f8981b2eec3fd4c0b97761fda5dccbb911512ede5db88d098132efc3c34c07977e1e22602c7c50f99300e3e287ce98031f143e84bff977a1fb25fecbbd0fdd2fee5de87f097f32eec3fe4bf797761ffa5facbb911552fce5dc88ac97e32edc4694bef976e23525dacbb511e92ece5d9890097632ec44834bed977e1e2a5f5cbbb10012b865708930946b28d438a4b9f973e24825cecb9d124d28ce519872c97d30d5c1a789f497cf05b40f64be58a52264c4c28078956308f4558854295c7))) (q (q (ReplayFast.packedGroup 6 0x7ec29d4afb81722bea66dc5430a522f940cd8b2499b32cc42d78ada99af074c29e4ca3967e328a66ac5a70a5932f665e834699a712dc65a8a4499a3052c58b495386520f1462a4ccf8902333a502c911140a243a4e4c9c9188d32e62968cb9073e14aa523c53b03f6291a502ca0512a5333e26384b709d9333641a85871065332e410814d10453326294804f14aa25946294cc78252312a662c1231895329657e8c7112e63292576c85d0b12216a65cccb915da14a2661c4a716f5283641083bf104532e665c852f073a14b24d4c47908fe27d2633c83502a220ca65cccb9073a14b24e1ca37163e270a660c53501b631325e2cc8b0a652f5e611853a997b166c1a44cb98a5214d40508cb918952b8e1cf852c994b2e3419f4c39845e30e265cc52900aa32e429a8ca515c6036c65e823103562f5a4adc391073e14cc4b4cb4719752f5e57e89730a52028458c8bd715962e3419f4973864e14b265ec53515c614a465c8ca5197a06ac4b980db0a5201540508c53163225a4565895b129e2f14660853c93870c0458d4cc18a5a0e446608532978b2c7c21c8431187a2c6c0f58bc512ae25d42a34cbd997a14d45718529197232942858cb7138606ac29980db0a5201540508c5316322b2c2968cc1873e32ec0818a9914aa08bc1938b47067e264c5c68b24938714d44e18529147e036c06c81ab0a5a0e7c29a8533024a151409385310a5201540508cc1064e2a9452a84d1066e040c0728c67135230f2660c52900aa2c645658533067e2e346388b25045e2f946608b4716593306294805516322b2c19f8b8d164a2f942998c530a5a14f451b8c79198228346618c3d198a038c5c44cc58a66295462d800f12da033c63f80bd145b28b401e4cc382062a6452a822f001e2d1c2938993078a2c945c68c54998314cc298852900aa2c645658ac1068a2e346388b25045e08b45f28b47191632fc0718b88997f14cc52a8c5b12da034454e8be8997b169c2964cbb965a158c61e4ae38a5214d40508c4c958b0d2419f847f158127f622289fc95472a8c2944cb999722b142974cb9958a14a402a85350142329465c84bd09ba2b8c06d852d19220cfc56581ab16312a8e1428acb0a7606bc58c4ae38a5214d40508c4c997314a429a80a1194a32e46254aa78382073c4f74a3f89f213bc64e4cb98a6a14a40508055189a036c65c8a3f163e142c65b89c30a6614c40928545098e13bc2968aa70902122455b8ac10a7606bc5718b18954f14a4276859116322a9c5658337154528fe29480a100aa036c296839f072232bc61e8b1b0a6614c451b8125024e25f404281030a8a2a6452a84c7045e093c19389ef18a62c6463c806d159631ac19f832f09022adc4f08a3e9973169c2964ca5994a14bc1ce852c994b3294295839f0a5932962948ca7194a14d40928533072214b265bc5ab0a1532966528ac50a5d2bb629a80d715b92c7e21e843b0a562c2e0e4853c994b32945858b1e947f13bc5bf4b0b873e14b24d4c529014201546298c2700da2e2258fcb1f0a86151429a89a90a5214ac02a8b0b096e291465a84bd01422b7451f80db0a5a14c45158aec996b13cc2778a3d0a652bb6296854516fa0e442998a3d020627a45968a3718f128fe29a81230a660e442964b0b8a5202842a289a90a8607340df850b138613c42778531098e2b6c5988b0b090211ec6298ac1147628fc6354b1f8a56072458f853c949329245088aec9967132c5984cb191ae111c46c4c91864632445154caf824632b61c88532994b14d42948ca5015a312a654c06d13dd3296652852d073e32a2655c47b18d132a629485350a8612ec297852b0142015461e8a4502060e442994ca58a5a0e7429685290a5e3294653839f0a55329e29a80a1149532961cf8ca4957729ec0f24ca58a5214d429580a100aa2c6c6528125072214ca652ca370a52015405085430a8a26a46528531098e2cc456d8489161614ec6298b1918462b34565852715760c8c64782cd189226fc5d34ca582460e442994ca393521512553c52919320d042938acb154d32862a185450a62131c56d8b311576115c23d848115aa13bc51d4c9f91ae23640eb81db13dd32762a281250a65326e2948c530aba310264cc3470b320d024ddcc6b1376318a64bc545088612b45ad4c95872614aa52cc5330a5e039452c4c939042051c4114a7b891229ea647c9b7191d324602c8526971f0ccc5c74c8f93662e9a646c3630a59322e2958b4718792bee0a18afa9913035c09f4c39828230e25bccb790a752f4e02a8bd2990f1d145f48742990b14ec0b58b1697431e345d0878e990724444a9890e9627217442d8a610796152259ac71b01821c625cac14f17292b0e2208ac295db2bb459a4a05940a2c4a4fdc29907da27ea640c297156a31e25e9ca4100be2f4c61f4a5b8d3e021c34e4a6190ba0f4442d4a63938a31aa4acc4c7174d299e1db8a24933307940f4899915352896520805f17012dde5048bab857a2eaa5cfc1f703f227ca513c9111626243a53dc16f0a752a062258a8093ab2444255890e939f27845a64a81889227c260cc8431082306442a885110d221945fc8bf71132225c5408c0711ce303a5b8c16f16e1268e4d189f298b3309462c89cf13aa27c2614c0251852149a4f2c9bf13e1317e51b803718be27946124bb38362) (ReplayFast.packedGroup 6 0x2de403e8b17132205245e28b4717122cb4071801114a926be298852d0a562a8c14e8323163a0d2463c832f066a0ccc5608ab7078a294c62e8ab1135e15241628ba713fa26f40438a5905ea288c1b94c95873e14b25bac1ab0452140c56a8ab116ea096c5e58cc1192a14ca669c3990a5934de68480ad189a0e642964c19994615140568c190a660e845b58c4a983302b46518111075e312a69acb6b1a6a14c40568c19198a14cc1c8852c98330e642964d358a8615142638d3308b2118423180ad15b634d429983a9183134d62a281111a6a34dc6694d358a8a131c5e58d3515a934de6518d35874a312a699c0550a560e7c2964d3195622e3426d8c4e9a5f14ac089809f00fe311268ccd190a592afe51b829b157e2c6a696c83b17ee214c4324d2b971a13746384b098a56014c08f8b1a998b331429a4bd597aa2c22690cb4704c62c8268ec41916512b6656c8a2e931b14a4051898d18a5336666c8542931b14ac0e58c3d131a07aa659c54308f632ca4b0cb1f19e526364cd898d12c1307e60f8d1d1a4134a62a184c70a422b6a59fc12f167e14c41d685449a4f34641908a54970710142058409170614ea685c5290832342a5eecbdd14b934960d381ab0a760a242944c318a522d8461849a798f6269c5904d23909233344234c3b96c230ec2984aa78a5601540d28d0496c714ac5b18aa7039e01444b4495d9a2e0ec46518c4a97a3079c4c58b88988714a45658c4317a2257458c4ac7867e32341b28c4c97a314a45658c431632264c5e84d179a2e2b1c2944be597ca066c5ed49e793ce2b52690c9ef183e01b44ac4d1f823a347a66bc29b19ad347e06b8c4c9a3b019c4ac4d1b95960cfa51aca350e7933f651a873a945328a467e4d19865a149c05d832b0a5d345e052852b061602bc29a4ac786222b1c29a4a49956229224adcb6b12b5335e66b852a99bb106466e4cc9999214ba640cc810a592abe557852e961b2c3429a4c8585123212675c12119d530e60d08c38954709fc5514a17897a285a5a5cb4b0a5d34562d3850a997732ec2954d1387823152688c485098e13b2687cbaf0a152c1e426884f160e212256fc1ab15ae2b424bdcccb12f614f2682cd050a55323664680db0a6933d667a8ade9a1b10cc61e4d0b861e30fa684c111023614cc1c9852a978b046c1cf839117892f8e5f185429a0f1e34615878e92d314ac08c8968986f017c61b4b07908e33345834d058232322a61bc5270502299a639c52b03922d72533c05f0a4e0a745334a638a62131c531895898a32a3c5f9889717ee2a345768860990f03346434b4b969615cc6284a8183b62a024acc9590a612a060eb8a81140627ba5b1c52b02322d8a54ac5270a762a54639814705062e025aecb5d0a5533de2a18cf718e127162a181ab18e125864b089ee94a7294c2a14c438a522b2c621498598e226146274a7f81b629fc1a489c5156d33ce29580a119e531860b581fb044d321e6438c61153933fe33680670cdd29f653e8cfe97832f042944a5383f6294a586c11116192fce44c8bf3180e30da681c27f0512291c29349e393c62a92649c3410b420d0a665cccb1926149a61bc8e7181d26ce61f89b316792e863c6878f17420da42994c618e8a1d0c1a980d10a6531962988c650b52318265ecac1197930ee09183910a652d4e5a98c3b186e28dc5c083bf0a4d34062948b3d0b3a2d7a5a1c333066a2d0c5604a7f81b6035c19f4aab95562d5a4ffc5430912107c5944af9844a088c1068af898d30de46344a17971a09345944a0d80b201f260cc4f315a933a60ea81ea998333042964c7598ea33a460c4bf599d22fd24b9c973141a285a5daca0d12e62ed253bca7713fd27de50689f694d728345354a0f941a25cc5074a29945229fa604ca0d18112eee6748bba97e733a45f94bb198ea2ec253cc97314f1303e63a8c0e983733a460d4c0799d2301a5dccce9177133fe4b9871099fb25cc3894a35946a1caa660cb6b19812c2e1f88b0a998302a41268cc116aa02a41288b8d03f607f429d8bd9067d33ee19f8b5596aa0c842974b0b87e60fa458581e499f308c455884d716e933de0d8898099eb12f4118854299e7046c02a8c3c99af28dc14e8cd7163533c62a284c718dd33be2508c5499db21741e7885a99d714d40508c4c94db0ddc59e4a2f876a2cba580caed160128ce4b689f298570394615853294ef28d453b872f14661c642c1871a9453283451486b90d6e28bc5364aed90e22bb44394ce991722b5c45d4c7592162b244844a35946a25ce38389730e1128362f78a0d0a760a342f64a0d8bde2834294802d0bd928362f7828b0bd928ce3948a3294db30245364c939926283429d4afb95f608b463a4cc186ba3302529c1af1649268e13f89a586460cfa5f1c4c717c52bee29e8aad18ea32f41a4853b04fe2bec2934b5586462d545154ce59042052c4114c758a7a2ab465e83490a760a2c13f816b0a4e089c01b814518ea339457989a5016e268a642c53b051609fc64281450a4d29261bd8a4914a5339e572852692af2c6c4ab8c3c964725cc5918a5496fb328c1348b7c98832c64620898712ca27ba54fca9f0a893396144853b04fe149c02f8c2d851609fc29381451859338e0e889ee936b311c4da8b8099c32b5c60e4cdf83962b3a60ec1c91839337620e841718e2)) (q (ReplayFast.packedGroup 6 0x343a58cc52d0a5e303c29a853302322ecc58c8a530a52106420b8cdd0a7608b411781fb164a26ec29880dd02462ba45ba8241168e269c5198c7a937714a420b853b03f614bc66e822f19ea100c2078419176614cc08c89bb163e10cc2148431178614f4642816d1a6e0adc2938b2b92de2dba4ddc529181e14ec0fd8b25156214b468a8d090a8a13c427789f116c2334c294853b03f614bc6078533023233545258cc5167e2e9c64789bb18562cac5608b2304fe0cf42938c55004e052c0b78b169a1314bc2998cd31619294e29a852f0232329c66a8123024a2cfc298854514a6131c20c84df1a122af2529c5350a5e329c0928545024614c459f80a1176604646968417081e100c66e82e305be0b9c29d8cf5045e07ec5298a7d073e324c4f88abd174e31ac4df84ef18560cdc5608aa514aa0cfc4ef8a21148e00845068993168e2cb451b801117de2c5a696c535014214bc08c8bc119722b2c0838b33194a0e7c67a8c3d163e345258ccbb30a5e046468b845d0b3e2c642948d0f159633d426f8ca49a47150c6388a2b15592606050839f197529465d985430a5e290402f806300aa0144293852904fe0c3c528840f1a6e2cac29d8a0b03f627bc5928ab1047615141d28ab897672ecc4c04a898a5209fc61f8b3d057a2ae2665c05517a614a2607c3990a592ec667a8b8d09ba313a60dcc1b17612a7654e8c0e95172a2c6654a35946a2a225f8ca3517e128a6514873898eb31d439c4a8f951e348a546ca8d1a592a265448cfc97e32fc467e4a87950e2cd2541ca83166929d653a8ce499e333c4294498d931a14aa4d7c9af0a5529260918a4892df25bc2a14bdd97ba14ba553c19b154d2f165e2852897ab10645ea4b7596ea150a5b1c29b16c5333e28b8cce96db05cc1fa4b9b9a3202f2503c2bd140d34ce69985289873073c61c4b07960e14aa695ccf51a55347e68f853497ff2ffc2974c678a7621246338b9a935f2e246824a9589e231ca559c8d715022362639c42b0a15281e2098a069a2310646884bc5883230fa69bc5291a6630fc2078b6099e334cc1bb834893cf151426389e719e12ae62a282c316c22b0c55c4c959a2e028461f4a1f985603ec51c4cab898a32aa4faca2713ea287c5ce4b6786be268a5fccbf91a45287650e8b6697af13c42778bd69a672d7c2cf8b2a9873018c61c4ab5956a14b25ebcb6114c627d255acab5052a31e2576cd17061e312a500c105197130366068a0115da21a25eac52917aa10545eb4cf998562562524c0dd1491287e6768bf292a712dc4a94bbb89de1264285499b873214d25adc489082a13b25e4c349179227844f58b5a92a7120424f8952932b26544cd8c3c9a1f14d408d8cb919aa343a539ca7319c9336666c854294f32eac2934c578226322a4edc9db13be315a535ca6b173933662638cd899d306fc6744bf797ee34b2538ca7114f125ce68b830f189931466288b9c94fb10a4278850a96df2d1c59b4b758486065c592496f8a76065c4b78b249a0f2b5c20c8b24939f273c5b94beb97d6332a50dca1b1a0d2a165428b74990f1d146438742943328645b74b07965a15f4619497b92f62c1a672cce514f92e865d08ce512f625ca5dacce51769283e6728a0e94e333945384a9d953a2eea50ac97b1429306e54e8c1a942725ec5094bbf97422efa53bca771742287a5bacba10f2d2dbe4bd882a99972a7444a4a2994521c9a51aca350ea92cd65d0879899fb2e843cd4d0792f620b25b3c97b105d34b654e88969a472a7444c4c7594521c925cdc851107631464358c5092df263c5bc496d92da25bc5cd4bf3953a210c420885710d22fe45008bf318ea225c6918d2c97ff0374297805514a92f765ee8a9896832d0463b4c51909a2a746284a6b945233945d0897b153a1c9439c875115061e643d48c0514d629cc53e87230e6e1d3454287970f4e305c5ff8a1b105a14cc3e98a5b182227dc50c8a71105629e44208b0310a22efc4358c131402302c50a884d18a3219c6284b218a66038c299808116412da65b48b8916cd2da60ec8b6896c728dc14e8b630a7928e651c853094ef28d43ac8a76946b28a451a87251a0e14c467e8b350e5d341e5148a3517221c925d0cba11a0e14ba4bdc97b0a76332c5b7853c9703149c14083bd1701334e05483990a6928a65148ce58dc6345c3704b6f96de33942934ad986660d6c1a44ccd9086215442b8847199a20fa59dcb3b15b227c264ec4fb09e23272528c30f082e294252ec06314b927ce103820b13e52a76449817311212fa65f480cd153934265d78cb89a6b34d4297839d0a59324e55884c7164934d669a80ad183214b24f1c33f13c6324a60cc39907222c342994d3588c6116469a8c191a12117c0568cd318962dd466a852d19f20e44699853299f32b5467c850a9a67118c22c8d35183234240568cd3189634cc64a852d073a14ac5ba8d37191a06ac2a28b3309e232e45e2853d18e632ec0e4852702062afc52a8a991a3208bc4b48a091756149c0b98ab317ce2c744c58989171a2c942448a94978b118c22c8d35183234240568cd318962dd45998cb90a8a13c427781231a663254296839d08be14ac66a8d37191a06ac23283e507da0f9c29d8173156607ec5e2852715460a7419189af197607241e9808518722db45bb8b80978b14ec29580ad0042) (ReplayFast.packedGroup 6 0x4642948cb91a1e329c0828a44951b2a3454e88e717ea2fac5808a8a956b09fc55a8b8f0691289e5028a2701720cbc6734ca18a6214a42a18125167e15146508a4d098e32ac66784b915722f5c6358bcb067a2b0c6478d329403345c2a185350a5e04644ae8a4b161a33142a28531098e2b6c5228cf9140134b6607852f1a5a323459c4d2d8a5e303c29981190a5a34b42988cd3198934b66968529163214b42978533023231d458f8433085210c421789c30a7a2d845db8b3d0a7609fc0fd8c390a4e321459b8197168d31d6696852918ea2c64296852f181e14d4299811916b6334c5254b5b8a5e048c0928b3f0a8a33e42638ccf1a2a2d6c2768cb5147e14ec5c6847b156e2a646938ac117ae298c127834915ca0b4c2938b2f02de009c6684c758a5a14bc6078533023231d42988cd3198931d66968529163214b42978533023231d458f8433085210c4217853d16c2270c59e8bb704fe14ec29381fb187205ac59549c3886214f4217842908662c7c294852f0232345c57689c312fa30f45ae80850206149c54c8d2704fe08bc4dc8b7713dd31d6296852f181e14cc63a854519a62c3263acd2d0a522c64296852f181e14cc08c8c7519ea2a645158d23185603745568c4f1562274466985290a5e303c2998a4b161a2cfc5d38ab913a6349461f49d18a5e046467a8a9901ba30ac29a8d17060e0c341828aed12ba33545868103174e2d345968cbb157228dc29e89d109822d0c62e4c758a5a334c60788030fa61e7c3ac872f172231d45f887ab0a66296c6048d2d0d0a14a45c989f714ea1c8c39b875315061ea46018bfd143a29dc6008a130a6a258409187af180a2ef450d884317f62eac08087430e9a2a143d38c17182228644208857181a040c29780e11856038c2968b191a2a24cc4948a91024a2fb45708a65167e13bc658891502320e7c35c8c3d197629c429e887116062efc6098c0b142a25ec429886710d62a3c5fb8c0703be07144d781e11a4608b46418b9d183623a45dc8beb10c2298413f82890a4e14ec0fd896e94c3217442d83cb14c214a459e89fb058e0b145898b8f15b2318c2688aa4975714b46698d2d0a5214bc2998119181e14d42968d27155a2a641178a5510061d6458c8d1512c224cc4948a91024a2fb45708a6509de13c41cf8bab04fe0a24293853b004e05bc4b78b47165a069c5acc011162d2eae294852f0a6604646938aad153208bc52a8c3f167a0d2419f82c91582120c5d5853b0a4e05bc4b78b47165a004400781a7162d29963e9879f0e5e2e4463a8bf10f5614cc52d8c090d0a14a45c989f714ea1c8c39b875315061ea46018bfd143a29dc6008a1302461ebc6028bbd1436210c5fd8b3f024a13bc278852f02320c1c66a86b914e2299454287a7182e304450c884110ae30345ac8a99164608bc5568c6f1a4a13bc1a4833f1582120c0d3853a98df14a46498c6f04fe0a2464282d70a4e14ec29e8c6b004e2b0419e816f19a233ba637c529060e0c141868d170a6614bc1a4833f1582120c4ef853b17ce2d7c637816b12d228244b78a7898df277c29e845b08ca31bc61289db052e27345c74be785a22f9a5acc3071a2e1ebc59f872f185603840818101165a30f465d8743146e2c0c5df8c13181628544bd885310d6077c4338a8f196221c45fb8c070a7a0c1418689151a4608b46418b9d183611944748b5917722fac430885b14c20f2c5c78c6518c60b5c6498b8d13c52586296852f181e334c5254d2d963214b42978c0f0a6a14cc08c8ca70142048c0928b3f189a14c42a28d2d098e333c4b08a2119f213b44c0847b086210bc29e8ab917ae340c4ac82f3179626dc5614cf98a8a14c426384b9148a2ae467c4981824a15140918531199e131c59f81191a2a260451f8b23158228e453f82dd18d528862a28531098e0b644ac8c6b18562b0452284ef13ce115468a49618a6a329c08c8cb9020a041c522839f12c2343a696c1ab181e14d4299852f194e14b469681250a8a33540508b190232348c67a822f14fa0e7c5108a0d163e10c42178c570a7a30ec5048d0316ba0bcc57582b70a4d283629785330232303c29a8ca7024614c42968d2d1a4633d40928545167e345451f8a0d155a0c945918aa509a2287a506c52f181e329c29a852d0a66046409185311a5a348c67a8d15147e3354510839f024a151453e822f01422cfc58c8b251926260452a8b23141a0d2419f8ac10906277c69a853d148e256c2938a0917560bcc5f3cb2f157134d666a80a11a6a256c4c581c917cd283608c827f15960a242938a0d0a76264c0b78b47162e00445964d3593f62b641a4833f158234d44ef846713b6309422284431355260668a8a3f024614c459f8125023230ac0818a1f174e260416a8ab90a7a0f045974a218a5e14cc08c8c0f0a6a329c09185310a5a34b469181250a8a0b945108c93171a2ab44f18b23142203845cf4a218a66303c29a852f194e2cfc0928a2108aa140456a4a21981e14d4299852f194e048c298852d1a5a0b9408c80a105b22cfc5d38c2b16460cfc66a8cf518d60ccc19782e1060a0c34092854514fa08bc58c8d15147e308456089df165e288422d846518de276c61289cd135726ac5c24a21948e256c5108a0913c934b629a852f0142329c08c8cb91a5a04140d2819b15320e7c62b8cf5163e)))) (q (q (ReplayFast.packedGroup 6 0x33546468ca30a5a2f7c54c8b551936346c107853d174631a44e14c9b8a5e14a402a8c9b02422a644b2852d0386074460f8aef0a8a308c58685270a66335c6344bdf988214d42978529181e33ac2968aeb1336122429d80551936323466a8ca70902048467a822917be26945698533198a14c42638adb17662f545e0852715960c8c66b834918f22b044f589e916fd2b4e296848108f62b4c55f8527071e2f545848adb146e131c63c853101ee349a4d2c52d183215125efc1cb181d307e294852f1532307c64d4c41873214b267fc66d0cde33fc654499b8a52028c2978c0f0242266c588852c933714bc294899b15d6303c6208ca70a5a2f7c5d98bd5134a2f025efc52d0a5e14a402a812115262f7c54c8b551a362b24107853d174631a44e1c5330206270a68dc52f02422a641338105072214ca620c3990a592f7e297852900aa04840e181d117bd307e6158c1e9337266c2964bdf8a5e2a4c2948bdf1532310468c8d1a934b149c56589a4957f14b41918abf18d331a42964a5183a6083c1334d0b8a5e33145258b3f139d326629a830f074a169463b4d1d89123472634c5a318f12bae57585350a5e303c0548d1e95d70e6429649c3873e33ca694ccf5045234a24bdca1512f529be5378528981f303c1c8852c949f0e442964c0f8a5a0e6429a8c0f0a5e035c59c4c0f8a66303c527852f023214d40548c4c9a3b34742a14c0f981e0e642964b4182462d02607c52f0a66046460785310a6a02a46624c0f991a303c29789c31482017c02a85270a5209fc6998aeb0a86121420c8c6919312bae29789c300be149c02a8529148209fc575830f1a1629445e94aeb991a270c29685350a5e01542948a4100be149c13f8d3305920b0c5758c0f0a6612745b38323158a34dc2858d2b17622ecc6618b33199534de29a852f09ee28fc69b8b339a2e292a4e1c53313862ccc527c3990a59270e29683990a5e270c2a18533181e121420c852d149e15145f380a91619270e29989c316660e642964b338a5214bc08c8535197202845998cd5149604140838a9919ea142c58f8d0c9387270c1cc852c938714d429789c30152292a4e1cc0f043e14bc2998119181e270c5748535024a2cfc6888a5502662bf411780e3157209fc1448527044225bc296839f135d2ae629785330232270c57e8cf50a6a04cc0928a5502062cfc6158ae9191a303c2968545073e30f458f8ac717760c945528d0789a228e24e1cc8d1a322ab44e14cc3824a2cfc51f8cc30a89270e68c8535181e14bc29989c3176610646838c71156233d455c80a914952ae620b853b0806103c5d98c8d0246049459f85451572335453e8c6b157a27c41978337147e28ec56289a904fe3154293814b004e088458b49c39a3214d46468c0f0a5e14cc08c89c3014233145868a4b167e34445b9827f0512149c607853304422d6c4b789b296e72cfc2a28ac5158e28fc2538b1f08662dcc5538c929a2334442a249c38a6a3234607852f0a66046411089c3015233145258d19191a303c29785330232049459f81330a8a2cf413f82890a4e2d6c4d9896f1a2333e46884b5b8a76009c0088d25162d26ce296852f02322bcc1cf8b2c967b2cf44d98ac705922baa4e1cc0f0a5a346429a852f0a66046468b830712ba2bb44e18b0d16b62b1c13f82890a4e14ec4b7802715e62cb40088d25162d2bce2978119010a040c5a3822f17b92e5629d803500222e545794ac78a8a2b1456384a7177628fc5bd8bb0981f303c29a83990a592f9e1cc85349a5b0e642964c0f981e0e642964c0f8a5e303c06b8b38981f14bc2998119181e14d4696853101523312696c52f1a5a0154294805f0a4e09fc5208c0f0a6a14cc08c8be70a8610645e28c9516ca33c45e68ca1174933c629780550a52017c293827f148234cc2a184b90a6a106464a8533191a14b419189a319e213545868ab896cb303c299852f1a5a01542948be70a86106402f852704fe29045e285351a660b241618aeb19aa2b6c5f1850b06fa15145d78ca116ca25e25f3c52f1a5a0154294805f0a4e09fc5208d33058a303c29a853302322f9c67a8cdd1996345c186897315da33545868c8d0a5a0c8c4d1834913ba34c419b8ac1156a28fc64b4be78a5e303c59c852f181e14d469680550a52017c293827f148234cc16482c315d614cc08c8c8d0a5a345419189a319e20d241bc8be71996103c6848ab897cf0de416482c315d6345c2cf8aed18322f9c51f89df158134b660785350a5e14cc08c8d2d0a86343c58f8433086214f44ff8419140214c406e8123179a29545228a99164632344cf8adb16522d1450b8481164e29241a4827f190a149c4bf898716dd27fe29a81190a5232e4653810719e528065008507085210bc5b08543083210c429e8433163e14d4297811915b62ca44ff8be3099a2e3429d854515d605ac0928ca718622cf415b8527006e05140138b5d166e34bc6168c35185e2bd40538083016e25444bb8af901aa151a500c54308322802687cc0f0a6a14bc29981191a1e14c40548cc495130c8c13f8a8914da0d22687c52d0a6614bc08c8c0f1a5a150c687896d01ba2a7c2a28cd316192a7e2a185350a5e04645f18a9f19a6292a54fc125167e33e24b6c5430a6a14cc2978a45153229545f18b45133e1514092852d1a2a2ebc4b68a9e9a1f) (q (ReplayFast.packedGroup 6 0x2ce268bc52f0a5a345c5c68cf7181e017c02a8527134614a2607cd170a5e303c6948543045204845188bb3199614cc68d826704c22e7a68dc207173d332e1c8852c9767072c6074d179a2e14bc6078d290a8608a46388bb31996346a690c1210a6603740918d209a3714b42978d1b191a0d7459c4d1b9a3614bc60781211a52150c1148a990a5a2d5466a89c501c6259c2998c69146e0e3c61949c58a5e303c6948543045231c40cf89c50a5214b44ae85311a52150c2978c0f0452313c0908a31192233dc4c28c711562346c5648d1d13e608e42a28c9913422bf45d98d171512149c0f1822501aa03644f7839f168e315c619809f001e2e524f7c52f13de282c2948289015227e44d74d1d8a5e303c694854304520484133826315352b2629683910a6527162978c0f1a52150c11489c492bb14bc60781211a52150c1148a9901ba14cc1c8852c9a37072c6074c918a5e303c6948543045231c45d98d17199614bc60781211a52150c114852d06be2d546388cf71922346c2948aeb034e14ea575c289090e0cfa68dc5350a5e303c0908d290a8608a40e580a1189a292c10d8d1a99230e642964cf79a52150c0fe8d170a5e303c6948543045233dc665852f181e34a42a18229024214b457e80cb07322ce268bc52f181e34a42a182290242345c2968c910b3e0c3c5758535191a2d54525895d1592290402f806300a2149c13f8d1d0a7a0a7451283c319aa347c5568cf913de14cc50589b9998a26e42984d1d992214bc564805f0a4e303c6948543045204842968b5515d632341838d1703a634745a580cb19aa29444ce8bdd130a2e3458e499d84c626742998c7718892ab64c28b8d163934766078c910a5e345c1878d290a86292c11481210a5a294408283910a652b2668b8c91061e14bc69485431496303c11481210a5a2d545758c8d060e2a64564853d19aa347455689849a3b048468e8c690a662f8408180e319c630f2564c52f02422a6464681d31976346c58d8103159228dc4cd495d8a5e150c4ae8c8d00aa0b6457e8a99019630ac67d8b8d1a62313c07c8ba6992314b468b852f181e34a42a18229024214a402a8c9115322f945888ceb0a6a292c5f3853d1a3a3354634853305fe2f8408180e319c633ca5f3cd170a5e34a42a1852919d6292c607852d045201540e9820f1a3533ae1cc852c97cb14a45f28542933731a42994d298a5e303c0908d29191a14b41ae853501523132575cd17061e3132694cd2915d6266c20c852f181e0484675820f040e14b429e8be7198e2f4c5f18a3116aa2a644f98b9f169214ec5e78c4101523472620c52f181e04844cd8ceb1592331c20c8bd318822aac6948be7175a14b45aa8a99185614c42638c7916a212040548b3f183228e25a8c50909d92f8e2978c0f024234a44cd8419198e2f4c5558bad0a6231042848be2967f2cfc5a88c4a947328e44f589ce9a3b04845ab81d11a392aae4cd852f0832331c5e98c0f1a5204845558d1915f92aae5f380a9181e33ac107853d0a5a2b242998c690a5e04845554c4197ce02a42978545183214b268ec2a1146e04845ab8b2d03862e62663cbe7181e33ac107853d0a5a2b246948aeb133614bc0908d17061e0c341828cc71a3a331429884c7188211ec2408aed12ba2d545878c81143e2a64520805f00aa149c13f829d069234cc63c8ac106ea27ac6854a1f8a62131c6158a1f169a279c2218b8e988314bc4d18c40979f065c5e74d1d8a5e33ac5648c0f0a5a083c29e85331a2e34a40908d1d16ae2d546344c77946e31a2663c52f1a2e266c1878545198e2c342994cc7872214b25f3cbe70a5933ae67580a9133614bc20c8cc717a634a460781210a5a31dc62581cb1a3531de1cc852c975b2eb42974ceb933614bc20c8cc717a633ac6948c0f024214d463b8b511531331e6758d2915d6266c2978c0f0242345c187830d060a14d466a8cc708f6121424084890a7614b454984db15da25745aa8b45024a33142988afb190214c46948aeb133614bc6078121156a149c02f8a99185628f465a8b4d192e2e3a55ac27f156a0d242818c9715812bee29781210a7a2bec5288c6115822a842578b7c968b0e442994a9393360c3c2978c0f0242345c5498cc50a6233ac2848be295272a4c2964cf986460a746344a93872214ca663c99b061e14d468b8ceb15d610642978c0f0242331c29689a30a4e017c5498cc50a62131c276895d19f12a4e29683910a6534760e58c0e998f266c18785351a2e33ac6948aeb0a5e303c090852d198e268c620c52700be25745aa8a99067e30ac16b895899d714bc2a28d29181e0484675825d0396099a675c533072214b267dc2e519f534a669480a917ce14b2694c52d133614bc607822919ea04846948be30a6233ac66283910a6534a66758c0f0a8a34a458785329a530e442964cc7998e14d2675cceb06ba14b2675c52f181e266c20c8ceb1a5214c46208aeb061e2f4c1148cf51a3a14ec5498481168a2b6c11a8233024214b41c58533168203745908a4914aa349c593834904fe149c01383971636322c008898713222bc2590cbe70a5933ae2a2899b0a5e33d46078229168a08d4090852d19d614cc12e8be7024a2c845a78a9699d70e2c2964c418396303a4cdc5290146266c244853b0a5e14a402a8c0f0242310429a8ceb194e) (ReplayFast.packedGroup 6 0x2ebc65c8aeb0a76306458f8a4b19462b1c5518527004e34945dd81c90a7a05bc1a38ac119de052c10f8b169857262c401852d0a5e2dac2a182290a6a345c0548c5107221f4c08d8533198a1ebc3cf8a8d0e5e0e7c35c8a5b181229cc514853117221c8c39b8753146a1eac5738bfd143a29dc5828a13126624a460c8bed15c20724438853d037e08bc1168a4b1946313464688e51856038c0708101193e2e2454d87430e9a1d645438a850f521e9c6028c17177a304450d8a19108621045fd8857181a275448a8c83131e2e745928c6717e62e345ec8ced067e0c946838aa493ab262c401852d0a5e2dac2a182290a6a345c0548c5107221f4c08d8533198a1ebc3cf8a8d0e5e0e7c35c8a5b181229cc514853117221c8c39b8753146a1eac5738bfd143a29dc5828a13149604043a1874d150e1ea46028bbd1436210c5fd884110ae30340df80e315362e241178c9f126624a460c8bed15c2313428c89d513fe2c2c29d81fb131e2c92585ca8d0a5e314428c898b0a6a02a42968cd502363134646848716162f6457589c1096a0c9458a4c518a5e262c29a80a90a8a30642964a8d93162a3262bcb6b131614d468b80a91a3e315a517c435057a28ba5e3cb1f03922f1c285498b873214b25e8cd1717a207924c7c8e5131e262c41981e7107605bc1108853108e24546284d1f8a860654592898b03d52dae68b8b6b0396347c56b8add0b5e14ec5cc8acd0a692e661cc852c95bb2b745cc835d0a592b765cc8c8d1a3e2dac0e5852f024214d456e80a9159e14a25cccb99015234b429a4b999a3e2dac0e5852f17320154567852897332e6468b8d1f15ae2dac0e581eb03ca25d429781211706337c0b8852915ba329c06a8bc118a614b44b5894f0a8e0e7c4ab4b839732345c68f8ad716d6072c0f5852f02422e0c5668cdf0a7614a45ec833f1a322bf457b8cc919ea08d44c68b4f0a8a148456f838d0a652e0e5cc8d171a3e2b5c5b581cb03d607940b9852f02422e0c6708acd19be322429e853b0a522f045548c531852149c1db852d16222d5c62c89b5140634645578af714aa33d411a80f7169e14c42a2852119b12e6629a83990a592c46251816d0a79347e5b5852f024214b468f853501522c442978b9900be29044ca80550a52149c13f852d06462dac0908d171a3e14d40548bd305fe072c5d08a7b175228dc624898314ba07a459d805116d22d7c0318349138e2adc1c88d210a620ddc28289e6974314bc5cc8055132a14a402f852704fe14b41918d1f0a6a02a45b5812116220cfa502ca0517422bfc5ce4b998a5a2e641c8853297332e6468b8d1f0a6a02a45b584890a7629ec59c81cb130614b41cf8c569733347c29a80a90a5a2dac0e5852f02422e645688505073e142459484ed12fa2f846608ab11536096a568cd1f0a6a02a45b5852f19ea08a45688b0f0a892e6629683910a65347e1cc852c932b2dac29789950a6a02a468f4995873214b259dc52f03ae076c52e49f193e20ae459d4c3d94aa30f44ca8b9896d72dac5274bed97da2a425b4cd1714f612245b44b399a2e07140ce81e496d32da429d4a4f8a5a293c29a80a91672145c6578544967314bc68b8a4f167232345658bff18e614b45aa8b490a7605bc29a80a91496328c66a8cbb00a2017c5b48527134609fc2408349072214cc6628531158228fc4f38b7f170e27a45b18c78997714bc68b8a4f167232345658bff18e614b45aa8b490a7605bc29a80a91496328c66a8a99185632bc2a28391073e14cc66280e3020614c45968cbb187a131c51b853d171231e45c38a3915aa12dc2788cb4995f30642974bff951a293e1cc852c959731cc297852900aa028c54c852d1596292c527851718321512527ccb9020a293c2994acb873214b2639c52f18e614d4054852d1596145c60c8544959731cc29a852f1a2e02a42968cd51596292c6518b39191a2ffc126824f045e33d46578c9d1a3203ac5cb8c1d19d22d2429e81e503ce0e7c58f8d15196e3064299854512a6149c5bc8989168e2c1c5acc00f16b1254e29889a312a6281c23d8bd6993b2b2c63985350a5e345c054852d19aa33d45258caf0a62328c59c8c8d17fe093c5cb8c1d0a7a327467481e503ce2c7c0df8d15183215142638cb514aa017c52e852703b60c8c13f8953053a2f2463c4cb58a6230ac65a8959064a12046898b6099d332bc298816f14f614ec20f84ed098e30642a24acb98e614bc68b853501522ce46468bff049e33d42948bc1159633a468c80c719aa2aec270833e957732e45d7850b067e2c7c55d4ce998e614d45ff824f0a5e345c054852900aa314c5258ca3045e332452a8c2b01ee14b44ff851709b215145d38ce9195127fe65c8105195931ce1cc852c936b26d462c4c9d993a31ca5ffc52f17fe145c29185450a6a02a460c852c97ff2ffc67a852f13fe14d40548a4b0a5a328c6578cb30a8a2c3467b8532996714c465984c715b62cc42098acf09022c7c5eb8d1499ef0e4429649ff873214b25ffc52f0a52028c5ff85170a8a30642964bff99ea14bc5ff8cb9175e14b468a8391073e2c7c4ff853297ff0e642964adf8146122466c8adf0a622f645ff8d19067d2a36297853501ae2ce257fcaff1519345e68b851b0a8a14bc292853519ee14cc0548b0c99ef0e442964d178a5e14b468b8c8d06ba))) (q (q (ReplayFast.packedGroup 5 0x2c9429d816f17a13146297898b0a6a046c68b80a90a5a2dac2a1822919aa31441c88533198a14c4499892918322fb45708a5b073e1ae40e481bf163e2a34117822d1496328c6268c8d100630ac52a8d270eb22f1c06c8ccd0a76069c0fd816f19262c940f38bd101022cb451b8c7918122d642938aa3069214c41978a371406349c52a853d002632fc1e28c25188e31744e589ad12e231f452182cb06e229645d3497192e225545cd8a2d18fd32fe29e8cbf158227845d789ed18da31741e18a809813280c3e987af0f3e1cbc6048a73145214c45c887230e6e1d4c51a87ab15ce2ff450e8a830f5230145de8a1b1086212442a853b122a14cc438853d11ca14bc29486871886314c6118c2719fe258c2938a5f141e2ed45428bbf0f4e30546098c111816286450a884110a621ac5fc897b13ae0f146128c4718ba272c4d68a4306e229645d34a43948629a452b89b116d925ee6048a730e461cdc5078a850f4e2ed45df8c15182228646098c0b12f628a43a98a830f5230145de8a1b108228544298867146a1eac5738bfd143a29dc5828a1310862fec42a8c0d190e2812666cbc7122a262c401852d0a5e2dac2a182290a6a345c0548c5107221f4c08d8533198a1ebc3cf8a8d0e5e0e7c35c8a5b181229cc514853117221c8c39b8753146a1eac5738bfd143a29dc5828a13189a30ac52a875915061ea46028bbd1436210c5fd8d27126624a460c8bed15c208b464688e5199a32040d581a71a4a07742948685108e0cfc46b8b930906289c6438a6a99032f1c48a898b100614b42978b6b0a8608a429a8d17015233546288cf507221f4c08d8533198a1ebc3cf8a8d0e5e0e7c35c8a5b181229cc514853117221c8c39b8753146a1eac5738bfd143a29dc5828a13189a30ac3ac8a830f5230145de8a1b10862fec6938933125230645f68ae1039221c429e8b1f045e08b464688e517b20cfc23e8483190e32043a68a850f4e305c6088a1914de32f41a489d913ea235c46c8c9f15661134227808108220ed45c78b2d145e0fac62f852694df14bc4c58535023602a42968b6b0a8633541c88533151a30ac6938c4d191a2f6419f8b8d14aa0e7c0e4853d163e292c5378cdb15e62cb451b800f18f22e2c29389ed076e27246104bc78a5a2dac2a1852f131614d408d80a9189a30ac5468d27045233546288cf5072214cc66285311832072429e8b1f1496328c6468519178e2a545d78cb915d62b1c29d8aa31a4a149c0138bbb171a0cf46498c6b05b60b4c5b08b2f02de33425ddc52f131614d408d8a8d16d6150c2968c2b1a4e02a46268c8d0452314467a83910a6633142988519178e) (ReplayFast.packedGroup 4 0x31c40648bd8953314bc5b58543131614d408d8a8d15fa2a640548c4d037e32b463880c917b207ec29d4cad8a5a2a6c0718cac97b314bc5b5898b0a6a046c54680a9189a32345ec8ca4951b2dac2a1898b0a6a345c0548a8d19ea2dc429d4cf58a5e33d402a852900be149c13f852d064603a40288a41151a2dac2a1898b0a6a345c0548cd5045a046c6268c8d186e14f460e8a9b02da2b8c4af81e913322ea44cb8a3716a631a45c08c79041214cc5f48c5a983b33d4297852d00be149c19180550a5230dc29e8d17131614d40548c1c99eb2a345b58543131614d468b80a919ea2dc429d4cf5951a14bc5b58543131614d4054852d045e33d4525811b1a3e2b5c0ca81ab1a4a14a466285311346349c1918527072214cc6828af301c6340404c8a9b05920b0c01b8a0b13e214f24d1cb6b0a86347c297898b0a6a046c054852d151a092c4d18a37073e2c6a662c52f131614d408d80a90a5a33141c885329a3f2a342978b6b0a86262c29a8d17015214b4117811b189a07ac0f28c1d043a14f468f8b57134634641cf8c3c93472a342978b6b0a86262c29a80a90a5a3354117811b189a3234634839f18a3315c2994a8d8a5e2dac2a1898b0a6a02a42968a8d0236313464681bf039214f4628805100aa017c54d85290a4e268c1918b8d186e)) (q (ReplayFast.packedGroup 3 0x14468b8c711536282c56b8b890a5a335402f852700aa14a45208a8d131614d408d80a9189a32341408b5515c6299c29e816d175228dc5128c69077626e42994c7197122a345b5852f131614d408d8d1701523134638821d03c92e262978a9900a22a345b58543131614d408d80a9189a06fc5c48a9b130a2f6c10e8bd09533345c4c5853501522dac2a18a9917b22dc429d4bd996d6150c5ec819f0a5a2a64297898b0a6a046c5468afd1a3202a46268c8d18a2349419f8391171a14cc1cf8c5698a314b454c852f131614d408d8a8d15fa02a462680c9073e0e446284bd98a5e2dac4c5853502362a3457e80a9189a) (ReplayFast.packedGroup 0 0xa5a0e7c1ce852b16d6150c63881a70a762dac2a1852f1532)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000210002000000000100020002000000000100100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000210002000000000100020002000000000100100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000210002000000000100020002000000000100100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 56, 97, 113, 128, 169, 184, 189, 253] 0x2000000000000000210002000000000100020002000000000100100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

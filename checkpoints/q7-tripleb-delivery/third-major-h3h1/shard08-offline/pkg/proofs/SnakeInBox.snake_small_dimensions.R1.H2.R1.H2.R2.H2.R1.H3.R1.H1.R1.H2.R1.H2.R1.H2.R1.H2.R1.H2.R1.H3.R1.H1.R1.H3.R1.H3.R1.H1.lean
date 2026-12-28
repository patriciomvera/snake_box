import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xe61ac32863) (leaf 0x132834))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xea1942a845)) (.fork (leaf 0x1b627c4d893) (leaf 0x16b6cf29c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21dc39867) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd5da4346)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a432829) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb6d66234)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeddd4254)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba354698c5)) (.fork (leaf 0xde1a433847) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021f43a83d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12789e)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba13425845) (leaf 0xc758723e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2644b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfc5f13e0)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1d434865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf61cc35863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43a839) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x104151) (leaf 0xdcdb224a)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xda1ac3282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbfd782ee)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x79072)) (.fork (leaf 0x1a626c49883) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf55e3258)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21a433865) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be36c678cb)) (.fork (leaf 0x14227448821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3545a875)) (.fork (leaf 0x13623445883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe6dc638a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d2394718a5)) (.fork (leaf 0xf61d439833) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xced96242)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xda19416825)) (.fork (leaf 0x1b22644a889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1025fd3f8)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xd619c31823) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10b139) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc33837) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd9dac248)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61bc3584b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbbd702de)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x5b036)) (.fork (leaf 0x14224446889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf15db256)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce19c23827) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822844f891) (leaf 0x184f02602)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x18628c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe45c124e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x10d1df)) (.fork (leaf 0x108a0f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcad8e240)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e27c4b817) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xff5f73ec)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ca19422825) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2d44e895)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239454869)) (.fork (leaf 0xf61cc3583b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdf5b736c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3544e85d)) (.fork (leaf 0xe21bc3584f) (leaf 0x13c848))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc357f2fc)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12620c09803)) (.fork (leaf 0x16a2744c895) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xf95eb25a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21a433849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10c145) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a2744688b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe9dcc252)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xd259d338)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x13e2744d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1318b2)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c6588f)) (.fork (leaf 0xe619431843) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xa213c2684b)) (.fork (leaf 0x17627c4d81b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd7da8248)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f23646a859)) (.fork (leaf 0xf61bc3686b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb8d6a236)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x4e01c)) (.fork (leaf 0x12223c46889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12b826)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea35469855)) (.fork (leaf 0x1ce1a433847) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822844f89d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c5786f)) (.fork (leaf 0x12622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe35bf24e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x120810)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e27c4b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfe5f525e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 22 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e234467851)) (.fork (leaf 0xda19422825) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23a472869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12681c)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1da1b43584d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e80c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2644a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf75e725a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c63857)) (.fork (leaf 0x1d21a433865) (leaf 0x13783e))) (.fork (.fork (leaf 0x102145) (leaf 0xb0d5a2b2)) (.fork (leaf 0x10e1a1) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19623c45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe7dc838e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea39471865)) (.fork (leaf 0xf61cc29833) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xee19c1b827)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1035ff3fc)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 2 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe61ac31843) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1726dd2a0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdbdb024a)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x125643274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbdd742e6)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x6d05a)) (.fork (leaf 0x12e25449883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12c8a8)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13683c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1c22844e899) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe5dc4250)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c434851) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x121892)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722644b889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x130830)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 55 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635c698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1be35c4f897)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1f61ec3585b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe05b9370)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc35867) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1322240c809)) (.fork (leaf 0x16a2744a815) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfb5ef25c)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21a433829) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb4d62234)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e27c4888f) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12a824)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d432855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd45a1246)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62744d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x106605262)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c658c7)) (.fork (leaf 0xd619431823) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xde19c27847)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21dc39837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x124818)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a432849) (leaf 0x139842))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb7d68236)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7)) (.fork (leaf 0x15e27c4780f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee5d53a8)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17a2d4568a5)) (.fork (leaf 0x14227c4e899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c678af)) (.fork (leaf 0x2022043c841) (leaf 0x146685508))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe2dbe24e)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc7d8830e)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xda1341680d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfcdf23e2)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1a432845) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10213d) (leaf 0x2023e440879)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1766e55c8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e434839) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdd5b324a)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1b43584d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc0d7a2f2)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x610a212422843084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12d82a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xd219c32849) (leaf 0x11862926c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1c22844e821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19623445883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe75c738c)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da394718c5)) (.fork (leaf 0xf61cc31853) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x122814)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22844c889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x102dfe3fa)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 56 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 23 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe619c31843) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2844e895) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12589a)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b634c6589b)) (.fork (leaf 0xf61ac3184b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbcd722e2)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x6704e)) (.fork (leaf 0x16228448889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf25dd256)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1aa3144a855)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11562326a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x14227c48821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x128820)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021c437869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xcbd9031e)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee15c1b817)) (.fork (leaf 0x10d197) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xffdf83ee)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110619430))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1be27c4b81f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1f61ec3985b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdfdb836e)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10e1dd)) (.fork (leaf 0xe21bc3384f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4581300)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12e8ac)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21e434867) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11a804)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x10ea1b)) (.fork (leaf 0x15a2744680d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xeadce252)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x123816)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b62744d893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x105e04262)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de37c6784f)) (.fork (leaf 0xe61ac33863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x16eed629e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd8daa248)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61b43582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x107147) (leaf 0xb9d6c236)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf05d9256)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x14227c4e821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de33c5786f)) (.fork (leaf 0x18622c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe3dc024e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc9d8c240)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfedf63ea)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 54 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1d432845) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdedb624c)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1da1b42682d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc2d7e23c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2744a893) (leaf 0x14a864))) (.fork (.fork (leaf 0x10c159) (leaf 0xf85e925a)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21a433829) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x107145) (leaf 0xb1d5c2b6)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1298a2)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21d439865) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xde1ac1782b)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x10aa13) (leaf 0x103e003fe)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 13 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1c61cc35863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xd219c32863)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e43a869) (leaf 0x142854))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdc5b124a)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21b43582d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11d88a)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x73066)) (.fork (leaf 0x16625c49883) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf45e1258)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822844e891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x14585a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe65c5388)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce39471863)) (.fork (leaf 0xf61dc3a873) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xcdd94242)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1422741081d)) (.fork (leaf 0x1422644a889) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x101dfc260)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11161b434))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17d6f32a6)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23bc738af)) (.fork (leaf 0x102a03) (leaf 0x145683504))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe0dba372)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x19222424809)) (.fork (leaf 0x13e2644b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfbdf025c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21c434865) (leaf 0x11e635270))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb5d64234)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e27c4788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xecdd2254)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de39c71867)) (.fork (leaf 0x108175) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd55a3246)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xba15426845)) (.fork (leaf 0x1762744d81b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x107607262)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10d1cb)) (.fork (leaf 0xd619431843) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xbe15c27847)) (.fork (leaf 0x17627c4d88b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce38c53867)) (.fork (leaf 0xf21dc39857) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd65a5348)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11b806)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x85)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee5d5254)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa34c62895)) (.fork (leaf 0xde1a433827) (leaf 0x13583a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021fc3d86f) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe25bd24e)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xfcdf225c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 21 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c234467891)) (.fork (leaf 0xd219422825) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x2023c440871)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e434859) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdcdb2362)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1da1b435865) (leaf 0x13b846))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc05792f0)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2102202402803004)) (.fork (leaf 0x1a62cc49883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf5de4258)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a433865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1822844e821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15623445883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe75c7250)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xf61dc39853) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xcf597242)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x15a29416825)) (.fork (leaf 0x1722844c889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x102dfe260)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1c61ac33863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb215c2a853)) (.fork (leaf 0x1422744d895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xee1cc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12581a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6989b)) (.fork (leaf 0xf61bc3582b) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbc5712e0)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x5d03a)) (.fork (leaf 0x16224446889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf1ddc256)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe45c1380)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x10c16f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xcb58f240)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xffdf825e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x110619268))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e27c4b81f) (leaf 0x179eec2a4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdfdb824c)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xe21bc3582f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc3d802fe)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2744c895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12e82c)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21a433829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb355f2bc)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x15a2744888d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xea5cd252)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd2d9e33a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762744d893) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x105603262)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de33c6584f)) (.fork (leaf 0xe619431823) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd85a9248)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b23544c859)) (.fork (leaf 0xf61b43584b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x101147) (leaf 0xb956b236)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4f01e)) (.fork (leaf 0x14224447889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12b8a6)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1de39c578a7)) (.fork (leaf 0x1c22844f89d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14622c41803) (leaf 0x147e88288))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde19c2782f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x120890)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xba1540e815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x160eba572))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfedf625e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233c48851)) (.fork (leaf 0xea19422825) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c4d897) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12689c)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xda1942682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11e88c)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2744a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xf7de825a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21a433849) (leaf 0x1378be))) (.fork (.fork (leaf 0x103145) (leaf 0xb155b2b4)) (.fork (leaf 0x1c62ac51883) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1962ac45883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x129822)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3a472865)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd159b244)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x620bc1682b)) (.fork (leaf 0x13e2744d893) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x103e00260)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe61ac31823) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x20238440861)) (.fork (leaf 0x1ba2844e81d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdbdb035e)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21b43584d) (leaf 0x125643484))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11d80a)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x72064)) (.fork (leaf 0x13625c49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf3de0258)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1422744c821) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19226444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5250)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xcd593242)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b22644b889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1308b0)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10e1ed)) (.fork (leaf 0x1f61ec3583b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe0dba24c)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213425845) (leaf 0x11f88e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfb5ef3dc)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a432849) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb5563234)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x12a8a4)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd4da2246)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x106e06262)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de344678cb)) (.fork (leaf 0x1c61ac32863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee19c2b847)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x124898)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21a432829) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb8569236)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x87)) (.fork (leaf 0x19e2bc4780f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea35469895)) (.fork (leaf 0xd219c23827) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da394568a5)) (.fork (leaf 0x14227c4e891) (leaf 0x180efa2a8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de39c6786f)) (.fork (leaf 0x20220430841) (leaf 0x144858))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe2dbe37a)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc8589310)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12f82e)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e234467891)) (.fork (leaf 0x1ca1a432825) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e42c839) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdd5b3364)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746d89d)) (.fork (leaf 0xda1ac2682d) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc157b2f4)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2402803004003004)) (.fork (leaf 0x13a2644a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d8aa)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be3646b857)) (.fork (leaf 0xd219c32829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d239c728e3)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da39471865)) (.fork (leaf 0xf61cc31833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x122894)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xde19c17827)) (.fork (leaf 0x1b22e44c889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1035ff260)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe619c31823) (leaf 0x133836))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23a4738e5)) (.fork (leaf 0xee19c2b837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdb5af24a)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61ac2582b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbd5732e4)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x6a054)) (.fork (leaf 0x1a22c448889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12c828)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x115623444))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822844e899) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19224444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1288a0)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021c437851) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde14427847) (leaf 0x121812)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422644b889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10815d) (leaf 0x1005f93f0)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635469853)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3945686d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe05b924c)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3382f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc4d82302)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x12222408809)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfadee25c)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21a433849) (leaf 0x138840))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb4561234)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15e2444788b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xeb5cf252)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ea1d439865) (leaf 0x140850))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x123896)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762744d88b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x105e04406)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd619c31843) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33857) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd95ab248)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61bc35863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba56d236)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5a034)) (.fork (leaf 0x1a224447889) (leaf 0x148860))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf0dda256)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba35462855)) (.fork (leaf 0x1ce1bc33827) (leaf 0x114621440))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1622bc568ab)) (.fork (leaf 0x14227c4c821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4778d1)) (.fork (leaf 0x18624c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xca58d240)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xff5f725e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca1d432825) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de33c5788f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc3585b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdf5b724c)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc35867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc357f23c)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf8dea25a)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d21c434867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x109145) (leaf 0xb255d2b8)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15a2444688b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe95cb252)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da39462865)) (.fork (leaf 0xf21d439855) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd1d9c336)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x167ec829a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x131832)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1a432845) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1ba2744a81d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1021e43a859) (leaf 0x1428d4))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xdc5b1360)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xda1ac3284d) (leaf 0x126645274))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbf57723a)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x7506a)) (.fork (leaf 0x1a625c49883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf4de2258)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1c22844e891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3945a875)) (.fork (leaf 0x11e23445883) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc6250)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf61d439853) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xce595242)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x14227c1081f)) (.fork (leaf 0x1722644a889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1025fd260)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x10d1d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23bc678af)) (.fork (leaf 0x104a07) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12781e)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1de1bc35867) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2644b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfbdf03de)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a432849) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6565234)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023e478881)) (.fork (leaf 0x19e27c4788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xed5d3254)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee39c71867)) (.fork (leaf 0x10a175) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd5da4246)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xda19426845)) (.fork (leaf 0x17627c4d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10760740c)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62c5b741e380162d9a0efc1a3161d07760d18b0c83b7068c58541d983462c220ebc0df15d9064e0c98adc839b064c56d4195832a2b3a0d3c1951599062655f8189834e06260c48ab08397069c55641c9878207264568998838f09940e3c7d5133507164cc81c591320716530889c8387262c0e1c09703870f8c07d41c1917a225a0dfc6830dd906f64ca81bd897606f614182f283771bc40ddc6750d7d06de0b381b78b5e06de41a85a4836b03fc4c541b3994606ce65281b18fd606c61428994835f32140d7c001190d06b65bc81ad8cfa2dea0d2c07700e5067e165819f80720b4a0c8cae503232b9c0c7c5b9131d026e2e8809b813626420c5cb6b031705a45b641879712061e5c581518d1e05463488151932205460a8899c830b2e940c2cba703071a944c64181972e06060b68b98818b17f4062c0c5132503be5ab80ef96aa03be59480ef93ba2caa070cb3f01c303bc5a0400b801603865a880e1967e03865a080e181e2038600580e1831a03860d180e196a20386070818195fe060658781819642060600581818346060606f818196a20606070818196a6060659b81819672060659481819656060658e8181961a06060d68afc81e32c4c078c9db162903865a080e1967e038657a80e193a62bda005c1af00170384005c1a300172c44005c18d00172c0c005c19f00172bcc005c19300172b8c005c0f10017060c005c1850017061c005c18b00170604005c00b031f39d40c7ce7314e5002e0058a8083030604547418b831e2a620c3c18b154d06160c38ab68307060c56340f183222b52070c1a301c30634070c0df01c3064c070c19501c32c94070cb2701c32c4c070cb1501c32c3c070caff01c32c04070caf501c32bdc070caef01c32b74070cacf01c303c4070c18901c30614070caaf01c32ac4070caab01c32a7c070c0e1153903c655f80f1957203c655d80f181e206920d7c1a3035f06340d7c0df035f2cec0d7cb3d035f2ca40d7cb2b035f06a40d7cb21035f2c3c0d7cb01035b2bb40d6cae5035b273457341a9965606a659481a9962606a64ec8b14834f069c0d4ca9b0353059454e41a7830a2a7a0d2c62f1315068e58281a382d62c1a0c6c0df031b067c57840df8346037e0d280df831a037e0c480df830a037e56080df9586037e55d80df955e037e55880df9556037e54f80df81be2a720d2c19515a1068e0c98ade833f067c0d1c19503470644569419f83262b820cacac9032b000c565419395ae064e0b38ad88323060c0c8c18d1589060e0c3818383062ad20c3c18b030f061c552418b831e062e0c58a96831f063c0c8c191032739cc0c9ce7114e106460058a7e831f0604546418d830606360c48ab28307061c0c1c1831545061e0c58187830e2a520c5c18b031b06340c7ce71031f39bc537418d801629f20c5c181151506260c18189830a2a820c1c1870307060c5494187830e06260c4818b9cde062e7368a6c8313002c53d418783022a220c2c183030b2a440c2c185030f061c0c4ce6b031339a45344187801629da0c2c1811509060e0c18185830a061e73681879cd629aa0c2c00b14f1060e5438181930a2a0a005c98114e90026004800b9452002a0bfc00902ff289c005417d801205f6512800a82f700240bdca23001505e600481799436002a003c009000f27ec0054005800a001e4de800682db00140b6c9bb000d05ae002816b9372001a001c005000726dc00340018002000e4da800282d300040b4c9b30005059e00081679362000a0b2c00102cb26bc0014163930e058e4c189a882c326140b0c981134d057e4c1815f930e26920aec98102bb26144d1415b8016056e4bf800882b325ec005415791aa002a0aac8d30015054e3fa800682971fcc00341418fda001a09ec7c5000504ee3df800282731ef400141378f6e002a09ac69b000d04c634c8006825f1a4c003412d8bce001a095c5e5000d04a62ef8006824f177400341258bae001a091c5a3000504862ce8002823f166c00140f98b2e001a07bc595000d03d62c9800681e7164400340eb8b1e001a073c589000d03962b5800281c715a400140e18ac2000a06fc55f0005037600380dd8aba001206cc00701b3156c00240d7800e035e2ac800481a7001c069c5550009034600380d18aa60012067c003019f154400040cb8006032e2a78000815f000c057c54d000102b600180ad8a960002055c0030157152400040a98a4a0022053c5210011029626c800881470a8400240a1853e001204fc29d0009027614d800481130a640024083852e0012040c295000901fe149800480e30a44002406f851e0012036c24b000101ae123800080d3057c002406782ba0012032c1590009018e0ab800480c304c4000405f825a000202ec0af0009016e055800480b302a40024057814e0012023c0a10009010e04f8004807f01c4000403d80ca001201cc061000900de02f800480670174002403180ae0012016c02d000100ae0158000805300a40004027804e0002012c0250001008e00280238046001a010c00500430084003401f800a007e00f8006803b001400ec01d000d006e002801b8036001a00cc0050033006400340178002005e00b8002802b000400ac0150005004e00080138026000a008c00100230044001400f8002003e0078002801b0004006c00d0005) (q (ReplayFast.packedGroup 6 0x1c9a076c83501db20cc0af40e1931603860da80e193a2041206fc38f01bf0e2c4d540c79332031e44d80c794c6225a005c3c300170f44005c1810017061c005c19300172e1c005c18b00170774005c1d70017002c063c0df018f0634063c1a3018f2d9c063cb55018f2da4063cb13018f06a4063c0e1018f2c54063cb13018f2d5c063cb55018f2b94063cae7018f031c076c6131311038657680e19602038607080ed962a03b658980ed96ae03b65aa80ed95ea03b657b80ed81da078e315898a81c32c3c070cafd01c32c34070cb2301c32cdc070c0e11699075e0eb81e3963a078e0f183d381de2cca0eec1e303bb03bc0eec1dd07a72cdc1e9cb4f07a7002c5b443d1830a2ec21e1cbc3176507ae0c28bae832707ac0c9c3c30327076c0c9cb4f0327064c1e8c1dd16710f0e5b283c383b60f0e5a483c3967e0f0e5a083c396c60f0e5ab83c393be2d520edc19303b72cd40edcb3303b706a40cac1891631064e0c4819383ae2c7a0c4c1db03130f0c0c4c3d10313064c0c4c19503130f040c443d183222baa1e1c3ad15f50f061e083c393160f0e55d83c38b0a2ae21e0cab90783015455d400798ee001e0038c78877332c41dcc00519650ede65f83b799820ede1db83b9856226621dbccbf076f0ae466043b5876a0ede4c583b79b060ede1f48d80876b36041dac29d1b050ece4c683b387660ed64cd83b59bfa0ed649b8dfe876737f41d9c2e51bfd0d5e4d083579c620d5e1ab8e2e8763395c1d8c17f1cb1077e72f81df801239820eec1d703bb2c8c0eec1df03bb0eb40eec18d15fd075e0ee81d78762075e0c881d687630eb457e419195ca06464c7819195ce06460c883b180fa26220d9cca5036706cc1d8c99d07630a1c65141f183e226421d7c67b0e4d0eb657a83ad81322bda1d5cb5507572d5c1d5c6610757196c0b143a7932e0e9e19283a784aa0d921d2c5710c410e860b1839b82d605821ccc27d07330ad412643958ae61b021c2c6830dd50de6396898e825f3764097c47d1bb503e637480f9825e03e607c816286df266c1b7c8f706df296c47c436b8e4a263a097c6e5025f04bc3744369863a0da61898160840b2644102c1f9040b07c4102c08f040b0584102c20506d307fc4d54367811e05821adcd4706b735241adc2bd06b722244cb435789ee0d5e1a1899a86a7262c1a9c60706a71ea431c407f86fa01fe03f838286a30a0c229434f8d7a26321a4c99506930f8c1a3c05105e50cd641b8335866a26621a1c95f131d0cfe169833f833e0cfe4cd833f887a0cfe21a833f81420cfe0338160867b01c40b0433b89360cee25289aa8673189c4c44337829a07c2190c4650643119c0b0431f88360c7e20c815c861f2654187c2f9061f0bf4187c9c9061f0a744c542b9933e0ae63ff82b985722652186c997061b2174186ca5b10bd04964c581258c7604960928638861721644cb42fb91e6266a17ac89d13310bc632e82f18cbe26b2177c91b05df245c177c91505df2464177c16305df195c177c65913590bae6ec82eb923a376a127c24f05d70dfc174c88505d3222c0b142e793320b9e44f82e794862282172c4a3133d0b8e4ce82e384f60b8e23282e388ba0b8e4f3845685330c9c14c405580aa0b8e2c38994841b30b4106c20d185d0a8e29882a385460b8e3c6899285c314d44cc42df8a660b7e29782df8a620b7e4cc82df93260b7e2fd82df8f1a0b7e35082df8f5a1dda16ece3905bb146c71d42db91020b6e43f816285af0bdc4ca42d597be2fd2081c10313150b1e4c982c78d421df2161c861132d0b0624189aa857f19c4336417b9c2a05ee0bd8e16857b351c15ec3931a910aee6ec82bb9bb60aee49282bb924e058a07fc1051315026e4c5809b939e03fa04cc0990137026c4c542af9a3634ba155cd8f055705e46c842a19c7e0a82151c531054714cc151c993054717b4151c6a104e905f60be8e4a854305f47244295852a265a14fc917053f24544d6429d919a0a761f28994853724344ce429989ea13aa14bc7130cd90a561b0829594020d8a149cdd9052711a46ed429190320a46517881682fb390c0bec17d1c890a3e372828f949e1b9a0d8c1b113390a364c6828d8d760a3652786b885171f8c4074289985a0a261018c2e8297052c4cb428588b20a16503845a84eb1ea43bb427189d62682137c2ab04df0a940ae407d80fa09be2dd899684930acc124426d829e114a135c6890dc909a61c88269871a0582133c81304cf297440b42658c4a262212fc51504bf25b44c8424f90ee093a129c8a904a722944d6414b8296094e42e824f90f6058a125c62913110926156815c80f301e439342479322091e2888245812207c2121c6ef0487292c3744241820e09060848160847f264411fc513047f02540f8423d905e08f6418815e84770ccc11dc33102b907ee4c881fb83f608ee4f481f6847320544ca414b932e052e42c814b8296217211bc32d046f0cac0ae41c19332070641681c0846320b444e42278602089e1838160844b399c73b41af835e3242111c1af191d08860d78c8c843f06bc645421d835e32220c0c1811745086e0c08ba0842f06045cf421583022e72109c1811735061e0c38b948423061c5c9420f830e2e420f7c187171d07b60c38b8c8317062c5bb41eb83162dd20f4c18b16e5079e0c58b7083cb) (ReplayFast.packedGroup 6 0x2aa40c841df844a077e0ef83b1876239720efc1df1cc9089611283b38766138e1d88e5a8767077c731417b82f60ece70983b38766381a0bdc17b1c3d0f061e084e39c22138e1d98e04878305ec70e43ad875a0f0670783c18766380a1d6c17b1c35088e11183ad876a3632111c2ab1b3508861108223876a362a110c2ab1b31087e10f8221876a361a10fc2ab1b29085e10b821f843e08860d98cae843f0ee465e4217876e332a10ac215042f085c10fc1b31959085e1dc8cba842b0edc664420f841e085610a8217836632aa10ac3b91971083e1db8cc683df07bc107c20f042b06cc654420f877232da0f7c3b7198906be0d781ef83de083e1f88c7483df001c64141e78446079e0f381ef87e231ca0f3c0071901076611081d983b2079e1f88c7083b3001c63f41cd843e07360e681d987e231ba0e6c00718f9072e0e581cd842e073607881cd9702083a0e5c1851759069e0d381cb842a072e0f781cb83ce2dfa0d3c185175506460ec8191875a06460c881a7839a069e0d381cb83960f02209c575082701044c444078826101e4ce8407880e138e46e899a87d338241f4c3d31c150cf66b9833d9ae20cf619e83e99ae20fa61e68d72867b07244cb429d853a0cf61f4898a849b0004126c2d3049b067c126c33d04990fb601b83ed82120fb601e83ed82320fb64c483ed859a0fb60e48624826705a4099c16f02670524099435b9a8e0d6e6a4835b86b60fb226dc00109b71fec26dc7e50f910e16378838487c3264c1f0c7a907c10e664ce83998a1e0f421cac00107310bc64c682f18de60e52039c16700e702cc039c09100e50a6614c89a0857f05a415f42ef922a0bbe48b82ef85e20bba1fec00107fb095c1fec3fd049906ee0dd898c836f18340dbc715036d13661c384d993a20e02125c9890497188c125ca330495135e4c784d78e5e135e51a872c8137026c081429185222652058c16b0161114e229899c89ab1cac4c744d38e52263a268c72f131d133e3a58990899b1b044c6435d86ba265a264c0010f91131e47a899a898724244ce44c1920e267225fc90f133912e6407899487770eec4cc44b58c422622259c623131112b63bc899289571dd44c944a790be265a252c85b132d128e000824c894321744cb426784ce265224ec8191329126640b8994892b20444ca449390262652248c8a11331123e44c8998886b226c4cc43f7886a266a1afc35f132d0d861b0899686cb0d944cb417982f20fda1b1c363132d122e0b6869c8913059c03940e981d22622240c165005d11fe44f8998887b10f44cd44338866266a21cc439133510ee21d899a88ab11544ce445d88ba267222dc45b1339116622c899c88fb12644cf447582d219b20fac1f5132107de0fb899083e707cc4c841f983f22642238c897133111be47b899a88d723e44cd44578d7e2632226c6bb1319112647d899a82ff05fc4bc42fd85fa2652179c2f313290026004897c888b1dec4c944438e4e263a220c8f1133503f607e898a81f703ec4c5443f8c7a262a21bc1670b4910c631c898a885f1df44c944218eee264a0f4c77313250656235819588e226aa078c1e901e303c40cacb5f032b2d840cacb57032b2d540cac0ef032b10840cac0f1032b2d7c0cac0ef032b2d540cacb57032b2d840cac64d032b262c0cacb41032b2d140cacb2f032b0654217cb13085f031458a44219312108608784219316108659f8421968a10865978421832a076e58981db962a02fe30580bf817e2662078c42101e3076c078cb4101e32cfc078c0f1085f076c217cb3f085f10c4217c421085f10bc21bc195086f2cc421bcb17086f076421bc3ad086f064421bc1cd086f069c21bc3c1086f072c21bcaa9086f270c555443183b610c659f8431884210c64c48431965610c65978431885e0652078cb2901e32cbc078c0f1032910be589842f81722c5216dcd4705b70b6c6a4442d932610b63ba842d94a61de2215c999085722ac215c5fb038910a615a8429856e0572061c99d0187145c061c99d0187053c0c540c181860306060815c884b2624212c787084b16dc13243d5884a0f564cf83d589320f564b983d5941e0f52212c4251331109e5ec84278dee2f6a080c101131506fe37881be85ef265417bc2f305ef0bdc213c277084f00f40b04425933e1096507849887830f0455e41db83b62d221abc3571c6d108e1ab8e348843076c5a5419183222ba21d6c3ad15f1107e4c8841f812e107e11a81f0883b132420ec4b51355106667b8419861233e2202cc2d080b1d7461743ff9a8e0ffe43e8d4887eb26641fac89907eb04e418543f385960fce04182cc800b00140b043f198d60fc60f18c6887df30ec1f7cc3d07df30b41f7cc2f07df30841f7c9f918310fb644189ac87d71d244c843e784760f9e26e837c87cb1ea43b943e18c0e1dca1ebc7850ee90f5615c889687a7131c1e9c99507a7251c1e9c4bf13390f46141845c8787053c22d43a985a60ea64e082ce86a305341a8c7a313210be643c82f990ea26b2119c99b04670984119c4f5086908be28b81f083c71eb40f1c99303c708bc0f1c23303c726440f1c7b51315077634686e483af0ea40ebc87d132d06a617c89948347266c0d1c4010347127c21a418d88ae26720c5c4cb06a1061e0b2856c8303263c0c0c72f0303292439541058ce6))) (q (q (ReplayFast.packedGroup 6 0xc0c2fec305135517ae20c8d008bd308942f4cdd30bd317242f4c54d0bd314242f4c3b50bcf05f42f3c5070bcf0a842f044cf899e179e52a83ea8bcb1c444c745e3923a178e23c899c8bbf1e144c7400b835a002e5d9800b8bbe002a1f4c99f07d336741f4c4071b3d06b64c681ad835a263a112c3e9133d06464c681918322089620982248bc339540ef45df832603c22eec4271769176e4ce85db8506176e25d84528317062c4ce45d9926217664978162878b0f142ecc3cf1355043e5ab810f821e2d522ebc6010baf18140af45d58b6e0c2a2e9ca3305850b96172899a8ba309fc25143cd879a17464588996810f021c03a45cf8de2058a2e4cde30b9337942e4c2930b93370c6e64285933a0a160a2828588ce0a12269cd27034f34ec6a84189931e06262698189948a1352077c18901df03bc0d345c59a02170e66a8cea8b7f37642dfc9311bb50e8e6a383a3874635222dec5170b7b0a0c2dec37d0b7b28641c445bb933a16ee0c685bb940a116a2dccdb71b9916b64c585ad812e03ea2d3cc0318150ba6084898a825b351c096c2e91a9104a60968129825212822d2c08b0161165e000815c88c7118c2cb45a3985a168e3b38c2e8b3f1d542cf45a18b06262a2cfc75b1359167669f8d5480eb01d4244459b9926166e0e38c9481eb113407ac0f508ad16666dd85999ba2378a0ebc1d702c1165e23089aa8b2b1d640b144b7896e26722c9c69f0b271a8c0af4591981630822c7c5b510c512de23084b7896e116a21fc98b087f191421fc5c5087d16362e584368b1726242c5c5b70b171e4425a45899322162628b8589829e107a1a1c96106870d0c4cb45878886161e094837884c7266c131c98d04c719ec131c93708d502f63c282c6817702ec05ec0bd02b9071e0e3826384c6265a2bec8a70afb22bc14f457980b615e602b80e88aef07d42bbc9e503ed15d60f4857594a212b22b6c6af0adb1ab40af44939336124e4d68493853e124e499846e82831f340a0c7d7099103e625c80f9892603e60a080f88ad71aa42b5c6a702bd15a6166856993fe0b422b3c19f0acf24dc4c642bf8d4e0afa0a9c46b02a7054c17d456591b2159646d815e8ac705c42b1c98d0ac71e142b1c183085d136e46c84da8ac324642b0c91b02c5063e0c7898889b71f3c26d455f84aa128a2aec2810945156e255855b8efe156e0e7855b8f4a264227cc1d509f3074c0ae4417882e13e620a815c86870d0c27cc4f91335120601a848182e612022acc5ff086d155e4568557879a265a2aacd550aab355c2aac2bd0aab34ec2aacd1d1a4d154e4c985538d42154e3c284448aa3264c2a8c6af0aa3183c0f44503893e140e154847c8a032674280c5170a03053422944ff9b66373a10fcda3043f35dc10f44fd9a9a358227dc1cd1a7913de6918d3c89e7348c69b44eb99fa344a272ccd119cd0ede6688cec843b08741db44e398663122109c21318390fc66038c1c87af301c61143b997722f420c2c18517950ece5dc8bca876307bc1d8c5031a9d07be0e681ef8a0234e20e6c1cd03df13fc69241cd8366073627e8d148367001c0d9c3f119fd001e00381b3877233a2003c1b3000f0734003c1ef000f001c64d41b38366334a0e6c3b1039b07341d9c4fb18c10ec61d083b189ee312a1d0c3a1076313cc61a43a184260e862758c1e8427084c1d0c4e51811084e10983a189c62fda109c1ed0427084c5f041ed830a07b60f68bcc834b059c0d2c013034b08dc0d2418583ca06160c28bba84df05c4137c99304df05d4137c3d7131900be007802f801a00be0b2802f80a200be137802e86af0a744674313863a0c4e410831390560c4e18983a0852f1ab414bc8db052f05a414bc689052f19cc14b41eb92ea19a20c4c18903d5069e0c481a7968a069e0d3835787662d720f2c18903cb07941abc3b1168d05ee0bd835687830f041ab450982f614222a7c3c10a1115366eb8de88a9737546f445499bae379a2a3cdd51bcd15166d58dc08a8736ac6df45419ada088a29fcd451ab514f66a18d5a8a6735146ac45299a863562293cd1b1a6114966798d088a4733d4684452199ea342a28fc21719b906be62a81ae8a3b315c0d74515985630fa10dcc2b188108465fe8c128017002c5f641eb968a07920c4c1eb0313062458d41eb962e2cc20efce4d03bd072e7268e5281e303c45ea400b81e2002e0058bd68327072c5de40f18a2a03c60f580f1843603c610880f181e2064e0c98b848a2b072c5e0450b83962efa0efce4f03bd05f6720817c86af38b41ab45099c560d5a211ce290845141e713842282f737ec0bd43c19bf205ea1dacdf507810eb66f883ac844735fc11142219afa0882155cd7b05570aac1dac3b51b110aae1558d968a0734d4280cd2109ff344427eccfb07e333941dcc1b3199d085e6508216842b327c10a420f993a083a1dbcc9903dd06ce00381b3876e06ce1dc81b3992e06ce0d98ca687730ee465a43b7876e330a0d7cc67035d079e63281e683b3318c0ec421d98be0732003c4fb000f0874003c00707e331741f8c3f118d9001e0038c7a89f7311c27bcc3109e7306c275cc0509cb2fcc271cbdd04272f240f6c185176d07965ad81a6830b0ecc0c2c18503cb084c0f2c1ed03cb2df40f2cb5903c906160c28ba887672d0c1d8cb17165906465558190844b) (ReplayFast.packedGroup 6 0x1c542acc5af0ab11746281899e89030acc24043c3933a0f0e28883c2834b00340d242b5856a174220ac4150d491bf615686fd881e18c2234c82108d30da4234c82b07d1100e243846884b3100c12cc32504b309641ca46258c4a267a2bac57513251bee38986fb8cde1bee353847489b720cc26d43b98a160ee229dc53b133d1be64c586f981160402118c70f0461133e26789908deb103c37ac41102b91bbe18f84a28ddb10344ce45d1881e1742373cd6904411b6e2c186e48817102c4cd40e9931203a601a80e88cf3160407c440b8ac2102e33c84c688131024205c40b02b91aee4c786bb8d76110a118c5af0d5503164cc80c5915608c205cc0b9018b03144c446d98ad60b8236bc98b0daf040436bc9c702050cf619e85428dab333466a469585d6267218bc3170d2b0c6c4d5466b91560bd2326c98b0c9b0404326c9c901fd18ae6a882ab8c560aae6b282aa8c2b19ac4cc4577822615de326898a896315dc4c8428789620a1e34a82868673262419cc265067328ac19c45cf8de6173a09ac13502c515364cd854d9b5a15366db854d9ba615362a686158a9e18560be86158bc2185615086158a0e185630a83b48da71084369ca5909550bb667182ed85da338218dccf706370c6c67c431799f20c5e18b8cf68d9b33dc366ca1119f113f627e821e86eb0dd469946c993261b2635086c98f461112362c8370d891b1e06386c5864e265a29bc9930a6f108429bc4ab0a6f078c29bca5903ed14d629b85358a6a1b164c986c592e62662361c98b0d87231421846bf9156228a1a1c343131d1af64ce86bd88ce1af60a385ba8d7729541b546b993321ae619386b9932e1ae641b842a8d6f027c0b046b5984230da2eac0970bab27e40fe45d39312174e59585d28b330ed42ccc5f70b3116964cc85a58922169651f8470851317544cb420d841a0a2614489aa88b709042d2408188a60206040845a8d6720e4359c83b02bd1aae41d86ab8b9a10da352c32b0d4b0954352c2a50ba1065601a82ca8217042c0cac10d032b065412043ef987a0fbe1f786a5982e308216bc99505af06a416bca0305ad1a8e207855c8d3f160434fc6a30d3f15c40c3469d9156123a34dc9910d37145c19b427584ea264a160cdd90583376c160c12f05811a6661686998c4230ba34bc2cf0d2f27f4166467d8cfa2632244c093091119460598651816a0572234c4690ca31214328c99d0ca30584328c9250ca11a561e389aa8d2717dc6dd4691812e19b21b0c9fd06c11a3e2d981628d0f13142814685933a1a1625e84528d032674340c4bd08b519fe23b867f923a2672339c60f0ce718340af40fb81f619ce4eb80fc8ce3264c338c60f0cb919b61c1866d94060e02335c7fb09491976057865d8156197632e89928cb7196c4cd4669812e0e0a332c04b0135198e04b898a8cbf089c167418f8f0e063e2db84b480fb01f40c746418c82264a32ec7850cbb15ac255465b898e196e52384488cb3000c32cc39d02c1195e02481608ca700cc07046518006058a325c99b0c97098419f46118fce1322174c5fb05d31844174c2e90c9507d64c881f583f207d64e781f48c972624325c03b0c970f2c0744649879618e2323c18308f9190e0f186438f46190e32189908c8b1a8413a463f8c7e264a09fc993027f04fc322c63f1321190e04b81f08c831e8c2a842e98bf60ba630382e985d2262231fc7a30aa506d604b80fc808706d4021c04301f502fe2978998817302e405fc0bf1315179667085e59a06179666684e483a317940e8c1d1132118f61f1863b812e0df231cc2610c73127c165463784b60b4a31ac10b0c6b04344d54631864a18c6140855e8c5f028c0b045d381de174e0f285d3821e2cfa2a0c2c90a83282c16844a5918a1296303847084eb181c13a43e982da058a170c44505c310bc170ca4305c10f064cb83c18ba61292112c22507810cf619e8540843f0fa410fc33d043d0eb611283ac85570cf4155450b835a142a10ec59b0439083e2cd820e842b166c10a451f8b36147a0c9c1ad032503c60d680f0839b06440e6c59b039b06b40e6c1cd1a6d001e0d680078b36001e0c88006842706b4109c191042507be0c881ef8b3607be0d681ee836706440d9c1ad0367166c0d9c1b31a2506160c88185835a06121d0c191074306b41d0c3a1189107b60d681ed832207b20f2c1ad03cb06440f240ef835a03be0c880ee8423002c10844fb835a13ee2cd84fb832213ea2a7c2250a9d05ee112817a8a13089428443b5844a0ed22a2c3e90a89150e1f4854284430cf41104223867a088e6b782228c570fa46d345f787d236a22f9c5f30bef17dc0af462985020df21f2c3e51325189e0a781f88c4b27bc23e462387de188e6008c0a8c431da4310c76702c5187e4c5861f87c6187e080861f836a187e049861f80a20572143c5fd050f05e44d541b1850e06c230ec98d0c3b133430eca47069d186e67b861b862633e22eac8ab0ba918664ca86198b0618664a284b8873f0e5c1cfc39f1355185e183861780760b4203ec07d131d17c65ab85f18c9a2d520edcb1303b72c540edc1db0be317c44c444d3932e134e68f84d3857a134a30acde30c2b379430ac2eb0c2b37146e64613931a184e2b886138f221132302c1910c0b06b4302c1ed0c0b109c16a4601915618062fc848e8bfb)) (q (ReplayFast.packedGroup 6 0x4b204fc09f06fd0f061e0868e85131f3c144447f9042058a1d8c4fd076302e41d8c2bd1a390ca611d839485bb141c15041ad915606b641681ac843f13b410fc4f1135506b62f781ad918211fa0c8c2dd0bc102e619480b9817206463bb81918bee064610f81918b3606460c881ad835a0ec61d88d608a9b0b742a645e985ba17a2302c7770c0b02e430244eb865213aa293c3290a4d0abe19482ae839b0ca40e6c0b9039b1ddc0e6c5f70399084e05c82138eee084a0f7c32903df1ddc0f7c0b903df17dc0f74185817206121d0c0b907431ddc1d041ed817207b2077c0b901dd0b563bb82d484231ddc108400b8eee002e00587b397fa305227dc32909f71ddc27dc0b909f717dc27d417d85ba05f2150c2dd05411ec61948d168f5b1ddc5fd479d8eee2fe23cdc3291a311e6604581f28f2f015404d43cd8f0e0f3621283cd879a092a38bc1810e2d1d5e0e88757839e10b22cac7570b291e5604580fc879b104c1e6c3cd05951c5e26a871789ae1c5e1a187168f1f19f422141b3845206ce08886f8800f1ddc003c329000f02e4003c007036713ac0d9c7810365179e16e85e78a12179a3c5c67f0f1705ac2ec46a58eaa1a921a8c3510c851e2601882fe8d0b145c342478381461e0e034816081f3049407c478199c21e063668ce285bb0b743c0c7810f0726743c1ce390f0725ac71d42dd85ba26423c0ce390f03146471d43ef984e0fba3bec75d0efb082c4c844a1932e128641684a1915612823bbcbef0eef07445f846239322188e60c8623984a188a116c993045b1084116c22d0eed1dee08c80fc8ef335443a347778f52262a3bac6931ba11dce3fd87738ffa057a3b7c9a10edf100414cc9a10533144c14c476d88260b2a116c643045b08b42104195879606523b5c99b0ed709840d1476989ca138e271821c8ecf0a7417a476593361d9613087648827104c4c6476589ea10f23b1c26105a51d862fc87618ffa1a7a3afc99b0ebf246432d475b985a1d6e1038c2e8c0702e4301c98b0c072d04301c10f03d9174e297899e867317ec19c44c982be132635984c883cb144c20f41db8172076e0f285d281732c4c05ccb150173076c05cc0b9131507460e886038c06264a116c09704591d663818cee8b331b9c2cc47558e261d5638a815e8be314bc4cc41e583ca17c607785f18be22d0219cc78d08410c4e4ca831386260a42089c1070227044c19c43e9873a0fa644283e88c77145c31d475185061d4628b863c8e9f264c3a7c78708591d3667b874d86d233e239ec0970e791d2e0ec874b986e31323a4ccf70e9311a467c4747855636da39ec73d06f91d1604b874599c21d1617687458c7a1cf6509837e8e7722ac39d405986ba016602c83648e7716dc43141d98bee076210ec5f70439079e2fb81e68a3b17dc28e41af8bee06ba003c5f7000d06ce2fb81b284b7265c12dc16104b709a412dc25b06c50fa61f481608e6f0c94399c27309451cbe1e5899688a72674229c28308a70e64229c06508a503e64ca80f9918a03e2396c23b04e11cae4cf872b881a11f22f0cd270bc335042f0c53f0bc30cf42f0c5470bc3153c2f0c17d0bc31784395c2a10e57141c395c3b50e57378c395cdd10e571a4c395c6e70e573554395c5550e530ffc69945a79876169e1f785a7880a169a33fc67f0e53178c0b04407880e267a12fc25f0e53144426146218c42263a33cc7fd0cf1168e2d1898e8e4b33dc392c82b19f11c8e2548723893e110209ac0f5026b04d422b47218ffa1c862c084b889832674260c4c10e43299c26140bd8e1a02f64c980bd8f4602f631f80bd948602f2201cdd90807376c201c92708051c5e1fb867d8cfa263a374c7830dd31e3c4d6457b8af61ba637986e88d1f1a3c4cb456f931a15be379856f8ade1872388c4bb08bd1c3e4cd870f83461c3e24f806780ce10f2218c5cb08611a3e347814a8783265c1e0c877078108b611681f08e17016c0fb4685933a1a160a786848e03022c32641a9932a06a617e81a9939206a2265c99d0997132c13645f798b617de3808c5881e317dc078c0f10e170cd45e740f181e22f9a19acbd9066b2f6c19ac9f3178d0ca668783299a1a0ca6194833593420cd619a899688073764201c4031bb51c26220865594ce0bea327c64f0cab19540b1469d8a5e2682136c99d04db144413641a58ca20692301c717131d17fe2ff86038c06057a20bc013082f003c20bc99d082f105c34ec5110d3b05340c6418b933a062e0c5869d89961a76141869d943a115233bc9990cef03b434e4585855614566a885159aa614561ff85159a6613ca259c98d09671bc4259c67708ad01562c2805580aa262a1e0c7d30781086e28a821b843612ce61684b3985e12ce61284b3983212ce4fc8c16824f12cc093c12709691c1e21087078a6a26822a2c6090955150e4cd8543853e150e4d6854392a6131a111c2230a89083e111854283b3076410745f781e22fa22a2c5f70a89085e2fb8dbc842b085410bc59b042f085c66f4705842a336a381c21519b108866b582208d83104c360460b8172182e305898a8e032634380c795131d182605c86098c12262a205c0d30815116e010845a8d0f1a1c4cf46b9865e1ae2170c2e11325129625289988c0318044cc46ff93321bfe1ee86ff854e0eea131c49f04c51a9605e89928ab3) (ReplayFast.packedGroup 6 0x92e423865a81ef15cc07bc24b01ef03dc30e48079336201e2498807926a201e4cd88078926201e4ab82fa900b2674402c50f0bb5200e35488038c8e200e2b2880389520bea396c9910e5b1444396c14f03e1189e4c886278a22189a380c7850e031d5425546b598161ad635a81d88107144c396406f80de020e04182fe8dd3262c374c1070e0117864c585e187c6178214fc915053f245c14fc999053f181c14fc2f5053f22ec14fc8c7053f0a7c374c6e902fd01360268801860e0b5a3ffc16f02b905fe49a817e8a7325cc29cc53913311be64c586f9820e1be23fcc4ab0ff329042224545843215123fbc7870feb17ec25547f3986e079a29cc539133d1fc614e843487a70f4c4cf46039312180e59586028763341429341cd839a0ec23efca4308891b0e068812c8b4326542d0cce30b4310643ef41df8b421b0a0bec17d03bd040e04681028fdb264c3f6c7870fdb17ec3f6411b82362d5a2ffc9950bff1fa42ffc8c90c3104962c1812488631ea4218c6ad086315b4218c5ff086108866a8822081f3265407cc98b01f31ea407cc8c501f11f363828cee80e707540394489847612222c7c87b0b1d16ce2d987cc8cd3144c33447c793221f1e28987c783a61f1a2cac70d0b2b165426b47ef932a1fbe3f487ef917a1fbe14b87ee83bb15b40eec1dd02bd1fbe22d815e83bb16040eec7a303b91a36307868d8c1a1a36339868d8aca18463e7861089832674260c68d09811fb64c987ed8e1a1fb63d1842e8c9f2d5c327c64f16a91fae07783b28faf34143ca43bb8776349a082c98f020b1c4c08247258fa21c963d887258e4a1f5e27287d78d32138a2c2c4f70b091eb614b87ac89832674260c96909831fa426047ad89b619ca3cdcd411aa91e6604b86d68a3f07540d2451d8efa14763cc8990834b26440d2c235048d004e00981a5802a069210ac51d042906be0d78214839706bc28f417d82fa072a293c79b0a4d1e763cd8d2c8f2b1e6c69540f181e21eb20f3cc5303cd146e5f2879c8a33146428dc99d0a3725ac28dc51b132108b611689908cf319e44ca47838a6226822adc1d10ab51cde3f589928e431f5c4c946f18de2264a0f2c1e513211a16342899c88b71c844ca440b81ae102a00fc01f08b506b60d68998805f02d4017425184a21cda05ec0bd13251b0633e86c08d171c64345c8db0d171a2c15f43a180ba1e0a10ec3a1043910ce219899a8ccb262c332c1090cc90416082898e8f171e2c6ec4577931615de2bb87948f73378c3dcce230f711dfe3d1877f8e1a1dfa0fcc1f103f3011c0fc400992c600223f5c7a30fd71c340f441b38366262a3e5c7cb094d063e0c789888beb17d43f5c5f902bd1f3643d84a685ab0b541eb47c9917a1c8239dc95d0e750e8660083a0834f069c11044cf9206133e47f84ce8f63340c3d843bb99aa1f7a191c99906470c8c1ddc3bd07751ece5ab87b382322d52185c3e30f9104761a1811d89ea0c2a08dcb550237046c08e462d8f9a262a1cdcdd90737376c1cdc2bb0737121c1cdc485073503ee07d898a8bc31ecc4c54357985a0d5e6178207840e178207dc09701f708d407d415982aa05660ac83578c5a0d5a002cc2d000b30bc002c699000b082c002c20700091f8661687e1985e1f8610587e1840e089a2f4c6e70bd31a4c2f444f1842e374221cc413096906460c884399a4e10e62aa84399bb210e66ed84399a7610e63738439890e10e649384398d2610e627884398ef217a2219c4390867287c21946cd999a1b364ca86cd99c61b3620c868e88ff33dc23fccf908ff1c9423f409f813e12d22f2c7b10bcb1b342f247df99d61f422f7c5ef13151f7630487dd843207a23edcc5103cd1f666ec87d98cfe376a3ebc70d0faf1e1c25646298a1e18a60ae8629847618a23eacbe30f3918de18086368f930ccc3e447d19a021ec23e6c23503850ae61d982d485630ac415cc2b913311f26049837c8f8f052420f478b8f16376a3e2c2d518191f0e47787c391da0c2a3b4c7a90db5108e16a83f086cf09a41b343e99a8e0fa66a483e987460fa2150c423054113ae3b484ea8f8313943e0c74909d50fa644583e88f7f34043dfc7b11a4d141e28387b08f771a4c3ddce230f750e1e69d862a86cf0e1c1b3c38306cf09dc1b341d9989a07623dec2d50f7b303461047bb9ba21eee6f187b9876a179a08ec11d135517162e287b08f1712143c5c48702c112066ec84818f16376a027c04f090302d424047b78bfe1ede0af87b78afe061a3dac75509ad0ca6194815c805f00d401747b3812e03ea3c7c95b0f1f25544d6477782be15662e585588de31ea4378c3e50de3295c210468f89ca13aa066c0fb1315032606680c981920b2a1d7c98f075f25741d744c3985a130e3be8c2e83df26740f7c7e1098500263d58008817302e40f7c1ef0d1f34cc347c3ff09f9196621e8659887219661a1878e8987249426145f7932617de3aa874e899b2634266c6f1099b19d426645eb8bd6263a2f7c63501c117ae4ae85eb8cf61aea1a7c98d069f1bcc1a7c573069d03ce0e880f3839e12aa04fc0f304c901c6038809e820b257408245c599c617164ca85c5999a171620c85c48bc31df40b0459b8746166e0b0839d9a8e0e761ce8d488a0f338c283c9950a0f335c283cceb0bd513c66a384f19a9213c61d184f18cb2)))) (q (q (q (ReplayFast.packedGroup 6 0x3de4c580f780a603de4c780f78a7203de03780f7898a03de07b8105820a079625481e588fa079629781e58a5a079629581e59332079609a81e583a2079638681e58e2607964c881e5846a07960a981e587c607962b981e5812e07960f282639312098e1e6826381fa098e0a182638856098e2bb82f6845720244cc41539316054e4c88153846a054e30481538bf6054e33981539312054e00081538c5a054e1d481538dd2054e3ff81538606054e11381538122054e0a1815383e2054e282822a826b091409ac531026b14bc09ac999026b0b5c4c74105848a04164c5810580a604164cd8105931e04164ae81058cf6041617d81058f9e041608281358e1a04d63aa8135932204d611a81358c2604d62f08988820b266c082c98f020b2574082c67b020b054c082c36f020b1e14082c587026903de12280f7931603de02980f7931e03de4cd80f780de03de26280f7820a03de25480f788fa03de29780f782e603de0b780f7933203de41980f787c603de19480f7812603de3ef80f783a203de38680f78e2603de2c480f7932203de33980f7933a03de2b980f6820b0914082c99b020b263c082c95d020b19ec082c785020b0bec082c7cf020b210c082c841020b17ac082c3af020b0414131c99104c71d54131c52f04c72664131c67304c715cc131c3a5131109164d08245944209164078245933209163038245934209164c782458f0a09164cd82458a7209163d28245932209160618245848a098e46c826384c61e8635487a18ad61e863aa861084c72684131c53904c7263c131c80f04c72664131c60704c714c43784245931e09164cd824592ba091629c82459342091640782459332091630382458f4a09164c882458186091633d8245898a091640b82458d52091635382458c8e0916298824581da0916254824584c6091617d8245848a1e863e787a18eaa15d2122c917048b2454122c999048b1e84122c7af0489205e4c788178a72205e4d08817901e205e4cc88178c0e205e29886f08f4b1e9440bc70d102f14c42ba480f8a5e26823afc99b0ebf1f4c3af46ff877e1bfe05d86fe884b376c212c8df0849201e1578528900714bc401c999100720b421546758a5e2662316c49b0c5b0c141d446118b5e0eba2dac201044d16563c285958cf6115a25ac99b096b201c25ac951102d049e2da873081ef20d407bc83301ef15ac07bc0ed01ef298c07bc99b01ef262407bc78d01ef03dc093c571024f049c25ac8430969156e46c8610884b376c212c481084b238407a43ed84f20582098c98f026319d4098c457026304c426b42d38cea165214fc5b7075d094e2fe825386760b4a037c06f13410916129829e847f1e3411fc5f30955065e11a824480df0aa4037ca2100df08fc037c06f032f060c343406f898a01be407806f832e01be4c5806f80a601be1f1806f847e01be03783ed8a620fb629c83ed931e0fb63c283ed85ae0fb60e883ed8e1a0fb60f283ed93220fb64f283ed82860fb628983ed8c5a0fb62b983ed812e0fb607e83ed8c120fb64c483ed8a6e0fb602d83ed8b6e0fb60b083ed93fe0fb216bc98b05af014c16bc53905af1e1416bc54505af18b416bc0bd132108fe0cb823f931608fe1f1823f80a608fe510823f931e08fe0e3823f898a08fe4cd823f92ba08fe33d823f847e0b5e32382d789520b5e17d82d788820b5e53382d7933a0b5e14182d7858a0bfa11fc4c5047f065c11fc98b047f014c11fc3e3047f01bc11fc531047f14e411fc80f047f263c11fc785047f08fc16bc1d105af1c3416bc1e505af264416bc9e505af050c16bc51305af18b416bc57305af025c16bc0fd05af182416bc98905af14dc16bc05b05af22ac16bc16105af0464212423f832e08fe4c5823f80a608fe298823f8a7208fe407823f931e08fe3c2823f8a8a08fe316823f817a26420cbca21032f200c0cbc197047f060c34341979006065e40781978c0e065e29881978a5e065e29581979442065e29c81978a5a065e4c781978f0a065e26281978ff2065e2ad81978e0e065e38681978e26065e38a819783c6065e409819793fe065e23e81979322065e262819782e6065e0b781978106065e27681979322065e289819784ae065e0ae8197832e08fe04a823f847e0b5e16b88198a6e20660a18819844e204610085fc9007203c401c60710072884401c531100714e4401c98f10071e14401c1c710071314401c99b10072574401c67b10072044401c70d10071c54401c9911007030c401c803103314c440cc98f10331e1440cc80f103314e413a48179336205e32d8817922e201a32ac6550e4520560ff85fc90272314409c773018d20464cd8811898a20463fc88118aea204632388118f4a204625488119322204617d88118882204653380c28fbf060c3efc98f0fbf1e143efc3af0fbf158c3efc5b70fbf078c0cdc0cd1311065e4c8819783aa065e0cb819b833608fa2b1c1710ac71f7c2b1480f8a5e2662118c60d046120263b981c08eef181c3bbc70d0eef1e942b1423d847a1dda3ffc1730ffd0b863c282e08457262c115c635045726ac115c22b0c991a064c88681846a1cb2229c99d08a7143c2294573931615ce0298573846a17820bcc10d02f1092e6f683b4828b051434041279156049e4cd812781da049e2b88127824e092e25a824b8ac2) (ReplayFast.packedGroup 6 0x9a41c441c38f52070e0f181c38f46070e0e1899084f3008413cc02304f3265413cc2a904f3089c13cc2790b8f12ec0d444c99b8613262288dc48877266c21dc3fb0877118c21d438d85ca1952001c40500071a64001c9910007000c1c6c75b02c10e062e3838190f621ca170c70d05c10a2e145899485c7057c171c7e309910a1616d82858006075a13dc27b050b0e341c04145933a05161fc8145897a05161428145931605161718145828a206e12087a5809203823bec77d01190c264d0830989ea0c261fd811c830f12e40c3c81b030f061c184c3090f491c963e887258e4a20864108cf6906b0aac418c2bd1aa120ae141882b87c60e22414c1511053053c1f5482780de2632135c58304d7251413541ab846a06ae02981aa904b2674412c2830a01208e0e9882383aa10a215cc1db05711816302898c86ff0a0c1bf47c98f922652327c0d90c9f035c327c10f0c9f193c4c5476d85521db2369c0f10da7064c5d942538552094a116c6d304591a36416868c903f267440fc991103f051c40fc1f5103f01a42dd46ff8dfe266209ac135133108fe11f89928107020c4d044318862262a40ec52f134120663c3898e81eb03d44ca462d855218b207bc0f713251fde3fb8992809b01344ca45b38b66265a004c943001107a60f489928ceb0cb433a4075816601d2046c07b01191b4e36989928a8b14e42a247dd8a721f722acc8310ab1075e0eb8d46902f14bc4cc437f8a2e0dfa409c26905f51e663cc898a872f0e5c0bc480f85fa203e01982f29013127c0cf47f9893e18923d0c7a1132d1c06380899282db05b416d47f58f1a09d23efc99308bb15ac3804459933a116622e845993d211623d7c1c706b9075e6a481d78746075a3d2c41305991e8612a835c856b095415a476393321d8e3038763918a031a0f4c42103d3295c0f446ef85020ff2343c06f0d0f136c4ca46858dde057233ac07700e518f64c5863d87c603f2313c49f0ec5184631285eb8a72264a2f3cd410bcf14fc2f3c33d0bcf151c2f3c54f0bcf05f42f3c2dd0bcf0ed42f3cde30bcf37442f3c6930bcf1b9c2ecc2bd1aa916d6308898e8b4f265c2d3c3250b4f09541b14011802e004600885a78476169e289837c85cb24dc1724577853a15de1ef843485732f1c15cc98d05732ecc15cc427057104364c5810d821a15de1ed8100820b2674082c10502c1140e14e8503917a0e0a0d1c99b0347095c0d14145933a05160b0814586420512145c8bd051513066a982aa892301f4248c5df088511064cd844184c21c3a018c037006300c407e4437829e10de11a81fc883f015425c4085828e07c203ac08500e9040e4c58103820e040a049c0930025104602c833e803f007c208c201082308244d542f98f3e0be63d582f8823b04744d0440f8a6a26821fbc78513190f363be801e86c3144c31e435f932e0d7e1b0835e877b302c1dec623077b309c2d34329933a0ca64a284c081632624058c5b7016322ac132408d8722023604680b1820e02c20dec055037b160c0de42fb8a2e0e2217bc813133102ee20880bb881e02ea16bc99d05af0a0416bc40f0d09098e6f18205876a0812122c715086d08be04c822f812e0d4a10fc98b043f2d0410fc10f0309081629c85e683cb109c4c6406580d2019603281f2837326440dcc143083d054e1de8638826b071409ac49102631fec339406f855201ba08ec51104e101be03789a0820b0c84082c27908b903d61f181bc812b264404ac14f045d01be07a806f8a7201be262806f880201be082806f83a201be0378095931202564c780958e1a025638980958b6e02564c880958a5e02564cc8095915602562fd80958b1602562b880958eaa025607680958cee02562818095827202560b9809582de025608e808280df01bc04ac0f5012b100404ac4c50ba101be082806f826201be0b8806f80de025607a8095893e02561d48095820a025629c80958306025633a8095931e025638680959322025630380958f0a0256210809583c602561808095860e025618180958c5a02560b7809582e602560e880958802025629680958a560256041809589ba025610f8095865202561028095812a04d60a181358b6a07da098c98f02631c34098c5731321019e03383f6820b03d4082c401020b0414098c1830d0d041629c8105931e04163c281058a6204163fc81058a5e04164cc81058a620b5a07bc78d0fe903d64d080f58d4203d651080f5848a03d64c780f58f0a03d64cd80f580de03d626280f581ee03d607a81058952041609a810588fa041629781058a5a0416295810583a2041638681058e26041638a8105933204164c8810582a604162b98105818604164c481058aca04162db810591560e9207ac0f701eb091407ac98b01eb014c07ac99b01eb263c07ac67b01eb1e1407ac0f5020b0744082c70d020b1c54082c991020b08d4082c457020b0414098c5650263184c098c5e1131104164c88105846a04160298105898a04164ce81058786041613681058c4e04160a781058e5a041613f810584f20416023810580d204160d281058ffe04160b08105837206aa07ac99b01eb263c07ac95d01eb19ec07ac78501eb131407ac58701eb03d4082c131020b058c082c7d3020b1104082ca67020b263c082c95d020b161c082c0f5020b17641cc40f7848a)) (q (ReplayFast.packedGroup 6 0x20a63aa898e8ea723643a9c8db0ea7267c3a9c9a10ea714c43a9c5350ea719cc3a9c42d0ea726343a9c785131d17564cf85d59342175615485d58566175612485d5847617560b385e487d716241f5c7a307d721641f5c3eb0bab20a42eac7530bab08d42ea48598e1a263a227c52f089f14d406341cf9342073e47f81cf9206073e0e881cf87d6073e4c781cf839e113e46c844f91b6113e339844f8a6a113e216844f8f0a2632225c99f08972684225c52f08972664225c5310897264c225c44b089f0744227c98f089f2364227c8db089f19cc227c535089f10b4227c7851319112e4cf844b897a112e4d0844b8a5e112e4cc844b8976112e4ca844b8a62112e4c9844b9042112e227844b88962166481885991b6216647e885991b2216642c885b9342216e297885b9332216e298885b9326216e339885b8976216e4ca885b9042216e29a885b889e216e225885b8c86216e42d885d815621763aa898e90b715d44c648598aca21662b688598b02216632186e48f9326643e4c8bd0f9320ec23845e5932a179648085e591b6179647e85e591b217962b285e58bca1f2622d87c98f9221664c88859853a18ea314c1650c53116c314c29d0c510fae4c883eb8f460faa317c7650c5f019c317418b8316267207cc98b01f3181c07c40ef81de21663ea88598a36216619a87ea90af20c442bcbcf10af146c42bc84510af2ed43f548438422210a0d7c563035f18140d7c21b035f188c0d747959a0e1e523cecd070f39149e68385268e0b34143ce45218e0a1482427c70519e11c0e38185208e371c0c67841e79872079a0eccc3903b11b4e3698c0e8e331b4c608400b8da6002a078c0f1181d18160788c108ac703c400543d78c0a0f5a1f8c60507e10ee63028c0c83b7076c1dc450b83b6142a077c0ef07710a0600a8280871b0e344cd417582ea158a139c0cf04e509ae055826a83bb1c6c0eec71903b90b8617089928d4b1a944c9429f853e263a1f2c3e513250b1e16389928e431c844c9484193422106289884183aa21061998840905f21044d0448f891e26622adc82f0ab51886069862081f303e44c5484d8e3a30ba425cccd0bd921265e7884983ca1f52421c21b108506be3ed81ae9087210c0d745ed8bda21260e58849988621264cf88498a6226822f6c5ed10932ed4424c193109303c4424c00b1093086c424cc01181d17b642485ed81e217b628585ed81de17b60ed85ed968217b659585ed909617b64c985ed8d4217b62f6884d8f5221363c6870690972684425c531133d21260058849980221266078849843621260e58849988621264d088498a62267a418c0ef0a15062e0a7818a886309741d44325864a10c23d8c03302c10f9635683e48cbf143c0a2407184ba01c603882ce8487127c121c70f0cbd039e30e80e781ce090a2bdc051013506fe4a281bf8af606fe0df8162832b09840ca45df8bbe263200ec01d0481145627b85148bcb25140ee444d80460072022c98b008b0584022c241008b011404d42c78c0e0b1a222c041089910be222842f948610ba25ccd1f0973265c25cc4f7106103ae07584b88b4316842f2c5e50fa100f629789a0806700cc01ec03d01351b1636289a088db1d5423644e58fa213963d884e58f0213923d0c07d0f4316bc397c72f0f4120160e888058e9e263a265c99d099709fc265454d8a721532376c6ed1009063e4c4818f8bf6063a0c6c99d031b051c0c6c46703190c7e33a831e908f2654423c451108f113c423c147108f089c0d4462181ba188213bcce304ef265413bc4190a49007600e827784ee171a131c69304c5137602c84dd908e137626e81f6908f0174423c05706c50cde4c883378a220cda422cbc7108b109c3844843877a1f6a335c66b1331210651082708deb0a7437ac8c501990a0625e82818dea0a06140845e85730ae41f841d7802213e20b6c16d03ad20fe4c6883f8ae21872291c9950a471fa4291c94508b5148629085238a4620fe3c08cee84fb20b44394273932a09ce46282738fca09ce3b984b880230f8c008c097002309f4008408984e602263998089811213621d9c1db07651c862fd8720907b17ec3a746b593221ad660c86b5839e1ad660086b598861ad235fc82d0d7d1c265e787d4889311244cd44a3855a128a322c64513251b5e159819485c71834171c60f05c704c417145ff931617fe08586d68b971c244cd45ab8d4226322b3c52f13410b1e4c982c78f520b1a1c1cc251875011e023838380ba0e0a221c99708870d8c221c56704d110c613e855e84d71e34135c98f04d71d54135c67b04d716ac22141df9316077e46081df8f52077e4ca81df8bfe077e0ef826b8b0609ae3fe826b8ff609ae2e5826b886209ae135815e81d703ac24e446f8b6e0daa224c44908df2924237448f886a123e532848e8ef70da42a040f9932a03e62c180f888e7262c239c0490ef511b64c7846d8f0a16d2085c10b08db11b4239c4730c6920de04c8837812e20864c588218f52208630381de90371dcc40dc8bd09711c9600184e2895f33ac257c7d1095f1c9467c40038986000a0a1c14303e5098e6e882638a92098a230c99d08c312bc230c46108b1195629886558a5e195629a8655932619562ba86558c0e266205bc0b70cab18242384399933a0e6625d8399881a0e622e3c3270b8f) (ReplayFast.packedGroup 6 0x8063d182019342080629a8201933e0806298820191b2080646d82018ce608060498201931a08062ba82018e1a263a0e7c995039f00440dec283037b0f8c0e7411b8b2a2632049c11b01270d1c049c3e70127264c049c093037b07440dec98f037b06dc0dec565037b19c44c64093933e024e4d0809391b6024e04981bd932a06f608d81bd868e06f61f381bd91b206f64c981bd8ce606f615481bd889606f648081bd920606f647f81bd91fa06f64c681bd80de06f635081bd840206f64c681bd87ce06f64c981bd823606f604981bd932a06f64cf81bd80de06f635081bd934206f629681bd8a5606f615481bd8a2206f622581bd920606f647e81bd837a08be4c5822f850608be04b81fa8403113c100c201045f038c117c701131d08064ca82018506080635082018a2208061a98201851e08061c282018dd60806117820187c608061a4820186a208063798201849e080613e83ea837b0a740dec7a9037b06f414741fb853a07ee4ca81fb920607ee47e81fb861e07ee17981fb80aa07ee37281fb83c607ee0fd820183e2080642382018402126e10485fc814f1444053c995014f263c053c1e9014f078c053c1fb014f07c4053c0a70937204442343eb84761d421f3c9a107cf14c44cf43478a6a268208dc9a10237265c08dc327023508463028622839f26540e7c429039f0d1c0ae41678452059e1008167811607da08dc8d90237268408dc99f023709fc08dc9930237236c08dc6730237046c0b3c98f02cf14d40b3c1e902cf1a844c6411b933e046e4d0811b8a6a046e4c7811b91b2046e46d811b84fe046e4c9811b8ce6046e08d81678e2a059e21683f68237267c08dc9a1023714bc08dc52b023714b408dc4070237265c08dc27f0237264c08dc7a90237262c08dcb4102370f9c08dc11b02cf024c0b3c1e302cf14440b3c44b02cf15940b3c21102cf059c0e7c7a9039f262c0e7c995039f0d44214416782ce073e22881ce82cf264c0b3c7a902cf190c4c5411b8126046e4ca811b9aba046e4d0811b933e046e4cb811b84fe046e621811b9326046e288811b82ce046e0ea811b8aca046e417811b8612046e1a1811b89de046e154811a87cf267c1f3c49707cf26841f3c99707cf101c1f3c27f07cf264c1f3c7a907cf2d041f3c09307cf26541f3c98b07cf294c1f3c53507cf23641f3c8db07cf19cc1f3c3eb07cf08441f3c3e709370c2424dc54d13190fae4cf83eb931e0fae13f83eb91b20fae380898c84ff14c44d04211934208460498211932a08464cb8211880e08464cf8211904608460b2821189f2084613f855e839f26540e7c0f5039f0f8c0e7c097039f20ac0e7c04b039f073c108c1470423114440941cf83e6073e1d0845e8237267c08dc44b0237101c08dc47d023712a408dc0930237265408dc6af0237300408dc211023720c408dc0f10237086c08dc98f0237347c08dcc190237338c08dcded0237388c08dcccd0237126c08dc4190237072c08dc98d02372ecc08dc1cf0237046c1f5c52507d719ec1f5c78507d7109c1f5c0ef07d72cac1f5c3b907d70abc1f5c45707d7188c1f5cc2107d71b441f5c7db07d72f1c1f5454d9a3e1536049854d906215364d0854d933e1536298854d988615365e3854d90ae15360d7854d98021536078854d8c4615363ed854d84ee1536157854d98321536605854d984215364c9854d892e153640e854d9aba1536225854d9bda1536711854d884e0fae6d683eb98020fae68f83eb932e0fae67183eb932a0fae5d983eb8fd60fae66683eb88460fae20c83eb8eb20fae0ec83eb8fae0fae2e283eb9a4e0fae6a083eb8a7e0fae2ec83eb867a0fae37383eb8d260fae2a683eb85560fae25c83eb8d9a0fae27183eb8fc20fae14181a887cf053c1f3c1a507cf1ffc1f3c27f0abd09ae4c9826b8d5e1bc2049c99f01272684049c52f01272664049c09304d714c4135c8211325073e4c781cf8cf6073e46c81cf8c26073e13585648127267c049c9a10127205c049c99f01272684049c093039f14c44c941c182ca070635781c18a6a070628781c183d2070639b81c18c8607061a881c19322070622881c1812e0f9a0c3c3510dc9024e4c68093839e024e4cf80939342024e29780938a62024e29a809391b2024e46d809391fe024e48180938a1e024e1f580938126061e24b8187891a061e0e081878f46061e4c881878c86061e228818786a2061e35881878ce6061e2ea818791b2061e46d81878ce6061e4d081879202061e47e81878156061e0b281878ffa061e2c081878476061e2f281878ea2061e45e8187891e061e2ab81868bab1c044c741dd81da10aa0e0c6b1038323640e0c8db038319cc0e0c1e9131d024e47e809391fe024e4818093839e024e4d080938a1e024e1f580938896024e3a980939052024e47e809391b2024e0ee80939322024e4d080938a6a024e4cf80938a5e024e287809391b6024e3398093880e024e321809386a2024e22880938baa024e23e8093931a024e04981c191b207060b281c18eaa263a049c23b01271a14049c16701271594049c77301271794049c69f01271d44049c98901270704049c093132d1a164cf8685893e1a164d08685880e1a1611d868581061a163428859868621660e38859871a216633d898e905320a442cc58110b31abc372482991b2))) (q (q (ReplayFast.packedGroup 6 0x2ecc077409987ba0266153832281272ecc1f840579316015e11a81b4802f267400bc4bb08b100564c78013933e004e4d08013802a004e4cf80138126004e0098017823e005e09080179342005e00b80578f0a263200bc531002f14d421640158a62264a009c99f0027004c00ac991002b159400ac8db002b08bc00ac999002b268400ac8d9002b14c400ac535002b264c00ac673002b1c3400ac65d1319004e4d08013802a004e1988013933e004e4d080138a62004e47e80139206004e0498013845e004e17980138026005e2b2801782ca005e00a80179342005e27c80178a22005e4ca80178132005e46c80179326005e00b80579332015e29a80e2802f029c00bc581002f015c11d4015934200562b28015845e00564cc8015933e00560628015933e00563c180159326005646c8015845e00564cc801591fa00564808015934200562b28015802600560498015813200563f78015802e005600a8628818b14c4062c535018b264c062c0c501cb1c3432040c591b2031646d80c5845e03164cc80c59326031633980c58aca031600980c585e603164cf80c59202031647e80c58fde0312071c99301c71c3432040c582ca03164c980c5934203164c880c58a22031627c80c5905e03160e080c5853a116a053c991014f13e434040578ada061a009c99f002712ec009c2f3002708bc009c9990027024c009c09900272684009c8db00272364009c407002714c4009c5350027264c009c1a900271594009c16500270c2c009c5110027004c02bc057014f029c062c743018b1d042a840a7814e031629a80c5933e031629880c5932603160b280c59332031633980c58a5a031629580c5833603164cf80c59326031615480c58a22031625d80c59332031648180c591fa031641680c58456031606280e3839e038e30080e381ca038e07181d7900a075e37281d783f6075e0f181d788a207c20cdc997033710540cdc15d033713e40cdc3370337078c0cdc353131d029e3a880a783ae029e1f580a787c6029e14180a78d72029e0a680a786fe029e15480a7901e029e053871080af06a402bc56500af08bc02bc99900af268402bc99f00af14c402bc53500af015c0cdc1d10337263c0cdc6711319029e1d081f480af004c02bc1a900af159402bc16500af268402bc09300af026402bc30b00af236c02bc99f00af08bc02bc2f300af09f402bc8d900af266402bc53100af264c02bc67300af029c02bc74300af078c02bc34700af057402bc19b00af0c3c02bc98900af144402bc52d00af14d402bc52b00af12ec02bc1f100af07dc02bc41500af015c123c22b132d029e4d080a78a62029e4c980a78a6a029e35780a783d2263a009c9a100270c2c009c1a900271594009c8d90027236c009c22f00272664009c99f002714c4009c993002719cc009c52d002714d4009c52b002712ec009c2f30027024c009c09900270754009c28f0027004c053c9a1014f0a3c053c1d5014f1444053c999014f267c053c531014f264c053c673014f14b4053c535014f14ac053c4bb014f0264053c903014f23f4053c407014f0aa4053c3a5014f267c053c9a1014f14d4053c531014f264c053c2a9014f0754053c999014f19cc053c52d014f14ac053c4bb014f0264053c32d014f263c053c11d014f0d4c053c1e3014f0c14053c247014f1144053c6af014f029c1f3c77307cf1a7c4c643a5932e0e9641683a584560e9606283a5839e0e9630083a581ca0e9607183a58dca0e960f183a58e860e9612383a588a207ea009c9890027004c1d2c997074b0aa41d2c22b074b1abc1d2c3e7074b07541d2c511074b02641d2c1e3074b1d0c1d2c3a5048d0f9e0f4898e874b015c0fb435393260d4e2b681e8861706a4185c565061708bc185c9a10617267c185c5310617264c185c99106170c14185c30b06a71c344c7430b8a6a0c2e4cf830b8a620c2e2a88998860b267c182c531060b1e8c4c9428f8a1e0a3e141830a839f267c41341a9934206a64cf81a9812606a629881a9824206a646c81a991b606a611781a9933206a64c981a98ce606a629a81a9851e06a625581a9931e06a63c2898c80af114402bc1a900af211c02bc30500af0c0c02bc057039f017400f40a7814e06a20cdc5310337264c0cdc535033712ec0cdc3eb03371d440cdc1cf03370f8c0cdc05103371ae40cd434783a60cda187c1e3061f14c4187c993061f10a4187c7a3061f2644187c823066d0a3e4d0828f933e0a3e298828f93260a3e529828f81260a3e090828f91b20a3e46d828f845e0a3e4cc828f93420a3e4cf828f8a620a3e4c9828f8ce60a3e29a828f8aea263213ec99f04fb0bcc13ec22f04fb024c13ec9a104fb236c13ec8d904fb18cc13ec27d051f0a3c187c565061f0484187c65513190bce4c582f384fa0bce179830f8aca0c3e117830f81260c3e4cc830f82420c3e4c7830f93260c3e4c6830f8f0a0b1a179c98b05e709f4179c22f05e72364179c8db051f2684147c999051f175c147c535051f09ac4c7427d933e09f629889a0849f078c0df422f933e08be29789a0840317cc100c78d0749024e4cf80939342024e04982018a5e2662049c09304030804117c4cf131d08060498201934208064cf82018a6208064c982018f462642049c99f01272684049c093040314c44c940938126) (ReplayFast.packedGroup 6 0x263401ec3d9007b060c01ec323007b02f401ec991007b266c01ec49f007b100401ec02b007b00a401ec025007b00b401ec165007b00f4021c4f500871924021c6970087054c021c63900871104021c76500872624021c55700870284021c2df008717ec021c5f70087010c022c7fb0fe100f60bb803d931a00f60b9803d976600f60c9803d908a00f6302803d873e00f65e3803d801600f610d803d988600f63ed803d842a00f6666803d8e0600f60c1803d87b200f61d2803d86fe00f666a803d909e00f612c803d934200f64c7803d9c4600f6191803d968200f64c5803d817a00f660c803d932200f6600803d9b5e00f64cd803d884e00f6015803d804a00f6016803d82ca00f64cb803d9a3a00f60ed803d8a5e00f66ae803d87ce00f64c4803d965600f6182803d821e00f61db803d8b4200f6693803d9a8200f629f803d867a00f66f6803d855600f6003803d8b4600f63ad803d898600f630d803d8d1e00f6670803d807a01161f1804487cf264c1f3c5fb07cf17dc1f3c83308550f8634783e18eb60f86261874c87bb000c27543d982ee0f6629c89928087010c3d843a593260e961d983a58fd60e9659583a58fea2d021cfc623073f0ef41cfc0bd18050dfe213837f8f8a0d4e213835398860d4e4c78353817a0d4e60c83499842061a131cd3f04c714cc131cd5504c70cf4131c6e704c50ade41985f6855736bc155c99b05570adc155c4f705570aac1a4cd57069336dc2f4433799ae0cde67183378a0e0cde67583379a4e0cde3ce83379a820cde29f8337841e0cde6aa83379aae0cd61ff83359a6634ea191c9930647181c3784197832e2642187c1e3061f1e8c0fb407f853a01fe462807f917a01fe331807e837b26540dec4bb03790c2e66a871a860b2624182c98b060b043c182cb2b060b2d04182cc43060b2634182c427060b2ecc182c98f060b0874182c0bd18310c060f183018f460c06385864c854f14d415342ff93360bfe46c84c685fb19d417ec7c702b9003e00782fd89f204ca179c1e504390b3e66b83b6856f145425c42a78a5e11c2142c52f133109f623f827d8832265212cc3b104b3076429342478336091e4228bb4813302644cc422f850608be28b822f87c61cf20fdc097105507c65e3885683c3079421141db8fae076e3ca81d98f0233aa0c5cd1d0317214468f405b893e016e313805b8d2e016e2ab8438807b127c01e403f860210c201ec301007b09741674027804e00f601f899c804f0aa4013c993004f009c01ec3e3007b262c01ec3dd007b266401ec607007b16ac01ec539007b1bc44c74027933a009e141802787f2009e00b8027804e00f6190803d897600f6407803d807a016e4ce805b8506016e25d805b87f2016e00b805b804e016e190805b901e016e4c9805b8a2e016e0c5805b8b56016e4d0805b8bb6016e0a8805b8c12016e02d81d9933a076614181d9897607661fc81d9802e076601381d98642076602581d9860e0bfa02dc98b00b71ea402dc76900b7203402dc80b00b714bc02dc53900b7113c02dc05b0fb900f601e81d99316076601981d980960bfa01ec99d007b264c01ec517007b062c01ec5ab007b0fe401ec5db007b054401ec769007b203401ec80b007b00f40ecc99d03b3264c0ecc5ab03b326840ecc99903b3181c0ecc53903b3113c0ecc3e100b71b1c02dc99700b70744184403980721e22013c02700b7076c02dc99900b7016c0ecc99303b3181c0ecc99303b316ac0ecc53903b31bc44c7405b933a00fe1fc803f897600fe15487f8804f0aa4013c027007f14b44d04027933a009e141802787f2009e2308027804e00fe01f805b873e016e29589a0807f262c01fc3e3007f076c01fc999007f023c01fc99d007f145c01fc4bb007f0a0c01fc3f9007f209401fc389007f127c01fc611007f189401fc47d007f264c01fc5ab007f00fc02dc98900b717ec02dc05b03b300ac0ecc23b1341016e0f0805b80b607620f0c99903c3264c0f0c5fb03c3262c0f0c3e303c3023c0f0c10103c3078c0f0c1e9131d076640c81d9885a03f60e88536807f267401fc4bb007f145c01fc993007f076c01fc999007f023c01fc98b007f0f8c01fc283007f0e2401fc6c5007f0fe401fc825007f041c01fc03f01fb265c07ec1d901fb08ec4d0403f931600fe083803f87c600fe047803f933a00fe25d803f87f200fe412803f8a2e00fe2ed803f84b200fe046803f8ca200fe0f08100804f262c013c3e3004f06cc013c111004f023c013c229004f03f4013c027007f267401fc3f9007f12ec01fc825007f00fc0f8c23b134100fe0ed803f933200fe4ce803f87f200fe25d803f893e00fe4ce803f8a2e00fe412803f8c4a00fe4c9803f8b5600fe01f81f18dde267201fc651007f057401fc989007f00fc0f8c16703e31fb44c741db8a5e26820ecc98b03b30f8c0ecc4bb03b30a0c0ecc2b703b30d240ecc05103b310ac0ecc09b03b302d44c441d7932a075e18181d787b20bf20e0c99b038319ec0e0c959038324d42e541b58cfa06d633d81b5933606d627a876a8353262c0d4c1090f49066e0ed819b8faa066e28d819b866a0eca071c5e301c5061e6008187931e061e3a5818783b2061e20281879832108a090c70d0c7d047e282811f8a1a17f2072c22701cb00ec2b440e38556038e1428d50818b)) (q (ReplayFast.packedGroup 6 0xa6e297829b93320a6e4c6829b817a26420f0c67b03c31c340f0c67103c31e140f0c95d03c31a1c0f0c68b03c319cc0f0c7df03c315d40f0c5af03c30eb40db4047808e195a0d0c1490343003c0d0c1fd034319f4014415b83c2138a09dc603027717ec3a740c18f8e0d92026c4f90edd00de01b804d933201364cf804d8a5e268201bc539006f263401bc989006f1e1c01bc0c1006f00dc026c99d009b013409dc989027717ec09dc78708590306322898a809b0744026c70d0b1100de4d08037931200de01b804d932a01364c6804d8276013629a804d9336013605e804d93220136289804d8ec20136350804d928a01362fd804d8f0e0136322804d8eae01362fb804d88420136116804d800201363fd804d8fca013646c804d8dba01363cf804d8f5601360d0804d829e013614d804d818201362be804c827702f409dc9910277262409dc5fb02771e1c09dc99f027704ec0adc99702b702c40adc53502b7267c0adc78702b717ec0adc99102b704ec0adc99702b720dc0adc51302b71d3c0adc6b902b71d5c0adc71302b71c540adc56702b71dcc0adc44f02b70bdc0adc29d02b701fc0adc98b02b7011c0adc23502b706e40adc47302c104ee3b7813b881e1d5a029c29f00a700943aa40058e9600160c280058f6600161f38004809b266c026c67b009b0714026c435009b04ec026c8b9009b0704026c543009b056c2494037931200de2fd80378f0e00de4cf8037934200de4c680378d4200de05e803780de00de4cb80378a6a00de1548037934200de1938037932200de2898037898a00de322803781e600de4c58037905e00de0dc8037812e00de01b804d809a0eda01bc991006f144c01bc327006f262c01bc053006f0f8c01bc361006f1a4401bc1b9006f015c01bc2d9006f0d0401bc345006f0d9c01bc0370a81023e40a8226808f023c023c0470961076638281d983b21e721f3cb5707cf19845aa42638a42098e1dd8263855e098a0bbcc1902ef33840bbc99502ef34cc0bbc17707cf108c1f3ccd507cf12bc1f3cceb07cf1e741f3cd3f0aa9064669981919a7e064629e8191867a064668e81918322265a169c98905a72664169c5b705a722ac169c0250ced03763c280dd81a6037606e82d287bf023c1efc3910cd90f76327874887b3104c34b43c999ae0f2667585a0877f134c3a34023985e008e3108c2c8043008c010c0210e99034606883bf81a609f200dc0d90037037413e40198032006e00d874c8777333409442458b8209162d48244876f0c9c1dbc2690cd90eb639a8730874b26641d2c60d0f910b5616a818686cb19d412440c193220306060898a86bb139469340c1846a03020bbcc1902ed0d264cd834992ba0d263e7865a866f24cc2cf431f809e0c7a180c127060310143f941278f8a049a17fc7d10f390aae22482ab86861eba10cc609043308642554215842a179a150c61b07b908560f98d2683cf08040f3c3b91841049e60c81279842049e09381e680b3098402cc4f500b101de4cb8077879601de03b8042840307940c3411f9832047a094ccd5025107ce66681f3895e07ce0f2842283b7265c0edc26103b701140edc62703b720240edc0590d6d05de3e2834882a71f1416a40c1931603061ef80c1932203063e380c1818216b20a1c207028504a642781da823f300408fc591023d049e6008422823f061c0f2411188f626aa083c29d020f0f7c2d240ff82760bfa06dc20703e502be25e872a81431d2c1dd409b8542026e6f683ac808b265c022c261008b13d41b24043932e010e130804389ea0d7201ec34309a900b64c5802d811600b608380fe8057265c015c129024d00a64c780298e1a00a63ae84d6804b02b4012c0af0401002e0bb800b931a002e0b9800b9766002e0c9800b908a002e302800b873e002e5e3800b8016009610d8025988600963ed8025842a00964d08025884e00964c98025805600960148025804a00b6016803d830600f64cd803d9b5e00f6666803d8e0600f64c7803d980200f63c2803d817a00f64c8803d983200f61ec803d874a00f6191803d86fe00f6211803d9c4600f666a803d909e00f612c803d807a010e4ca80438b8a010e20c80438e0a010e0218045932e011668e80459a4e01166a08045808a026e2b4809b8fc2026e271809b8d9a026e19b809b9bda026e155809b8a5e3572022c177008b2634022c173008b2ecc022c193008b2114022c183008b2f1c022c3d9008b0e94022c37f008b310c022c605008b0e7c022c7db008b3334022ccd5008b213c022c03d008b2654022c419008b1714022c705008b002c022c21b008b0854022c703008b0964022c02d008b0094022c029008b00ac022c9a1008b264c022c98f008b1e14022c0bd008b2644022c323008b010c022cd1d008b349c022cd41008b14fc022c997008b388c022cdaf008b0594022c04501370efc04dcd5d01370cf404dc0a10137155c04dc993013717ec04dc5f70137036c04dc83301371d9c04d40a1860a028636680a19bda0aaa022c993008b2624022c1c30671010e4c580439336010e24f80438802010e4c9804389ea010e32480438d2e010e31c80438882010e1e480439312010e11380438bf6010e19c80438116010e3ab804383c6010e07f80438602010e088811e807b05dc01ec9a1007b263c01ec993007b) (ReplayFast.packedGroup 6 0x11e4cf80478a6a011e29780479332011e322804680eb264403ac04f05f9011e4d08047933e011e29680479442011e4c68047808e01d64cd80758cf601d63c28075806e01d64c58075809e01d603a807f8a2601fe11a807f812e01fe044807f8f8e01fe11d807f814a01fe4d0807f933e01fe510807f931601fe03a807f811201fe01b807f809e01fe3e3807f847601fe2b9807f932a01fe04b807f846a01fe289807f8a5e01fe4cc807f8a6a01fe023807f933601fe4ce807f80fe2632052c997014b0f2c052c675014b0304052c15d014b0944052c55f014b0954052c0a501ab074406ac08301ab06e406ac1f701ab137406ac34301ab13bc06ac16101ab012406ac1a901ab03ec06ac3db01ab0db406ac5a701ab01f406ac0c901ab0dac06ac203067502964cb80a584aa02961e580a59316029604b80a5846a029628980a58cf602963c280a5814a03561a180d589c2035624880d58372035626e80d58b4e035612080d582c203561b68056814b265c052c3cb014b262c052c097014b08d4052c72f014b0e9c052c07d014b0db4052c181014b03ec052c049014b050c13440578092015a044c98b011301d4044c097011308d4044c9a10113144c044c0370113267c044c04f011314bc044c999011314d4044c98d0113011c044c99b011319ec044c99d01131e14044c70d01131a2c044c1e1011319c4044c99701130c9c044c675011301e4044c001011319cc044c15f011312b4044c73901130de4044c4d101130d0c3d04079934201e627c807982ba01e64178079829201e61a1807983fa01e63ae837880eb268403ac53500eb263403ac1211321011e4cf80479342011e4c680478a6a011e02380758f0a01d629780758c8a2662023c99f008f2684023c037008f262c023c52f008f2664023c04f008f1004023c99d008f2634023c535008f0a6c023c513008f15cc023c235008f025c023c995008f0134023c1a3008f1f1c023c23b008f01fc023c9a1008f00dc023c99f008f262c023c04f008f0a6c023c04d008f068c023c7c7008f08ec023c573008f2654023c097008f08d4023c513008f14bc023c999008f1004023c84b008f370c023cc43008f36bc023c079008f0744023c713008f1c54023c76f008f06e4023c773008f3474023c075008f0004023c2ad008f0224023c673008f113c023c29d008d01d64c58075837201d64d08075809e01d63e38075847601d667080758a5e01d66ae8075968201d64188075999a01d671180759a6601d60ae80758ca201d603a80a5835202963a680a58f1602962cd80a58a4a029615780a58a52029619e80a58a8e029606280a5842202963ed80a58eb202963eb80a59a7e02966aa80a58dce029634980a59ba202966f180a59bda081203cc9a100f300dc03cc99f00f3262c03cc04f00f30a6c03cc04d00f3068c03cc7c700f308ec03cc57300f3265403cc40100f3025c03cc23500f3144c03cc52b00f314b403cc53500f314bc03cc99900f3127c03cc98d00f31e1403cc67100f3029403cc34300f313b403cc4e100f306e403cc1f700f301e406ac00101ab0ab406ac08901ab095c06ac0d501b71a9c06dc66f01b7151406dc4d701b706a410340d59332035607680d582be035633980d58b5e03560e280d5831203562ab819e80f308ec03cc98b00f3025c03cc23500f3057403cc65100f301cc03cc07500f306a403cc10d00f301f403cc07901ab058406ac18901ab19f406ac25d01ab080c06ac111086502964cf80a5806e02964d080a5931a02963c280a59316029614d80a5809e029620080a5809a02960d180a5814a035624f80d5880203561e580d584c203560da80d589ea035606080d5867e03563be84d6814b36bc052c7c7014b08ec052cc19014b2d04052c831014b3004052c0f1014b15cc052c513014b14ac052c52d014b14d4052c52f014b3574052cccd014b127c052c84b014b370c052c99d014b388c052cc43014b2104052c083014b0924052c15d014b0224052c257014b1c3c052c43d014b0ea4052c0a501ab37b406ac19101ab0e0c06ac7db01ab035406dc6b501b703bc5d9407f8d0e01fe06d807f83a201fe389807f8e2a01fe0dc807f8ee601fe339807f889e01fe14e807f80fe011a06dc99f01b7268406dc03701b7262c06dc52f01b7266406dc98d01b7267406dc68701b719ec06dc04f01b71f1c06dc23b01b7025c06dc23501b7144c06dc78501b719c406dc3af01b716d406dc4d701b71f7c06dc07d01b7159406dc15f01b7182406dc07301b70afc06dc1a901b7092406dc15d01b7054406dc08901b5011e02386f4833f067c103419186ae064618a820c81ab338406accd501ab33ac06acd1d01ab34cc06ac70301ab04a406ac2af01ab064406ac7d101ab006406ac0d101ab166c06ac39b04c501364c5804d809e013624f804d880201364cb804d864e01361e5804d84c2013602680d5808a035602180d5855a03562af80d586da035606480d58c72035606a8798834726840d1c98d0347267c0d1c52f034702f44cc41a1812e068611a81a19342068628981a1933e068601b81a18a5e06864cc81a1809e06864c681a18f0a068642081a18342068e38681a38f0a068e00081a3834606de33e81b789ae06de39f81b78e7206de0db86d8834313e40d0c1a102b90a6e4d0829b933e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c403ac53500eb11f403ac2e500eb19d403ac04f00eb19ec03ac78500eb115c03ac29700eb1b4403ac6f700eb07a403ac1ab00eb19cc03ac1490b2d015e02b807582e201d64cc8075817a263202bc04d00af013c02bc01300af263402bc06f00af265c02bc9a100af05bc02bc23700af264402bc31f00af19d402bc7ff00af09541ca404d933201364c5804d931a01363c2804d9342013629c804d8a621912009c98d002700dc009c99500272684009c5350027004c026c713009b1c54026c04d00af265c02bc3cb00af1c3402bc99100af074402bca2100af01fc02bc23500af022402bc0c100af01d402bc32700af144c02bc09700af06e402bc25500af157c02bc25100af137402bc24100af058402bc37b00ad022600980898e1a02264c88089806e02264cc8089932a02260e880898e26022638a80899342022629a8089809a022603f8089846a02264cb8089879602263b980898a6202263f48089917a02263038089894a022605280898d8e022641c80898d5202262bf80898f6e022624c80898082022603a80898a26022604b80898372022612a808989ba1dea03fc99900ff265403fc77300ff00dc03fc7e900ff22f403fc619131501364cc804d8ee60136346822a80272684009c531002714d4009c1210027004c026c997009b013403fc99900ff00dc03fc9a100ff14c403fc53500ff19c403fca2100ff265403fc08900ff004c03fc04d00ff268403fc09500ff265c03fc99100ff013c03fc2b100fd02564cc8095934202563c280958a620256163898a81130e94044c0a50113262c044c991011319d4044c04f0113022404ac169012b057404ac2490c6102260af8089800201d2009c99900272684009c531002714d4009c67100272654009c4db0027004c044c7850b69004e0af8013809a004e00980898cf6022635380898d1211d2026c037009b2654026c329009b00dc026c995009b2664026c9a1009b14d4026c531009b19c4026c089009b0294026c98b009b0254026c997009b0e94026c0d5009b0254026cdc3009b033c026cbb3009903560af80d5800201d2052c3a5014b2664052c607014b1294052c8390fbd02564cc8095806e02564d08095932a02560448095917a02563d6844e8113370c044c999011300dc044c9a1011314c4044c535011319c4044c67b01131e14044c99501131fa4044c8bd01130254044c99901132684044c53101132654044c53501131fec044c78501130224052c5b50ad502564cb80958796025604a80a592d2029634580a58d6602963b980a58262029609a80a58d5602962e680a58aea029603e80a590e602963d380a5864e02961c980a582ae029602180a586be02961b180a5868602960e380a586f202962e580a583820cda04ac995012b266404ac7fb012b2ecc026c999009b2684026c991009b0254026c0a5009902560c98095933202564d080958a6a025668f80958a62025662180959bda0256711809585d6025666680958bda02566ae80959b5a025604a80d5933203564d080d58a6203563c282c6812b2d0404ac13b012b03bc04ac605012b188c04ac7db012b1c0c04ac2af0129029629880a58a6a029633880a5806e029630380a58fbe029641d80a58b1a029603e80a5932e02961e580a5864e010a04acc19012b347c04ac997012b338404ac995012b333404acc01012b047c04accd5012b04a410a4089932a02264cc80898f0a02263d684aa80ff162403fc4e700ff18c427c4079931201e6455818e80e7098436b4047932a011e24a804794c208e201bc037008f267c023c5311341007e4cb801f9316007e04b801f828a007e086801f8f32007e1c8801f80f6007e1b9801f852a007e1e7801e801f106c0074037806e011e4d08047933e011e4c680478f0a011e29a80478a5e011e3228998806f268401bc073006f265c01bc327006f267c01bc089006f011c01bc50f006f263401bc785006f00dc03cc98b00f308d403cc09700f319d403cc6fd00f306d403cc04f00f301d403cc70d00f101ce0238073933e01ce4d08073881a01ce25e8073931a01ce039807f80de01fe4ca807f8f0a01fe29a807f8a5e01fe3b1807f933201fe158807f8ff601fe3fe807f8c0e01fe3aa807f895601fe3ef807f8c8e01fe2d7807f893e01fe1d7899a80e70224039c98b00e7025c039c23500e7011c039c14f00e72684039c50f00e72634039c03700e7267c039c04f00e70254039c08900e7025c039c99f00e72684039c04700e71034039c50f00e72634039c78500e701cc03fc4e900ff137c03fc43700ff068403fc67b005101ce4c68073934201ce4cf80738a5e01ce4cc80738a6a01ce38680738ce201ce01b8073809e01ce0448073812e01ce0238073881a01ce28780738f0a01ce03f80738e1a01ce20680738f0a01ce1a1807389c201ce21b80738eba01ce0148073831201ce33e80738cde01ce03e80738b5e01ce099807382be01ce039859680ff047403fc1a100ff13e403fc67b00fd025604a80a58f8e029605380a589d202960ea80a58492029616b80a58502029637780a58d4602964cd80a5838e029633d80a592ba029600980a5923a131a03fc00100fd02264cf8089934202264c68089932202262978089817a266203fc4d700ff16d403fc73900ff15ac2174047931a011e3c280479342) (ReplayFast.packedGroup 6 0xb611a802d8f0a00b6016804783a2011e04b872c805b267c016c99d005b004c016c99b005b0fe4016c49f005b262c016c1c1005b14e4016c1b7005b12f4016c04f005b01d4016c0a7005b004c016c99b005b2674016c98b005b015c016c99f005b0fe4016c4bd005b09b4016c1b1005b0f0c016c467005b08d4016c49f005b007c016c1cf005b0774016c175005b125c016c7ff005b0674016c6df005b1b84016c257005b00b4023c047015f0da41d440a7815e029e15680a6838306dc0e0c0130383266c0e0c99f038300dc0e0c49f038326740e0c3f9038312f40e0c98b03831c340e0c9a103830f0c0e0c26d0383119c0e0c465038309040e0c539038301d40c741b7931a06de29c81b78f0a06de4c881b7934206de38681b7933e06de29886c880eb077403ac03700eb22f403ac99f00eb007c03ac82d00eb182c03ac26f00e9029e04b80a6831f0dec3cc414f867a053e373814f9b5e053e4cd814f933a053e6e2814f85260702040c99b010313d4325401f803e263203ac60b07a9007e0ee801f933e007e00f8075934201d63c280758a7201d62988644803f268400fc013003f266c00fc99f003f100400fc997003f13d400fc01f00eb131403ac3cb00eb110403ac2a900eb076c03ac32d00eb0cac03ac7ff0ba101160c780458b9201161da8045828a01160db817c803f265c00fc9a1003f0c9c00fc9a1003f265c00fc1dd003f00dc00fc995003f22f400fc01f008b1fa4022c013008b266c022c99f008b1004022c4f5008b0f2c022c49f008b0984022c441008b011403ac05900eb104403ac62f00eb0ac403ac03b00eb150403ac36900e901ee0a2817c803f1a8400fc9a1003f265c00fc327003f268400fc013003f266c00fc07b003f267400fc98b003f267c00fc997003f100400fc309003f074400fc785003f151400fc4bd003f09b400fc511003f053c00fc4b7003f08d400fc3c3003f119c00fc081003f090400fc52d003d01ee4d0807b80f60816193899680f7268403dc01300f7266c03dc99700f7083403dc07b040907860c181e19a76078619e81e183120782106c013041b266c106c1dd041b2684106c99f041b2674106c991041b1c34106c785041b14e4106c219041b14c4106c111041b078c32f4205932e08161e5804283f334ec0fcc0d10f7d079e0778bb283c3151c0f0c6e70f7507764cc81dd8ba626820e0c1910f7506e60be81b98b3205120dbc17b0357152c0d5c19103570a4c6e141a59b6e063a0d1cccd0e05068610b8548833f085c6e941918d2615220c7c6931ba506266a08d56830734fc29e41819a7e355a0b8c5630435059e711854e82af388c28441459c460b72054c6e9015101fe1b7807e828707744cc400d801a1222099c49f0719016602c8996815f02bc4cf41218672264a08fc0cb04e5037606e898e804b00944c44111885e264a084c167132103ee1a3899081c304844c940db81820f5a06ac2a5064903060cd83b881531be4054c02d01530a7420f40a5968202965d980a581de029659580a58c06079a024c98b00930424024c04901c1004e009899e812b0abc299409188ee024649780918bc60a82009c013012314bc4d040899036265203ac26700eb1b8c24e406d8c0e01b630486e880d719c422e40138026267a02bc99100af053c28f40139342004e29880138026015e4c88057931a015e05e8998809b0b9423e4013931a004e009804d933a0136206804d809a015e25e8057829e015e02b806b855201ae037806b899601ae350806b932e01ae33a806b8ffe01ae0d5806b8dee01ae044811a80af004c02bc04d00af263402bc99900af01d402bc03700af266402bc01300af267402bc40d00af12f402bc26d00af0f0c02bc98d00af1e1402bc04d00af060c02bc05700d71c34035c77700d714b4035c52b00d7125c035c54500d701ac036c09100db0dec2ff406b8ffe01ae036806b80d6157202bc17100af263402bc18300af00dc02bc99900af265402bc8bd00af004c02bc99d00af12f402bc40d00af144402bc14f00af020402bc26d00af06c402bc3c300af013402bc23500af19ec02bc78500af013c02bc057012b14d404ac52d012b14ac04ac48d012b125c04ac19d012b0254052c1d1014b1d5c052c4f9014b05d4052c545014b19c4052c60d014b0004052c06b014b1b44052c6df014b1b74052c6e1014b00b4052c15f014b0ea4052c11b014b1bec052c495014b238c052c58708d1025601b8095932a025645e80958362025611a80958a2202560a78095881a02560d2809583ea02560fc80958ffe0256034809581520256000809580da0256035809582c2025612680958752025618c8095863a025618a8095879602561488095935602564cb80958ffa025610187b480eb14c403ac0bd00eb267403ac53100eb14d403ac98d00eb01d404ac1d1012b075404ac1d3012b092404ac6a1012b154c04ac6d1012b046c044c2e5015d01d62c4899c80af05c402bc18300af14d4191404d934201364c6804d8d4201364c6804d8f0a01364cc804d9316013629a804d8a6209d2009c98d00272664009c013009b013402bc05700eb01d4044c70d01131e14044c9a1011314d4044c5310d9101fe155846a80eb263403ac6a100eb268403ac4c500eb263403ac06f00eb265c03ac99100eb0c7c03ac2a900eb)) (q (ReplayFast.packedGroup 6 0x2684023c535008f10ac023c78d008f3574023c99f008f37b4023c531008f310c023c353008f10b4023c98f008f16dc023c713008f1c54023c047035300940d4c15f035325741fa41a79342069e297899e800b3064002cc21000b00144c840479a3a011e594804780d6011e02b80478fb6011e2858047835e011e13b8047855e011e4cb80478776011e02381a78b8a349a0cfcce1033f08740cfc3e1010d052e4cb814b8b6e052e0dd814b869e052a0b6c98902db26340b6c79102db19ec0b6c2f102db05b40cfc2db033f0c1c0cfc4b3033f13340cfc2e507b106762fa818e800b2634002c4270009063e2b8858a81233764048cddb012316fc048401399c2004a0c5c75b0e9504066998101857a167206dc98b01b70b0406dc1b301b708a406dc0db020105d6264837c800b2ca4002c989000b001416a40c1818230820adcd3302b70af40d3414f89de053e282882e8293264c0a4c7a30e4101f603e8dac828713dc41a413b857a1e6a097c98b025f230421f411985060466287845e822f1f441df41158a7617aa086cd3b021b00643df40db9bb2036e6ed80db825e036e3c580db8906036e08a80da81fb0a8c4cf400f9342003e29a800f9b5e003e4cf800f9bda003e297800f801e03f66ae877881df17ec077c78d01df03f407b40df9316037e02580df823218f206ec7ab01bb1e7c1ad40db822e26aa064c539019314bc0a140b38a72200a011cce100472654011c7db00471d64011c3bb00471f5c011c74b0047008c30d40af8a5e267a053c3c91a4d00b6699802d99c200b64ca802d89fa00b601681cc814b36e40cf4087999a001a041c1910107152c041c2eb1b8901f6149869480eb18ac03ac4c100eb0e8c03ac7c109e501ae285824680af1c6431140138f9a004a027c00302b501264c580499682012608780da808f2674023c99b008f0a4c023cdaf008f3714023c1e1008f34cc023c3ff008f14cc023c79b029d00f601e8996808b1a3c27b403d81be00f61e28362805b0e8c3a440298422212200fc5b70941004e36a8258801b267c006c01f001b0034009c995002701bc4c6400d9342003600f800d806e003600680138ab2004e0ee80139182004e3038013933e004e41680138a72004e15380138a62004e3fd80138ffa004e3b980138eaa0f92006c99f001b007c006c00d00272654009c06f131900364d0800d931a00364cf800d803e0036037800d90960036298800d9886003600680139682004e41880139316004e087801383ba004e01b8013905a004e0098029933600a62e980298a7200a6215802983ce00a610880298fb600a60d1802999c200a666680298eb200a60358029983200a6052802999aa00a612c8029976600a630180299aba00a60278029893e00a611a8029880200a645e80299bda00a61ff80299b5e00a6600802983e600a60ec80298a6600a619e80298a2600a63e38029812e00a611d8029805a00a60e48029805200f6059803d816e00f6328803d849200f63fd803d84ae00f6251803d86e200f601e80458ffa1d5201ec0c9007b1e1401ec057007b16bc01ec717007b196401ec065007b0f341264029931600a604b80298f8e00a628980298a5a00a62958029846a00a66d78029933600a60868029835200a6014803d8d0200f63b7803d9b8600f601e80459a3a01162a380459a4e01160b380458f3606e201ec78b007b04241604029931600a60278029847600a60ea8029849200a2016c99f005b262c016c04f005b0034016c7c7005b08ec016c06b005b025c016c513005b14b4016c52b005b007c016c1dd005b00dc016c82d005b14e4016c013005b266c016c5d3005b127c016c785005b08d4016c8bd005b04d4016c1c5005b0b9c016c713005b19bc016c60b005b0ac4016c4d7005b0434016c1a9005b00a4016c82f005b07dc016c4ed005b080c016c207005b26ac016c25d005b0c441d44029931600a60278029933600a6200802989f200a6270802984ae00a63998029894600a638780298482063a007cdaf001f01144cd400d976600364cf800d803e0036037800d99c2003601b800d802600364cd800d8ba60036666800d8a620036621800d96820036418800d81de0036302800d93160036087800d83ba0036416800d8a720036215800d96560036060800d87de00363ed800d8eb20036425800d83460036386800d82760036035800d809e0036118800d8ce2003645e800d805a00363f4800d80ea00360af800d8002003627c800d826a00364b4800d846a003602b800d809200361c0800d9aba00363c2800d880200366f6800d87fe00366d7800d9802003606e800d808e003606d800d84fa0036157800d8fae0036100800d8a66003666a800d867a0036675800d8fa20036693800d8f360036373800d8a26003604b800d810e003627c800d8e1a00363ae800d8052003633e800d801e00360ae800d801a00f6041803d80fa00f2043c1fd010f10dc043c149010f370c043c15d010f08ec043c775010f021c053c54b014f1e2c3dc40758a6201d638680758f0a01d635380758cde01d617080758e72135a035c98d00d7267c035c78500d72644035c70d00d714e4035c5310d91015e3058057816e015e3fd806a808f3474023c18b008f06d4023c8530d7500b64d0802d931a00b64ce802d931600b60e0802d836e) (ReplayFast.packedGroup 6 0x142c011c0f100470ef4011cc4300471f6c011c843004714bc011cd5d00472884011cd3300470014011c99b004736b4011c2eb004719ec011c05300470c9c011c2bd004709c4011c343004700c4011c2b100470aa4011c2d300472654011c1a30047347c011c7610047201c011c75500470cf4011cccd0047008c03fc10100ff1b9c03fc19100ff059c03fc17d00ff051403fc1d900ff1dd403fcdc300ff132403fc63b00ff15dc03fc10700ff15f407f4031933e00c65108031931200c60a58031932200c62898031841a00c62988031932600c62fd80318a6a00c63c880318eae00c6193803184e200c627780318d4200c61168031854600c64c58031812e00c6077803180c600c616f80318a5600c6296803180fe00c61f1803187be00c63488031876e00c60478031868200c61a2803180620b4203fc99f00ff288403fc98900ff052c03fc99100ff144c03fc20d00ff14c403fc99300ff17ec03fc53500ff1e4403fc75700ff0c9c03fc27100ff0af403fc99b00ff19ec03fc00500ff0bac03fcdad00ff1a8403fc22d00ff0a8c03fc98b00ff025c03fc0ef00ff018c03fc42100ff1e7c03fc7ab00ff1d3c03fc71500ff1c4c03fcc4300ff1f6c03fc52f00ff357403fcd3300ff265403fc1a300ff1d8403fc77300ff032403fc56500ff347c03fc80700ff333403fc33d00ff008c03fc10100ff1b9c03fc19100ff059c03fc17d00ff051403fc1d900ff1dd403fcdc300ff132403fc4d900ff18ec03fc34b00ff0d0403fc34500ff15dc03fc44300ff15f403f419d93120676455819d906606760ce80ec83170eec0c5c18b0045014e4c780539312014e3c88053932e014e09180539156014e2db8052842b076403d407d80fa36ba062c0c50e3108464cc82118a5e267a106c999041b14bc4cf418782a6061a03acd1d00e9002645f8008840b144c102c0970a6d080e4cb820390ee1f2a0ffc99503ff22f4291418f8bf2063a0e0cce1038307040ffcccd0b8507f60cf81e4839b0b3c1ae41b7836e073639481cc810f34cc043c62b010f1304043cd47010f3524043c39d010f13cc043c885010f000c043407583fa01d606b8074814f338405341fd9a3a07f64cb81fd8c5607f6361807599c201d603a899483ef247c245402d800600b2071c77501c7152c071c16701c705f4071c14501c70764071c1dd01c7376c071c5bf01c7038c2dc4005931200164d08005933e001600281f7931607de151898c83e700840f9c01b0e49076e0ec81db83b601ea061c995018713dc061c6cd0187030c0f9cbc70439079e66681a883c30af40db41579bca055a0bdcde502f507766f2824a83b7378c0ab41d99bc6092a0eacdb709fd059e6f68166839f37b411241838762060a0e6c5270305071615781828383149c29441b9876214ca0dbc5270a6506ce272879c8353139469441178fa234a2077c0ef132503d60dc8998802706cc4cc40118fb6004642181a2800b2624002c9a1000b0044002c99f000b205c002c1b7000b2644002c27f000b264c002c5fb000b14d4002c52b000b263c002c787000b1d5c002c00500272654009c2a900272634009c2df00272654009c99d00270c9c009c0f50027012c0d44005931e00164ce8005802200164cf8005934200160db80059322001613f8005932600164c480058a6a001640b80058bf600163a780058e2a001638980058a5e00164c680058ec200160dc8005845e00166708005931200164cf8005934200164c68005854600165a080058a6a00162978005933a00160088005881a00160db80059322001613f8005932600164c78005902e00162fd80058e9e001638980058e2a00163b9800585a600163c380058eae00166ae8005988600166f680059652001628580059a66001601b8005857a001614c8005978e00160358005980200164cd80059b5a001602b8005835e001660580058fb6001600280138346004e00981178a52045e19e8117999a045a0dcc6b3036506de4cf81b7934206de4c481b78296263a0d9c8bd03671dcc23841b183ca06c62118090822f34cc08bcd1f022f371408bc99d022f0eec08bccd5022f040408bcceb022f1b9c08bc775022f152c08bc167022f05f408bc145022f0ed408bcde3022f379408bcdd9022f376c08bc5bf022f373408bc479022f186c08b41a9933a06a628881a987c606a614181a9812e06a61c481a98b8e06a61c581a9871e06a60a381a983fa06a60ff81a980d206a620e8454831f063c4c44011802206a64d081a9931206a64c781a9933e052e29a814b8a62052e297814b82922662091c99702472574091c833051100464d080118022048e4c981238a62267a023c791008f22ac0a54011931e00464d08011932200460238011933e00460918011933a00462068011932a00461478011802206a2091c9890247267c091c1b102472664091c5fb02472684091c997024714d4091c531024710ac091c74f0247048c0d9c71303671dcc0d9c2d3131906c629789a0835312ec0d3c8250379011e4c48047932e011e02381a7932a069e4d081a78166267a037c93305f1011e4cb8047931a011e023806f80de267a023cb29008f2ecc023c19b008f2f1c023c3b3008f2634023c427008f1f14023c997008f069c023c999008f20b4023c989008f2664023c5fb008f265c023c8ab008f))) (q (q (ReplayFast.packedGroup 6 0x64403fc16700ff05f403fc14500ff076403fc1a500ff050c03fc0a11765012629789a080830454020c99f00832684020c99d0083265c020c3cb0083063c020c99300831034020c0bf00830124020c3090083010c020c07700830164020c49f00830744020c1d300830924020c63900830204020c5df00832634020c04100ff06d403fc49100ff23b41464049933a01264cb80499342012660080498a2201264ca8049831e01264c98049801a01265e38049818201266ae8049857a012641b8049809201fe191807f8c0e01fe350807f976a01fe0c9807f810601fe13d807f80fe052638481e480ff063c03fcc4300ff264c03fcd3300ff1ea403fcdad00ff1b4c03fcd1f00ff0ef403fc01100ff201c03fc33d00ff01fc0a4c591029330640a4c70d029312b41fb4049932a01260c78049932601260068049933a01264cb8049934201260608049906e012615e80499aba01266d680499802012636980498a22012668f8049988601265a0804983e201261de8049802201260248149831e05264c98149801a05265a0814983e2052606081499aba05266008149978e054a024cd33009309ec024c80700930cf4024c07f00931644024cc1900930384024c14900932ed402440839326020e19180838d5a020e35780838c0e020e3d481ea80932cac024407f9b5a01fe4cd807f9b8a01fe4ce807f99c201fe4ca807f9a3e01fe4cb807f999a01fe03a807f820201fe373807f8eea01fe041807f82ce01fe0be807f828a01fe0ec807f83ba01fe6ec807f9bb601fe2df807f8b7201fe23c807f925e01fe30d807f80fe049a03dc1dd00f7055c03d41b18dce06c63ba81b181c606c604181b189ee06c60b381b1812208520c3c5fb030f1d8407a415399c2054e66681539886054e3698153877a054e3ed81538eb2054e00881539b5a054e4cd81539b8a054e4ce8153932a054e68f8153932e054e4c681539766054e213815381c2054e3f58153830e054e0a981b1983206c62e181b1877606c607781b183c206c609d81b1867a06c637381b18eea06c607181b1810606c627b81b182ce06c60d8821483d703d40f5c71503d70fdc25641e78e26079e38a80f481c7038c0f3c77503cf37640f3c08303b5030629789a080d73334035cce100d701ac060c05701831f6c060c75901833064060c99101832654060c07501831f5c060c3dd0181077e2718070807700ec0efc31d0591053e0a789a08347265c0d1c82d034725740d1c98d034719ec0d1c791034505fe3c9817e821b262c086c60703bd03964ce80e58a2203961fd80e58d7a0396072810481a70624069c0d30219005e4ce80178b76005e00b81e7828e0fb20e0c995038323140e0c583038325140e0c11f0383164c0e0c995038325140e0c6190383241436d41a3932e068e45581a385e20f02016cd33005b3474016c997005b3334016c0a1005b13cc016419d81f60572023c8ab008f16dc023c7c3008d039e0b180e78b9e039a0afc46d02bd063e0c7899e832b266c0cac4f5032b192c0cac1950811060660c8181978e06065d98181820e06063f58200821b34cc086cd1d021b265c086c59d021b0604086c10d07d1063e29889a0808f265c023c82d008d062e4c5818b9682062e0878212831334740c4c1290313170c0c4cd1d0313265c0c4c59d031306040c4c1f90259041635e8104818301ac060cbc7018306140604159968205660f88159978e056610f80c1818205662ee87bc824b262c092c8c5024905564ce815589760f42095c2ff025707cc0d941279a66049e15e838682271efc089c1f30399041e0f88107978e041e4c681079766041e21381078fd61ef207fc79b01ff0cd40c4404f9bb2013e6ed804f890a013e492804e81e3267c078c5311341016e4cf805b8552016e4c4805b82d6016e2d8805b844e016a077cce101df0804077c5c30035037e38180df83ca049a011c0231341032667080c98f9a0702010c989004322ac0c7401b814e006e3df801b8042006e00d804e814333340fe408f9832023e4c8808f85e6023e0cf81e680ff000c05040758fb6062a016c4fd005b351c016cd49005b0e7401640719a3a01c605380719a7601d2016c88b005b221401640539a76014e0c480538dce014e11180538c56014e0d0803789e2076a018c1a5006306840ed4025932a009602588008047267c011c98f0047008c012c037004b14c44c94023931e008e1068023933e008e4c48023931a008e3c880238a62008e29a80238a5e008e15180238296008e16f80239326008e4c580239322008e2fd80238d42008e2898023812e008e3ab80238e9e008e210802381de008e11680238e26008e3cf802380c6008e0118025893e00963b78025932e009645580258b6e009603c8025816200960ce802585a6009604f802585ea00960128031882600c62158031856200c614e803182aa00c63aa803180e200c64ca803182b200c609c803181be00c64688031894e00c60b0803183d600c609580318226199a011c98900470834011c99f004714c4011c993004717ec011c53500472634011c6a10047263c011c7910047052c011c99100471d5c011c513004708b4011c2a30047262c011c097004703bc011c06300471084011c79f00471eac011c74f00471c4c011cc0100472ca4011c06b00473064011c5910047) (ReplayFast.packedGroup 6 0xf608a803d8c8a00f65a0803d817a00f6418803d805200f63ed803d8e0600f60c0803d825200f6296803d8a5600f6510803d931600f615e803d812a00f619e803d8a2600f604b803d933600f614b803d85d600f620c803d83a200f638a803d829e00f6138803d808200f609d803d8dce00f60c8803d82ce00f60be803d828a00f60ec803d8eea00f66e1803d905600f61c8803d868a00f61a5803d8c5a00f630b803d807a01de12d807784520212035c0d500a3144c028c18f00a3264c028c78500a31914028c98b00a30f8c028c6a100a3154c028c42d00a30864028c1e300a300c4028c66500a301b4028c15d00a313e4028c16100a304fc3214041932601063df8041839a01062e18041860a01060c38ce28063063c018c99300630144018c0b50385007600d801d932e00764ce801d856a007625d801d8062007600e8041803601064ce80418ea201064c58041831e01064c98041822a010619180418d422632018c99900630264018c6ff006302ec412401d806200764c6801d932e00761e5801d803600764d0801d803a01064ce8041881a01062888041897601061548041932e010613080419012010602c8104803b266c00ec115003b063c00ec993003b003400ecbc7003b267400ec2b5003b347c00ecc43003b1e1400ec0bd003b191400ecb41003b20c400ec029003b1f6c00e4031850a268200ecccd003b063c00ec993003b212c00ec703003b1e1400ec115003b003400ec645003b2d0400ec0bd003b310c00ec181003b04a400ec30b003b063c00ec993003b003400ec785003b045400ec645003b2d0400ecc43003b02f400ec181003b268400ec98b003b19d400ecc19003b109c00ec52f003b357400ec99d003b103400ec511003b12ec00ec01d00630744018c71300631c54018c81f00630104018cbb3006336b4018c98b0063043c018cb4100632674018c9a100631444018cdc500633334018c18f0063264c018c00d00632f1c018cc4300631824018c5fb00632cac018c30500630734018c2cf006304ec018c1e100631b9c018c20f0063038c018c0c3006320dc0184041834e010607a804182ca0106412815c803b063c00ec993003b003400ec785003b045400ec645003b2d0400ecc43003b02f400ec181003b2ecc00ecdad003b262c00ec10f003b306400ec6a1003b109c00ec99d003b268400ec511003b371400ecccd003b2f1c00ec553003b03dc00ec545003b078c00ecb2b003b0c1400ec1cd003b0b3c00ec13b003b078400ec6e7003b083c00ec0e3003b030c00ec837003b114c00ec825003b0f8c00ec01d0c3d00c6141803187c600c633285c68037045400dc99f0037268400dc0bf0037265c00dc01b006300c4020c1d10edd00c600d8031893e00c64cb803184c200c636b8031879600c64d0803180b200c603b8031880200c60208031831e00c64c980318ede00c60e9803189f200c61248031800200c604080318bbe00c614b80318ce610b200dc18f0037264c00dc0410037266c00dcdad0037012400dcd5d0037006c018c70d0063295c018c06b0063063c018c99300630104018c00d0063266c018c29700632654018c01b00631c54018c77300631c34018cc190063265c018c04900633574018c2eb006336b4018c94500633384018cd1f00633334018cc4300631fa4018c8bd0063020c018c10d006307fc018c6b300630224018c0eb00632d04018c10f00631d54018c56500630504018c5a5006302dc018c055006307c4018c0c500631a64018cb2b0063015c018c15900633004018c7db00630044018c07500631d2c018c09300631d64018c5c30063138c018c1e10063044c018c33d006304ec018c6e700630644018c99700630744018c14f00630bac018c9a10063347c018c167006305f4018c14500630764018c1a50063050c018c68f006314b4018c52b00630c6c018c031062d01ae4c6806b831e01ae4c9806b801a01ae5e3806b932e01ae600806b8da601ae15e806b9a6601ae60c806b85d601ae68f806b999a01ae621806b8c8a01ae5a0806b906201ae0f8806b805201ae2c8806b802201ae03a806b900e01ae080806b867a01ae373806b832201ae0b3806b82fa01ae0a2806b83b201ae0d2806b824e01ae077806b8fd62eca018c2290bdd006e020801b9336006e024801b9aba006e6d6801b803600c66008031931a00c60c78031932600c60068031978e00c64cb8031857a00c6699803185d600c668f8031909600c66668031988600c621380318d4200c63c2803181c200c6163803181ee00c660c8031931600c65a08031965600c60878031906200c60f88031843e00c60ac8031805200c61bf803180ea00c6180803181de00c606f8031819200c6080803182b600c60938031867a00c200dc98d0037063c00dc9930037003400dcbc70037265c00dc9950037010400dc99b0037012400dc08300372d0400dc1f1003720c400dc10d0037043c00dc29700371fa400dcd5d00370bac00dcdad0037251400dcce10037347c00dc84b0037333400dcc4300371a8400dc7850037038400dc553003703dc00dc029003712ac00dc2190037306400dc1e300372cac00dc7db003704c400dc0a90037087c00dc06b00371c0c00dc75900370dfc00dc5c30037300400dc1e10037006c03fc33d00ff04ec03fc6e700ff)) (q (ReplayFast.packedGroup 6 0x1464c680518ea201461848051823a01464cd8051868601462b280518f9e01462ad80518ebe01462058051911e014202ccdc300b30164035c1d100d7063c035c99300d7006c035c01300d72684035cccd00d70bac035c7ad00d71b34035c1a900d704ec035c52f00d73574035c6e700d7088c035c54700d7059c035c17d00d70514035c1d900d71dd4035c2991b5901664cd8059802e016613080598c4e016603680598606016629580598452094a028c58f01cd01260c78049932601264c68049803a012600d8049802601263c280499342012633a8049836a01261548049879601262a98049885a01260f1804980da012600b804992ba012614b80498ce6012600080498f9e012609980498c6e014200bc3cb002f266c00bc49f0329004e0c780139326004e4c680138d42004e3c2801380d6004e08a80138036004e00e8013933a004e3a88013905a004e0c780139326004e4c680138f0a004e3508013817a004e4d08013881a004e2888013856a004e15480138796004e19180138026005e0c780179326005e4ce80179342005e00e80178036005e4c680178cea005e20680178976005e15a80178796005e30480178bf6005e29680178a56005e00b804983a201260a78049823a01261ac804986aa012631680498c6a01260748049904a057200bc18f002f264c00bc5fb002f182400bc1b5002f1e1400bc0bd002f267400bc40d002f144400bc4bb002f0aa400bc3cb002f154c00bc1e3002f01b400bc0e5002f266c00bc95d002f0ebc00bc491002f215400bc2e9002f005c024c67f0093042c024c723009303a4024c637009313e40244013885a004e0f4801381e6004e38980138e2a004e34e801383c6004e08e8013903e004e009805986aa016613c80598c2e01660b080598116016602c86e880d7262c035c7a900d7181c383405981f61942024c81f02c100764cf801d822a00760c7801d932600764c6801d8f0a0076350801d80360076191801d931600764d0801d836a007602c801d831e00764c9801d803600764c6801d8f0a007600e8049934201263508049864601264c58049932a012614b804989b60126024806b8ce601ae380806b8eae01ae3fe806b818e01ae04b806b8a2601ae01e850280b3266c02cc4f500b3100402cc44100b3127c02cc07300b3268402cc40100b3098402cc67500b30f2c02cc29900b3074c02cc4f900b3092402cc24d00b3074402cc08d00b3082c26b403d869a20ba00ec99f003b045400ec01d007b266c01ec49f007b01cc01ec99d007b0fe401ec261007b063c01ec993007b263401ec0bd007b1e1401ec6a1007b0f2c01ec01b007b0c8c01ec98b007b268401ec309007b06d401ec511007b13d401ec765007b19d401ec1d1007b074c01ec4f9007b110401ec111007b135c01ec249007b0ff401ec24d007b078c01ec4470a3900764cf801d822a00764ce801d9342007600e803d893e00f6184803d80e600f637e84f8803b36b400ecccd003b063c00ecc43003b338400ec993003b003400ec98d003b02f400ecbc7003b2ecc00ec193003b211400ec057003b1f6c00ec759003b306400ec99d003b268400ecc01003b109c00ec6a1003b0c8c00ecb41003b1fac00ec423003b060400ec5c3003b04ac00ec84b003b1c0c00ec1e1003b262c00ec10f003b371400ec995003b006c00ec52f003b357400ec33d003b007401ec9a1007b14bc01ecd5d007b306401ecdc5007b267401ecce1007b265401ecccd007b02cc01ecb2b007b023c01ec13b007b1b9c01ec775007b038c01ec54b007b059c01ec17d007b051401ec1d9007b376401ecddb007b16fc01ec479007b24bc01ec477007b186c01ec00309f50076080801d8dce00763ba801d8a9600760b3801d82fa00760a2801d83b200760ee801d9bb200766ed801d8b7e0076048801d8b72007623c801d824e007630d81168037267c00dc01b003b17c44d0401b831e006e4c9801b931a006e350801b8f0a006e02c801b807a006e00d801d932e00764c6801d9342007615e801d9a66007668f801d999a00760c7801d93260076425801d98860076006801d978e00765d9801d83260076213801d8e12007605e801d80ae00763ed801d8e060076403801d8f0a007600e806b883201ae117806b8a5e01ae1f1806b9b8601ae6ae806b822a01ae322806b968201ae0c0806b825201ae080806b8dce01ae111806b808601ae0c7806b932601ae006806b988601ae4c6806b817a01ae3c2806b822a01ae322806b968201ae0c0806b812e01ae289806b978e01ae3df806b839a01ae2e1806b860a01ae3a2806b85be033202cc98b00b31ea402cc6070e0d010e69d8043822a010e029804385d6003a01ec98d007b063c01ec993007b1e1401ec115007b191401ec997007b0f2c01ec01b007b0aa401ec9a1007b262c01ec675007b06d401ec6a1007b00f4021c49f008718e4021c04300b30164035c19500d71114035c8ed00d71244035c1d10edd00f60c7803d932600f63c2803d822a00f6322803d932e00f600d803d934200f64c5803d8cea00f6510803d812e00f61f1803d8a2600f6226803d80d600f60c7803d932600f64cb803d879600f600d803d855200f600e803d934200f6297803d9aba00f66d6803d9a3e00f6666803d909600f6621803d801a00f65e3803d8f0a) (ReplayFast.packedGroup 6 0xc04040cccd0103310c040c18101030c2c040c84b01031c0c040c41901030ffc040c01301033474040c129010306e4040c33d01031a84040c99b0103043c040c82d01033714040c07f01031efc040c79b01031b9c040c155010307ec040c0e301031dd4040c0a3010313dc040c54b0103059c040c17d01030514040c1d90103376c040c5bf010324bc040c1a30103000c040cb2b01033004003407f932601fe2e1807f859e01fe671807f88560c1201bc037133d01ce057807280ef10ac03bc5fb00ef1d8415b4073905a01ce4c980738c0e01ce191807384d601ce30a80738d5a08f2036c18f00db264c036c78500db1a84036c8bd00db02dc036c21900db1ff4036c7fb0ea901ae60c806b980203ba00cc59d00331b9c00cc7750033038c00cc54b003334ec00cc16700331efc00cc17d00330064035c0d100d70514035c48103b100de0c78037931a00de0288037806e262a028c99300a31e14028c6a100a31ea4028c6070e0d00de08a803799c200de6668037831e00de6218037932600de0068037978e00de5d98037832600de4c68037884e00de3848037817a00de02b80378fb600de3ac8037909600de3818037983200de3c28037934200de6e28037802600de68e8037803600de3228037968200de3f58037830200de08380378b8600de1dd8037836e00de0358037803600de6668037831e00de4c98037909600de6218037801a00de5e38037976600de0c98037931a00de21380378e1200de05e803780ae00de3ed80378e0600de67080378eb200de00980379a3a00de3c280378c8a00de5a08037830200de1dd80378b8600de0db8037983200de08380378fd600de0878037932a00de6e28037933a00de1ff8037905a00de0288037852600de600803781de00de3cd8037806e01b629789a0806f357401bc42b006f1b9c01bcb2b006f088c01bc0a1006f151c01bc4f7006f18ac01b406b9a6601ae024806b8a5e01ae6ae806b8dce01ae111806b80b201ae03e806b8a8e01ae600806b82ce01ae211806b81de01ae0be806b80a601ae0a2806b9a8e01ae6a4806b873a01ae0ec806b910a01ae278806b8006077a02cc98d00b3264c02cc78500b3191402cc99500b3371402cc99d00b3333402cc77500b3152c02cc16700b305f402cc14500b3076402cc1dd00b30a4c02cc5b900b3266c02cc07100b30c1402cc12300b317ec02cc7610bed007627b801c80a3006c028c82d00a30ffc028cccd00a3063c028c99300a3212c028cc4300a30034028cbc700a32ecc028c19300a32634028c42700a31c24028c0bd00a3015c028c7db00a31c0c028cce100a31d64028c01300a33474028c78500a31914028cb4100a30604028c3bb00a3170c028c1b700a33064028c99500a33714028c99d00a3266c028cdad00a3014402ccd5d00b310ac02cc33d00b32cac02cc30500b3062c02cc0a700b31e6c0d840518a5e2682024c5c3009334cc069403d931600f604b803d831e00f64c9803d83c600f6321803d861e00f60a3803d8af200f6120803d8ca6058200ec221003b1dd400ec1d9003b073c00ec17d003b026c00ecddf003b16e400ec62b003b14bc6ae40138026267a00bc18f002f264c00bc7a3002f078c00bc097002f00c40ce4013831e004e4c98013931a004e35080138f0a004e00b8013822a004a00bc98b002f1ea400bc6070e0d004e4d080139442004e0c780139326004e00d8013931a004e3c280139342004e33a80138d42004e00e80138552004e024801383a2004e028801383d2004e02c8013807a004e00b80138036004e00e8013831e004e4c98013802601ae4c6806b8f0a01ae024806b83a201ae01e806b80b201ae6e1806b8d4201ae028806b83d201ae4d0806b8e2a01ae389806b836a01ae154806b879601ae4ae806b85d601ae297806b80da01ae6d6806b84c201ae24f806b8c9201ae27a806b8eda01ae222806b905e01ae30e806b91ce01ae475806b8a3201aa036cd5d00db063c036c99300db0034036c98d00db1a84036c1e900db078c036cc4300db2f1c036cbb300db064c036c42700db1c24036c71900db0e7c036c7db00db3334036c0bd00db0c8c036cb4100db0604036c30b00db2684036c1b500db212c036c70300db1e14036c41900db0ffc036c22b00db338c036c5c300db0bfc036c1b700db0cf4036c54700db059c036c17d00db0514036c1d900db1dd4036c6e700db1e6c036c11700db025c036c3e300db144c036c5e100db0814036c6cd00db1134036c04b00db081c036c46f0609005e4cd8017802e01b624f806d8c9201b627a806d82d601b63b2806d846601b6417806d8d8201b628c806d8d9e01b6365806d83de173a035c6cf00d71b2c25f403d934200f604b803d8a2600f601e866c80b3012402cc1d100b3007402cc01b00b3268402cc51100b3047402cc34d03f501460c78051932601460068051803601460098051931a01463c28051809201460e88051829e01464d080518a5a014638a80518e2601466218051978e01465d980518326014621380518e12014638c8051873e01463ed8051999a014600e8051817a01463508051864601465a080518302014618580518cea014642580518e06014615480518796014630780518bf601463b880518ce601460768051860a01461678051836601460db805180b2)))) (q (q (q (ReplayFast.packedGroup 6 0x151c023c167008f003c023c6e700531dd4012c1d9004b051400fc11502f9003e68e800f8252003e699800f8092003e2ce800f99c6003e176800f9a92003e066800f9116003e442824e800f063c003c007001f262c007c98d001f264c007c607001f1ea4007c6a1001f1e143834007831e001e4c98007931a001e35080078f0a001e003800f8f52003e3038706800f0044003c18f000f264c003c00d000f006c003c027000f2634003c9a1000f14bc003cd5d000f3334003c84b000f310c003cbc7000f2ecc003c193000f109c003c709000f1c64003c39f000f1f6c003c703000f00a4003c0bd000f3064003c6a1000f043c003c49f000f0aa4003c03f000f20b4003c3ff000f1064003c013000f3474003cb41000f1fac003c181000f04a4003c095000f0454003c037000f1efc003c79b000f1b9c003c223000f001c007c3ff001f1e6c007c6e7001f088c007c115001f264c007c98d001f1a84007c82d001f3474007c95d001f0bac007c06b001f3004007c047001f338c007cb41001f2634007c0bd001f3064007c427001f2ecc007c2a9001f1064007cccd001f310c007cb2b001f0c14007c6cd001f13dc007c62b001f0684007c167001f05f4007c145001f0764007c4f1001f0294007cdc3001f02e4007c4bb001f00941ab40079b5e001e007800789ee001e04b800787c6001e60080078846001e00f8007822a001e5a08007831e001e05e80079832001e4c98007801a001e2138007821e001e4168007978e001e621800780da001e05980078cca001e595800786ae001a00fc6cd003f0c1400fc04f003f138c00fc7f7003f213400f4029931a00a60c78029932600a635080298f0a00a603f8029822a00a203fc98b00ff1ea403fc6070e0d00a60088029804e00a600d8029831e00a64c98029933600a64d080298a5e00a66ae8029821e00a600680298d4200a605e802985d600a64ae80299b5a00a6416802987fe00a620c8029802600a668e8029909600a66668029978e00a66218029864600a65a08029906200a60f88029805201fe041807f8fb601fe381807f812a01fe19e807f812e01fe1f1807f80d6007e6ae801f905a007e1ff801f8832007e68e801f999a007e5e3801f806e007e3df801f8f36007e373801f8322007e0b3801f82fa007e0a2801f83b2007e3ba801f834a007e6e1801f8c56007e2de801f89ee007e366801f803e0c12035c99300d71a84035c9a100d722f4035c7ad00d7136c035c44f00d71ff43804037968200de5e38037988600de0c0807e8023009c008c18f0023264c008c00d00232654008c945002300dc008c115002100de4c580378f5200de3038037918a00de0928037811600de0c78037932600de3d480378c0e00de4ca8037928a00de2c18037823e00de352898c80232634008c18f0023264c008c00d00232f1c008c9a100230204008c06b00233004008c6d3002314bc008cd5d00232654008cd33002300dc008cdaf00233384008c0270023004c008cd1d0023006c008cccd0023310c008c427002302f4008c05100233064008cb41002320c4008c1f1002300a4008c59100231f6c008c011010f01d4043c759010f0714043c33d010f01dc043cb2b010f087c043c2b9010f05dc043c37f010f03bc043c6e7010f34ec043c00f010f3334043cd47010f3524043c3a3010f0e74043c88b010f2214043c003010f100c043c4e3010f0644043c071010f06940ed407780ee264a03dcd1d00f700b403dc08700f7029403dc1d500f706ac03d406b831e01ae4c9806b801a01ae5e3806b803601ae4d0806b932a01ae039806b968201ae0f8806b906201ae416806b87fe01ae01b806b9b5e01ae087806b99c201ae009806b9a3a01ae425806b999a01ae621806b931a01ae5d9806b884e01ae05e806b805201ae3f5806b983201ae0c0806b8fb601ae06f806b8f7a01ae2e1806b8eb201ae1dd806b836e01ae297806b80d60236600808d9aba0236215808d8f36023619e808d8dce0236595808d833e023627b800e806f045401b4081822a0202045c6af0cf102260af8992810b264c042c995010b136c042c297010b07fc0af4081933600de00d8037932a00de013803789b600de0c78037932600de00680378f5a00de1758037934200de4a28037802600de68e8037909600de6668037978e00de6218037931a00de5d98037884e00de35080378f0a00de05e80378c8a00de3808037832600de384803783d200de3ab8037983200de02b8037931600de5a0803783fe00de2b780378ec200de3fe80378b0200de08380378fb600de0c080379a6600de1828037870a00de03a80378e0600de41b80378a2600de2978037838a00de0538037825a00de32180379aba00de063803780a600de14e8174804f267c013c037004f2674013c18f004f009c040c7510103262c0424027831e009e0448027806e009e01380808113262c042c0511319020e6218083818a020e1cf80838fb6020e4c980838fae020e09480838eb2020e1bf808399c6020e0c2808388562caa040c115010300dc040c9a1010314bc040cd5d010336b4040c18f0103264c040c00d01032f1c040cbb30103064c040c98d0103109c040c70901031c64040c39f01032674040c40d01031444040c05101032d04040c7eb0103006c040c0bd01033064040c1070103) (ReplayFast.packedGroup 6 0x12400cc1b700331b9c00cc223003313c400cc54b0033006402c401b8cf6006e4ae801b9326006e3c2801b8b6e006e091801b8ec2006e3aa87268033059c00cc07d0049003e08a800f8006003e198800f8666003e0c7800f9326003e006800f932a003e008800f8026003e68e800f999a003e425800f9886003e5e3800f9766003e0c9800f931a003e213800f8e12003e02b800f8fb6003e381800f87fe003e4cf800f80e6003e5a0800f8302003e1dd800f812a003e670800f8b86003e4c5800f821e003e4c8800f9b8a003e60c800f8006003e362800f8032003e6ae800f8856003e595800f860a003e1ae800f8f36003e373800f8446003e007801b893e006e6d6801b81c6006e27b801b98020282007c01d001f004c007cd1d001f3334007c18f001f264c007c84b001f310c007c00d001f2f1c007cbb3001f064c007c98d001f109c007c709001f015c007c7db001f1c0c007c011001f0ffc007c995001f267c007c99d001f1034007c073001f2d04007c181001f0eec007c095001f3384007c5c3001f000c007c6c5001f0064007c42b001f0c14007c35d001f1e6c007cd5d001f1b9c007c223001f3714007c00f00370ddc00dc3750037264400dc1c70037006c013c02700570724015c02b005f127c017c2c5005f36b4017ccf7005f0114071402b806a00ae4cf802b856600ae0b2802b800600ae1ba802b932a00ae0c7802b933a00ae206802b802200ae039802b8a2200ae274802b800600ae1bb802b931a00ae4ca802b8d8a00ae4c5802b80da00ae45e802b9b8a00ae4ce802b831e00ae4c9802b8f0a00ae350802b87e600ae166802b806600ae01e802b8aa600ae0f4802b8e2600ae3aa802b85c600ae098802b8fc600ae212802b8a8e00ae0b3802b803e00ae0a2802b83b200ae3ba802b9b5a00ae0c6802b91ce00ae0dd8312803b004c00ecd1d003b333400ec18f003b264c00ec84b003b310c00ec00d003b2f1c00ecbb3003b064c00ec98d003b109c00ec709003b015c00ec7db003b1c0c00ec011003b0ffc00ec995003b267c00ec99d003b01cc00ecb41003b060400ec3bb003b025400ecce1003b170c00ec003003b1b1400ec019003b10ac00ec305003b0d7400ec79b003b357400ec6e7003b088c00ecdc5003b003c00ec375003b262c00ec8bd003b19ec00ec95d003b264400ec511003b1e1400ec6a1003b0074015c2b3005700d4015c4e900570b2c015c557005704d4015c02700571c4c015c7d300570444015c02b005f190c017c5cf005f0544017c11b005f239437d401d800600761bb801d932a0076362801d831e00764c9801d933e00764ce801d881a0076008801d80e600764c5801d80da00761ff801d917a00764c8801d8a2200766e2801d8f0a0076350801d8026007668e801d99c20076666801d82ba007627c801d82d200760a6801d882e0076280801d826a0076116801d83ea0076034801d87a600760e4801d911e0076339801d851600763f1801d80aa0076148801d8206007601d801d8fb200763a6801d864200762a3801d8d1e00766d6801c804f22f4013c95d004f264c013c98d004f1e14013c6a1004f0b0c013c58f004f04d4013c17f004f21dc013c5cf004f1c4c013c11b004f01bc088401b932a006e4c5801b80da006e45e801b9322006e4ce801b8a22006e0c7801b9326006e3c2801b8d42006e0ae801b89f2006e0b4801b829a006e20b801b8a02006e09a801b845a006e0fa801b80d2006e04e801b87a6006e447801b8ce6006e120801b8f2e0a2a00cc32f0005004e1938002801f0d7400740118006004619389968007000c008c9a10023267c008c52f1331000e0c78003800600464c88011817a2632007c79b001f1b9c007c223001f0064007c07d00a500264b8800880170764005c17b0017377c005c09b003d000e4cf80039342000e001800b8a5e2662001c003133d001e005802e80070044001c0470007127c001c2a9000700fc001c007000734cc001c4190007009c001c01300073474001c01b0007063c001c9930007212c001cccd00070034001cbc70007310c001c98d00072ecc001c0bd0007109c001c6a10007064c001cc1900071c24001c71900070e7c001c9a100071f6c001c51300071c0c001c05100073004001c98b00072d04001c7510007025c001c3e3000714bc001c36100071a44001c7eb00070604001cdc30007003c001cd5d0007108c001c12900071b9c001c1c50007088c001c1150007000c021c7bf00870734021c5c300870c14021c07719c5000e4c680038d42000e69d80038086000e6a480038746000e44280039116000e20180038006013e2e7804f8a8e013e271804f82ce013e00f804f828a013e0ec804f8eea013e278804f9b5e013e260804f8236013e279804f926a013e499804f8d9a013e06e81be808f011c027c98b009f063c027c0511319011e0c78047808e013e028898c808f0044023c007008f1d44023cdc3008f0f8c023c097008f009c023c013008f006c023c9a1008f14bc023c361008f19a4023cd5d008f063c023c993008f0034023cb41008f0314023c1f1008f266c023c2eb008f36b4023cd33008f1064023cd1d008f212c023cccd008f310c023c98d008f02f4023c6a1008f0e7c023c181008f1f6c023c129008f0c2c023c703008f060c023c33d008f)) (q (ReplayFast.packedGroup 6 0x151c00ac167002b007c00ac145002b076400ac4f1002b005400cc7070033048400cc7ad00330c1400c40079336001e6d78007800e006e00a801b8476006e383801b8c12006e332801b803600764cf801d9336007624f801d9322007604b801d87c6007625d801d8d3600760a6801d8ba20076114801d823200760fa801d80be007621d801d874200761e3801d860605e200dcdc300371dd400dc1ab0037059c00dc01f0037051400dc1d90037036c00dc78b00370f1c00dc303072d00663668584802b002c00ac99f002b127c00ac2a9002b00fc00ac991002b263400ac003002b0cbc00ac999002b063c00ac993002b1e1400ac115002b191400ac98b002b025c00ac3e3002b13a400aca21002b14b400ac52b002b285400ac1e3002b00c400ac643002b0c3c00ac5e1002b08ec00ac063002b012c00ac061002b090400ac161002b11f400ac109002b017400ac209050d003e175800f933e003e6d6800f801e00560c780159326005614b80158f0a005608a80158c8a00564c580159442005635080158976005600a8019802e006638380198f5a00663398019837a00661a48019829a006648e8118801f064400740139316004e1f180138662004e4ce80138732004e37680138216004e0a680138476004e328857a8023264c008c98d00231a84008c1cd00230104008c3050023032c008c715047d002e001800b8016004619789988017063c005c00b002302f44c6400f82ce003e6e1802880170454005c00f001736bc005c99b0017063c005c99300170034005c98d00170044005cce100173334005cc4300172f1c005cbb30017064c005c42700171c24005c05700171f6c005c7590017212c005c70300171a84005c01300173474005cc1900172644005c9950017000c005c3230017262c005cb410017043c005c1810017170c005c3bb001706dc005c01d00170044005cccd0017063c005c9930017212c005cc4300170034005cbc700172ecc005c19300172634005c42700171c24005c05700171f6c005c70300173384005c7590017004c005cd1d00171a84005c32300172d04005c18100170eec005c5c3001706dc005cc190017262c005c00f001736bc005c99b0017002c00cc9910033265400cc00300330ffc00cc1ff0033006400dcb2b00370c1400dc35d00371e6c00dc20f00370cbc00dcd5d00350076699801d80920076197801d8d720076107801d9aba0076595801d860a0076373801d86ba007669d801d980201ea00dc6e70037006c00ecccd003b347400ecce1003b170c00ec35d003b043c00ec99b003b36bc00ec18f003b264c00ec00d003b2f1c00ecc43003b0a4c00ec191003b059c00ec01f003b051400ec1d9003b069400ec62b003b13dc00ecc010141006e6e1801b8eea006e2a5801b82ce006e00f801b828a006e0ec801b83ba006e6ec801b9bb6006e2dc801b924e006e243801b8c56006e30d8044803322f400cc993003317ec00cc5f700331fec35f400f831e003e4c9800f801a003e4c6800f8f0a003e008800f8016003e4ca800f928a003e666800f9096003e621800f978e003e5d9800f8326003e213800f8e12003e02b800f8fb6003e381800f8d42003e009800f9a3a003e60c800f9322003e670800f8006003e042800f852e003e175800f89b6003e699800f865e003e199800f8662003e50a800f9aba003e00d800f8112003e595800f8156003e0b2800f8ade003e3fe800f8b02003e1d9800f82ba003e27c800f81f2003e1c2800f86fe003e3de800f821e003e0c4800f825a003e064800f8dce003e111800f9802003e077800f9a76003e315800f8342003e0b3800f803e003e0a2800f83b2003e278800f814a003e6e1800f805a003e1a8800f83822d02005cccd0017063c005c9930017212c005cc4300170034005cbc700172ecc005c19300172634005c42700171c24005c05700171f6c005c7030017004c005c0110017000c005c99d00173714005c00f0017266c005cdaf00170a4c005c00b0033267400cc00f0033266c00cc293003336bc00ccdc50033333400cc18f0033264c00cc84b0033310c00cc00d00332f1c00ccbb30033064c00cc98d0033109c00cc7090033015c00cc7db00331c0c00cc7850033004c00ccd1d0033306400cc9910033004400cc9950033000c00cc3ff0033300400cc591003301d400cc09500330cbc00ccd5d00330cf400cc5470033059c00cc01f0033051400cc1d900331dd400cc6e700331e6c00cc0ef00331fac00cc3b300332d0400ccb2b00330b1c00cc559003306b400cc7130ee5002e08a800b865e002e6ae800b9a66002e670800b9886002e5e3800b9766002e0c9800b931a002e213800b8e12002e02b800b8fb6002e3ac800b9326002e350800b8d8a002e4ca800b8646002e35c800b9682002e01b800b860a002e0c0800b8366002e0db800b8092002e038800b867a002e373800b89e2002e2dc800b8342002a007c115001f000c007c00f00330cbc00ccd5d003334cc00ccdc50033338400ccccd0033063c00ccc430033264c00cc00d00332f1c00ccbb30033064c00cc98d0033109c00cc7090033015c00cc7db00331d6400cc84b00331c0c00cc6a10033004c00cc01100331b1400cc99500330c8c00cc6b900332d0400cc03700330c1400cc181003306cc00cc0710033) (ReplayFast.packedGroup 5 0x3e0e8800f801e00465948011976600460cd80118a1600464d08011933e004629880119886004608a8011931a00463508011931200463c380118bf600463bf8011835e00463028011873e00463ed80118a5e00460118011999a0046381801180160046389801183a2004607e8011968200464c58011932200460028011836a0046178801185760046383801185be004668f80119aba004651080118552004620c801182da00462b08011800200465e380118302004609480118022004e04a80138276004e3738013800e004e3b78dac801f1dbc4cd40079322001e4cf80078a5e001e6ae80079442001e1548007867a001e0c8800782ce001e00f8007828a001e0ec80078eea001e6e180078976001e2888007864e001e1f18007812e001e141800785f6001e003800f905e003e01c800f860e003e1a0800f868a0b42000c11500032634000c6a100032624000c78700031dfc000c99100032684000c99f00030aa4000c02300030014000c4c500031b84000c6d100031b74000c11b000320fc000c04d00031c04000c17300030664000c16f00030004007c7e7001f0574007c25f032d0036011800d931200364c5800d8f5204ba005c83d1325001e28980078506001e2e38007828e001e032871080072684001c18f0007264c001c003000f1e8c003c98d000f1a8417040039322000e00580038832000e4cf80038006001e0c780079326001e4258007999a001e0068007978e001e6218007931a001e5d98007884e001e35080078f0a001e0c980078e12001e02b80078fb6001e3818007865e001e1938007942a001e4cc80079aba001e4cb80079a3a001e3628007822a001e26f80078a56001e29680079442001e27480078c8a001e01b80079316001e5a080078f7e001e087800787c6001e04b80078302001e04180078616001e0db800781fe001e37380078446001e003800f8006003e193800f932e003e666800f831e003e4c9800f9096003e621800f801a003e5e3800f9766003e0c9800f931a003e213800f8e12003e02b800f8fb6003e381800f865e003e4cc800f8f0a003e08a800f8c8a003e362800f806e003e68e800f8016003e20c800f9316003e087800f9682003e041800f8302003e185800f836e003e3df800f81fe003e6ae800f8dce003e111800f933e003e4c8800f8a56003e296800f8026003e274800f8662003e199800f8d42003e175800f801e005600a80179322005e04b80179442005e29680178a56005e1548017831e005e4c980178976005e00b80198506006638380198f5a00660de801983ae006634d8019829a0066114801988c6046200acdc3002b))) (q (q (ReplayFast.packedGroup 4 0x4008c6d1002315f4008c11b00230994008c93505dd001e5e38007843a001e16780078022001e68f80079322001e002800785d6001e4cf80078ede001a008c989002317ec008c02300230044009c013002f21ec00bc82d002f008400bc2d3002f1cec00bc1390bed00564d08015933e00564cd8015893e0056130801589ea0056033805a802702b4009c0cf0fbd004641d8244800f1064003c7d7000f36b4003c99f000f14bc003cd5d000f1efc003c1e1000f04ec003c6e7000d003e4c4800f8bf6003e3c3800f822a003e4d0800f8046003e4cf800f800a003e4c6800f8a62003e297800f801e00464cb80118b6e00464558011905a00460588011804200463358011813e004645f8011916e00463508011801600462fb80118e0e0046101801187ea004609b80118b9e00460b180118e3e00463c780118e3a004634181f6801f2684007c98d001f267c007c1b5001f14bc007c531001f2624007c5fb001f1e1c007c115001f008c007c005001f003c008c8ab002320b4008c021002302f4008c66b0023123c008c991002322fc008c8b700231a84008c5f700231d5c008c707002304f4008c13900231e7c008c76f0969003e4d0800f931a003e4cf800f8a62003e4c4800f8bf6003e3c3800f822a003e350800f8efe003e005800f9322) (ReplayFast.packedGroup 3 0x1e0e380079336001e20082428003267c000c9a1000314bc000c5310003310c000ca2100032624000c5fb0003003c000c0d700030364000c3ab00031e1c000c11500032ca4000c50b00032634000cbb30003066c000cccd00031814000c1710003072c000c01500030034000c14b0003002c000c39f000303f4000c2df0003109c000cc1900030744000c7db00032d04000c703000307b4000c37f00030c2c000c00700032624000c787000317ec000c9a10003267c000c53100032634000c6a100031c1c000c79f00030454000c00b00030744000c0050003008c000c0090003003c000c00d00032884000c5b10003)) (q (ReplayFast.packedGroup 2 0x267c002c005000f2624003c531000f14bc003c993000f07fc003c1e700150006000800781e2264a000c001000f08444d040018002001e4c48007801e001e2d8800782d6001e4d08007933e001e15480078046001e4cb800790f6001e4558007905a001e03c80078942001e2d98007861a001e20980078686) (ReplayFast.packedGroup 1 0x263c000c00300032684000c99f00030004002c52f133100064c48001800200162fd800581e2264a000c9a100030454000c001000b2654002c023000b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000001000000080000000000008000000008020000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000001000000080000000000008000000008020000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040000001000000080000000000008000000008020000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 77, 87, 123, 175, 204, 234, 242] 0x4040000001000000080000000000008000000008020000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)

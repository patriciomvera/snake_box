import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc758730c)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xc216424819) (leaf 0x11de34466)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x12c828)) (leaf 0x1101bf)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x15eeb6294)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xdcdb224a)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x133e604be)) (leaf 0x1f23a46c8b9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x132834)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1a625c4a893) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xd3da0246)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12964b494)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xfc5f125c)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x3004004087e0f81c030040) (leaf 0x153876)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xe75c7250)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1448d8)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x111e1c268)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 31 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(pinD h 19 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 21 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 64 [63, 62, 56, 48, 32, 128] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xce595242)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13a8c4)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf75e73cc)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14f86e)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe0dba372)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x13be70280)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x10c611266)) (leaf 0x1be36c698cb)) (.fork (leaf 0x1aa2644a885) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xd85a9350)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xea19431825) (leaf 0x13d84a)) (leaf 0x3e83e07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x102dfe260)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x19222443885) (leaf 0x15787e)) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xecdd23a2)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x15369f28e)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0xea15429845) (leaf 0x116e2626c)) (leaf 0x1c2364688a1)) (.fork (leaf 0x13a26c4a81d) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 17 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 46 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xcad8e240)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x139842)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf4de23c2)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x165ec4298)) (leaf 0x3205404805)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xdedb636a)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x13766727e)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x109e0c416)) (leaf 0x1f23846c899)) (.fork (leaf 0x1a62cc49883) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xd5da4346)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x12c651278)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x12a23442805) (leaf 0x15587a)) (leaf 0x1021e430859)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xe9dcc252)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x14d69328a)) (leaf 0x1fe3dc7787f))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11462126a)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1762744d81b) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 19 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 13 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 38 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 66 [70, 74, 2] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [44, 48, 60, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xd1d9c244)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x126e4648a)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12e82c)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x173ee05be)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe45c124e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14267d284)) (leaf 0x1161fb))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x10e615266)) (leaf 0x1c23746a89d)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xb85692d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x12589a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x130e5a4b2)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x2b7)) (leaf 0x1822fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xf05d9256)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x1576a754c)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0xc21642b819) (leaf 0x11a62d26e)) (leaf 0x1d639c71863)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xc3d8023c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 33 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 41 6 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(start h 3 (by decide))⟩,(cycle h [91, 92, 95, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(prev h 47 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x120890)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x11f637270)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xf3de03be)) (leaf 0x1822e4588a1)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x1626bd296)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x12681c)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x134e624c2)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x108e0a412)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1a626c4b893) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xd4da2342)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x12a64d498)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x12f8ae)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x12621441803) (leaf 0x154878)) (leaf 0xfa1b42e84d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x129822)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x14585a)) (leaf 0x1fe3ec7787f))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x11361f26a)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1722644a819) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 31 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 19 3 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 50 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 34 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x122894)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x125643274)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf85e93d0)) (leaf 0x1ca31442845)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x1706d95b0)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe25bd24e)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x13f6774ec)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0xd216424845) (leaf 0x10d613266)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xd95ab354)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12fe584ae)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1318b2)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x15a23445885) (leaf 0x158900)) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xeedd63aa)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x1546a1540)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xee1642b853) (leaf 0x118e2a26c)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1ba2744a88d) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 20 5 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 40 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 52] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 11 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 29 7 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x121892)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12263d272)) (leaf 0x1e23a464869))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12d82a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1696cb29a)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xdfdb836e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1408d0)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x10ae0e41a)) (leaf 0x3b03e06c8d61a83204c058)) (.fork (leaf 0x16a2744a893) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xd75a7248)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12d653278)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1308b0)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x15687c)) (leaf 0x1021f43c875)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x12a824)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x15069928c)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11562326a)) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 25 7 (by decide))⟩,(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 11 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 35 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 28 7 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd2d9e244)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x128649490)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xfb5ef25c)) (leaf 0x1d2364648c7)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x152874)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe5dc4250)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x145683286)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x10fe18268)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xba56d2d8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xdbdb024a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13e8cc)) (leaf 0x1f23dc5c879))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x106e06262)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x2bf)) (leaf 0x1e23a4688c9)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xf15db256)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x15b6af55c)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0xc21642a819) (leaf 0x11c63126e)) (leaf 0x1d2394718a5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 9 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 108, 116] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(start h 7 (by decide))⟩,(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(prev h 48 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 30 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xc8589310)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x11ee36270)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf35df258)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x14b8e6)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xdd5b324a)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1346614c0)) (leaf 0x1f23a45c879))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x108609264)) (leaf 0x1f23646b899)) (.fork (leaf 0x1a625449883) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xd45a1340)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x129e4c496)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xfcdf225c)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x108181) (leaf 0x17def42a6)) (leaf 0xf21a42c849)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xe7dc8250)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x14968b288)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1358ba)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1b22644b895) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 19 2 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 37 6 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 34 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 21 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(bitC h 63 0 3 (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xcf597242)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x124e42274)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xf7de83ce)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x16fed829e)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x12789e)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13e6754e8)) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x10ce12266)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1aa2744a885) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xd8daa352)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12f65727a)) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x103e00260)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x18c7112ae)) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xeddd4254)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x153ea053e)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x117e2826c)) (leaf 0x1c234450861)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 40 5 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 11 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 36 3 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xcbd90240)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12163b272)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xf55e33c4)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x14d8ea)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xdf5b736c)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x13866927e)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x10a60d418)) (leaf 0x1f236464899)) (.fork (leaf 0x13225449885) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd65a5348)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x12ce52278)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1005f925e)) (leaf 0x1be33c6388f)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x184f022aa)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xeadce252)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x1468dc)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x114e2226a)) (leaf 0x1c237c50861)) (.fork (leaf 0x17626c4981b) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 7 7 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 19 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 22 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xd259d244)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13b8c6)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xfadee25c)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x176ee62a2)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1288a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x143856)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x134838)) (leaf 0x1c23746689d)) (.fork (leaf 0x115195) (leaf 0xb956b2d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xdb5af24a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13165b4b4)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x106605262)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x2bb)) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf0dda256)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x157ea854e)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0xb215c24819) (leaf 0x11b62f26e)) (leaf 0x1d638c51863)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xc458123c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 9 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(start h 5 (by decide))⟩,(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xc9d8c240)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x11fe38270)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xf45e13c0)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x14c8e8)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xde5b524c)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x13f8ce)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x10960b414)) (leaf 0x1c236464899)) (.fork (leaf 0x1a626c49883) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xd55a3344)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x13c8c8)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x12a23442883) (leaf 0x1816fb2a8)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xe8dca252)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x14c69128a)) (leaf 0x1fe3ec5f87f))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x113e2026a)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x13a26c4981b) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 19 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 13 2 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 10 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 66 [65, 70, 74] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 16 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xd0d9a244)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x126645274)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf8dea3d2)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1736df2a0)) (leaf 0x420740c815)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xe35bf24e)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1428d4)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x10de14266)) (leaf 0x1c23746d89d)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd9dac356)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1306594b0)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x105603262)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x15a24446885) (leaf 0x2b3)) (leaf 0x1822e450899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12b8a6)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x156ea6290)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1378be)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1ba2744a81d) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 20 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 11 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 70 [72, 66, 86] (by decide)),(start h 1 (by decide))⟩,(cycle h [76, 80, 92, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xcd593242)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12363f272)) (leaf 0x3d03e0748e61c832054068))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf6de625a)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x16c6d129c)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe05b9370)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13ae6e280)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x1338b6)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x13a2644a885) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xd7da834e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12de54278)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x101dfc260)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x18e23c43883) (leaf 0x188f0a2ac)) (leaf 0x1021fc3e87b)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xec5d1254)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x14785e)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0xb215429845) (leaf 0x13683c)) (leaf 0x1c237468861)) (.fork (leaf 0x1422744d88d) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 32 7 (by decide))⟩,(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 20 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 13 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 11 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 35 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 67 [65, 71, 99] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 17 2 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x123816)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x128e4a492)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xfbdf025c)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x17a6ed2a4)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe65c5250)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x146685286)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x110e1a268)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x11c888))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xdc5b124a)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13365f4bc)) (leaf 0x1f23d46c8b9))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x107607262)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11318d) (leaf 0x1c2374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xf1ddc3b6)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x14a8e4)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0xb215424819) (leaf 0x11d633270)) (leaf 0x1ea394718a5)) (.fork (leaf 0x17e27c4d88f) (leaf 0xc6585308))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 42 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 31 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xc7d8830e)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x11e635270)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12c8a8)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x14b866)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xdcdb2362)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13466127c)) (leaf 0x1f23a46c879))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1328b4)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a626c4a893) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xd45a1246)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x129e4c276)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xfc5f13e0)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x3004004087e0f81e030040) (leaf 0x1538f6)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xe75c738c)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x148e8a288)) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13583a)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1422644b895) (leaf 0xbb56f2dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 34 6 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 64 [63, 62, 60, 48, 32, 128] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xced96242)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x124641274)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0xf7de825a)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x14f8ee)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x12781e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13be704de)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x10c611420)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x16a2744a885) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xd8daa248)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13d8ca)) (leaf 0x3e83f07c0f51e43906a074))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1035ff260)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x1578fe)) (leaf 0x15a29446885)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xed5d3254)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x153ea028e)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11762726c)) (leaf 0x1c236468861)) (.fork (leaf 0x1422744a81d) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [66, 70, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xcb58f240)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x120e3a272)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xf55e3258)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x14d86a)) (leaf 0x5209404805)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xdf5b724c)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x137e6827e)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x10a60d264)) (leaf 0x1f23846c859)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd65a5246)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x12c6514a0)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1558fa)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xea5cd252)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x14685c)) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x114621440)) (leaf 0x1c237c688a1)) (.fork (leaf 0x17627c4d81b) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 7 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 19 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 10 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xd1d9c336)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13b846)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xfa5ed25c)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x151872)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x128820)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x142e7e284)) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x10e615428)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x10e195) (leaf 0xb8d6a2d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xdadae24a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xd219424829) (leaf 0x13165b27a)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x105e04406)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x2b9)) (leaf 0x1f23dc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xf05d93b0)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x157ea8290)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x11ae2e26e)) (leaf 0x1ce38c51863)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 21 2 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 41 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 12 2 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(start h 4 (by decide))⟩,(cycle h [91, 92, 123, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xc958b240)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x11f63746c)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xf45e1258)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x14c868)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x12689c)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13f84e)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x10960b264)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1a62cc4b893) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xd55a3246)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x13c848)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xfddf425e)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x14621441803) (leaf 0x1548f8)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1298a2)) (leaf 0x1161b9)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x1458da)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x11361f43c)) (leaf 0x116a2b)) (.fork (leaf 0x1762744d893) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 7 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 31 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 22 2 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 28 3 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xd0599244)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x125e44274)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf8dea25a)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x150870)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xe2dbe24e)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x142854)) (leaf 0x10f1fb))) (.fork (.fork (.fork (leaf 0xd216428849) (leaf 0x10d613424)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1aa2d44a885) (leaf 0xb7567236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xd9dac248)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13065927a)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x104e02262)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x18ff182b0)) (leaf 0x1722d44c895)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x12b826)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x148860)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xb215c29817) (leaf 0x13783e)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x13a2544681d) (leaf 0xc257d23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 9 2 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 52] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 24 2 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xccd92242)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x122e3e272)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x12d8aa)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14e8ec)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13a66d280)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x133836)) (leaf 0x1101d9)) (.fork (leaf 0x16a25449885) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xd7da8248)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12d6534a4)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1015fb260)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x1568fc)) (leaf 0x1021fc3c877)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12a8a4)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x150e9a28c)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0xba1642a853) (leaf 0x115623444)) (leaf 0x1c2374688a1)) (.fork (leaf 0x1422744d895) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 8 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 26 0 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 35 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 23 2 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [59, 60, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 28 7 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xd2d9e33a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x128e4a276)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xfb5ef3dc)) (leaf 0x1d2364648c5)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x1528f4)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe5dc4386)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x145e84286)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x110619268)) (leaf 0x1fa3746689d)) (.fork (leaf 0x16e25c49817) (leaf 0x11c808))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xdbdb035e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13365f27c)) (leaf 0x1f23d4748b9))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x106e0640a)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x63e)) (leaf 0x1f23a46c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xf15db3b4)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x14a864)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x138840)) (leaf 0x1ea394718c5)) (.fork (leaf 0x17e2844f88f) (leaf 0xc5d84306))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 15 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 42 6 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 24 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(finish h)⟩,(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x120810)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11ee3646a)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf3de0258)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x161ebc296)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xdd5b3364)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x134e6227c)) (leaf 0x1f23645c879))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x108e0a264)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1a62cc4a893) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xd4da2246)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12a64d276)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12f82e)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x17e6f52a6)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe7dc838e)) (leaf 0x3703e05c8b61682a04c038)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x149e8c288)) (leaf 0x1fe3ec778bf))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x112e1e26a)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1b22844c895) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 31 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 50 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 37 7 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 34 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 15 7 (by decide))⟩,(low h 92 [91, 90, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 28 2 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x122814)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x124e42482)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf85e925a)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x1fe2043f877) (leaf 0x1706d929e)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe1dbc24e)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13ee764ea)) (leaf 0x10d1fb))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x10ce12422)) (leaf 0x1f636c6989b)) (.fork (leaf 0x13a25442815) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xd95ab248)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12fe5827a)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x131832)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x1962ac4788b) (leaf 0x158880)) (leaf 0x16a2944a885)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xee5d5254)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1546a128e)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11862926c)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1422744681d) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 33 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(up h 63 [64, 59, 127] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 14 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 40 6 (by decide))⟩,(bitC h 60 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 36 4 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 29 6 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x121812)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x121e3c272)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xf5de4258)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x168eca29a)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xdfdb824c)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x140850)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x10ae0e264)) (leaf 0x1f236464859)) (.fork (leaf 0x13a25449885) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x124898)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x12ce524a2)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x130830)) (leaf 0x1de33c6388f)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x1857032aa)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xeb5cf252)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x14fe9828c)) (leaf 0x1fe3bc5f87f))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x114e22442)) (leaf 0x1c23746c8d1)) (.fork (leaf 0x17626c4581b) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xd259d338)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x128649276)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xfadee3da)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1776e72a2)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe55c3250)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1438d6)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10f617268)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x16e2644b893) (leaf 0xb9d6c2d6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xdb5af35c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x13e84c)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x106605408)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x2bd)) (leaf 0x1c2364688c9)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf0dda3b2)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x15aeae55a)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xf21642b819) (leaf 0x11be3026e)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 21 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 15 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 12 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 24 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(start h 6 (by decide))⟩,(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xca58d240)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11fe3846e)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xf4de2258)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x1656c3298)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xdedb624c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x10716d) (leaf 0x136e6627e)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x109e0c264)) (leaf 0x1c236464859)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xd5da4246)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x12be50278)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xfedf625e)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x14a25446885) (leaf 0x181efc2a8)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xe95cb252)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x14ce9228a)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0x113e2043e)) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 19 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 38 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 10 6 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 66 [70, 74, 82] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xd159b244)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x126e46274)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf95eb3d4)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x173ee02a0)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xe3dc024e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x141e7c284)) (leaf 0x1141fb))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10de14426)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x12581a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x130e5a27a)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x105603404)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x2b5)) (leaf 0x1f23d45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xefdd8256)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1576a7290)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0xee15c29817) (leaf 0x119e2c26e)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1ba2744681d) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 20 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 24 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(start h 2 (by decide))⟩,(cycle h [90, 92, 122, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 30 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xcdd94242)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13a844)) (leaf 0x1131e9))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xf75e725a)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x16ced229c)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe0dba24c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13b66f280)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x10be10266)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x16a2744c895) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xda19431825) (leaf 0x12de544a6)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1025fd260)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x3185309611021c41006) (leaf 0x188f0a612)) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xecdd2254)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1478de)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0xea1642a853) (leaf 0x11662526c)) (leaf 0x1c237450861)) (.fork (leaf 0x13a26c4a88d) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 33 0 (by decide))⟩,(bitC h 51 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 35 7 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 29 2 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x123896)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x12964b276)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xfbdf03de)) (leaf 0x1d236464849)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x17aeee2a4)) (leaf 0xfe1dc1f837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xe6dc6250)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x144858)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x11161b268)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x16e25c43817) (leaf 0xbad6e238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xdc5b1360)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x133e6027c)) (leaf 0x1f23d45c879))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x10760740c)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13e2444780f) (leaf 0x1c237c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf25dd3b8)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x15e6b5294)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0xf21642a819) (leaf 0x11de34270)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17e27c4b88f) (leaf 0xc6d8630a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 34 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 18 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 31 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe9c02e86e299a72134431886517f6211a65fccbf1702207a65fccbf191e203a65fccbb197e1ffa65dccd119761fb2668c7e50fce332e66583790dc9332e01983750dc533266608cc911ad33064648c99119533266648cc7198623144598ccf1982219c4278851107a20c403b8826998332446648cbb197e323c6618b81118a333c46388af199a226c4408cc10fda1ffc665880f103e20ca667c8b511661cd442b4ccd916a22cc44487391115332e65d8cbf191e2e0445a88b31102220c437887110c6213466087ed0ffe203c40f882f104e20a405383db0dc93306438886f116a22cc3f287e701520f743724cc9992233244584c91914632444524cc99992330c663889f114222244458cc1106221445be8881198b21bc39b887096fb2df44334cc19116222441387311051331e6618cc7106d330e6618b811041330e6618c8f1021330e65f8cc31001332665d8cc8997f32ec65f87ee997732ec64687da997732ec65e8cb70f8a1f1c3dd87bd0f5a1e643c987150f2933266648cbf1986331c5c08c8f110e2df4433888510e221bc3f788011022208441b8851106220cc4138829103e203c3ff87ed0fca1f9c05583df0dc92df66638cbb191a32fc6618c8f17022fec5be8cb9106a1f1442787db10d21fbc4258801106220444104cc7998e2e044114cc7998e323c4094cc79986331c4014cc3997e330c3f94cbf997e32343ee4cbf997632fc3e54cbb997a32ec3d74cbd8f4e322c3d44cb99972215a664ccc91702323c6638cc3191a32fc435886d10ae2fec4278b7d106a208c40988030fe61f743e48cb98f761c743de4b7d90ae209c397882897f7215c41e8733107d33266648cc3198e2e046478c8d1976214c42a883d107e2fec3ee87f31006204c4118835106e209c410881110021fbc3ed8b7d0f5e1f1403c87ba96fb1e9c5be87a897f732fc65d87c90f961ef43d78bfb0f5133266648b81191e331c6618c8d197e32ec65b88391076209c411881310061fc43f987e50fba1f243e587bb0f6200443c987989987323466187de991b1f4c64687d499932e0466488249703205c64b88189993323c6648814991f201c64788089993331c6648804998f331c66187f50fee1f943ef87d317021f52664ccc9198e1fe2664ccc919721f8a664ccc9197a1f42664ccc919821ee2664ccc9198a1e92664cb7916ee1e42663ccb919861f8265cccbd19721f3a65eccc1197a1eda660ccc519821e8a662cb7716ea1e3a661ccb9197e1f3265cccbd19721ed265eccc1197a1e82660cb7516e61e3265fccb919761eca65cccbd19721e7a65ecb7316e21e2a65dccb9196e1e7265ccb7116de1e2265bcb6f16da1e1a659ccb3166d32d659a8cb38df22cca653cca7143932c66538a1a995f329c50c4cad994e285a655cca7142932a65098ca78de22842652c0090eae002a651c0090eaa002a650c0090ea6002a64fc0050e9e001a64ec0050e9a001a64dc0050e96001a64cc0090e76002a64bc0050e56001a64ac0010e52000a649c0010e4e000a648c0010e4a000a647c0010e46000a646c0010e3e000a645c0010e32000a644c6fb0de61c32643c6f90de21c2a642c6f30df61c22641c6f10df21c1a640c629001531fe313800a98fb18940054c7b8c46002a63cc621001531de305800a98eb18240054c738c0e002a638c605001531be301800a98db18040054c6b8bfa002a634c5fb0015319e2fc800a98cb17dc0054c63801617d40044c61801617cc0044c5f801617c40044c5d8b4e001a62dc5a5000d31662d1800698af16840034c558b3e001a629c59d000d31462bd8006989f15e40034c4d8aee001a625c575000d31262b98006988f15bc0034c458ada001a621c56b000d31060038569000930fe0038567000930f62ac80029877155c0014c398aaa000a61bc467000530d623280029867118c0014c318842002a617c41f001530b620e800a9857106c0054c298832002a613c4170015309620a800a9847104c0054c218802000a60fc3ff000530761fe800298370fec0014c198722001a60bc38f000d30561c6800698270e2c0034c118712001a607c387000d30361c2800698170e0c0034c098702001a603c00306fe0002602c3670005300e1b2800298030d8c0014bff86ba000a5fec35b00052fee1ac800297f30a1c0044bf7850a00225fac28300112fce140800897e309fc0044bef84fa00225f6c27b00112fae13c800897d309a40044be784ce00225f2c26500112f8e130800897c3097c0044bdf84ba00225eec00904b6002a5edc00904b2002a5ecc21b00092f5e10c800497ab085c0024bd3842a00125e8c21300092f3e1088004979b083c0024bcb83de00125e4c1ed00092f1e0f58004978b07a40024bc383ce00125e0c1e300092efe0f08004977b077c0024bbb83ba00125dcc1db00092ede00281d9000d2ed600281d7000d2ece00281d5000d2ec600281d3000d2ebe00281d1000d2eb60e48000975704840004ba9823e00025d3c0d900112e9606b8008974703540044ba181a600225cfc0d100112e760678008973703340044b99819600225cbc04500092e560218004972701040024b91807e00125c7c03d00092e3601d8004971700e40024b89800200dc0014b87800200d40014b85805e00025c1c02d00012e06015800096ff00a40004b7d8032) (q (ReplayFast.packedGroup 6 0x28cc51a819b034a1c0a756c51b0dc53aae0938cf29d531b947418c83009e02da753c6e51c2202d40318e829d4b392437a4ea3876e0ee46424ea1806201847084e9f8dc21c0274ec6e90a2613342514e9b8d761bfa74cc5510ded3a5e36d87009d2b384403086e29d271b940278099016d39a67378e689d231af437f4e8f8ac6179a746c6f7038a1c5c0e34e8b89d613cc37681270dd53a2611f824319053a1e0a686e89d0b1ba40268d3e9d07025c04e8c829d031bf42c88d670d1939fe2b086469cfb157c307864c9cf703d40768c869cf3117422c8c7b1ab139de18d86fe9ceb1bf425b8e470dd639ce15a82d89ce31ba4093814c9cdf060427686ec9cdb1bbc26084070a2139ae0c186ef1cd313d43754e6780ca012c0474e658dfa19ac3484e63803a355c04286e919aa1272730c6910df936ae0518dab1905397e2f58c490bcd397627d84f30dd603b409a8db69cb703c407987029cb313ac2884e57873611dc24e4e558dce2f8c1388dac9ca71b94059872d0169394600e804b011138de71b86750dd5393e372803101653936375813902d5392e0e086f69c9319243bc86469c8f130c10286fc9c8b0fdc3724e4383fe320a720c6fd00da0194641829d03fe0b7271fce3f05ea1c0271fc6990d461bfc17886ec9c7b0a7416b4e3b83861bda71cc68f0df938de6b382bd0df938d605d86e49c6710243724e318dd6389c23c81390dd938be37e85971c2538b634486fc9c5738146f98d469c53021c388808a9c4f05a43754e2589e613ac37586ed027205a2711c2d90df9388623784731c3f05dc3764e1d999637aa70dc23b045a08d42f38e198ac21bda69ac2a11a6a1bf270bc5870afe321270ac6e507ea1d841f94e138dfa18543444e1181621b92707c6f718fa154a706c0550092320a705c1cd0c8938260d686f49c0f1b941fa876907ed3816317862b1911380e2f385e90b6217146424e0182ce1baa6ffc63b0c7a32226fec36b06de1c126fdc37708b137e63778df788d2142a6faccd500b2128a6f9c6330c5a32226f8c6eb0306378a6f7cd670cda13ec6f14ded82161b9a6f5c46908b137a637f82231b81379e2cb8de584161bd26f1c1650dd536766ce86e69bc31b8c38b8ddf802a1b8a6eec5bb0d71374e6e98ab89ba337445834ddb9ba62aea6eccdd31579375e6e88b089bab1b942d683cf07e5374e55a8c9d156d37465818ca3160935d62228d749b1336245664dcf9b122b3a6e6cd8915a1372e56e824515bd372627384eb09da1bac38082b502c9371e37e86891b8b194c32a8dc3828e1ba26e0c2e5063536fe65082629b7b13ac2894dbb89c21bb26dcc399075232126dbc16d0dd536d62df85bd0dfe08dc37b4db399360a740f24db18dd20a7c0a34daf8c3636b608686e69b570f4405286ec9b531bbc203850a99d311ac6744da7862e1bfa6d2c6ef0812142a6d1c1b10de936860fe81f51905367e27385129b3b185c0864d379a6e1a2463786111911366e0fc81f1190536663778d9789e6144a6cac70117862f141994ce799ce1bf26c9c31d0dfd364632986591b1f0c6437f4d8d8b5616bc6424d8b8dd2049c6794d899592327c5654d878552361632f86e897e30cbc5f883329b07049c3764d8184ee1b9a6bfc68d0df935f637f85b30d7135ee2e38c849af31c0436f86dd186a30f43824d778dba1c026bac43f191135ce38086d918b21b7a6b8c6e704ea00940844c518dd612d4257847118a232126b7c5c1190935b602986e49ad706046784d698b8216b42f64d678ce619bc37582c30e013596173831c9ac708ec11a85e71ac3157437b4d5f80a6051a6aec6190ac6190a6adc3770ded356621684231911355e00e80590109355614f82a91aa71afc37f4d51840a08342f44d4f88121b9401880510161353617486a30e01352e376869f07b213826a4c5930b22162c04280250de9351e19a87009a8b328c6434d438c5e18343244d418882108c22f4d3f82961ba269ec3330e0134ee37780c70a1534e628586ee9a6f1a3437e4d358cb20abc3744d3396d62dea64acc95152934c664a8a929a5f32545484d2d992a2a3a649cc9312a934ae64989529a53324c4a84d279926253a692cc931299348e649894a999333244744cc199822352690ccc111a5347e66088d09a3b33044674d1b99822332648cc91115d346664888ac9a2f32444554d15992222a2689cc91114d331e663889c9a23331c44d4cc3998621fa687ccc310f932fe65f88489a1b32fc4234cd799ae20b2685ccd710552e065c0881c9a132e0440d4c8f991e2032683cc8f101532ee65d87fc99a333443f54d0599a21fa2646cc8d0fb1340e64687d6997b32f43d64d01997a1eaa65bccb70f3533fe65b879899fb2db43c24cfb8df61a9267cc6fb0cc533de37d866099eb179c2f48c450efe3212679c14f0dd133c628986ee99df005c3714ced88de11e4675c16b0dd533a608986e699cf194c3444ce58dfa12fc336868a99c701b402981f70115338637a85610aca1bdc0c481ac99bf1bfc2db86b899bb15843214cdb8ca619540a54cd98d2e1aea5bec6e900a6052a64aca8b192a2a32649c94719262522663ccc31106331c5be4cd380de01c43758c830782326c6424cc3997e330c6694cc79986331c4284cbf99ae32fc4174cc3997e330c4194cd7904e20a466ac0570dca) (ReplayFast.packedGroup 6 0x2a9477b4ca993fa32a27a9cf531e793d567aa8f4e9eaf3d5c7a84f699ed23d927b5cf6b1df53d8e7b189c71ecd3db64cf8f6c9927324c79f4d2b9a563d7a694cd291ec1349e6938f729a4b34947ba4efd9dfa24cc6914d1b916e346a689c88d1a2532ee65d8cd69a0f341c6854cbb99762e02683cd071a1132ee65d8c8e9a0f341c3fd8d050f7e340a680cd0119fa1e5a71fce3f1ddd4046101900f8b1e1bd2806c6551c0734d437f4f0d9e1a1b92793c1571e4d3a7674e86ee9e5b10c47964e75898639d26b4cd691c0534de69b86fc9ac708b46b14e9586ee3a5278dc39f1e353bb677686e89caf395c3744e599cb21bba712ce691c49402e6cf86ee99c3158c670500999aa0ec2803ccd5075d40166c0861ca007332c1bd500199aa0eb26a7c4111a9d3ffe16b86fc999f333c3724cb7996e1b927fec14b0dd133be28986ee9bc337846774bf197e21c027fdcc9f04393fe664b80469fef05ec3764ff582ea1bb27f9c1730dd93fc619787009fdf13943764fed8a221bba7f5c50f0ddd3fa628686ee9fcf137c3764fe5835e1bd27f1c2d70df93f8636c87009fbf0fd43724fdd82221b9a7edc10f0dcd3f6608486e69faf1a2c37e4fd58d221bf27e9c4e30dd93f4625886ea9f9f12843744fcd893e1ba27e5c6b90dfd3f2664b839299a7019c6694fc7993a15f27e2c5450de9322e645835e9f870cc43804fc1865a1c027dfc3370e013ef62a486f49f7732842ff4fb982921ba27dbc2db0df93ed616f86fc9f670c7c37f4fb187e61b927d7c3f10dc93eb61ab86e29f5702d43724fa9893a1ba27d3c49b0dd13e9605b86e49f4702e43724fa1838a1bda7cfcc9b03c93e760e386f69f3702cc3724f9980261b8a7cbc5470de93e562a186f49f27150437a4c7798f631da7c8c6e50b6e10241fa4f8f825a11ec3754f8d8dde11a42894f8b8dca08d47294f898dde10242884c35986a18c43824f878a9a1bda7c2c059003e02127c1c5630c99353671f8d4d0dd93e0637f86530d713dfe032806d19053df664d85709c6f18d431b87049e170ad478b4c7798ee3c2a6b3cd671c6d3dee651826a9ef3332c1b981c0997b32f43e14f77997a1f0277ecefd12b53dd677e895c9ee73bf44af4f71936a26e27b7c9b513753db64da89b69ed727744f04f6993ba278a7b3c9dd13bd3bee77d89f09ecb3bec4f94f639df627ba77bcef7155d3be677c8ad69deb3bd457f4ef39de62c3a778cef1162d3b6676c8b3c9da33b445a24ecf9d9e2d527b0cefd12c13d7e77e89629ebb26d44de4f5b936a26fa7acc9b513813d5e4ee89e49eab27744f34f5393ba27a27a8cefb13e93d3e77d89f69e9b3bdc5584f4b9dee2aca7a4cef915b13d1e77c8ada9e8b3bd45804f439de62c427a0cef116313cfe77e89649e7b3bec4fc4f3b9d9e2d5a660ccc111cd3ce676c8b3e9e6f3b445a34cc9999223fa79ac44908823222799c0db01c6321a798cbcb178a022a6b3c2b71ace1bf2797c2910526321a796c5210bfd3cae6658dea9e53009401385409e4f1bb4036815f1e4b3a0c0bb4f239a6a0a7c3444f218dca089c04e80b69e3f1ba40a38db11a6a1a2278ec4690c853c6e66a83a3010a3c6600e86e2989b1ba40318d3e98931c046248c4d0db93c5e16e86fc9e2b10d42148c889e2701440424f0988b211746128f089d2b1b9466583731d293c4607086e29e1f017c6414f0d8bd60fc41f98c5b1b713c2e6158c889e1331ec6444f078e020b9c3764c13981e36ea608cc11182636ea782cdb1173a34fa781cccb08b13c060278c829dff062437b4d1187960f3c6424cc786aa1b8a67fc1b303721c0a65bcbd117b202e2667cbcd17aa02e2648c6e909461dbc24e4c8d8dca025c02780b299a310fc22f4e938dca3a4c05b8ccd8142320a65cccb910bd33266648cc19982333465f8cd71702323c65d8cd1191a32f43e087bb192223044598d0d00fa20f2666cccd198632444608ccf10bd333664888c31a3223046668896997332e45fd8d0d10c132e665c8cbd0f8232346688cbb191e2e0466b8bfb108532f665e8cb719fa1e0c3c08cff0f261c3c3ca4c919922331c687887110de3444444873711153bf64ac846d12ad3bee37789ed1cd227aa77bcaab19362ab277ccef90dee3bdc37f85b315a93bde77b86e515a608ec56a4ef99dee1b9456a823915a53bde56a8db515a53bd657d8ca115f93bce5868d8116153bc65898ca516293b3e76786ed1de21bfc5a98d4d16a13bc65a88b531d9e3bbe35086ec9d9f2d4c71f8b509db32ce476c86fd1d9e1bfc6c38b3a9db32ce459d8ecf0caa1bfa768cb4116863b4471bce370e013b467688ed90df93bb6093814a9dd7051c3744ee9872a3212773ca1f0a3a2882772ca33146a14d429687049dc700740844ea980d201ac3814bb7976e2ed45d88ea89dc339ec6f64edf89661baa76ec0510dc53b6e23981390dd53b665a082b716853b5e25186e89dab2d8c5b24ed3856a0b7a768cb411ace2d0a767cb391a6a2cea766c6fd040a0b62765c6fd05720b6a764c1790dd93ae60298eb89d8f06843814ec581de03e46434ec38dd2051c67982ad0256320a760cd810c913afe37b85510eea153a75ec2210452320a75dc2011d7300940424eb786a61b8a759c7011c6e3aca6c0c6171b021bf275acc8d19a13ace36f87009d63287c2928a209d5f))) (q (ReplayFast.packedGroup 6 0x3cd448c4ee18e26039c7704b8b8dd21bac17781271ce233cc15582ad1cf636dc6758b8b1796320a83ccb2316420a5c14a8702a0ef1eec01387bca0eb259c76d8968a0e72c8c6f98b20a0e323b407b88ea9d8f06647634d6f8b8a35ba837c07500e6320a829c45f19a2414a836c871013e21ba835ca35034628ca834ce2717d236da833c5ed0efa17a2832c42508623812831ce951bd5418673d8e00a0bf36fc73d505d9cf6378a7d6c6e3198e1d947d6505b8cda3b7a82cc44508b9413628d8f929e8704a46794ee987423ba26ffcb231bfe2c8277cc37308b131be7168c6f1afd3bbe1b98dea99fb2f2c6db4ef184e609bc6434cbd964618e45904fdb8dce321c73d826f1fb5347668e8cbd1a2a347c4718ef11a36242c6e78d2519fa348447288f91222330466488fd1226324c4958f491dde3be44938f4712f625dc7a18993131e262c7a88f5b1eba3dbc7b38f4f1e7a3dac80a8efb195632b45168a2b1452290c51f8a3b14b229545288f7514e229b4826505786761c042758cf0a0ab38143235053888a3222828ca630a962982827ca451482406452c8a5514de29ac826cf7320973d8454f8a9d203634245778cd6a0930aec7114f0789ce13cc7835041a0821b9a823c2e305da411638084eb0dd9410e27b84e91e0d410673d8fdca07f0084371503d85763c5a5ffc6f506c23e5c5ff8cc6a0771bf4798903983ee3eda81bc2090b261bf281aca4f14d140ce5278a649977289451b4d079a0e28f2654ca2514793d8e7b18ca89edf261c7b74f6d930e3db26e8cdd112d93bf677e896c9e8737444b94dcd920e247a779cef31249373e48389249ba7237c4784d1b91be23da76cced91a35344e6898d1a9e7f3cfc683cd071ecb3d946e98dcf1b9a3be677c8dd19ba2375e6eb8ef39de6347668e8f429e1b397c7864d1d9a3a3bc676c8ef09e5b184c7964ed999723b6279cc6b90dfd32f665e8f389eef3ddc65d501f9eee407a65fcf77197d40c67bb8f389e7f3ddc79f4d079eee341a7b2cf771ec9374e7bb8dd29b9f3ddc6e74dcd9eee373277ccf771df137467bb8dd09baf3ddc6eb4ef39eee3bca7a1cf771e8534767bb8d1c9de33ddc7784ed99eee3b6275acf771d6932e67bb8cb8a0433ddc8104d0d9eee3432817c5cb076940b631f861ea05718fc22850298c7e0df2813c6ad0d55409614c8124a0470a641474cc38d521a9a65fccbf19853ce665f8878a04332fc8104d0d9a1a3ce280fcd0d203d3ad675a8874997732ec43a50219d6a21ea79ccf3910f5407e65d887a997332ec65c4f3b9e762d7a80ecf3b16b932ce5938cb29a172ca46854c8f964e342a7a2cf45163d335e66b8b1e9e973d2c647501b9e962b9a691cd2315cd325653a8c949eeb29d47ba501994e63dd280bca4914b940565238a5ca027292452f4ca7994e28c27a9cca7145d3d9e7b38a2e9eb33d647a94f519eb23d426edcddb1ea13bbe4bf89969e8325f44cb4d1992fa2662649c92f1925332666489169a1f343c68c4cc399863d0267ecd0f1e813ad675a885a997732ec42d4f3999763ce2681cb6116c934063c98d009a0b1e546804f378f263cda5c0c7951e6d3bd677a8b1c9e9b3d345c04c8f9e9a2ba2684cf4d15c53bde77b8ae097033bdc5724cbb9976210a65fccbb197d3ad665d8eb49e772d3c79d4ecf969a3b3a659cb311965342e5978cb2996b2cb465a4f4595ea3d1266bcaf31e893d2e5518f4a9a472a847a54c95951232527baca87192934c65428d309ee72a0c6984d2f950234ba7b0ca7f1a5d34b653e8d2c9ebf29ec6964f3f9e7e28e2683cd07144d3cfe6838a22994f283c6534f67941a329a658ca0b19613bee5048cb0995f281c6574cab940a32ba656ca0319593d967b28caa995327fc6554d079a0e32a27b2cd0714013d4e4ed8f529ea327647a94f5593ae3d527a7c9d51ea93d5e4e98f569e7b27447ab4f69939e3da27b5c9cd1ed1374e6e98f6a9ec727247b54d079a0e3d8a6e9cd0713953d664d98f589bb726c47ac4f5b935e3d6a6ecc9ad1eb53d764d58f5c9b1326a47ae4f6f934e3dba7b8c9a51edd373e6e78f709edb26847b84d079a0e3db26e7c9a31a0f341c4c24dcd9312341e683896a9df3341c4b74c93928a324a695c9431a553d264a08d2a9a5324fc6944f47927a34a2693c93b1a4d349649c8d269ba337446924efd926a3492683cd071df9374649b8d079a0e24726ebc9211a0f341c4824ef39212341e68388ee9e8723cc683cd0711b9347668388e09a4322fc6904d1f917a347a778cef11a39346e45c8d1c9a0f341c68d4ef19a0e22ea68cc8991a313d0644b8d189a2f225468b4d159126345a76cced91a29344e4478d149a0f341c6894ed99122341e68388729973341c43b4cbf997e32e2686cd0d1971341e68388589e732174683cd0710813ad66838844997b32f475a4f779eee3ad2699cb671a653b465b48d329a031e046804f378f063402659ccb31e6d32d665a8ed0996732cc79c4cb5996a3b627a2cf451e813bd677a8ef09e8b3d147a14ef59dea3bca7a2cf451bad3bd677a8dd09e8b2be47a24ef595ee3bd27a5cf4b1e8d3d367a68f489def3bdc77c4f4b9e9637327a6cf4d1b9d3bde77b8d889e973d2c5634f4d9e9a2b1277bcef715853d2e7a58dd89e9b3d346ed4ef79dee374a7a5caa91e953d365538f4c9def) (q (ReplayFast.packedGroup 6 0x38b28b5ce050c9e430a8b8d171163645aa844d17116364222825cb1b22e2412a88ed17116364472639d171163631ca827cb1b22e2413a80dd1711636406a853d1711636429a886d10d20ee429268ed10d22e241dc58d8d1c9e9b45c47a64f3fa21a41dc79f4f65a21a41dc7b24dd7a0ee44346eb4cc99992324a7bbd0771eed407e83b901e9d6b41dc75a4cb9a0ee32e2686d0771a193bce83b910d1de5346e8868d1a9db341dc76c4cbf997e3482818d0772061341e88690771a0d3d2e8b88f4a9e8b2c6c7a24dd3a21a374a66bcb1b19ad3bd658d8ef49a4745c46914d09a2e2342277bd1711ded374683b910d1ba1461e88688e2a30b44344724cc1998223f2810d0210dd1315662a8c84a307082480751818dca421c74185b921d2443a76fd00d05521bf272fc5e71cbe17ac2c48edea2ff10cc07486e2a2fb009c3734d6b9cd61c0427984eb0dd635ac376517b9e42320a882c6e51f5644148755179888610ec3825177806208d4708513f99960dcc89f8e10a2eb443c371517385c6321a819c5171ef934b67af8d2d223240ca687cb9b190d358611a8d60998b335466583e91f353e3e0998f8f0dd933266608903199132fe83b8cbf111622246628d0ea23329dc88c8a78a2e32afc8b886f5206e2b028b8cabf0b1e2b02660ccc1221b443437186e711b603a446c510d91b610cc46c5077a0ee1b9a687d0311a1d3026604910d0de92e16213842319e545a67bf91689b7f0aac6df50ef999643ba5dfc06b00d23dfc5df8b84a2df1d147da515d825645728b6c6ff1a9a08d473b516b9e9a3d1457890c11ded45a60128201012141be41e906f107d459e37f8d4d1f6545966368c88a2c7287c0c88a209e4b3c943764b7f9c222dfc7d25161840e3f8a8afc6ff046a369a8aec0651c4d456e08b86eca2b302140478bc71722320a6dfc0e304e636fa8abcdcd1df940860308dc297f71bdc64190df036e3e82686cd0d17f640828aacb8d1c4d454e371915183123e628a7c40d0bcd453643883d510dd30667f38c171fa5305660a8c191b7545268a486eca2971bf479881f71c4545266ba8fd2a28f07dc64151459c721dec6bf4f4381b63d0a8a1c5c11c2d450609684871a7d44fe11a86f6a27b089c1198f7ea2770ae4675513982523ee289bcccb1f313f961b8842b08b1441e13891069d8f3b1c7f251358bd61ddc2f651339f5e302c7d84c5b8dca0dc470a8faf18b642aa898c6e506e20e8c7d7512f9e5e351a85dd0bb0b3544b632386c50bd5427e3758249048e427a844ca4514b23dd48608aeb1482447452a8a6314c229c40de8f73190e2a7c8359088a037291452c8a6f1ee63dd454f901b209e335c5148aef195a34247b58a9d1ee23d844c58a6b12e229546928a3f124628d4519853320f54476575911ca25728d43a18a32a253287c0cb8a20a24f3db47b1512592ce3e3c4b450899476406c5288cd714da4222891c87107a221ba846cf6b12463dc4846898aa2432b7456f911f8492091c6414c7395d631cc88ed0c1209d446e41e806f107d4466531874714c1445e6b785eaa22b183c3098c88a2273cdc1a48d00a2231ba40708dc2a21f1bdc1b990d2a21b287c2918a20a2173224702860f0c95368e30985211f753f967f287411b45336666c86fea213298c53081bf036a1c0a883c26d190d438601290e098e72a642b28a96a20301b48804e979d2e31cc6bb510581423832881c2bb1c4d440615d8e30a1ff28d40cf8a3299ff15942b18cff0de943f686f8e831f5543ee66585b921dd43e624b8fcaa1ef336437f50f59ed62a746568f61145229b451d8a5099a70eec66950f39e6e0d2c68050f19d0643a2877c3ef1c2143b66a28f34a1d7384439b80bca1d338d43908fa4a1cf3c0c70850e59c0a1922871c2070de943861038084a1bf08941188c82a1bb298c0de8a60a1b73dfc04550d999323cba86bc6eb1efe389c1608c82a1ab25d44c750d38dee15748504e8582563a12825cca914ae29c47b98cbb14a629b482550d188561b8a867cc731cc1433664e8c84a16f039407090b708b13cb66508f2ca19718343388e38a19338b43b98fd49dc7038477150c78a3e3df2862c0251b420212861c6ff0d2e354a860cadd0b922b7a85fcda11d7142f66658458a177409c67d50b98dca335402c8faf216f0dc437150b59ade35da859cdab1c3d42c63348fd4a14710e485150a5a062345468f88e3214942be53181bb14c142b60fe9080a1570e5c1d28c84a15323b476288eaa14f290452a8a711ee62a7c80d8cd715de342454e8f6114d629b45318a6114a206ec51d8c83146a069c51950a591ea346c4768d13094e20fc7bb50a3886e3222850c51b1f0d2eb61008eb89ccb1bf42c18e6499ff1bdc7d08e4b030a33fa5c2ce3b1c962e145d68702a13f320c7bf812b1c4d427609681271b7533fe035806919fe3dfa84dcb231e5e2c82688c6e5190a34441cb8e44a133022c84a8e2f0de9425e2c58e8ea12b022c38d808ea12701b40fa808aa123305c7ef508f824e336a846cd2512e1422e647901c9813287c0c58a20981f303c6044edf98b63212604cc091dbd42267b08aef153a3422676cced1c9a1bb2843c6e51d063e92842c4eb1d161bb40c08cea9b7f061c6df5083889a112c6445081830a3e7a83fcd6f0bd938967188e2520fb39ac380507b9236) (ReplayFast.packedGroup 6 0x46166608912997f32fc8c24cd3907a20fc88d8cd30dd547be09c81271f5147b621986e301d610bc37451eb8b7208ec37f51e9818e1b9420586eea1fb43f43724b8b85da2e2a8b5d16b0dfd44fe89f86e4a10b13cc8424ee19dc21b9a5ffcbff0dc5434602990d09abf357c37451c5a38a1bf26fbcdf70ddd450676f91409e873d0c3745177a2ee1b9285cc053217141de01286e6a01b403483b4be797ce1bf26dfc28b1b7d42f66f790bca1d343a437250f3a1e61b8a5d5cedb1d91477e15c8c86a13b1a5c6dd50f582c63eda8e9ca5114a6474c526518789d64782785c6fd040a3c2a737c2b51cdd347e8188d151a3e461c375899d223636247bb8f3d1a2632ac68d91b91456248c51f8d2514aa25c4538898b1ee63dc487a8cd69cdf194c6c28f169f7f3f0c39f8fbe9af7170c6bd4ee7a2523b9c37b4daf881216d42f351e58dce009407a826f1b592fc680a904ea0231bbc2349010a3c736141818e3f1aa537be23586ee9b0b3b7c6c251e78dde139c7f64b7f9dee2bc2808d01116fe1baa808c6ef040a1bf480690110496094c25e8cf123ae479c6b58d99060634f25bfd011040a1bf480682010dea1bbc37381f1177a0954125824f04a62dfc03d8f7f1bde3fac67885e50bbe102472390871f4a1ba47a18bd91f961bf480682ab0c2a3f546b391e30e023efc7978644a3c71bb434b86c09bdf1bbc10286fd201a404412582531bde1ba42618d7f1a72478c2ef86c09bdf404410286fd201a080437a86ef1bde130c7094def840a1bf410086f50c2a2dfc03d9011040a1bf480686ef0dce07c45de82550496093c12990c91faa359c8f18def19e62f8c5f8908520fa33aa5f8c16302be3dfc0708e7b0dc62fc48e484eb0dee1bb40db908705ee3fec2db840906e23c9c6d58fb096ff080437a82050dfa40348088b7f0c2a3f525bfcb7f0dde47940f882050dfa40345de82550496093c1298d671b5e12f472386e90dce39bc7f584090dca014c04790871d2603fc3768cf302a6427471f86971a7939be6b3824b04a6478c6f78e6f1c4d37be12a824b049e094c745813d025647846cd830317b23a442db8fa49b5f080437a82050dfa40348088e1296ff1bbc10286fd201a40445bf8d7f19e2475c2568d6b1bc52dfe37791e504021bd410286fd201a404412a84bd1c8e1ba45bf808f028204f46d78fdd9fba38025bfc2050dfa1bbc72384bd04021bd40f8900d177a404412a824b049e094c0418b7f060637bc30a8fd523c63fac2f286429bdf1ba437e8def0c2a3f526f7c6ef1ace38046f78feb213a10247494def9ace37bc8f04b7f840a1bf48068b7f1aa53f766b38fd496ff081437e86ef1c8e1ba4806901104aa092c127825316fe3f747ea91e31fd6177c7e54fdd8dce40346c08fdd1f96477c8d64b7f9c7e1bf437786e70106008c00d8e470dd2080437a90110496094c0828cf3024e04ac3768d9b0d2e2dfc7f591e30c2a3f525bfc6fd20220954125824f04a6179420486e51f4a2dfc04a8bab1a7a359c30a8fd497571c045d5873f0e063efc14a86150c89478e6b391e2a3cf1bf4808824b04a635fc69c8cf123ae177c8f18e90a3cb08146f986fca3c738fc36191e09be71bbc20684c51a71436686c8df2a3c31c047358d3ca3bf050407290ef08b1477637784bb09e63fb2887c6f70b66443a771cee30dcd476e4b38f8f12d143c687886e4a3b302145e3808ea33b1bac093919ca0bb417437550d18dd2335402890d11f4d475e6b382cb1afd475637290ef08b9474e525912b197545565ca91549833332c22c517fa2fe3a1a609ca9d19ad302e6058c129d2f3a5c6bb8d750cd630628e8c0991999473e3618d7ea39b34c466b8a9d23973d84697911914cd472607080e51df21b8a615c69d1911308e6118c2b08bd471e7978648a38b19ac2c28d7ea0b7416c3754c55992e320a60ccfe718323152750cea10dc9470e37180e1006200840c480611f31470637f8c890d26354a8c1c6fd23063f8a8dfc6fd040a3f8a8decb8d190546ee6388c65191146e6485890d120241c46e94bfda326116a7c9cf9317fa3ef28dbc6ff0b6e3a6a5f3cfd50ede3f5a5f4cbe917ce351a6e5c6e50812372a8dacf7f1b42021a8d9cccb0062116421886e2a3631b947088e3504663a0a8d7cfe3178a3ed26c3cd870ca63ed28d6c5b70dc9372e2db8fae9e9740645378f73153e29ac7b08a9d1e96299c7af8a9b1e9a3d145778af115d6372c77b5171953a2a6c7a59170a35721c443791231b561bb28abd07b231235127b4cf6b1ed227147b690d522ad46a665a91a795da469677a8b24a3471b8c682800d1701468641e8067107d467e68f9186a33b3dfc713519ba1ba442407d8c86a1ab246c2238918a24b3d3c7aa89c51b12449486a4cd7953e3d2c6848cd6a33328d42998a32a32f16042c48c849813316c37150218dd203848105129a25230243714cd795de335a8cac8ed214623aa85ac7010d2e42d28c9c42f0856464678c8fd89e270074789518f8dd210ac1d18fa8a31b163c2c58e22a31716dc20485e6a0eb259c4b4907508f21bb28c4c91b12323486223811d0dd9432686486fca0072e446755029a052400a649cd4d1b75429676f829f1f95397e37584e70dd9344627384eb0dd60ad43804dd59baa1b948558d110b623eba899cfb12266397a83bcd81059e)))) (q (q (ReplayFast.packedGroup 6 0x380a901c6fd040e480a909cdb507de3e8a846c6ed138643548464faf8dca16d47d74d359a6a1bba90dc2ef1ced2e1630a86f51ab210ac65286e31cf600846ce4eff99960dc481fd03f22a548568f48bf38ac2179a6f3c58b0de941f63758db70e7e3802716cb8d1c3d3a066858fa49a6b34d414f86fd09863a04716907d0c2a1bd283ec6e720fa1bac155813f1a6a0a7c37e84c31d0235fc6b38de71a3e33ac73d8ca5020637bc5f98c6f0286051490a8d5908b2332c89f83770dc63bfc7cc52159a6a0a7c0a286fd09863a043738de7027e41f46bf8d671a3e33ac37582ab1cf6329469b8def242a332c5c28458a42b1b946f3813f1a6a0a7c37e84c31d0235fc6b3907d1a3e1bac7138bf3055a051470882271efd379e14f86fd09863a040a18de7242a1bd26f3c29f0dfa130c7408d350c2a38b25f9cd35053e1bf42618e811afe359c806907d027e050c5f98e591c4e01f47ec4e81853e051474086fd0986162c37a8de723d237e2740c29f0b221bf28a2d1450df941f683e86f5053e1bf42618d350b16384a83ed07d1d020a7c37e84c324361b9c20692131bde347c20491f709ce33c26f3cde7242d484e37e84c3028605149099216a43741f414f86fd0986050c0a28d391bde1b9c6a49214a0fb0a7c37e84c323d237da90ac6e7201a48528decbd5179246f2740c29f0dfa130c74091e91bed39668f48def1a712fce2618bf31cb241f2740c29f0dfa130c69a8e810dea162c7094e81853e1bf42618e811a3e051490d9217081a11a46b58514a4370a7c37e84c30286484a90ac0251fb1484e37e8de70e3640347ec4e8186020a7c37e84c3055a051469a8e81242642647bf86eb1e0e3fb490a86f5242e0204685921988123e9290bc085004a1b9a90ac6fd0986162c7095213a08a2f647f684091f4948460458e271bce475a740c29f0dfa130c2068fed208e3c1c375813f055634d43738e7b1d0233aa907ce831f35483637e866d1afd39ae0c08e6b0dd613f43804ec5803a02128d9cccb236635d422e4e59a3d2130c72c8bf30dda13f40c086eaa3ff47fc7624d1f9bde35ac6784ca7874600743714bf3a3d23fb25facbf517e63f02660c99d197e23e4660890f125a3d244bc89931bb23d3c6648f411bb63bec6538a2d206234548cf88f5121624a47a38975131e362479e8cab145629148098f771a26374c6e78d2512e2262c7b88f6b195a28a45208a5b1eea347a905c5b31d35482625e900aa40f36b40ab808ea2eb007401291749f5f0ddc7d75175a2ea1bd2902c4c31dd5480e37e82751c4547ae0128088a1171c046818cbd21153c0637481271dda31347804db59b6a47ac37252018b6e3a3a8ffcca5214545268a4862f1d6547f61bb8dea9cbf04bc0948e5e9e073c1c7d94c1f983e1c127d6d1350daa1c025fbcff717ee387a61ccedf08121bba66ccecb190d410e526912b149536ee6dd86ec9e5731b43234bb9844a08c45dc4eb788d230626fac2bb03e63eda76fcedf08d21bba76fcedf0926125c8fc8df51d6e1bdc3728c190dfa3cac8f4904321d23844112823119b21c043ad86ef19e210346b58d0b187240ec7db8ea721be02043768b9509ce389a66cc6e523d2306470891eb046208948748cd90dda3a9c7d68d0b207630e66ae90770de93eb620686eea087014c3724d918dfe16ac34a8e9a9e571b9437b91e9046a1bbc0298e1108d2306275bceb70ddd3e362b186429d6f1b9c75b8f8d23f21bf413a8f2b0de93ade76f91f91d6e1bd47c68f2b8ac63c7275bc6fd040e3f8a7c6c6ef08d2125c60c86ef1b023b7c8fc86fd1f6a46bc7c68df50dee47a42498ea70dda3444678509d98323842753c6e51d4e437c118804f21e13e3620486ee9e173c2c3754df5892e37d43718ef908d21bba5dcce8319061bb404c8dbb8d2e13ac6dd4df58926121c24b8df50dde47a4204840d177238d47c68e109773332c23484589f1b2f4c7e18f8d17720212749d0871d2642743764f8d9f86342a8fcc499092e124c76f86530dfe1bbc8fc840d23d2102437280531f1a1bdc75b8d931e561b940298e350466089c68586e7003a3ab41b986e29f1b1b9437f82351f1a384275bc6530dde1bfc8f484971d6e0c148314ead804a3ab437a4eb79d6e3b7c32986ef23f2103420486e500a61b9c8f48d490dfe103c2028499092e124c6d38d9123d608cc2348cf11e0e410c3758f7f011e42548be8fc30dea3eb43718d611d5a146c2f78c011f2e2ffc61c87049d6f194c37791e90dfe125c24984090dca014c1168f8d1c21411617282ef20893e363778f8d0a0e3062756d17d003a3ab475b51f9a3f21b9a6c8c6e50ca61bfc1138fa517b236428fcc6ef081247a48fc87010ca61bfc37280530dde125c2498edf08d233c4745815101c21b8c89f8458a3f700748fd51f98dde103420491e908d247e285fc053212a2e4485f51f98ca61bfc37280530eba1bbc24b849319e235ac8fc8f03046a337437b51fb9d5a3ca2781cf031c2147e632986ff0cae125c30a860d0dce1bd482991f78dca3ae40fe802500a6476484a86ed1e423a0c85f8b911c3d47d60fe805f045e420289fc371227d47ce3208d72a3e318543214d0b811e47648de51739e0646c27e1c01d0dcd3fc67f88fc3057e45ca80dcee720353a5e74b86ec99ff158467f4ef59dea342a660ccc11229) (q (ReplayFast.packedGroup 6 0x4a244c58f711eae32ac93e8a4514b23dac6569287148229545388f7324ee33247ac8f67202e3dd477e8f6d1ec6412c65491d314da3d8493c8d0915de3bd45768ef7250a34b465d8f3f146a28cc0d28f40a54329449284ba78dda3a0c5d3529f9c06323a94eca5b219b32a452b91d314e24332682cd050dc5433664a91cc974f3c945d38ff4a47b21bc926923d219946a657791a897432e845d18ec8a5373d7c942501b9e7a406c94cccab24f9420e48d90831231493e37a8a4b1dca493a94bc6530dfa0ad46c3524d90e24744437524f94aa493a5cec9030dce248c692928913163d748948f3d1ed632ac656927d250e2e72825d04b1952410c52b924ca52b1bfc2d98fca9e83246c48c811b1e814a4e6929288a5233ddc689528f97aa2f648f0528d856a388a945ccad250d3d0608a870299af024c71a5019a4ea243c9418f4924fe407c68a919f11ea242c4948f472502265468c8dd91eb23d9c52686f50dda27148368f4f1eee3bec689927b1ba6405c6e790191a4a4a244c88d891e7a32ac93e8a451c0629649438a6f195a3dcc7b58cd71ee249e44c68f611dfa29ac6e68a55123228fc08d8eae9983373477e52439b02190a7e7c45f099a3f3a83acca914ae474c53591cb14ce49e47af91719a124a145778ef715da2cac77a51f3a3e6321262bc5a90bde315c74c4ee79dce45c2917d22f20ea490c7738cc0a11b41d484651d39dce474a8cfd243233d2fc69178bf099af48bc66b4f4ba45e3d2a7b4d0751ed142269179088a0973b9c917904aa23b48bc88e504fa45e413a80dd075245e406a853d22f214d4436921910c9a3b490c773922f1a393cfe83a92431dce3cfa7b2d07524863d926ebd2431bad3bce9218ef29db3490c76c4d13a486344a7a9cee71ea532ee7738cba9a0f41d49218d0699533b9c6544d23a45e348a7b3cee71ecd374692190751ba13bf683a8efc9993332483a8f409a3341d46648d18a51341d44b852879dce28a2942d22f153546168c2892a997f32fc47d5283a30a24b2940d07512e949fe83a8978a4fb3b9c515527b9dce28b293cd22f153949de9178a9ea4eb32fc47c52739b0a0a7c7e752719656422a937ca350a6e28ca936ca5514764936538924ca0071bac14d829d20ba39ec8018c82a4d703740738c86a4cf07ec933516fa2de3c5a91ec87120da48f2934cb2b191d499e0c68db2a4cb10346fb4e798c8e39e432152638c1e1bd273ccc6d1cf149866c08cdca417482c37f4b9d948a404c7014b9b97362e74764525f8dc6063c0738f989e1f013478752418dd2194c25c9240a4bb10c42128c889bbb377437f4e03a45e29145208a5b14de3dcc64a8cd7209e2a748218e02a4b747a42068d0b21d1496609392578dd2014c6795255824e2df2929cbc51796359c37e805323d6022437a8d6b0b163f5267eccfd19d5384e2c58e1297a3014c376812719d6389c8ce8f2717a202747cd525195d643048e64ea7a3d210346718ea6a49f28ec926ca51239b48bc8e64d2da06a34b2925ccbf248641d4773922f11f2243c4938f4712ea263c6c4901f1a2a467c47a890b124634944b8898b1ee23d5c6558a2b0dda27148368f6b1eee32b46898a291ba629046e68a551dfa29c47b68c951ec632a452891cd94da4732924c6e500c2421a697c6ed012e387a758cccb06e63a9c37b4d1b997e33248c290751dce48bc4958f4912f2264c68c8f511ece240c47d890f124e3d1c4ba898f1eb63d3c77d8a2d202e346c48589231a4a25c44c58f5d1e7a32ac5158a4514b21b9c8948f6b195a28a45208a5514e232547588a3b223229446975129a0ea44a2666ccb91eee3404438886f23562e4c66686e49d6332fc8c28cc9245e3b9c83a8f4112563d244bc89931ea23d9c80a890311f6243c4938f4712ea263c7ad8f4f1df628b45218a591eea1b9c68d890b124634944b8898b1eba3cf46558a2b147e29545388f7319ae2a747b08a6d14a228ec5148cad1ed644a67b88f6f13363bf48388dd31b99476e6ba853122f133268c289311991461665f8903230941d683a91db0dd13b9e77386f522523ac437b4e0799aa01447035247885a195c7d34cf58b8a33d2922c1cb039e1c0a65fccbf248722d48f488b2a2c7407c68a8d17111241b47bb4eb19d62458c371524188e23f32682cd05001e2e0291fcadd1af62b7a91ec3d90dd948ee4988f46a257291452c8a5b149644ac51f51a79a123bdc57791a6a4730acc69e52378cb610d46d14c3b987645e2897d12f0e01304e144845906e61bda697ca6b14ce34c46978c12a46b148437152339b024392780c6ed0dd23a1c7808c4d1d063ccc17b8e1ea4630dc4614c43108b130be6178c2908bd45c69179170984b1164612845ca2e332a454f8a5723a629ac5338f611ebe45c2917ca990aca2a5a916d047245704747644d459e6a045c6a2522184ea4882914c55d0de9489e6c2829f1f9548961448c86a1f347b487c8dc2a4471bac5318a6121ba06d40df8c871d5241a2910c5630de9487e6b38d810cee3ed2906c6fd097a483290ec6eb1efe4172840c1fd04624202635cc6b0ec6414a635c45d08b231ac6ba4bad818a2eb25fecdef08ae114c5fe4d6b8c2a1bd401286e6a42f11a437751f5855a47d26b6cccb06e235b470851f78dd201648884e0394763d8452b8a6a9bcb163c6f24d859b0a) (ReplayFast.packedGroup 6 0x222c3718d150ece3bbc8cf845908be1bdc1a6836d06d230cc11a8f371972344c63b83ab073648fc3b38aeb0dea158c2348a4b23223b448f48d3b13f6124424784c31302368c37e8b4b06722cac72486430e0231b427584f9222e33d483d89c51dca15fc68d8d8d16b6422a885c6f50ac611a48c886e722164b6463bccd51cf2332c1f58e10a217158c734846923224ae43738cd523d234ec24484c308b2117c37e8c0306721d649568e490c861c0431786d518f6184c27584f922163cd46a885e918ee1bb461780891f6e3b2c29e853900de058c0ad8c8b1b5a3b2471b82ed06da49ac3715191a3221bbc8f484691fd63f3c95c91910dde140c73489fb0922260448186e7096e1bac8389275121e4a0c42b911b203e123c7e583ed111634548cf88f5121624a4695927f132633244ce8dd91eb23d9c062929514f231146a98c530dfe38fc26186fd180e081c66a8025011201ac13a8b4b09122bac05f80c323d22d64768893108b2117c7a384d318fe4bac94086ed138a2b7c4c7906d1e9e36247bb8efb1e7a344c93d8cab1ba649f46e78a451a4a404c944898b1ee23da465692871482296c7ba8b2b21764ba4526900906a20d3479b8dd71dfa3db47b1904b21161b3476a901d191e3bcc5c39078a0131b8c8048ce10766191c66186c719f54ba62b192e8a17738fc37e820718820e6c3718ce10bd23c74323853f0d8e42ec2cc4d718dfa1b9c13a8207004a35c46f6816302ae3edc5f18e7b1a423b22603d2b923221bbc8f484691fd639a47e784c30dce03144fd84911302240c25b86eb20e249d4487928310ae446c80f848f1f960fb44458d15233e23d448589291a5649fc4c98cc9133a37647ac8f671aa6314c37f8e3f252a1bd42b18a4b169612245758b591da224c422c845f1e8e300c61984d318fe4a0437689c5131e41b47a78d891eee3bec79e8d1324f632ac6e9901724fa373c8958d252512262c7b88f6b195a4a1c52092e9073630345c08dd71dfa4bac56f8f6d1ec62cac72490cd21161b2467d8b990d5e301c8144ee19bda3f647708d2102ae3b22975cc7f09a630cc61086cb17314ba663f84d31866385c2f48cf518422e627e7d19123d237e2973cb4b0dfa3b44595908b0eb61b5c7db8d810c95306e35986cb226946468c88c1a9983344c660907498371bfc37e86531f9616cc37b83ed1b6a335437792cf1c21384e70986fca3231bbc8c883ed0dfe16cc37b8db519aa4b3c708511588d23c746689114a32346442478fcaa32346447e583ed1b6a1bbc66a92950dee3844967c031259e3ada8c8ccd525721b9c87086f50ac61bbc24a919108d237e467883e3183639a49738f1d0c1e3f3c23492e49f9f361492186ff0ca61c043ad8fb71bca191c61b833d092a126474d85ef1c7e31e462c8fcf173313fc67d90270a014b9e678849519aa4ae487086f525ca3a6c3638e48a5cb36d460c8e10a3231bbc66a92b90dce438437a91911bde34e467883e309e61c043ad92e50ac63ce478e8d530c8e36d43078c791c22356475b52e599aa4ae487086f50dfe194c24a8d851bde33c427386ed1a720f8c66a90bd1aba3edc9688e34a3231bfc8c8865325c9464666a92b90dce438437a84691e72357466f8db523223adc70852e599aa4ae437390e10dea125497287010eb64b9c64b839b07321b8c762801d1c3a0b4c0ff81f71bda3f646418b9901ce11a46678cb71c9233c47978e691f814b9e97287010eb60cf437f865b188e12546c28cd525721b9c87086f525ce13c427784e70dda158c37f92b919aa11a46fc8f1d1c92357473c845f07c6103c3078c7718f63edc6658c03191237949688c2f242617bc74d8c3d1c7e31643828c8519f60ef462786b1191640bc1b09008a5cf11a467852e589e611a467852e3a12a019486252a19b9e3494944898b1ee23d5c7b48cab25414b8604582c91c4d4b7e37784f3096e3fb296ec117190d378e6f1873d1c014b6e0b18088a2f735bc6c69134a0ff36d486f8c9720fd40e615d9038a5af0f8c96b4d619ac245ea96cd2b919aa36d411a822704663dfc8ba808ea2f736d411685ee9e33335478c8c97073245ea78cd2b919aa33d41f190871e4236d47bf85ef011e3c646b74e3d8dfa4b4471e8e82a5af0e641d483ed1ade44d296ace11210e46cc376509d846a4272969c5b30d812e3684a8b8d21894b460fb81ff1d05342e762801d03fe342a8c8c6e723da1d9c8c852cf8ece1b8a67accf50bd14b368908c97247d4b2e6898cc0a5931bb40bf92a2a58f04ac83e52c5853a064c0ff8f9ea5873bf47b64f1987563c62660cf631ba633047b652c1a33e4afe68a8d171116448c7bb52bd9ec249e295dcd131ba54ae63b5929ea56f008467052b5a0f2323a5d5cbab0dd94ace30a85631e39499693286eea4731c041739238a563404c5ee4e9f9c0a3a7a957cbd522aa320a956d22124854aae7da8bbd1c454776377840d23b94a7e94f86eea553363c3ac8e76a53f10346fc4bdd94f21bdc5ee90dd21364a7a7e7cfcf0cb6414a953cdbd0ddd4a9657692851ded4a8e3768ef51e494a766e68cad1dfa4a1c7b68a411ec64a725cacb951c013bd609b8c82a54349f46568a3f250e295451d8a7125413bce93a890f2506407c68a919f11ea242c4948d2b24fe264c6ec923b2502263c6c48f551df649ec7798dd71a4e))) (q (q (ReplayFast.packedGroup 6 0x3d1c8928efb24f64a044c78cc91eb23d9c86b9121176642bc6668f251a2643545ce89c31d2a3a0c6658f8aa09726744c189310dd641c493a890f25063d2493f89931bb21ba488d901f1a2a467c47a890b12523d1c8928efb24f64a044c78d8919923d647b38cd51e863b446e18eed22223ff474291ed01c61bb44e1908d0dc63a2c79e8cad195e3bbc3808ed5250e49f437b8a792136290452291f514b6404c8908f7516561b8c7778a7921aa11a44988aeb16921bf49598a4d08b2117c52a834d09a229c479b88711ee63d9479f8d0724ee474c8258d2d14da472c647928524f23cec7a68ef723523b3a7b0c6fd202a47a46fb84bd0dd611a46f986e725721ba466a8de50b16160434086f523d63d84445904f055a3dfc64f90ab2386337437b504f88d21ba485b8dc29ec31bf480a91e91bee12f43758de519aa1b9c95c86e908d237cc2c586f523d601b40328a4d0d0227ec4c18931120641c493a890f25063d2493f8993199226746ec8f591ece215c88d901f1e863fac5758ed1169234548cf88f5121624a47a39281224a263c77d8d8924f6405c7b0830d05560ab45ad8f7f249a3ddc6898dd31b9e3494944898b1ee23d5c7b48cab195a49f4943904f19e647947458c870e023b54890901d165633745ee504f861a2d6c17c82ad055639a48f680e102761b8c7928eef09d61bdc53c87011daa42bc84d9121203a413c9344f61a02a27ec95c89831262240c37386fd23d237dc25e86eb20e249d448792831e9249fc4c98cc9133a37647ac8f670b16293437484691be6215c88d901f1a2a467c47a890b12523d1c8928efb24f6405c940898f1b12379466a86f523d601b40328f431fd62bac7688b491b863bb48888ffd23da038c37689c3211a1b8c7458eef21aa3cf46568caf0e023b5437b8a79250e49f484d91f5148229145958f7f249a448452d8a55193e42bc5388a6b232e413c7b98f61181a323c93b92791e6e3cec6848f651e7e341c7678aef23a634b465a92a52349419e38090671cfe447c82c504da09a1b8a82ccf2f1f81492637e8d6702b236747ea51e7897a479a80accd50dce4ae437486fd1a922bac7688b491306332448184691e320fac1f083ed07c621c42f685e7212e40c42b086f5149a1bdc53c8dbf23860e5c1d2839d247e35bc42b87011daa1d744fd8da51fd62cac25e8e690dd6267488d90711e864b8c7bb92752136327c8578d17121e42ac8cf9283189e23d451a890b125234ac93f89931bb23d647b3901512623d1c9409125131e3bec6c4927b1d2a270c8468f3d195a32bc943927d1c06323c80e8b5b061a42dc6e14e958dd20274093817d19e6387c22391ed08c13c6637e8f19098a4a7a78cccd525721bf423486e70dd2352478c86e3003a47dc070917723b2361418582ad19e61bdc74a92490dda309482c8d37097a1bac93092069e33335495c86fd0dce44fc63986ed1e321bdc8748b8d1d761bd25c6c6fd19aa1b9c95c86e9227e3c6437b8235004a3ae45c68bd724be1bac86c8d5f19e6481c18481a903563e7286cc46923da116292fc4690dfa12f48054f1988d237ac82c925d0c1a3372639d13f0dfa3c8463986f721d22e3437a8ebba5661bf2639c6e91a9237ac2b091ed209a357c67982ad22b14136012917d1ad6413437a5051938a1bb483690311a2a467c65f890f124e3d1c940898f11ea242c4918d252512262c7ae8f3d195649f466491851e9249fc4c98f511ece3d6c7a78efb24f6405c8608aeb1ee2492c7b58cd3195a41446395291a522374a72dc9030dce1bac8389275121e4a0c4948d2b24fe346491d9281132a3d447b3899d1bb23d3c77d927b131e362479e8cab24fa29148098dcf1a4a4a244c58f711ed632b49438a411c06296c8668a6314c23d8c0df81b51eda396c77e8dcd12323d040b7806b1b6d4b3e491929313152e1637784c31a714b0e9618f62a03742bc80d4cc58dde130c6784c73a50e31ca95cd2b90ddd464673f86f698af315c37b510b9c6a38441138b8ca573335495c910b0dce464466290e10dfa130c2348cf0998b47a42348feaa323464466a8cc50dfa130c5c285610dee08d49678ebb1c220f8c6fc4ebb898647a46fc4b85998a1bf488591910dce130c95c802519aa11a469d8b8509e613ac37586ed25c63aec8ec8d49175e3c625c2d2b9098611a469d8e69004a3354380875d1b4a190c3238e790c22332c5c286eb09ce1bb489f8e351e4246c492f80971b4202345e58bc921b23f025c2ce791996190c308860d2572009466a91d91b4647b43b3925f1709331695c86e7221600948c88cd5067243843ac820704ea1c048f491eb09e613ac37586ed00da33142b08ce10dee1b8c11a92cf215a0e8c9074cc586721c0427586ed0eb20cfc66a84691bf2191c73c84890daa17ac6da8cc51d06445e93390810dc63bbc37b510ba2161bba96bd1e91fd931de2b18ca717ce1c02885d10b08d231dc37e84c319e131de37a919108d2158c63b8ca70e024b5c88592b90dce33543ac92ad1c92190c6788feb0c5e1854309848923d240ec6d1ce7920a6332c8d886eca21711a437a91910ac631dc653870109e6442c3754be78ac61bf430a858b0c9a1b3c5f350f5a1ea0222653c339194d31de19f8ca78c86185437e510ba572215c88d901f12621bd42b1846923221b9c8858ca7003a) (ReplayFast.packedGroup 6 0x36c45be911123da3a2c37184691dde47147f586f723d24272605c60f0c8933de95c8cd519ee36147768cf71cca19fc95c8c530e021bb427586ff0d2e302c62386e919aa45046dd83e1200e40bc26584c7095242d267bd2b90dce399462987010dd2335467b86ed1dda362c16282a7054a47b48008c458dfe11a479c845921f647a47f55001824e39a427990851766467417b8e7a99ef314c861870098a71bd473292b919aa0ce42b1846925663c74724860f0c263c241f58c531b0a311c67b8667205e40046358eed0dd9314e37f84691e120fac66586e90dce33546a98d7d1e7238fc62986c918f21bdc6da8c451912409c7f591e91d4e3e8c3768d7520a6327c61386e31fde02846855027894a131c26584c9205e409c8008cb119f5429e53c8f752136323c37b9121214d2e7668a919e9f1b158c7c18c751f7a1d7c7ca5265a15e380a658c5031961399637e8e65098a4992658c4d3193d3d4e0718f331cf60afc67550ab95ba2b7c91f8329064a326c84f52bfa03e4afa80ad1ed08b13996732911b10ae407c95c86e90dce33547a190150dfe240c8389275121e4a0c37e8ed116b22d244c18cc9165611a44988f4924fe264c8558d850c9e37147768e85222247b407191c9216e1bb44e186e308b2117c66891570dee29e44458d751ea20d3483989271a2a328c3068d431e6e3d1c8cf8f330e023b5465c928111ea437480e8d13131e242c6478f5b12463d3c6928f532512262c8948f5d1eae32c493d8f8d175a4204575912113f62e727c6cf8d0de942ae80a90ab1afa1bda855d0150dfe1bf46a98e3f1e720fb42348cd50dce4ae473286e925661bd48e18c9f21561bb476381270e0233cc6a191ed25ca47a47f58e690d8e3b246bd86489d8f1bd401286e91e861bb4093817f19e634bc70f8ec923da0274049809b022a04749728da11e663bc40618ec6a15736d423484d31fd647a42ed8e111e3a18348d94c9f88ba0d3c22f4cff8aca33fc7d091eb17ae368284cc6fd097a057427392d721313f0688f8fc09ccb11a437e8df31cca1bf480a86eb097a11a43738cd51a7635247eecf391aa636d48778c2508ba31fc69b4e6599aa1b9c95c86e90dfa405437f84690dd612f469d8dc519b63c668e486f723da4acc75b86f5216e384411290be978b298470152c3a58643325d9ce6909d63c9467e8bb300da03fc8ce8bc50111493e37a89c324ea243c94186ed21aa249c695927f132637647a78efb24f6407c68a919f11ea242c4918d292502263c6c48f3d195649f48958cc91bb63d9c5259017211a32b49438a41219a29547b18a711eda325477e8dcd1ba6344c7bb887110de0f5c1e9924e99df36848f55015a5721ba480a833b0e0203142348cef1d163c648e2c3e31fd533be37e8cef098a12f437592b90dd233543739015018a471437a861506761c047fe8cf31b0a0ab40708e650dc63f747bf8c9f21563c627eec08b011e379407f8fdc99df1bf48e286f50c2a405419d870125721ba466a8cef0b2a3c8c6728ffd0dd6049c82b86ec99df471437a901506761c0495c86e90dce33540628cef1d1611a46784cef8dd20cec38086fd1ffa33cc6c28e2f228a02146b3866d08d203fc375908519dd471680a833b0e021bf495c86e90dce2eb426291c51f1e3a2c90681270dda415e2349056a41b1bf426287010dd6483482d866d188e0f0c1e28ea31fae35cc3208fe8a38b1bf480a86e725721ba45d684c506761c0466a8ffd1b0a0ab48e2920d19e603843718ee9193e03148b4520d8e021bf426291c50dd6483433684f3078e310c71c8c0f23e63fa2929c6ed1c3e3c9404e92532339412e376817f1c3e34bc04e90d69af7184479a504f9e422edc8da50a797ba429c64351259e4243127b0d24d1eed405680a91e925721ba437e86e719aa11a46fb8feb097a39a43758f431ec2386c89283ed015e413c84b92150bda179c6c2830905561bd437b8565004a470c7d08397074a35bc6bd904b027649248f28bf4a0971ba485b8cf297eb2fd464351258dfa40548f48f6125721ba43738cd51bee12f43758f4308d23fac7348df315d6449437a85630c2a17a48258d8505560ab417c8e951faa33cc6b386d302561c0488f90590c89412e2b184690dd23ff47458ca70e01449680a89fb0dfa47a46fb84bd133a4ae44c1893112061b9c375907124ea243c9418f4924fe264c6ec86e908d237cc42b911b203e222c68a919f11ea242c4948f47224a3bec93d9281131e36247b08cc91eb23d9c66a8f431fd639a45758ed1169200948258d85061a0aac15682f916b63a5467991e51d16049c0959249190e1c0476a89c3211a448480e8f3d195a32bc5959067250e49f452292b09d2b0be437482ad1b0a1bf48f48e1b1bee12f437584691fd639a442b80c30dce27ec8f680e102761b8c77786f714f23a542758e1f1e4a02a49298bd09d2b0c345ad82f90dd20ab4155899d130624c448186e70dd641c493a890f25063d2493f89931bb2446c80f888b1a2a467c47a890b12523d1c8928efb24f64a044c78cc91eb23d9c7a18ed116921c0476a909b203a2cac6478e95176a34bc0328ccd21aa36dc7138d1301e20c949118add173a270c22c8ccb19193a564ce89831262240c37386eb20e249d448792831e9249fc4c98dd90dd2446c80f888b1a2a467c47a890b1252)) (q (ReplayFast.packedGroup 6 0x3694029913f08b2309422e91ed08561b9c6398d5f1a921bb46c284451a6d494e37686eb024e494a648c6ff0dde1ba4662842b248e39a47d38c911dde361437b82351b1e0a2c144845f099a1bb46a28baa9f871b8c7e180610dfa1bbc817917709861b9c070801d204237141868d7d0dee00c48a992b30de945de69c86fd1b4a34ec3718fc300c21c048bb8edf1fba361463b4fdd9fba3ce263bcc770dc53b7e37e8edf1f023f762ec8fdca05f1b8c7e1806116921bf47688ed50e0227ec37789310dfe2d6c19d875d203a2cac575902f098a130c25e88570dce240c4c186eb133a00748fb80e11992446c8388f4324ae361415582ad24ea049c095890f0dda270c94190d5257e376c7a48927233e3d9c93f8f4711ea264c940890b1bb2263c8468f4f1b1232b477d8f3d250e49ec655927d148a404c9648cdd0d0236746b6924902a647a483352c9948a290452d86f7214e470c525502f8e021bfc3718fc322ee1bf263bd0210dcd329e2b18ca6a2ef01846f98d3b1b4a45dc37b8e7f0ac233743738ca70c1a184437a8f091996442a7e1c6ef0dfa1ba46628e69098634ec69c86e30e0237cc0288fc318ee1ba495c86fd0ca63f347d38e1320021bd481786ed1db6387c04e92c90dd649042558d7f1c7217648cb860d0d821a6c6ac502f899a133c22e90fb0d8131de37e86ef0dd2130c3718df300a2369469d8cc50dfe45dc37b85610dce31dc73c86f51996442a863c5af218d401e20485b706e20fe2725c6f7236649746448e4b0a523eea8a0c60d0c222f3e92e905297e310946684c7598ea1b9a7c6cf8d0de931d659592b319ba192464786f5149a1bdc53c8c75175a425475c92e303fa28d45758065215e44845f8529d9bca3c4a841c6ed1386420c7b5929ca1df3ce469d84591b6a43ba8d0d1851e9249fc4c98cc91bb23d647b3927520da40c44458d15233e23d448889271e8e4a044c78d891e7a32ac93e8a452026242c4918d252512262c7b88f6b195a4a1c5208a5b219a3d8c7b68efd1b9a374c6898f77107a20fc8d080711d06320c7cd8225179d4b2e7bb92caa00338fc17e8d52988f019409b92e099a7495437452299bca081c91485eea587344c6568dd3250e373452092c2978b47d437a50d78dd21bac093817f24aa389c675915d054e3c9c17990d699af02fc66b4bcf94ee2f3c5e25195a5ca3f2a964c08503ea07f4964510d9ee634c488c8a6aa2a3007c8a84bcd979a2f547d24f618bb63faa5f9c5b317e545768ae86eaa47b1bac8748e1122aa437c118822503ee436a95cd2b90ddd45368a6923ca4a3270c93a890f25061bb486a89271a5649fc4c98dd91e9e3bec93d92bf233e23d448589231a524a044c78d891e7a32ac93e8a4514b233246ed8f67202e4304575908d195a4a1c52090cd14aa3d8c5388f6d192a494477e8a511b9a28ec6e990ff1ec2344a80ac6970d8135b66c08d6b240d32c680c908aa38b328484d4f1199e21db47f54c53a45639ea95cd2b907924a7a732d2cd17b94ae695c86e71cca335462986eb1e220ce43ac8db10e02408427986e308d247146584eaf822a046c75792a0996347b438084f308d23bbc7f586f723d2427267bc4691fd611648f4913ea2131bdc53c91091c053c4673286e719aa3c4467b90e123d237e267bc6ff1e221bd467b8cb10e02314c37584f308d233c2658d2b90dd21b9c7328cd50eb611a42b192b31bf234ec3218e49255a0f8c6584cf798a61bac37684e725721ba47328cd521f13c4662986eb0ee21b9c7328cd51e2243848f484691fd53c4637f8c530dd612f43b88f1119ee1c0437392b90dd2399437a8d6d21822bac525906d206227ec4988b4b1336215c4c1890319aa11a480a85631fd647146c889c523d2222c8868d151216467c65f890f250624a47a48f4724fe4a044c9898f1bb236247a78f3d1df632ac93d927d225633244e28ddb1ece24c48369031111634548cf8cbf121e4a0c7a4927f132637647a78efb24f6405c23487011da22d645958e491e3a422c317862b0c263c2483d91951996492c7088e3517a6334a6b6c205018a355c23486e31c92419477784590dee08ac6b64cf7a5721ba43738e6519aa1d6c23492ad1fd647148f490e10dea158c7248f1d1963183c3098f09199643ec71a90a525a23eda788cc530dd61dc495c86e90dce399466a86ed1e2243e437a90e1040e47a46584f118dda314c37587712572399466a8701202b1bfc34b86e908d23fac87b8d5523d243ec80a8dc2a1f31bfc23485631fd6392478e91e90c1e184c784905321f6429487c4c9fa1c21bd2629cc531cca1b9c66a8c9f21c247a46fc4c9f9cca314c95c86e90dce335437a85631bf211a478e864723d20f8c956860f0c26338c7848c9f0dda362c7588f10993f4ae43738cd51aea414c64f91ed0dc63b1400e82cd240e45fa629d2b90dd21b9c7328cd518a643848f48cf706721d643808b7d08d23a2c7f54cf799aa4ae437486e71cca314c10391eb00ca01b487091e919ee049c6c58b7d23da038c6c282c5054e320c623870120023112623d2b90dd2049c658817f05e63c9267bc6e71cca314c66a820721c247a43768cb10e0213ac2348fea99633994373827525721ba43ad84691fd632c46c2867f1f6d32c694a8d530dee32c48e14c53a5721ba43738e6519aa314c3808cf70eb2) (ReplayFast.packedGroup 6 0x475426084c3096e215c5a586eb133a407488d9071203e49d468a890f233e4a0c47a8f49121649fc49489931e8e37649408f59131e3d9c6c48f551df649ec63d906d02fe3ddc6898dd31b9e3494944898b1ee23d5c7b48cab195a49f49438a4520263b84215845f08b23ea48b28c0318fe30b47268e3119f603b407980f100da01a4357902b2212465402a8e0d259a42bc7018c8f238a41ca884cc7f0dd605fc8f480c31fd630cc975844f15be046c88492b49dc327ec4c0893112061b9c375907124ea243c9418f4924fe264c664899d1bb23d647b38a4520264ab437b86e300a200740188e1123d23fac26c8ee123da2f766d680f517b93b8637386e3003a1bac0bf86e908be3ea47268e3101ea3b8407e8bdc98f7260437489310dda270c846869d1e7a32b4655928724fa2914809916523da3564651842b17bb1bdc37386e300a200740188de11b5a3e645d28193032a4b345ee8c86a2cb117c26d8fa8a3ab36d43748d391a763e9c2ed90d11cf211548ea506b9302332437487011a8a0ce437f86ef16560cf45758b590eb63b4476a89fb12624ae46c2865d0ca6196c5a5901d20d610ac7f28ef908be222c37b8a7922ca130425b88570dce240c375899d255a446c83890391f6e407c93a820703fe345448786f514964b34926919f250639242b18f7711ea3d2463d8f1d1a26242c93f911518da374c49489930dda271483d8f351b9e37347a38f511bb205fc7418d251dfa4a047b38f4f25123db44c68f6f131e3bec7b18f5d1eae3dac93d8cab195a405c93e9287148244ac52a924b14e244346479277164241d419190af1dea3fca8b2c6ef08be3b5c61686e7255a3edc10386f51c92158c63d91651e3941ae5ac8ed11daa1bfc37486531696407432d865d1b0a260466486ef15d61c044fd89310dc641ac260848b096e215c373890308be1bac4ce92ad223641c47db9039203e49d46f2820703fe493448786f514964b347bb92831c92158c68b8f4918f63c748c5919f24fe4454636888b11ea264c4e2907b1912242c7a88dd9124e30bc91d89231ece3d3c5c092811a4a3bec79f8dd11eca263c944927b131a3dbc6c490171eae3dac6558cad24fa4a1c520912b1a0e295492591d314e2443453691cb1a5a49dc93c9170a0d72d647688ed50dfe1ba43298b4b203a196c3778b2b15d61c0494f8d391a76103c2048051111641ac37390e11d8a1bd42b18e7919964b4471a506b90ae33c44c086e913f61bbc49886ed201613a4375899d22363a7421186e7120641cc8708ec5003a41c4647924f03fe399c8904e9d9d3a117a6a2c7010dde1bf46a284c3097a1b9c37486eb00a641ac8ab90011f86049c0bf8eed24ae3d4c18691ed1aa6117c26e922a9f871bbc8358fc30dda2fc48ab86fd1a8a130c37480530dce2d247688ed50e02427c80e8b59061e0c44186920523da472422f8cf7088a134c8a086c11e3a19242b285d7219e392a84fc9fb13861bbc37e84bd133a130c4c1893112061b9c375907124ea243c37690d5124e3d1c940898f1b123cf4655927d098a215c88d92bf233e23d4485908d195a4a1c9418f4924fe264c6ec8f4f1df649ec5f88cc91eb23d9c3748053213e354c34e914119fe10c43b1925d20e611742698feb23d2014c63a4cff9aa6117c2698c44a2af1bbc83586fd1a8a130c4c189030dce12f43759071133a1ba426280531e86446c7e18b491da23b543808d850ca219f4327867b1b8a3a1492a91ed01c6472437691570dee29e463590b71946222c64390dd19fe2d6480e89fb1262215c37692bf233e23d4485908d195a4a1c4e19275121e4a0c7a4927f132637647a78efb24f6249c7a39281131e362479e8cab24fa29145208a5b14de3dcc93b8cc91eb23d9c809805310ae3e345d6908115d645349668f771c06330267fc6ef0dee3064375830f062242747c58f1d01863e3467b856519fe42045fd80f100da0b046f8506b8dfa35147e18b491da23b5438086ff16b64074835909f8dde1bf426286e7194e1bd4012875d09861ba402984bd0dd6427c0938eed24ae0ab418591ed216e412c827845f23d2399284fc33b194e29345758b2b13f61bf437784c3130624c448186e7097a1bac8389275121e4a0c7a4927f132633244ce8dd91eb23d9c37484c500a63d0c88d88570dda270c86a92bf1e9e249c8cf8efb1e8e23d493d92811216405c4c7908d1b1232b479e9287195649f45228a59213e47b43b18eeb24ae117415582ad02561114853914119b9427e19d8ca7149a291452c86f515d62cac37480530dd63d0c37e8eef08be116437b8445046a36fc8fa9141213e429c32190531d0a15947dd83090a523de2732c4d51fd5427e37e8ca3213e321c2c48e64a13f1bf4651860d190e3f545ee8d6715ba2b7c194909ea0d71bfc19d8aeb16561d7437784c30dd2131402986e7097a1bac7a190712236260c481885713f624c46c2867b240a3a1492a8cdd23da038c37689c30dee29e484d90d5046a323c6c78c130c92329c85b8e7b1e663cbc37a8a4d111609bc83582bf1ef642040ce9121249a48ba6a2cfc31a8a3ff495c86fd175634ec69c8c7300a63f727fecd450dfa4ae47e186ef175634e461c8d851a7637cc02986e71abe3c647fe4bab8dd210ac3298fa69a8b3f0c37e870125721bfc3ae8c9118e71bf43778df31a76))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb28a2c30d2042357c37191ed227e11626ccc6ef213a491c02986fd1a8a34ec6788d991d16336c6a986c31afe45146f286f51d721b9a84ec6ef1a8a1bfc92386fd0dce36642618b7d1fd647a425e86eb00a6102484e86ed024e4954679830b23da439a84ec6ef1a8a1bfc92386fd0dce36642618b7d1fd647a437e84bd0dd6130c3738053213a1bdc2b0906323da495c6b68642a0c7418c777830b20421b8a84ec6fd23d21b9c6a48409097a1bac26182351a9e427437191ed0862475477592571aea36146b690b09b33351492386fd0dce014c3778d391a76366467886eb1cd213ac5be8e8b0dda47e469a921102a201b48f690b722e5491e37e8d450dde4ae43748d97170a331426192470dd647a473484eb0dda2f9c5d58653253a1b9c3718fcd1f4e43446318c5f194a00747898e671db647b48ec91c11bca475c835830f061a339c6758bbb1b02417a648c42b1db92f9e6a286ef0dd2365c37586e70dfa130c6d28cc50dfe2e148f492b9248e2f9c37a802519221bdc2b0910b08464152885c4591dde332c37180512215324637786e90986369437f8b8523d2331411a8d4f0dc610ac648909d208a481a5e3c6eb1e020aec7138bc71f6d3e8e2798fa30dd53c9e377840d098237e28cec4eb0dda3a2c73486eb058a0a9c15290851c4e467473d82f71e4d37fe0708d57059a05428ccc93120e249d448792831e9249fc4c98cc91bb23d647b389291e8e4a044c78d891eaa3bec93d8a452026290452d8f7521822bac63091991bfe009464792652369365e37784b71b2d466652586f5126231848cc8dff2542323a76cc6e925720b542618f1317561b8a94ec6fd0dde1ba432984c30dce3e9c5d58d590dc64a746374e5ba3d2014c37792df1fd61b9c3758e8b208e05447998fa3857203d48424b7d89e61bac02984eb1d161bb45be9257055a0be45d94c0b8ac6302a95fc6eb22361b9c838899d12061bfc11a90c110ae27ec37789310dc6014401892bf20da458c9548d4f233e0bb41778feb11ea39a4275890b138a3e8c06180bf1cb6374c76c8d052346441c81c92c519053e8e0288d0b01794afe4fd893124ea243c9418f4924fe264c6648dd91eb23d9c86088570dde1bb44e190d509d64afc7a789271fd6467c77d8f4723d2102447a927b250243847d1890b131e1bd45258d0b1b12405c80d5207809201548da506b9cd2320c8228f249a8b1bbc3808d4506721d6c37f906b240e354c80090ef2096130478884bb0dce39a43758c7923aa134c37681271d9233ac08e8f531cf60a947384c7993f643bc377904b0982260c49889030dce12ec375907124ea243c9418f4924fe264c664899d1bb23d647b387011a8a0ce45ac8ed11daa13145a5901d067a1bfc9568f111cd210349038fcb0b5e16ac66f888b1afa1bdc8008d5320d62cac57586e32386038437a8a4b0b1a39242b185e918f230dc61092eb1732246c26c84d7124e270c4388f471e9e40c49408efb1a2a263c93d919f1b12405c47a8f3d121632ac846927d195a4a1c37186e7003a2f72825d0ef0e02351419c86ef0dfe481c8008d531f96337c835875b00a6412c7cc91d518fe1b9c7c286ed21ae1dc47f58c450bb63cac92e4f858dde475463f8f8509a649747f585db1e573cac78e4f998e0235143ad83390dfe0cf4835920719be1bbc7e58d53200235f437b90ef2096260c02988570b5e222c5958aeb16b23b4476a89fb12621b8c01886e712064ab48e180e1003a1bd46d68de11f324acc7248563174a064c0ca8b4b18f23c7484d92cd203a31b43098c8f191241ec6118c2f230a23b45c08f4924ea343493f890f1a2a264c493919f1e8e23d4940890b131e248c7ad8d252512262c7ae8f551df649ec8a686ed138a46846c5899aa29b27ec3808d450eb60ce437f833d20d6481c66f86ef1f96354c8008d7d0dee43bc825898312621b9c8e186f51c92158c78e8c6d0c2641ec8c28f4924fe264c664890318f2322461188ed24ea243c4938f472502263c7ad8f591ece292c4458c2f1702343468a919f11ea242c4918d252512262c7ae8f551df649ec80b8b2b16b23b4476a92b316964074371803100a6038400e8f99032a37849568dad174a426c64785af03264b3442b8aeb229a3ad46898dd322523d5c655927d148a420c3b890f8a107260c375899d1b16420a825c0531b6a1bbc261848d096e1b9c60c86eb255a3e1437681271ca6412c96882a71f6d3e16377845f18fe134c7f591e90bb6438488ad1150de943be3808d4506721bbc9038fcb1b6a35f437b8d5319be41ac69c8d3b0bb6014c78e864718da31e475086e324ba43ba903d06b0e02351419c86ff067a1d6c9038f84a3ab11743b1845ea40f124c33f8d850dde481c37392ad1f6e379410381f70dea39242b18f1d231631946368c6b1e121bb475891e921ae3ee63b88feaa40f124c6c286e320421b9a7c2cd850dde4a7c69c8d3b081230e40298f850dda370c69f91ed08b2332c71a92d10dce4ab478c8fb69f0b1bbc94f8d391872361480586eb1f0a1b8c37390e10dea39242b18f1d18ca31b46354f859f0a1bd46ae86e701c200749038fb89f0b081c7c2506b8e02351419c86ff0dde2cac19e8aeb16b21d6c7688ed513f624c495c86e9130233248358d7d19be3f2c6a990010dce240c37b8a79111636d42d585af255a) (q (ReplayFast.packedGroup 6 0x1bb422c8ccb0dce4ab43968db31d0641ac66e86430dee158c7c586f51fca081c0128ce10dc541ae376861318ca1bd48f7820723d601948354db38e5a08cc6d98613222e1bd26d9c72d19ba190c37b856321021bd295fc6ef0dd23b5c8f48b8516962cac92383391da22d6c845875908be35147f584eb0dda41b44e28d970dd61b9c83880c5218213dc27c890315d61cb488d898113f64ae495f823303fe36cc67c8c031f521bdc616856120a94afe37786e91dae47a45c28b4b1656491c19c8ed116b6422c6a28feb09d61bb422c8ccb13f627146cb899d130224c448186eb0dce41c493a890f25063d2493f89931bb23d3c77d927b018a4304575872d10ae4afc37b91fd1cfe4684317907aa57f1bbc6a286e91dae47a47f584eb0dda1b9c92380c5255a365c3758b850eb240e474184591996117c7348aeb13023e2c8fe8fe514f24afc17d828b05123fd45d390ec99f327ec4e286ef1b2e267449889030dd61b9c8389275121e215c88d86ed22c6467c47a890b12523d1c940898f1b123cf4655927d25063d2493f89931bb23d3c77d927b20da43045758c9b175e08cc0ff8db319f219948168c030dee29dc8fe8eef1cfe337444586e30c5e499c83d9005149644ac8284c0388b2117c6018857126242040c986f514961b8c7af8fe506e60db463090f3111629e4772907b1a393b5e9238d450dd21b9c76b8423085610b43718f13040e1bd47afce051c91472e65491d314ae29b453391cb1ebe49e494291a69daf27ec4c089311a8a1bbc3748d970dd61b9c838927510ae446c80f8ed700a21b8c7f2888b1a2a467c47a891125063d2493f8993199226746ec8f591ece484c8368f771a2646e44948f472502263c6c48f551df649ec9238da30092015474d89c51e7a32ac93e8a452026374c37f8ef914f21bdc22f8ed916962d6476892b91206373c692928913163dc47b48cad250e352c650865b246e40047d48fcb1aa647bc37a8a4d004a46d4857809d1fe649c488e85df0bba3fac36386469fe71bac195832719da3fcc08e8e7a9a974ae46a292471b46240c37392ad0dde1ba46c88ed71d362714909906d0dfe01443718ef914f21bdc22c836d08be300c76c8b4b16b2365c375907110ae3b446a58751067a49c47738fa91f9630b42ee90549dcf27ec4c0893124ea1ba46cb86eb2236407c02886e31fca222c68a919f11ea24449418f4924fe264c664899d1bb23d647b38f771a2646e44948f472502263c6c48f551df649ec79e8cab24fa29148098dd31b9e3494944898b1ee23da465692871482296c7ba8d850cba40e47db8e0d1ace42bc5378f731dce3d8c7b68efd1b9a375c48c907b1e6e3404879843d089218bc1a3834920aa43948dd8c851ade156c2f18fc7183e3f826a5c9fb1a8a1bbc3748d970dd61b9c8388ed700a21b8c7f2888b10ae446c909906d1eee344c6e992b9248e368c48189811262267480f8d15233e23d48dc8dcf1a4a4a244c58f711ed232b494392ad165649d448889291e8e4a044c78d890092015474d89c51e7a32ac93e86ff1df229e437b84591996117c76c8b4b16b23b446a58d851f523f2c6a98c2d238241548cc85db203a3fac3668d029a971bac02a8049207243f274dc6ef0dfe430c87b84eb19a2196c7f585db20a9484e6a286ef0dd2368c37f86ed218643dc2758cd10cb63fac2ed90549daf1bbc37484591996491c3738da30dfe3b645a58b591a8a365c375907124ea446c4ce89811992215c4fd893121c21bd45258ed71206243c9418f4924fe264c6ec8f591ece484c8b1919f11ea242c4948f472502263c6c48f551df649ec80b923321ee3f2c74d89c50cb63cf4655927d2256352c7f583e7111638446248ed11262392431786c90d8a41ec9388adf249531261288aea9a971b1c7245233999636d41f78e10a427438437a84591996117c37f86ed0d2e430c87b84eb19a211146c284810cba196c6da9213246632246dd8d4b07aa40e40508c8523a2342c29781ff0dc602147db8f9f22fa1d6c7598523189231b47e24ed799961bbc3748d970dd64ae469c92a719e23b5c1f386ed1cd23b6c7088c4725c236d40368e9b1d7a437c36586f722ea48a40424da38dce491c6a286e91b46108c215842d0dc64154789856321c5368e3739247067e4ab46a290c115d61d6419c86ef0dd2365c375907124ea215c88d901f133a26046648ed113f624c495c845f08b2332c481890f25063d2493f89931bb23d647b38da300a2012402a86e31fca0dcc44586f714f2345411a919f11ea242c4948f472502263c6c48f551df649ec74e84c3169640e47068ccd215e344c6e98dcf1a4a4a244c58f711eae3da46558cad24fa4a1c52290131c0649c45ad830f1f1643f45eb86ed1c763e8422285650e82445274ec6ef0dd2116466586eb19e23a7476b8e690dda440487e4da38dde11649568d970dd6438437a8e490ac618bc32186150c2640e46d1840907de3fac36a85eaa48f351437786fd248e014c84e8d99098612f437386eb228a47a406280c31fd639a42758e8b16fa1bb492a908f19b633cc8f18db50b66354c8f680e317663b2470f86cd08be2ebc08e811501520d0c799834520d2408c1468bbea28b1bbc37e8d99097a1bac37384c3213a491c0298d45228a423c87d845923da371492b90c31b05423e87b8fcb211e) (ReplayFast.packedGroup 6 0x353e6da85b31a9e1bda691cc83224249928a8d1510dc52f0e5e1808a96ff2dfc6914f458dfa12f47094d239a463d12941d2831a5546168c28f48a4ef4a0c7a44cbf997e243a93ad275121d34c66989276995f32bc93e4d2b9a5649fa7a4cf4924fd34a669492809e8f3d1c94052eb8dca47447d24e979d2e1c02972c5b725c93a9e2048ea69fe33fc43804f539ea61baa936d26d0ddd3aae75586e898b331649755209a4121bba914c20524513e2e1b88f8aa3cf479c3774df59bea1bf266bccd70dc949ee75586e8a51b4a3437e4eb186e23ac26f1cde30dd53c4678886eea5534aa437f516fa2de1bf27dfcfbf0e01420602a90809d0b3a143744d9b9b36436a91eccf11a7649b4734923ca4db139c6785259a4b21ba287fc6f5149a43fc9364fc18ac639242f482911f814a2652c912b1499349e6939288977343a45dc8e109ee73dcc93b4efb9df649ea889d1130dc5467e2b191f0a2c727143769163233e32fc48792831e9249fc68c8ddb1ece293447a890b12523d1c94089951bb23d3c77d927b202e263c6c48f3d195649f45228a591eea41b47bb86f521822bac689924b1ba6246c7578918a2771bac73d913b190d32567ea86d10c9146d603080e11d5540566df86f6a20701b48814d8d9b1a405281fc6e3006240fa971cbaf004a4b8c02491b49a8b1bbc2348d44a18f161c8634f759eea325488c8a6ea4cb1bdc53c9264a00315942f44f8b99960dcc7c586f6976300940288e6722492ebe5d78bb100aa43126a2c6ef1a8a400476b924723da419437f8f111e4e13ac37684f30dd647b43748d8b1ce2018437191d518a61b9a832c6ef0eb23c9c3748e871d163c42923d2471dae40046a286ef20ca1bfc788845f1cd213cc27586eb0dda4674745917f09821b9c7d18c531ce22f1c780810119f9314e27986eb1d1613ac3768e69058a0a948f18c53210945fe94f9000a33b400479386e8a0cb491c76b90011a8a1bbc3ac8f27253e12ec37392ad1e222f1e3748e6909d63a2c7d18bc69daf1bf4923cdf3200340049238ed71a8a1bbc373906523d234ec7f5848d09e63a2c8ce917ea0cb47b402990e10dea3924315862f20ca35643718d57059a370a7decfbd1f2630ea671c5630c26190a800ced7248e351437784591996400467191e91fd639a427984eb0dd61bb492a8d850eb20b141538cdf17a1338e8008459248e3b5c0298d450dde1b9c87086f51c9218bc67186eb09e63fac67883e7097a48cc37690530c26158c321523380a6438437a9233214a158c81092430dc640ec7584ce388b240043738d451dae014c92390e10dea39243178ce30dda414c30985630c85396e66e86f699c7014c92a92332149400622f92471dae014c6a2900119c61b9c87086f50c26158c32150019b2e014c37791e91a763fac24986e71cd213ac7458fa3233a1bb40a88f33023a3b248008e5b0dfd338e6a28d970dd6116476b8053248e338c37390e10dea3d7c66886ed024e37fc3718fe51d613b5e9238d450dd21b9c9568ed7084610ac21686e3003a41547af90e319c13b5e37786e908be27ec6a28d97133a26046648ed723d23fac27589c51bb63d9c49889030dd61b9c8389275121e4a0c7a4927f132637647a78efb24f6215c88d86ed22c6467c47a890b12523d1c940898f1b123cf4655927d148a404c06290c11cd22e145a58aeb017e030c39692471da22cac6d986ff16b2482c32d90011aa6337c36686c711160d048458e49068a1bd45269025040e47ac6b88a59249601ac0918b891e81482e3778d450dd23b5c8f480c51b66482c53c86f716b22cac22c845f1b2e1bac373907121823fac2758e69170a2d2c4818aeb017e030c923911b133a215c76889fb12624ae4601906b1b0a0b147d48d5319be38946768c2d0d9a222c7bf80f11ebe422c8579018a0d71bbc6a286e91dae47a4062920b14f21bdc5ac8b2b13f6365c4ce898119923fac27589c51bb63d9c49889030dd61b9c8389275121e4a0c7a4927f132637647a78efb24f6215c88d86ed22c6467c47a890b12523d1c940898f1b123cf4655927d148a404c92392ad21822e145a58aeb017e030c3968ed120d61bd4103802523d63edc87a806b1efe1d6c6f690af0682422c7018345250e409465681231ed62e247b88f41259d41ae4fd8d450dde1ba46cb899d1302332476b91e91fd613ac4e28ddb1ece24c448186eb0dce41c493a890f25063d2493f89931bb23d3c77d927b10ae446c3769163233e23d448589291e8e4a044c78d891e7a32ac93e8a45202603148608aeb170a491c7af912b1c92158c8358c610daa3c746a892e707de41ec2f4888b0a7e292c9254c038dde35143748ed723d203146d9920b14f21bdc5ac8b2b08be3fac27586ed20da27146cb86eb0dce41c492392ad218213dc27c8e69170a2d2c4818aeb017e030c396911b133a260442b8ed113f624c495c8c031b0a0b141518fa91aa6337c7128ced185a1b34445806b01e203d48cd8f5f1961300e0ff8b4b1da23edc601875b24e1482e37f920b0b6615848964c038462300c7cf4db38dde1ba422f8d451dae47a47f584eb0dce491c06292ad1cd22e143968d970dd64ae43ac90391b664afc18882fd1df21bd410391eb24ce3edc0ad8f249df33d7c8358c2d0d6e3ea2933d08124ce1bdc77c86e2a0d7392436a91349b67))) (q (ReplayFast.packedGroup 6 0x37148f680e101c6472437186f70e021ba43758f4308b23cb422f8f8b23ea11148a08ca51d0a33bc8e38ff099df2f548de8cee994b361414f830324d9371637491b500a63d0c6a28db11abe33cc15583031b8a49b46c0860d1ada35ac30a80c51b5a1bd45f98e7b0dee32948d9914122a549b67ea8d67225e1922730c4691cc210248f486e900a649b467892a70dd639a47a18d7f1abe3c6469f4d7f8dd246d46a28d85053e0aac18183151afe31bc7088d67236644bc8c84e61881247a43748053236a12f428485050dd639848108d5f0dc647b467b4e618dd2014c8da83151c22332c73091ed08b139868da86e900a60c5418182ad05560a7c6c28f430dd2014c6798f8f1a8a35b47308d671d62424c84a86491d2605548974eb1a5661bd28dac6ef236a3ac42348df29d631bbc23491b50dfe3ac4377913923d2479c375911b10ae407c4fd89830dce35f486a8931230a264c4ce8dd919a6270c7a78efb19923d647b3890320e249d44938f47131e362479e9299148a404c0628aeb1b8e2d646a28d330dd234ec8618feb09d63b5487b91ed01c2472485b845f0dc61bdc53c888b09a613445ce8d5310e223d4327867d18d619fc7bb890b19462d2495d908d1e6640746e6928b21ba3bf45208f6d14b63d8c5378ca923a63dcc52b8f4b20ea3cb484092cca1ef35f46af51398dde46d489c84691be5430e6e390c30dfd44e66be8eb1236a371c37f86ef08d249b43758cd32272430e38084eb0d2e430c87b8feb0c9e3a5a89cc6e71afa1ba402986ff1d621bbc8da846924da1bac89c8d491a8a476c8f680e101c642dc22f845919a21b8c2228ccb22823cb49718ccf196e1924797916b1f7d3cb622f84451f1a3cb432790529e53007479492351f29476e6be8d5e9f2b009c00e8f950dc6476c8ea52c78dd6019496351c39952474a89cc6e901b644e2936c4bd24d935f637784691af93a5e2e78e969afb361437486e70dfe3ac437791b51aa61a747e58d7d0dee4acc37a91c32282475432184d31ec1476e8ed852b1ae946d637386fd0dde43c48da91e90dfa3ac43778d45252a3ed468884691fd54a5637784690dfa1ba41538eb10dfe1bbc8f182a51a8a4a5438091b523d21b9c7f58d3b0ee2344473491e11c46093481b82071f814a568da91e91d621bbc27584691fd546d63778469236a351437480530dce1bf43778eb121e24a547da8d112306438437a8bcf1fd610142078ee30dc64754222856318c94a568da8d450dd2014c37386fd0dde43c48a590e108d21ba46c28cdf252a355491382a71d4146d68da84690ddd2f3e37386e90dfa1bfc75886ef1a8a37bc9568bcf23d239647f5877109d6344473487011f6a4aac71182a523c640dc80892031f83457403f86f51f8241725e7c6e70dfa37bc95686e91d621bbc6a291b500a643845e791831f6a46fc7c991110dc53e4e6f786fd1a223fac20784050dea47542228f930bb631967c68f2d18d631946348fbd1f053e4e37a8def23aa3f2c2b18f8d0bde31ac6328c691f063e4c61e9178979f1bf437386e91bde46d402990e11a8a4ab48a58d85054e489c6aa929519be3a82796c6f51f1a3cb45e74ea18dfe1bdc6da8eb10dd2014c75090fb25aa1b8c22e84d31fd617647c6c6f50c1e3e328dac6e70dfa4ab437486ff1d621bbc6a28f111a223ed46c292271aaa4a5426986f70b6e36d475091d50dc5447e88f8d3ca1e311a49564d23a1fe348a6e3c6ff0b5e19447e5506fa062407c438886f014241ba758c6ff0dd21bb43738eb10dde371c87886fd097a1bac09391b500a6334c92c86e319b6478c8f680e31f9636d42db84691d6e38448ea91e91fd639ac764811d1e6639ec8348ceb00fa2f946f650f18dce1bfc37790f108d21bb437592590dd21bb437591b50dc6049c8f680e32392116437b8ccb1d4e3fac735913b19a543c637784691f7243c26e3c6ef1d621b9c37486ed16b21bfc6f78dc70dfa2d2425e84c50dd626744818857024e41c48da805319a6446c92c86e319b647b449890b723aa478c85e888b232a335c8f480c3018a27ec7f58e6b1d9204747a9919f22c5371e37786e70dda1bfc6e386eb24b21bac6f786ed0dd247b48e490bd0dee3a9c5fb8e691fd52fde37480e30dda1bac8da86e3024e37bc5fb913b1899371e6f78fb91bde43c25dbc4091fd543c637486ed1d621bbc25d80530dce1dc46a292ad21e14226380908924e142a64918dcf231242a495d4eb18dd23ac437586ed0dfe1bbc0298cd324b236148f68fcb08d234ec972513b8dda478c8ea8ec9022e047489d4eb18dde11a46fb8eb10dfa1ba4373929f00a61bbc5db86ff23d235248648dc71e32336a758cd390dce1ba494f8053176e47a487086f50ac6190a5dbcbb708d21bba5dbcbb71b0a360437386e90dda351481086e3253e014c6af91ed1a761164758914b1ad647625dbc6e70dd21bb494f80530dfe3ce46a98cdf252a34ec6da86f7232a43ec7d28ea1176e117404e86e318fe4314931925c9a1f44bc32451639a8a34cc4c1870122c649c25fbc0fd17ed2ef604291d91f4a2ef474151cfa39e33c25fbc6eb17ee33aa7dcc6ef23d23ee469d50f1a1c21bd437786ff0dd233c47f584bd0812452c87891111fc61b8c0ff9180a1e336141538d7d21e21bda5fbc6ed05760ae47418bf71a1e3fda81bd037201d) (q (ReplayFast.packedGroup 6 0x431c8878c19220a3eac87e90b498573f9490b4bd5a1c2335490b8bb921d2014c7d480510dc601540248469206e391c10381f71f1a1bd4706910f246e3aac1128c19220a3eac87e8bd517b21bb48c38d7508ea30ac7f350e1a42e43a437384b70dd6130423490e10dea4b54789808b0dc6437c88752d5a42e43a437384c121c21bd426190f122962ee423490371c8e07fc7558e1d0dc63e34887923d25a92ee690b90e90dce43c425b86eb0982130c2348d85090237dc94b91bf207240dc0ff82070e021bd47558e1d0dc6443c60c8bb91c1a012411290fd220a36ea874c4691a761b9c8748ebf08d2485c94f8f1321a21b8c870842b0dea443c60c923d1c2243ac78d9006a47b36d411a8f38a1d31b9c874929f040a081c6f286f51d5643c475f921721a211a469c923d23da10b4211842b0dc6353c00e8f390d823f646a68d1ea47b11a46788d111c3a1b8c8878c19247943a675f84690dda40dc94f820503fe081c0fb90d125a21bd42b18eab210e38d487491811b6a332c37b91751e7211647c3808f044e47b428e8c83171e377a70ece1d00a238d47088bd31a153afe373921708d23afc80586eb1b7a1c0495692969d7f11a469d8ebf242e428421586e30dce4a7c7894ebf88d234ec90b90a108561b8c373848523da1bb4329865b1b0a11a494f820503fe081c6f281f725a2014400e86f5011e43c47558fb51b5a421c71a90e91ace058c6da8ccb0dee1bac7478ebf08ba10142078c81180a35648518e7d1fa20efc61a50a188d2485c22c8ccb1a720f9c85086e7255a37da850c4691a761bb410386f503fe07dc9688e351ca6158c02480511b6a43f485086e29c5f485c37e86531c5e1bd46f290d11a6e40fc96986f69a3f11a468f8cf11a2238ac7244eef88563bba893cccb1cf1437e22c8ccb242e3f94036806521be3842895c6f7215e29e494989911b123d5477d901713163dc479e8f6925324a2c8959265148229bc6598f731dfa449a6fbcd850ca63f8a618c6e30a7614f43078c891e2a3ea46188cc699c3007c67050b597aa1bb48c386ed1c464a346b38701216a11dc6dd4eab8ac6462a8c3cd11230d37ae2e185c11a7a05fc3804bc99792023289fc025010940866da83151f952f2e5e5837108b1428637b837321413b461f092eaa4e349c4768508ba1163b4276aced51da1340e6818ed09abf1a5c2758d76a24f449c8e54bc3924e4a0a8decbcd237a2f0c6414db1844e0b946c951b5923624648c492dc9cb7321c1448e5aa42f1b9c90b86ef0dd246d46d886fd053e357c8f690210dc644fc6a292ad1f6a3f8c22c8f8b25a21bb46888fea97972f645e58faaa27f1ba48da8db10dfa1b9c14f90210dc647a402986ef227e357c8f68dea9b6336c43734bcb99961162969c69d25a545468a886f697932f245e591e09cc33f842e986469a4729345228a591eea29048908d229b631bbc6d884c5253d36c66d891e9236a398475586e90dde1bb46a28df708d212f47f586eb1cd2049c6698d85053e0ab492982ff06060bb490d90691e653aae6d886ef0dd2014c73086ed1d561bac25e91e91bed36c637791b51b62352290dcf7f227a486a6d8c6e900a60384371913f23da11a422c4d498dd2014c6a491b51cc21bb46d88d5f19e63aac6c281310dd612f4864900d097a3d146b586f51fb244946f78da49cc31bbc73086e900a646d46a29099206e35242c591e90dea479c8f586eb1e863f6c071913d1de211a407086e323da3fac609845909d63ccc7c583730e020afc94786f723ea3dfa778c0251b4e39dc1568f7f208a0bac7f58e7b1de237bc6f64fdb8dd2014c8f386eb1e8601b40128d451abe33cc76182ab02b6055c0aa8fdb19d234e47f5868109d6343a7edd04505d63fac6f78fdaa133426437584bd09ce11a467850999cc242646ed91e708d21ba407086e301c647b48da8d451fd613ac73487011ea6304c22c91d51e663e2c1b98ca3057e4a3c37b8d75243a338c5e24f538dd2351470d8da71cee04ec1718f529bb742648da91e91bb537061138dc09bb71ba407086e300a644fc8f6846908b1426637491b51abe0ab41558d8500a633cc6d88f4313f639846a284692132376c70d8feb09d639a43808fd51b0235ac6d692491cf634cc73b8beb1a8d3f563808fd51ace49b4699c2e305ca48726edc6e9236a014c93d89c3130633246d88cf31abe361484c899d1bb63d9c23490d505562d2442b911b203e3d0c8388e6116b6351469991e9081210142078d6d111624c44818f1f173a461493a850511ea264c493890b1bb23d1c8468f4f131e4a2c77d8d891e7a4a6452290131f1e337432186f714f2158c2f286f5149a32548444f8f8dd246d46af82ab1b0a014c6798db11e8635147c782ff24da055404790950dea158c7944f8f96b61ba48da80531b622d246a28d331daa40746af82ab1e861c0484d8903126233cc156927b0dd204ac8908f8f223641c402988571a8a260c5958cdd191e1bdc6f4916d1b3642fc7e98aeb0876493a826c01d209939863748053236a398481b8d490b1647a437a91eb1b8a47b407086e31a9247a42348df719ee117c33e868109a61b042eb8f1c9b8b1ba402991e70dd63d0c0128d451abe33cc155830302ae05540ad8ce91b5a3fac6c084eb1a1d39862348e610dd246d402991e70dd635147f584eb1cd2) (ReplayFast.packedGroup 6 0x37bc67884b70dd641247f591e9053a3b4466286ff0dfa457c3ac8e771a9a485c7d991931bde33c425b86eb20921b9c7f5840923d23c44376829d053634d46c292c11c463c4c94690e91ace0ae475986e30e020bac6bb8c870c5618bc2e785d11932322478a8e571ade149c7be52c18dfa331437f87590dd64124373829b242e34d46c282c725820bac5ec8e7b1f4a01ec0418e011b5a11e48f68fa8a5831bac37e8cc50dfe0a743ac8f7f1c1a320c9608fa502062e528c9c4690dfa464c95686e6a32711a437e8cc50dfe457c14e87591f66485c6788feb1e2212dc8f486e70dd6412483791931da311fc768506f998a1bfc6da8227046a44f47069175011d464e376921722be36147d98cf12326331437f8d351f5211e44fd89c3096e26744c089030dd61b9c8388feb0812222c37e829d1e22215c8378b9d11ea242c88d8759209249347bb829b21524aec86a8dcd1a4e262c7b88f6b251647a470e86e316962d6c73b8dc11dde1c0468186f7203a2f2c65e8cc50dfe0a7492684091116485c25b86eb12061b9c42b91e913861bb469a8981053627ec9718e0d21d2496c72382c71a613b4666a86ff1cee3b4464950498dfa07dc8244dc1a42e12dc37586e70dfa331437f8dc105c60ad47209060a2bf35148af4fc988ee3f228afcfb3242e457c37584b708d233c28afccc522be1bdc37f8da70466089c6da91671f6644f42348f178dfa331437f921719e23fac78891e9080a102420786e71e2e4b8c81b81f724521bd47068e671906174c04786e3192e45f48fd851b1b02487c76987011ade0eac819848b09022ffc6638ead1802332c6bc91b11fa53ece23486fd198a1bfc7d9829d1b0a39a490b903f096e139c78384f31f7234e486892a9081a10241138e2124e610ac37386e3003a342c8ac8e1e9c431bb414e8759242e11cc7108f251a5e46f491c503f8dfa331437f8fb3053a0a6c3ac8e690dd640fc9548227046a44f437b8dc9254607dc15d8e231b0233726e4ce6909d634446e48e27174644bc73f503f8dd61bf466286ff053a0a6c7349045208e3dfc81f86ed05ce1c0472e86e6a07f331437f9045208e39a437e8d11243a1b9a7d9cd451f654b4696881f7207d3ece6628da722be3ecc37b8cc50dfe36d437e90cb0dda0b9c3808cdd1cfe360436a92291ffd432e37e8d111f6a360466e4c55a06e07dc0ff8c551ad13c5e37e8f17057643a2960ccc50dfe3904659ce0d011d34c649890d5230a264c4ce8dd91e9e3bec375907124ea249c7a3898f1b123cf494c8a451482296c5258a5514e2446c7bb92bb1b9a3bf47b68f63238629b469890c115d633247a88f672026433465986f5203e4b0447a890b1246007404086e321961bdc53c912b257a472c6418d0921ba2bbc73d91a51c022bb45cb8ef71a024a6c79f9034a1970dcc22c503f9c1a3e925d8ce0d210d3e062f486d50c89397682e8e5d23bd47c62af91f09c871bb409b8d2e9c2f35bc70b85e8a5bb348496e5193a3261b9a733c01d1cce390c7894e2f81c205428aad03722a9451e73d8de2a2ab391c7474fad867e0ce47d64c0b8c5e302a748c6cb1d214aae73486fd1a2213ac71192ab22aa4a3c8a34f278c8e1b1c8db4d4f8daa191a874ce0d21b5331690b8cc508561b8c37390e90dfa194c2618e130dea00846a7842323da11a469d8f2721a238bc0424d4fa42e331421586e30dce43a437e86530986384c37a80210dda47b42348b851a763c9c6d28d4f1f021b048688bb1207e1bac37b85612196356463e8e0f1d32064489b50cba1961bf2673cccb08b1331690b90e90dfa130c32984691a7633147098f270dea41dc8688085206e339c637861120a5331623490e90dfa485c6628e69098634ec5c286530dda2ee47098f270dea434497291950d8238fc6a291cf20ee36548d88ccb08b136566ca8bc8a39f1bf46628b85239e1b1c6f285e10c9a35ac0424bb987ce1162874cd4521d1440e88186eaa1d3485c87484c1098612dc37386eb21e22ee48f6842b0dc600740288dad179a4b6c7114bcda1d22ee48f692170dce43c4260842b0dc600746d6805108fa122c25b86eb098611a481b8e4703fe081c0fb86f51d562f348f48bf31d1e3fac37b8db51c9e378496891d117261bb46dd8c831a224a3a5e6c0511cce023c641816302be2f347da91e3204234f45de92eb1b752ee690b90e90dce43c425b86eb0982130c2348bb923d203143968feb1cd237dc9008fe31c464a348f182bb05723444380923d0dc6306437a802523d6058c0ad8e552275306637186ed2042306491b8f9b06e2116291bd2170dc648dc2b18e3d1d06354c6c882a70d261b1c3658f830bd230c41cd8e16a47b1bb425b86eb0dce130400e808902c6056c6d68ec908be047493552019bee485c2348bb923d243a47f58e69018a1b9c87884b7098640dc0ff820703ee2fcc37a86f72402306491e8e5325a21bb46888fb5255e478c8c34df7a42e11a45dc91e921d23fac39680c50dce43c425b86eb0986361432e8df7252e361c81c903703fe081c3808d1117e61bd437686f724023a0c60c907f1f352ee690b90e90dce43c425b86eb0982130c2348bb921c23354024805100aa014c3718bd51fc6388c94691e32042359c15d87011c1a30ac86386f5004a021c0ad81611e4a395c6af85c51b19431e71182bb242e)))) (q (q (ReplayFast.packedGroup 6 0x45ba8c5ccc523161b9281ec6fd03ee40f28b7cfb522de357437a4d4d9b6a353435a8d92a58f4b1c6414c11a42e1b9437490b9216e370a912c28b244946b666291ac982b39a42759045208e1bb47bf8e5ca5534aa47e586e90eb2130c766840924061bd471184b705360a742b18d690e0234cc73484691fd535a62048de51a9a35a462a839905de41143768c1518220f2c7e451238dda448c86a90309da73b4c37e5031938640c45ce8cbf1786249c7a3899511ea242c491929313223d6c7a78efb1a323d447b3898b1eba3cf494c8a4520264a24375899d223642347bb92c29b5f15846d74d659aca1bfa690c6ff1e0e364a8add15b1a41461680f8b9d197e249c7a3898f1b123cf494c88f51216248c949898b1ee23dac9458a41230a264c6ec8f4f1df633247a88f67148a404c9448f7521fe43348d592ca9c8f1a0c7f15291a522391c37f8cc50dca11a485b86e6a57b4af481a929b1e9a43045bf4e8d9cd205847464e47a5223f2c19f8e470dca11a485b86e69aa73fac7458d3e9c8f485c02980c51c8e130426180850dce041c8df5291a522354c38092051d4a08147318f0a9d4b3f2c74581509cc73ecc37284691fd647a47314f0b9f96370a902d2911f9648126a9cfcb2522354c6e184c3096e3c2a731c4c1091a120c2498fe50dce398c3714d53a5223f2c19e833f1a8a1c0437284691b86123424986e723fa116479c8d5307ca3fac36386f71dfe3a92948ccd500a6016437286e306e24a4419f8dcb0dfd4a463738fcb252243c48df5291a522014c02c86e3009a017c66a867f097a19e434286eb21da3c3c64e86e506e23f2c73886ed08123752876d0ed1b6a087c79c50ed88d21b941b88fcb21da1bfc73886ed1d12461c2b286429d130904744870109d63f846148d431e11461e19f820504ae47a47f59045230d43b637283711b954a4602986e500b21b8c1b8848d08d211627b7d031173a32fc93b8993124e3d1c4c78f5b1e9e3bec47a890b12464a4c4c58f5d1e7a4a64701928b1ed63dc47b7899d13363bf425d911b1b9a215c9484e8d9fd647a404350b3a1661bb2922d2451d193f2e14f86ff198a1b946c285b71f95348669090ec976f33145db86e4a2b7111c8ad51af9fd61dc469c5289948a4a2271ec6ef080613e47f5516189861bf413a91609f673ecc37e90f10dcd3ece6a284690dfa3ecc71e86eb235e361490b8cc50dfe0c4c14e84b722923ee469c840d081243448a59086a35f485c71e86eb096e45247d986fd198a1bfc8d78fb5237e3f8c6b39037040e1bd42b18e831ac633c496b86e71bde4b446da8227046a358470686f72362332c7c38c5721a6146428b86e318a200746f68fd917c247fa6b1ccc50dfe158c90b8f071b26089c6b18e0d23d2141c89391b09c7b45247d98cc50dfe412471e8fff06262f7c23492171fd647a42048e531f4a32446734bdf8dfa331437f8fff053a3ecc5ef82ff0dce45248248e3d242e39a49558e1f1fea2e9c76d8bef190e0ae490186f51a82140c5fe92729a8335042b1864719c638aa7ffc6e70dfa41248a48cc50dfe485c7ff84691b2e3fb47f591e908124b446da8227046a44f48ba8cb2a5a3331437f8d9305de4b426cbcfb3198a1bfc37e8fff040e1bd42b18469242e1b9c76987011b2e07fc8a490491c7a39a49558bed1b26089c9514bed9cd22fb48228f7f1906397409b8ca11fee350482a51498dda452490b86eb09ce12dc2348cf0a29335143769049255645248f484691fd545262349217198a1bfc8a48d3513021bf414e8fb317be0c4c6c286ed20924aac373907112063fb442b911b169627ec5ad8cf11fd612dc204899d111631b46b382c7056a0ae47308f130e0249c431786e30c563c546098c871932381467186f5149a44fc66a893122ca49442ea8d7698db1b9c82486ed24061bd42b18ce31c92190c6368e7920a635d4665847d220a3fba8a4c6ed0dfa41249559217198a1bfc2348fe3040e1bd42b18ed30e0207fc81b8fb519c6191c82a84752292364c6da8227046a44f46b086f70d8a3c5a8a4c7011a9a4522955cfb30dfa331437f8e6909ce13ac68892ab0e023ed4711831305fe2f7c10391871a8e1bd45f585630dce400c82e824700fe01ec90c8d509d0710246fc4fb38dfa3ecc87886e69f67485c7d98e830dd612dc2348cf09d07331437f8e83044e08b46da92171f663fb48c986fd22be0a743ac921b209238346418c9721b647a43738e1b251a47ac38086f5226a450c6b14e1ba06e386a86dccc50dfe08d437b8301044e36d490b8fed053a1d646c290db212a023c3739037058e48a437a917d003a358c2e98deb0dc6146c7cb8c4f190a0eac7be4fed898210347f64e83a3261bf466286ff22be0a743ac8fb3242e39dc17782e70e023a0c6f78feb1b2e47a420486eb20922ec2741d193198a1bfc37e915f0eb239dc173870105de0a746c28fb3242e3a0c37584b723ba4b5c7c492d11762388c8688f309d07464c66286ff0dfa457c3ac8e7705ce1c0417682ef053a0a6c7d99217243641247418e0d190604dc7fc8e6d23d24b7c37390411cf62e7c8ef8de29cdb421c2048e6d25be022c37382c7228d464e37e91931bde1b9c95686fd198a1bfc8af8759242e3ecc8c98def19e212dc37590490dce3fac8f48f1120de1bf466286ff22be1d6490b8fb32326) (q (ReplayFast.packedGroup 6 0x260448186e720e249d444488572236407c5ce88f5121624a494189931bb20a748d58f772576373c694898f1b123d5477d8cc91eb23d9c79e9299148a404c8608bdb15d60a6c5a58b5b211624c48da4f6f965627ec8b786e9096e26744c089030dce1bac83892751f66222426088572236407c5ce88f5121624a494189931bb21b9437e8de5053a1d6482491ab1eee4aec6e78d29131e36247aa8efb19923d647b38f3d2532291480990f10e0243045ed8aeb05362d2c7558daf16b61bdc53c908b126243748dad1b51edd46367d986e521e23ebc37e8de50eb246342b18daf0dee0a2487886fd1bca1d64373918d1f661b9420485e7231636d49544faf88d21bf495686e6a3db11a437e86e7255a45bc374848923da11a47d986e508123fac37e8de505361d6437384b70dd610ac7d786e30dee00746d68e7b208e0a247ef8db5235a39da7efd16f0dd212dc37586e70dfa37943ac904908d23ecc37284091fd63f7c85991551c4542ce14d8e7b208e0a74688815921653f262d88fc8a1e311a48b786e90dce130437e8de50eb243c47668205096e1bac8f7801d1d1a3ecc372840922de1ba437e8de50536130410284b70dd61b9c3ac91bf248643c47668e750e023b6c8f7801d20923ecc7f58ded1c52058c6d691ed231e4b7422f4ded853a1bac37382051ca2320c10f82ef003a0a6c37280c90182463c96e8ded1b562e0c5eb8db702c636b48f6845e9b6f007410286eb1b6e022472e80f101e6381c5f792450ded37b637386eb1bda36dc72e80f101e604645fc8ffb0e0537b6373801d02c636b46f6926b175204645fc8ea91ff708f47fd518f89d60a7437586e71ca2320c1778ec8a3df45bc3748fb30dca3f943714edba2de1ba437384c10dfa37943ac90f11d9a12dc3759243040a36147d986e51db605640ad91ef003a463c37151ef9b5a02248f68cd523dd43c637e90f10dcd39460328e50a37f1bf413682b91d99490e37686fd1bca1d647d986e508d2490c7668d1108123faa921c6e70dfa488423492429bcb1b9c37e8de5067e43c48df4de59bca1b9c37e8ed321e23f8a769d16f0dd21b9c25b8fb30dca10246f28ed30e0224c448186eb20e2222426088572236407c5ce88f5121626744c086fd13f611a47f584eb0dda27147d6928b1ed63dc44c592931246373c48d891923124aec22081171eee441c66c887110de40e46508dab079a05c483d8e051936302c73f8d6f0dea1bdc0128187051608bc7048d8f0aca46b42f54fad9da61c048b786e90dce12dc7d986e508121bf42348feb09d627143768e3d1bca24c437590710982446c4818857133a26045a589fb1f5a09d46fa8ecb219a49c45ad91ad22621b8c95b8d4f0bd5433601292751112407c5ce88f5121624a47a3898f1b123cf494c8a412506264c6ec8f551df633247ac8f67148a404c94490c115d61b948668f631eda3bf493291310dc64adc2f586d50c8d499652092891eea43045758db50b6216b42da86f724ca338c5268a5514e247345288a3b146a42b47bb92bb1b9a246c48c91b5089211046508187191238147048c711c1542b6438886f23560f348568bc11ade32147048c4b2001338e2b18c0b19c6385c83d8c971b9a320c95d90ad1972016c8894fada4ea222480f8b9d11ea242c4948f47131e362438084eb138a3cf494c8a412506264c6ec8f551df633247ac8f67148a404c9448f7509ee11a486086e508122bac37a8a4b0ac6302c6718a5520f629c47d68b5b24e243348e68f6314a23db451d8efd146a28cc6e6852d0a6a4aec6fe8f771e1a21c443785b10b5a0f3470b4fad88d246b47d68e489bcb3b4c4fd916f0dd212dc4ce898112061b9c375907124ea3ecc44484c110ae446c80f8b9d11ea242c4949283132637644988f47131e36247aa8efb19923d647b386e516961bf410381ff03ee292c8d590171eee4aec6e7929313163dc47ab8f6925324a2c10386f5040a1c042b18de49da745bc37486e7096e1bac37e83391da611a49564de5a182102457582071bca315437a8daf1d5649945ad9270a2c31b547244cd98dfa441c66c516f8dfa45bc8b091ad0dfe0ce43808fb30dca10242348feb1d1613ac73491af1f96440c74786e306e23edc6a98cd51e1e39127dbcfb30dca1bf47e5840922de45848d686ff06721c042348e8f0dc60dc47f58e8b235e39a488184eb09221b9c7228f0f216e0542747cfeb1d1601640a880e10dcd458637e92911f661b942048fcb08d246bc37591610e020ad474786f5040e3edc13a86e6983b307462e84d717313a3e7478d5d206e3eda8b0c6e5081211a47f590b91d16458489886e71c5e1b8a8b0c40908d23fac74590b91a7d3f262c38e8ea2df3ecc372916f081211a48d7516f9f661b9420486eb22de3f242348fea9f931bf47e58fc90dce458437a8491092640f49488fb30dca10246b491ad226a30247484d698a061bf47e58fc90dce458437a8491207a4a447d986e50dfe30246da8d930ac64ab46b48fe298133a2c27586e508123f7c89a85c51e1e05440708c089e1f39a402f8f0f208a42ca7e4c6fd1f9640f47d986e508123f2437f90d51cd2140c2758e8b1aa63c3c8228d9317a6387a86acfb30dca10242348fea9f931bf48d68fb30dca10247e484691fd53f267e58e8b217234fa8b7c6eb0dfa3f2c38082b508d2) (ReplayFast.packedGroup 6 0x370a948c4692522364a782cfcb1e0a44c437180df1cbe34ea77fce4519e21b8c02c80e11dfd30e661c84931a731bbc2348d389e073c0c37f4fb39f66316a918d231193d3c3e7878c9e9c5b38b48918c9e9b5f36bc64f50b7a16e327a854ce2d215136966d28c9ea57738b495d4b9d9c5a2e7277fceff193d46ae8d58c9e9bab3ecc6ea50d1a16e327a70acfb31c29364e6d28c9e9a8b16d464f4cc58b6e327a678c371193d45462048c9e9c8b3ecc7224fb19f663ec2898cfb32261332e64f8ccb06ee45426d4cda9193d48b691686eca2673ecc2b091329a773f2c0a852179f960b82716cfb31111327e3728fb39f661bbc2348c9f0e021b9c7169217215e34ec67884f30dd613ac3768da5198a1bfc6a28d931b0a434479092e3233e1bd26c9c6ef193e1c0467884eb0dda13cc37584691c5a485c8578d3b1f661b9c66286ff233e1bd4971822705de364a64fc6e70dde331437f8c9f1c323ecc11a86f71bce08b46da914f242e39fc1738d9f227a485404780511dde1b8a90ac72d242a40dc0444e7f8dde331437f8c9f1c323ecc11a86f71bce08b46da914f044e485c8578d4508d233c46d28e7f23e234ec73c8e690dae1bd46658f8b25c602b46cf8d952361327e3779217215e327c8f48df8993f351464f8cc50dfe36f46cf82e71b26361490b86ef215e384c37a86e70dde009490b90af198a1bfc2348da5253e43445d78f211d0136f63738c9f0dde485c8578cc50dfe36f437682e702fe364c7218d851c261bd490b86ef215e331437f84691b4a38b486891249b7b1b9c7d986ef242e42bc66284691b7a33c46d28e2d233e1bd483b92e31b6236148688fa5010a475c9474c9f993e1bbc66286ff06721b9c7d98469241238b4375913f05ca4b8c8cf86f4a27f11a43739217215e33146c98d8505a2467c868913f0de9327e66286ff06721b9c7d986ef242e42bc37682e71b2636142348e2d21a2467c64f4cf1a42e1bbc85786ef08d233c28a7c591229d3e2e7c58e34998b331437751af8dde11a48d74da99b521bba5d0cb2b191d39ee73d86eb1cd23c1c2798ba1190d2fa60fb82b305c138ce0298e332171321e73d8c870dd63c1c5f4516f840e45ba755d037198a1b9410382051d561bd271acccb017a38d411a8d5a9b3f1bb437592170dde11a46cf50439482410a6f3c0251bce413270cc2351c3145be2b186f49b7b36f43774da988d236a2716c6ef19be103469c50a7a512429a62dc5cd18b546b68d686e89b7b11a46de4db19b621bfa8d7d1af0ddd475e81b91d69f673ecc3774edd897a43c26cfc6ef215e367a7c5cf8b1db936a666f8da897232e4471651ad81b604a467951338dca16d48994cdf898a43c2963c67f21e142be26190f098b717142e98c5aa0fb01ec09e907ca1bb1bac86e90af1cf64b1a878d0f11f661b9466f91ad14961bd47d986e522de1ba487886ff08d2377453c8b5912061b9c2608857096e267437589811112122c247845f250610248db8bb71f2238fc60d8c7f1cd230cc60e528388b20dbc1b5865b13f641c493a911b203e2e7447a890b12524a0c4c98dd912623d1c4c78d891eaa3bec6648f591ece405c7f28b4b0dfa39bc3808e4924e23d7c71e86370c5e33446178ee520f627145c08a4312463cf465c8a5925264a6495d8f75131628fc6e68f7114aa3bf47b48a711eda4a2c7b98f63238632ec95e51ada35a3ecc37290f119bd46b6234916f0dd23ecc37290f10dfe3f9437186e70dfa09d410391ad096e1bac7378701176e4adc7934ddd9bba122c6fd51ad8dfa45bc37482070dce09d42348fb30dca43c437f8fe50dc612dc20491ad236e337c5db92b71c7e122c73485eb18b2117a95eca6d257939be102833d1cdd410e52b8a55208628ea878d0f11cd23ecc372840908d23faa878cfb30dca43c42048aeb0dfa379414e829b0eb236148b786e9096e26744c089030dce1bac83888890982215c88d8b4b13f611a47f58fc90dea480c13a8207056a0ae46888701138a430460a8b9b23121c04372840924e22d6c8d691310d821b8c95b912ca31324c48c4918497371b9c37a80250dd639ec6438b9b1b593f267d986e521e210247e484691f661b94878840922de1ba47f586fd1bca0a7414d87591b0a1b9c25b86eb23da46347d791351ade1c0415a8d33243a478612391e09f5f45bc37484b70dd61b9c37e8de50536463473d8fb30dca0a743ac91ed1f5e11a487884091fd636142d69049056a39cc6998df119da01947d483990ac6354470b911ea0933ecc37290f10b6a29e437b91ad16b646344fd916f0dd212dc4ce898112061b9c375907124ea222426088572236407c5ce88f5121624a494189931bb21bf46f2829d0eb23ebc82491ab1eee4aec6e78d29131e36247aa8efb08d210247f5829b19923d647b3870109d61bb44e28e5d1e7a3dfc94c90af148a404c4e2870121822bac4ce8981169624c4949898b1ee23dac9458e0324e146368b786e9096e1bac7d986e50dfa47b47d7846908123fac8c682b51a221bb44e28f6e9adf1ba437291350b8235bc2e28db921223ea27b7d0f10e023ecc3728de51b0a45bc7b7857f22f62f6c8fe86f697b73ecc3728bdb23fa29e28bdc6e508121ba48bd83991f52305c7c84bdba2de1ba426084b70dd61bf46f2875920921c047d986e521e2437459589fb133a))) (q (q (ReplayFast.packedGroup 5 0x1ba49488b4908d24344878915122de3a2c3808ed5203a48b4371805919e646b409581270dda270c8468f3d251632bc5229013206e467c37a91e519963684743845d08b241146508c6709a2396c7d88db51ced3a1e23490af1dba337c87886e70dd2434437f91511d1627ec4c186eb20e2240c42b870125222d2491686e300b233cc09581271d0e332c0fe8c25224238b281bd037194e0cec59586f5149a2bac6d781fd0dee36fc853522da15e1ba49488b4916b61bfc3738edd21e245447458ed5203a1c044fd899d130624c43759071120649d493b89931bb2337c42b911b203e2e7447a890b12523d1c4c78d891eaa3bec6648f591ece11a46789231184a48b4653833b16561bd45268aeb20e644cc0fa81fd202e323c37b8a79235636fc7bb90a921ba4aec949898b1ee23d5c7b492992516348c7018c97215548b62348cf1184a475491886ff0dce42bc76e90f122a23a2c380916f0dd24a445a486eb20e243444818cdf10ae260c4fd8e87245a1bb46ea8c41187e48fc716522d9cd21bac37481271ce2135467982ab245a39ec83e4e2d95d62d6c76a901d126238b48398b2b191d3a1e100919f0de93a2e23486e921a23fac73484eb1d163a1c67986ed055601645c586e31d9248c48ad91d49a731bbc69c86fd08d246bc7f58b850dce1ba485b86e90dd634e437e8d85198a42e493d86ed198a4acc37a86c109ae3ec470a8ccaa2df11a48a88fea9a73454494886e9215e34e2948c469252245447f5916f1f963e0479c92c71bf13e068a88feb067237e438090f10d0a1a1c7c04f398dfe331479c4fcb8ac61bd42b086f722a23f2c37f8cc51e724b1c6fc4fcb9cd245447e583391bf21c048578edd09d63a2c69f86e7220633547878efea2df45bc6c0864324421b9a8b7d16f252245447f592ad0e023a2c61c8fcb1fc6485c6b38d4f0d06162c37a86430bae338485c86e3226234fa6a7c70122a2353c2b186f519c21b8c6788fb30bda35346148c251d3d353e8a88feb1a9e17a28b7d29122a24ab43808feb206e081c8b786f522c217a2956cc39252245447f58e691f964ab45f48cdd1b6a33146908d650dd61bb415a84eb05c2457481b81ff22de320c2f4904523c133769568cdd0dee30e494891511fd63f2c85c8da91e0e3ed4170909721c53c1e8a88fcb05620ad43758f071e0a48941904da9a55a337437b8fcb17d230e48a88feb1cd236a4111822f1e06320c75583071fc6485c9598d110dea2e4483b808899bb4a447e58daf19ba40dc7234f039cd23f2c3a48223045e3c0c64186eb056a4572956d2ad0dcd30e68a886ff198a42e437f8cc51e7230e47e586e721a2) (ReplayFast.packedGroup 4 0x42346d686f71e7a4a2c657827323ea429a678c46921e23a2c38086ff1aae0cec8cf8a4d0dea454485786e925222d245ad8ed5203a1b9c86889fb19be3b74678923123aa44cc80a915a9d171bfc3738edd215e45447454d579aae1bd4234919f21e1355e23490af19be43c476e86eb0dce1ba486886ff245a355c37191d5246239c48cf86e30dd24a445a48b5b1daa407438086ff13f629348add15b0dd61ba48a8916f1cd238cc6a286f714f24a4c09382e709aa3b22949c6e923ea1b9c4ce898312621bac838890324ea49dc4c98dd910ae446c80f8b9d11ea242c4948f47131e36247aa8efb19923d647b3915b1232248c949898b1ee23d5c94c8a4520264a2467886ed211a35d46ea84d1251632749378e452086437451d8cd514a246b47a5909b174138ce8a886e91c66385467984d11b0539c623490af19be43c476e86eb0dce1ba486886ff245a355c37191d524620aac73886ed1aea3e346df86f722a245bc6a284d11c293e3637a858b1f19355e37386e9003a01646ab8cf3011247a40aa806d02ae056c7f58dad1d8209cc8cf86f49d833b043748059235a44bc8228ec2a45b2d6c37f89fb1dba2674857898312621b9c3759071120649d493b89931bb2337c42b911b203e2e7447a890b12523d1c4c78d891eaa3bec6648f591ece)) (q (ReplayFast.packedGroup 2 0x3b744ce90af130624c437386eb20e2240c93a92771326376466f88572236407c5ce88f5121624a47a3898f1b123d5477d8cc91eb23d9c3749291169211a486890f10dfe2d6c9168e8b0e023b546ab901d06762cac5759151233e1bd45268025202e33c437180591ca233cc8d691eb1996049c0ab91331386) (ReplayFast.packedGroup 0 0xdde11a46d286e71dba11a48578cc522a234e46084edd93f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10002100200000000100021000000000000010000000000011100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002100200000000100021000000000000010000000000011100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10002100200000000100021000000000000010000000000011100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 60, 64, 112, 168, 173, 188, 225, 236, 241, 256] 0x10002100200000000100021000000000000010000000000011100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 32 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)

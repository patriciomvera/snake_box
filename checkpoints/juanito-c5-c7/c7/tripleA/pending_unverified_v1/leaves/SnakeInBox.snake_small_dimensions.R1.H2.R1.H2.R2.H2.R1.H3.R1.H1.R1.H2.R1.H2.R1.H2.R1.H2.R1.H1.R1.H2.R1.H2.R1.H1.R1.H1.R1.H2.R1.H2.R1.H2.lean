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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x400788ec1d034058070)) (.fork (leaf 0xf21dc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xd4da2342)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16a2744a893) (leaf 0x158880))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xffdf825e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1298a2)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbc571238)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x115623444)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x12681c)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xb0d5a2b2)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x133836)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x9211404805)) (.fork (leaf 0x14e25c47887) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf4de2258)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x120890)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13a8c4)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 3 4 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 19 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1f22043c859) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd95ab354)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1722d44c895)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x106605262)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x73)) (.fork (leaf 0x1021f430841) (leaf 0x14b866))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x12b826)) (leaf 0x37c3f8600bf1742b84f03e))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc1d7c23c)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1388c0)) (leaf 0x400708de1b834050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe2dbe24e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x11b806)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x110619268)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x420740c815)) (.fork (leaf 0x15a2744680d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xfa5ed25c)) (leaf 0x1131cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x122894)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x129e4c276)) (leaf 0x1e23a464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 11 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 5 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 21 2 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1f21e43b875) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd75a7248)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1aa2744a885) (leaf 0x2bd))) (.fork (.fork (leaf 0xb215424819) (leaf 0x1035ff260)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x54028)) (.fork (leaf 0x1021fc3e879) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12a8a4)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xbed7623a)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xea19431825) (leaf 0x13783e)) (leaf 0x1c23746c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f23645c879)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xb3d60234)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613424)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x11e22c0780b)) (.fork (leaf 0x15a23445885) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf7de825a)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x121892)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x10616d) (leaf 0x13b846)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 11 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 4 2 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 1 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1f23dc5b877)) (.fork (leaf 0xfe1f43d86b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xdbdb024a)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c2364688c9)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10960b264)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x790da1ac35061092)) (.fork (leaf 0x18a2944a885) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf15db3b4)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xc4d82302)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x139842)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x10f1fb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14685c))) (.fork (.fork (leaf 0x105145) (leaf 0xe5dc4386)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb9d6c2d6)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x11361f43c)) (leaf 0x1fa3846e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c628c31823)) (.fork (leaf 0x1a626c49883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xfc5f13e0)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xd2d9e244)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12c6514a0)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 18 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 15 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 2 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 9 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 35 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xd5da4346)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ce38c33863)) (.fork (leaf 0x16a2644a885) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1015fb260)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x148860))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xea5cd252)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xbdd742e6)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xd219431825) (leaf 0x11762726c)) (leaf 0x1c237c6e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23d45c879)) (.fork (leaf 0x104a07) (leaf 0x142854))) (.fork (.fork (leaf 0x18220420831) (leaf 0xdedb636a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb2d5e2ba)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10c611420)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x11e21c07807)) (.fork (leaf 0x19226444885) (leaf 0x150870))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12d8aa)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xcad8e240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x125643274)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 13 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1141f5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12589a)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x17e2ec5b8b3)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1328b4)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x7f07e)) (.fork (leaf 0x18a23442883) (leaf 0x14c868))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xf05d93b0)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xc3d8023c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11e635270)) (leaf 0x400708de1b8360680a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1458da))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x128820)) (leaf 0x3703005c8b61682a04c038))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb8569236)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13583a)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc216410819)) (.fork (leaf 0x1a626c4a893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xea15429815) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd1d9c244)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13c848)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 18 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 31 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 9 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1f21e43b859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xd85a9350)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15a29446885)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x104e02262)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x43)) (.fork (leaf 0x1021fc3c841) (leaf 0x14a864))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xed5d3254)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xc0d7a2f2)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11ae2e26e)) (leaf 0x1c236450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1021f43a86d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12781e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xb55632c4)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x10e615428)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x15e23c1780f)) (.fork (leaf 0x19a27446885) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xf8dea25a)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xce595242)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x128e4a276)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 11 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 24 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 1 4 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 8 5 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1c237c6e8db)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x10a60d264)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x2a04c02803)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf35df258)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xc758730c)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x12263d272)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe75c738c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xbad6e238)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x114621440)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19231c24847)) (.fork (leaf 0x13a2644a893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xfddf425e)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xd3da0246)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x12d6534a4)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 3 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 10 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 35 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x400788ee1d834058070)) (.fork (leaf 0xfe1dc33837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xd55a3344)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b634c2d853)) (.fork (leaf 0x16a2744c895) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x130830)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe95cb252)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x11662526c)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1f23d474879)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x10210418821) (leaf 0xde5b524c)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb1d5c2b6)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10be10266)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x9a11406805)) (.fork (leaf 0x19222443885) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf5de4258)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc9d8c240)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x124e42274)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 29 2 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 13 2 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3d45a875)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd9dac356)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c23745089d)) (leaf 0x1ae2dc4b887)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x107607262)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x7c078)) (.fork (leaf 0x12621c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xefdd8256)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xc2d7e23c)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11de34270)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xca12422805) (leaf 0xe3dc024e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xb7567236)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11161b268)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x13a2540e815)) (.fork (leaf 0x340580a012223044010) (leaf 0x154878))) (.fork (.fork (leaf 0xba15429815) (leaf 0xfadee3da)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12a64d276)) (leaf 0x1de3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 11 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,(up h 75 [67, 91, 107] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 65 [67, 73, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 18 2 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 31 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 2 1 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 21 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 34 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fa3e47a875)) (.fork (leaf 0xf21dc34859) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd7da834e)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19231444885)) (.fork (leaf 0x1aa2d44e895) (leaf 0x63e))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x131832)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x5b036)) (.fork (leaf 0x1021fc3e841) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xecdd2254)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbfd7823a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x119e2c26e)) (leaf 0x1c2364688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe0dba24c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb45612c0)) (leaf 0x11519b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10de14426)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x12223c0880f)) (.fork (leaf 0x15a2744888d) (leaf 0x152874))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf85e925a)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xcd593242)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x128649276)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 11 3 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 4 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 2 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 1 2 (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 20 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0xfe1f43d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xdc5b124a)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1f23a46c8c9)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x109e0c264)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3105209411821441004) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf25dd3b8)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xc6585308)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12163b272)) (leaf 0x1d638c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1141fb)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe6dc6250)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x11c808)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x113e2043e)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1021fc2083f)) (.fork (leaf 0x1a62cc49883) (leaf 0x15687c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x12f82e)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x123816)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x12ce524a2)) (leaf 0x1e23bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 35 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0xf21dc3a869) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd65a5348)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1021f43c875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1025fd260)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x42004)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xeb5cf252)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x11d88a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xda19431845) (leaf 0x11862926c)) (leaf 0x1c237c6c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1f23a46c879)) (.fork (leaf 0x1fa2043e87b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xdfdb824c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x11a804)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x10ce12422)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1322240c809)) (.fork (leaf 0x15626c4788b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf75e725a)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xcbd90240)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x126645274)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(filled h 1 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 7 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xdb5af24a)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc5c8b7)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x108e0a264)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x670ae13c24045086)) (.fork (leaf 0x14a25446885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf0dda3b2)) (leaf 0x1822e450841))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xc458123c)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x11f637270)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xe55c3250)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0xb8d6a2d2)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x112e1e26a)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a626c4b893) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfbdf03de)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xd259d244)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x12be50278)) (leaf 0x1d638c658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 18 4 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 5 6 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 15 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(prev h 2 4 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 28 2 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 35 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1f23d45a875)) (.fork (leaf 0x1f21e43a869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xd8daa352)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3344e88d)) (leaf 0x16e25c49887)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x105603404)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x64048)) (.fork (leaf 0x1021f43c861) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xee5d5254)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x11e80c)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11be3026e)) (leaf 0x400708dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0xfa1d43685d) (leaf 0x144858))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xe1dbc24e)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xb65652c8)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x10f617268)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x3205c0a813)) (.fork (leaf 0x15a2344280d) (leaf 0x153876))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf95eb3d4)) (leaf 0x3a06c0d019231862088))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xcf597242)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x12964b276)) (leaf 0x1f23c4748c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 11 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 75 [73, 67, 91] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 30 6 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 14 2 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 1 6 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 20 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1f23dc7a879)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x10413f) (leaf 0xdd5b324a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x119882)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10ae0e264)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3205404805)) (.fork (leaf 0x18e23c44887) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf3de03be)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xc8589310)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12363f272)) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1478de))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xe7dc838e)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbbd70238)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x114e22442)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x19a32c2684b)) (.fork (leaf 0x16a2644a893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xfedf625e)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xd45a1340)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x12de544a6)) (leaf 0x1e23bc748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 3 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 10 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 35 7 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x400788ee1d034058070)) (.fork (leaf 0xf21dc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xd55a3246)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ae34c2b853)) (.fork (leaf 0x13a2644a885) (leaf 0x158900))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1005f925e)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xe8dca252)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xbc5712e0)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13683c)) (leaf 0x1c237c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1f23d4748b9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x12689c)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xb155b2b4)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x1338b6)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x11221404805)) (.fork (leaf 0x18e25c47887) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf55e3258)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc958b240)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x124641274)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 16 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 7 2 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 33 2 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1f21e434859) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd9dac248)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1722dc4c897)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x106e06262)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xf3)) (.fork (leaf 0x1021e430841) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xba13425845) (leaf 0x12b8a6)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc257d23c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x11d633270)) (leaf 0x400708de1b836050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xe35bf24e)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11b886)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x110e1a268)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1322540c815)) (.fork (leaf 0x1a22c44888f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd0599244)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x129e4c496)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 5 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 31 2 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 9 2 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1f22043c877) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd7da8248)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x13a25442815) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x103e00260)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x5a034)) (.fork (leaf 0x1021fc3e861) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xec5d1254)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xbf57723a)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1378be)) (leaf 0x1c237468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1fa1f43d875) (leaf 0x143856))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xe05b9370)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xb4561234)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10de14266)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2744688b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf7de83ce)) (leaf 0x1d234464849))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xccd92242)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13b8c6)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 17 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 1 2 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 20 4 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xfe1f43d85b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xdbdb035e)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1e23a4688c9)) (leaf 0x1722844c819)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10960b414)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3105209411822042804) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf1ddc3b6)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xc5d84306)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xd219424829) (leaf 0x120e3a272)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x110a1f)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe65c5250)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xba56d2d8)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x113e2026a)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xfcdf225c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xd2d9e33a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12ce52278)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 76 [80, 92, 12] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 32 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 2 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x106a0b) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd65a5246)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d638c35863)) (.fork (leaf 0x1aa2644a885) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x101dfc260)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xeadce252)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x11d80a)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x117e2826c)) (leaf 0x1c237c6c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x1021f43d875) (leaf 0x1428d4))) (.fork (.fork (leaf 0x18220420821) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb355f2bc)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x10ce12266)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xb21240c809)) (.fork (leaf 0x19226448889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xa213424811) (leaf 0xf6de625a)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xcb58f240)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x125e44274)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 10 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 20 2 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdadae24a)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1f23d45c8b5)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x108609264)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x2702e03c04005006)) (.fork (leaf 0x14a25444885) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xf0dda256)) (leaf 0x1822e458841))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0xc3d802fe)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11ee36270)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1288a0)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb85692d0)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1358ba)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14226410819)) (.fork (leaf 0x1a62cc4a893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfbdf025c)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd1d9c336)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13c8c8)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 12 2 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 2 3 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021e43a859) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xd8daa248)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x16a2944a885)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0xf216424819) (leaf 0x105603262)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xc3)) (.fork (leaf 0x1021fc30841) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xeddd4254)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xc157b2f4)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11b62f26e)) (leaf 0x1c234450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1021f43a85d) (leaf 0x146685286))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12789e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xb5d642c6)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x134838)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e23c2780f)) (.fork (leaf 0x19a2b446885) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf8dea3d2)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xced96242)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x128e4a492)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 1 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xdcdb2362)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x119802)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10a60d418)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x10a20c02803)) (.fork (leaf 0x12e23c44887) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf3de0258)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xc7d8830e)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x122e3e272)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x14785e))) (.fork (.fork (leaf 0xae12423807) (leaf 0xe7dc8250)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xbb56f238)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x114e2226a)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xf21a42c849)) (.fork (leaf 0x13225449885) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xfe5f525e)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xd45a1246)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x12de54278)) (leaf 0x1e23bc748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 3 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 35 7 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xd5da4246)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ca38c32863)) (.fork (leaf 0x1aa2744c895) (leaf 0x2b3))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1308b0)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xe9dcc252)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbd5732e4)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x116e2626c)) (leaf 0x1c237c6e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1f23d46c879)) (.fork (leaf 0x10317b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x18210418821) (leaf 0xdedb624c)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xb255d2b8)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x10c611266)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x6a0940a805)) (.fork (leaf 0x19224444885) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12d82a)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xca58d240)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x124e42482)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 33 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12581a)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1722dc5a8b3)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x132834)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x7e07c)) (.fork (leaf 0x12a23442883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf05d9256)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xc357f2fc)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x11de34466)) (leaf 0x400708de1b836068060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x14585a))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xe45c124e)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xb7d68236)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x111e1c268)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x13225c0c817)) (.fork (leaf 0x1a625c4a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xea15429845) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd159b244)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x12a64d498)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 31 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 34 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1f21e43b869) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xd85a9248)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13a25446885)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xc216424819) (leaf 0x1318b2)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x5d03a)) (.fork (leaf 0x1021fc3c861) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xecdd23a2)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc057923a)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11a62d26e)) (leaf 0x1c236468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x145683286))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xe0dba372)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xb4d622c2)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x10e615266)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a27446885) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf85e93d0)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xcdd94242)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x128649490)) (leaf 0x1f23c4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 4 5 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(prev h 1 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 20 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x10d1f7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1c2374688cd)) (leaf 0x17226444819)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x109e0c416)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1201c02803)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12c8a8)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xc6d8630a)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x121e3c272)) (leaf 0x1ea3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1161fb)) (.fork (leaf 0x1021fc3b85f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xe75c7250)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x11c888)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x11462126a)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xa213424845)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1568fc))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12f8ae)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x123896)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x12d653278)) (leaf 0x1e23bc6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 76 [68, 92, 12] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 6 4 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0xf21dc3a859) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x124898)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1021fc3c877)) (.fork (leaf 0x16a2744a885) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x102dfe260)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x4e01c)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x12a824)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbe57523a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xda19431825) (leaf 0x118e2a26c)) (leaf 0x1c23746c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1f23a45c879)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x11a884)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10d613266)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xd212414809)) (.fork (leaf 0x1962ac4788b) (leaf 0x151872))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xf75e73cc)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x121812)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x126e46274)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 4 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(prev h 20 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xdb5af35c)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a2334648c5)) (leaf 0x1422644b819)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x108e0a412)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x18a23442805) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf15db256)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xc4581300)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11fe38270)) (leaf 0x1ca38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x10ea1b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xe5dc4250)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xb956b2d4)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11361f26a)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1422741081d)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xfc5f125c)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xd259d338)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x12c651278)) (leaf 0x1e23bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 12 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 76 [75, 80, 12] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 66 [70, 98, 2] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 2 5 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 4 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1f21e43a859) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd95ab248)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1422744c895)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x105e04262)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x6604c)) (.fork (leaf 0x1021f43c841) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xeedd63aa)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11e88c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11c63126e)) (leaf 0x400708de1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xe25bd24e)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xb6d662ca)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x10fe18268)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1a624c29813)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12e82c)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x122814)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12964b494)) (leaf 0x1f23c474869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 30 7 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 1 7 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1f23dc748d9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xdd5b3364)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xb0559232)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10ae0e41a)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x5209404805)) (.fork (leaf 0x12e23c43883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf45e1258)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x120810)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13a844)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3d46e87d)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xce12423807) (leaf 0x129822)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xbbd702de)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11562326a)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0xfa1b42e84d)) (.fork (leaf 0x13a25449885) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xff5f725e)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xd4da2246)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13d84a)) (leaf 0x1e23a4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 0 1 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x349c51f8d1f143e28f45148a27134e26e44e489d913de28244f489eb13be27844eb89c7136e26944ce899f020a156c4474d1f9dc63b5c7548edb1dbe349c76a8ed91a3e3b744f6897d140e264c51089a7140626e44f489c913b13b8e7718ed513b53b8e7718d2713953b8e76f8ee313753b7e76d8edf13553b6e76d8ea913293b6e76b8edb13053b5e7538ed712d13a9e4b08ea712c53b7676e8a0e9dcb3b9476a8d271dc63b7c7548edb144628945078ed9140e347c4f689db139626ec4d5899513023b764ba88cd12ed347e50789df11c6278276cca0f13ea239c4fb4ee59dca3b7c7718ed51a4e3aa476b8a0b141a27d44fb8ed9132a26ac4dd89cb13b627b44f789df13b227244dc89a71326347c4b4897d017625d268fc9611a3e258a76ccedb1dae26044c1897712d237e44b14ee59dca3b546938ee31dbe3aa476d8ed71da627c44f989df13b6272c4dd89a9135626744ca8981130625d44b58023129a254a76fcea91dbe265a754c98b1d522632772ced51dca277276ac9cf1d662742772cd271dca2732693c9bf1d562702772cee31dca26f2771cee31dbe26b44d7899d132e262c693898c9dcb3b9477189b09dcb3b9476a899a9dcb3b9476c89889dcb3b9476e89729dcb3b94770895e9dcb344c688894a9dc73b5476f89989dab3b6476a89869db33b7476c89709dbb3b8476e895c9dc3344468789489dbf3b5476d89849dab3b6476a896e9db33b7476c895a9dbb343c68689469db73b5476b896c9dab3b6476a89589db3343468589449daf3b5476989569dab342c68489429da7342468389409d9f3b3c6694ed199a23b3e4508cce9d873b0c5de4ecd9d862eea765cec317713b267618bb69d8f3b0c5da4ec597663b0e44c8bb09d830024485800a9d7f0024484800a9d7b0024483800a9d77001448280069d73001448180069d6f001448080069d6b0024478800a9d67001446f80069d63000446d80029d5f000446c80029d5b000446b80029d57000446a80029d53000446880029d4f000446480029d4b228c44d88b49d47228444c88b29d43226c45188b09d3f226445088ae9d3b1fb40054e9b8fd6002a74cc7e900153a5e3f3800a9d2b1f940054e938fc6002a748c7cf00153a3e3e6800a9d1b1f2c0054e8b8f92002a744c7c700153a1e3e2800a9d0b1f0c0054e838f82002a740c7bd001539fe3dd800a9cfb1ee40054e7b8f6e002a73cc00b0f6a002273bc00b0f66002273ac00b0f620022739c00b0f5e0022738c00b0f5a0022737c00b0f560022736c757000d39ae3aa80069cd31d4c0034e678ea2001a732c74f000d398e3a680069cc31d2c0034e5f8e92001a72ec747000d396e39380069cb31c940034e578e46001a72ac721000d394e38f80069ca31c740034e4f8e36001a726c717000d392e38a80069c931c4c0034e478e22001a722c70f000d390e38680069c83001c38580049c7f001c38480049c7b001c38380049c77001c38280049c73001c38180049c6f001c38080049c6b1bb40014e338dd6000a718c5f7000538be2fa80029c5b17cc0014e2b8be2000a714c5a70015389e2d2800a9c4b168c0054e238b42002a710c59f0015387e2ce800a9c3b166c0054e1b8b06000a70cc5810005385e27a80069c2b13cc0034e1389e2001a708c4ef000d383e27680069c1b13ac0034e0b89d2001a704c4e7000d381e27180029c0b133c0014e03899a000a700c4c3000537fe26080029bfb12fc0014dfb897a000a6fcc4bb000537de1e480089beb0f1c0044df3878a00226f8c3c3001137be1e080089bdb0efc0044deb877a00226f4c3bb0011379e1dc80089bcb0e9c0044de3874a00226f0c3a30011377e1d080089bbb0e7c0044ddb873a00226ecc39b0011375e1cc80089bab0e5c0044dd3872a00226e8c3910011373e1c780089b9b0e340044dcb871600226e4c3890011371e00483870015371600483850015370e0048383001537060048381001536fe004837f001536f6004837d001536ee19980049b730cc40024db7865e00126dac32d000936ce19580049b630ca40024daf864e00126d6c325000936ae19180049b530bfc0024da785fa00126d2c2fb0009368e17c80049b430bdc0024d9f85ea00126cec2f30009366e17880049b330bbc0024d9785da00126cac2e90009364e17380049b230b940024d8f85c600126c6c2e10009362e16f80049b130b740024d87800a0b6c0034d85800a0b640034d83800a0b5c0034d81800a0b540034d7f800a0b4c0034d7d800a0b440034d7b858a00026bcc2c3000135de16080009aeb0afc0004d73857a00026b8c2bb000135be0d280009adb068c0004d6b834200026b4c19f0001359e0a580089acb05240044d63828e00226b0c1450011357e0a180089abb05040044d5b827e00226acc13d0011355e09d80089aab04940004d53824600026a8c1210001353e08f80009a9b04740004d4b823600026a4c0790009351e03b80049a8b01d40024d4380e600126a0c071000934fe03780049a7b01b40024d3b80d6001269cc069000934de03380009a6b000403280029a67000403180029a6301640004d2f80ae0002696c055000134ae02980009a5301440004d27809e0002692c04d0001348e02580009a4300ec0004d1f8072000268ec0370001346e01a80009a3300cc0004d178062) (ReplayFast.packedGroup 6 0xc8444e86f70dad41ce143889ca0e3223c2bc891d0af941be1f283e70c6541b61068894a0d714e42a088aca0d3223c8048ea10a7a15e2833ce190efe22b2832c4d309aa22b2831c8a707ca119a830c4df0bc9417e2ca859304a1417677a808f0c75416e44684d90d6e12ca82cc8a7092a10d482bc46911fe119a82acef503b616cc31d5053892a41461168250a09f1fd43f78ea4a09b1f7c823504b846a08b480590498c02225a823c18b112141162fd85e4a02b229c19d9014a08722944098852a0831d1481fc31f113940f610588949fd33fa4448503b911a231481b503988d6229a81bc02911193c8644f889d0d723c82816d02d18ad40ae8158ca4a06b40b462c5033a05a316a818d02b194d40be447875d0a8a15da816cc531d723152815cca11d7e328a7e0c5cf1f81407e44a822f203d40a61178895045e08b411a88970c02193a7edcfdb18d5409e7ed8c6ca04b3f6c637502398f60d9463e50218d2a1a5c44a88a9203f0fec105501d914a4064429501b86860baa80cc813102a405e0f08892a02b10cc2325013914e0ce4249843308d5404644790091d4214f42ba500f8b2a163c06e500d9d7a0e4a805c68f112d402628085151d41401e1098894a00b1dec3bc88a706ae227a801ceb707c60baa800c89307ca07827ffc6ff0dee3ff6147889c9ff706344484ff98a8e03ec44b4ff790a621544078e891d493fd6409881d1fe711844534ff1851a22727f7c28b11393fb618883071d3d3fae18b889c9fd31f7c0c64fe79eda214c74287d71d493f9618683031d3d3f8e4548d971b361222782cf0511493f8623388a69fbf118c4534f1f912e22543098f1e9fbb1d6c3b38ea09fb7319c75d8c689fb30fb47ebc82511253f5611782569fa704dc1264def890a37bc2444fd1876e22427e7c85711493f36453876b11013f2e2d981dd0c653f263c18ea09f8f1d843b98ea09f8b22440a781631e113f0e71a88ac9f8317247524fbf91263ef630086389f77180431c4fb987c611827dbc22d1151355e44881890316355c7dacddf1d453ece44883b51f63011c0c44faf9cb23eb67048ea09f5739647504fa99dea16cc0ed86329f4f02244474fa5896e22327d1c831112a10244544fa1886a119a7cfc08903c13e763f086f710013e6e1ab876f08c13e661a58347111e3e5e26f889e9f2b16c42d48ea49f27229c40988869f23010404780d49f1f0f941f68f8d910e229a7c5c31906421e7a7c4c43711513e1e44b88630aa21a3a7c2c73f0e7a1cdc06a804711393e0e4348f81891622a27bfcebf1d453df618583011d3d3dee3e888089ef307944494f77891222a27bac3b7084d3dce37b8f01060a22727b8c5090c653dbe44a817104213db642b88a49ed70a4444e4f69903a0fd44494f679a0a345268fcd1f18653d9668f8c309ec7347c6174f619a3e30b2757ceaf16053d7e7578b009ebb3abc57f4f5b9d5e2bf27acceaf15f53d5e7578af89dcb3b9454f4ee99dd22a2a7aacee915113d4e7748a869ea33ba45424f4f9dd22a0a770cee114c93d367708a629e973b845304f499dc2297a7a3cee114b93b8e7718a529e8b3b8c5284edf9dbe28da7a1cedf14693b6e76d8a009e833b6c4ff4ef79dee279279fcef713c53b5676a89d49e7b3b544e94d279a4e271279dcd2713853b5e76b89b49de33bc44d14f399de22682754cea913213cde754898e9d4f3a9c4b34f359d4e2592769ced312a93cce76989529e63341c49f4f2f914621b2796c8a310d53cae45188349e53228c4134f2791361b7a792c89b0d813c8e45084449e4322641374f1f9142072a78ec899003d392672487591d413c6e3ce879f1c9224e47504f1983d2224a78bc88d004a22dc0134f15805e2232789c6011e220fec44a4f118c021834787c21111293c36449822f045a225444b86010c6d3c2e11582109e1306444484f07914a1994782c81310a53c0e44e825d05920a1a780c89d0dea1bfc44f825d050d3bfe453876f11013bf637a88009df7204c40a81e49df3224c04481e49a3f30a47588c2a9d5f2bd47578af69dc73b7c51d8ee31a3d3bce05880b3112a3a7c2948eb71d413b7e76d8edf1de53b8e76f8ee314113b6e77b8edb13cd3b7e76d8edf13d53bde4ef89e11deb0234447851301262232779ca051436287476c89fe9db73b6c76a89d69db73b6c69389c69db73b5c76d89b69daf3bc476b89a49de326744cf8eeb9dd613844474eeb80c213744464ee59dd23b945464ee994fe3ad45404ee59dca3b8c76f8a7b14d23bbc7748a1f140e28244fa89e90172277a774cee11dca3b5c76d8d271dbe3b5453d8eef14fa29947768a5114723ba44d289b71dd6271c4eb89ea9ddf29ac53488eb141d3bb65358a69148223bc5214eeb9dae3b6c6938ed514d629a451c8a3b144e28a450d8a051dd226944db89c713ae279c4ef89e10202155c4474ee99452289c5358a69133a267c0818559111d3b967708ee514cd3b8652c8ead14b53b967728edf1dc6295452b8a4114863b844f48a091a3e28e4773ca2711da28a268fcd1f143d3b865218a4113be23944f04ee39dbe3b8c4f74edf9dbe3b544ec4edf9dbe349c4e44edf9db63b7c4dc4ee59dae3b9276dced71db6269a76bced71d52264a76bced71d4e3b4c4be897f12ea25dc4b38953129a230c4a74ee59dca3b6c76f8ee31daa)) (q (ReplayFast.packedGroup 6 0x18e47068632a3c7198c12651e1825a16bc4468891008a021c06a51df911e04b489b8890a3bb1cf48e251db81363a7a8e8c5e50bd2387c8e05121859e200489087d121e1445e4478eeb09b6445a8ebcef523ad47663bb888aa35347143b789132352224c409888aa35347143b789132352223404791d902a622428ecd0191115475e316815f03c146a68d491c50e561ccc8eb8897234a1cfc39e876f089a244c8ec91d11d51476683f812d226e22428d4d1c50e561ccc8eb8897234a1cf439f876f08aa115c3ca91a9025a44dc44851a9a0fe15dc4468eeb2351475e21a88a8a3ab3bac26b91a91119474e04a8e9e9e173c2c44a51d18bfe222c4208800a39f0ffc21751cd8f42472e2b985771cce40228e4c22b04a5355609480db1aaa095a8e3ce251d4947162268453114a0c748d08890a387151480551c19d2e3a928dfc8a9086a225a8dec47b115146ee706900aa373383c708900aa36f04b48dac08901a946ce8008d5b1ef146c60418e9ea35f180431d51ad88f622a28d5cd411d3d46a637a90cf234f097444f51a58a7a151475051a39dd6135c26f90871119468645283b50849467e1498299115546766d78dbb0229466e21984889e8b22942128fd110013b8e77590f09e67224c31d892b0c693b4e4468025117200aa777cf9d11393b862e485ec9d53164c2ca824c9de303cc74f4eed862e035276ecedd142d3b967728ee99dd23bb476d8ef71daa349c76b8ef11d523a9c4bd89751dc229dc5348f41017a27d2776ceed1dbe3b8453b8eef142d3bb67708a791e9a29dc7768a4c9dbb3b7476c8f4114313b7676e8ea712f63aa47788ed71a4e3b5477b8ed913f53a9e7538ed31e6224f449d8f33129a22ec4a74ee19dc23b8c7a18a29144e3d1452088ed1485466658385ff1609465e4548b93046a2e428c9cc491d6e312a8cad195113e464c453876b18e5464e8c9888f18e20d6c6395195a326223c639835918e1464e639900518e1464664c8ebd1935463e6558fd1195146366588ec1196545668ac88a719de3e24676515999da33bc8ac918b90ca225a8acccef216e33b28b2ccd522ca22948ac88a71fb2335a8b2ccd519ae456440a88a6a2b722a48ad9165114946260d881e4a30f13ec750516d9ed245b28c2cfa31eed460e0ba816b115546065df86b9178145fe5e88bd30da21b1c456517d9026215a8bdcd53115545e60208188a2ef029405488aaa24f361c6c28d81224d45d603e8091221545ce8799046a2e3193c44a516f912e1534305900aa2db21fc230516b911e3bac26d907b010e22328aec8970d2a45728b4cebb1d41459e30381c51129459666e83fd19bd458e31d8892a2c333f467f515f87f610b28aec6012015456e66e8fa319bd456666a8f6919ad455e30090f6a2ab3f647c65153914a0c642135151844e225a89bc089226d453e251824ca29b05940b088aaa28b229424e9144a29709fc455514982ce05e475151479126078478c83f3036a3a7a8a2c3e50849450e4fa851b13ed450625188a4a27f0274175513d9fa2202289dc89f0dce24bc3725139862e44de02380d4a26b12cc44651339112229a7b5c28911823daa7e8c7df1fa22292898cea91de144be4528319085544b65df86bf178144ae5e88bd304ee0a0c455512983623c62893c88f21fe3a7c0418112a243448440251259b3a426a891c88f20f6044404d90fea2430b3c863889ca23f145c28c8ea0a23b017c04b907aa237220c45351198dce227a88bd07b012e2232873c88f010603a408950e9a1d2439a88ac8a706721182889c885114d444637b879ca21f227c15988c5057144362ff85fb04a5442e1ae83611d3d442644a865112461922883c1e71125441609b8fe5a1ca3f94881d0b9015e035a880c89300fe3de287fc0e701de3a7a87ec8a50e7a3e8c42b50fb8dea201287cc6f30fa6203287bc8950d2a195432850f5912e088c6a38226a1e705c40b18ea2a1e317a42f28e971f2943be23288a6a173427406a88dd217143b60d881c50c7543ae44981b103cd43a611c8697112d439e34c8894a1cb028403e80dca1c7126c117824ea1c3224c77a8634a1bf216c45250dd81ee3fe474f4e4f8f42393c3ce4d25913e0abc69282b8a1b705a40b788aaa1b3223c08788e10221435e44684b9122a12d286ac04100fa0362869c88f00be043a868c895038a0842867c6f50dfe4336157889ea19722340158ff11ac243266f28ea2a18f20244998804a18b198c861c319114943062be888ea17f0c4c74f50bd914a02bc0508e9f07c60c4c2155049a092225285dc07d2173024474f50b7888222a285ac2b1113d42ce42c88a4a163045c44750ad913e42b437b889d04ba0abc6d682b4a15f39b475050ad8df60b3444e50ab9b2236c469d8e9ea153164c44750a7912a426c30681c5112d4296452874520f9428e42988a4a1430d847bb509fa09e3e0284ec0d7117a036a84dc20f1129426621388a4a12f225469e8d39041d425630086072127089444b4fb99f72229a848ceeb2089423e1ad834b06aa1e74846c6f5113d422e2fd86b0a1130d2c2304f6987ce3da44525087913e0b24842c25d055d420e454822f07f63dda840c7310e523a8283fc88f0af2245c2bb507d914a1f74429507b821a223a74cc89f1d321ba283cc08b00f63a7a83bc8950c021a7c32850758636) (q (ReplayFast.packedGroup 6 0x3b6a898ced72261482e675920aa2b333a48ac4ecf999a3b3a768cccb1da148566499214a463324490a521b9882486a917cc3f2435347e6138d1ea41f309468f4f6598463d9291bcc211ec93d8e60f8f62a32f30747b14f6198363d8291acc191ec13b1e7638bd69e773cec5e34ec79e762f0a761cbaf1d853b365d68ecc9d972eac7654ec997523b22910d2211d8d3b165d28ec69e773cec76252219e762e9a911cb812445487e5bf9222a44b2df4912520d96f64892913cb79244d40b65bb9226a4732dd491c523b96e648e281ad035247548ce5b7923a9e773cec91950359e762dc2914cb59245140ce5ab9228a4572d549154fdb96a648aa916cb512459409e5a7922ca47f2d3491f5241969648fa812d025248148f65a392409e773cec91e502596923cee79d8b2aa32b2cbc79dcf3b1631486679d8b1c9d5f2bcc7574f5f95e23d7a90bcaef1ebd3d765768f5ca0572bac7ae4f5b95d23d6a7accae71eb540c68188f58a3332b8c7ac4f3b9e764662818cae51e773cec565518f959e3cee79d8ab8a4272af479dcf3b154946365548f3b9e762a4a7a8cf3b152d3d5653a8f549ea729cc7a95211a4223d427a7ca6f1ea13cee79d8f4ea4233cec5384f4d949e3d327a4ca4d1e993d2e5258f4aa2cb45947a44f47948e3d2279dcf3b1e8d45965248f3b9e7628aa76ecf3b145d3b6e76d8edc9e833d0476e4f3b9e762842904ca151e773cec4fc51319e7627f2753cea722613d9e6808f66a2b7340c7b34f3592763cd2903c93d1e693b3e76792069da33b448ad4ecf9d9e4822768ced122c9485690a9210a32346448c65215a42a484a8c8d191231d485690a9030a32346448155215992e48528c8cc952321486e90d9216a43b487490c5193a326465290dd21b2049487690e9026a327464c7ed521ba436319290ed21d18c5464e8c98c60a437486c819521da43a40d28c9d1932059486e623921aa43b311490e51939886464a762cba31d89488e911920ca44b489490f5227a44e488291cd239246948ee91d9196a46748cc5b69236a47b2d1491e4eaf9d5e483a7afcf5f245d3d767ae92309eb73d6c9214f599eb249128ccd19915c23d5a7a7ca6d1e9d3d1e5228f469daf3b5c77b4f3b9e763cfa76bced71da93cee79d8f3c9daf3b5c6934f3b9e7626cc79c89791e6d3cd679a8f3112a1462e85b918aa5cb1cec44e52e38626225492983091d3e06d420a909aa5c3205489fcf69114d47368e6888e9fef3fdc45251f98b6a47e27f3cfe7114945ae26f916a9d6f3adc89f511789be445a8f4c50523d14b7e8c48892a5bb08b44545089a112229a80dceb720353dd67ba88a49f773eec4494f018dee3c028ced19d111d4b6e0f28892a07740ec78a4def9bde22a296ccebb06694b5e1148896a5ab088c44b52d38442225a968c48511514b3e34988969d5b3ab42c252cd8d16225a965c68d112d4b2615a889ea58f0a2444e52c5884a2292961c579111d4b06015888ca57f009c44652bd831e224295dc18911214ae63258894a56f215445252b590b62292959c691112d4ac63248894a55f194c44a52ad8ca22252955c64d11294aa631c8892a54f18dc44952a58aea223a951c881114d4a8675984f69de7028c779529f8db2227294ec48711514a6e24188a8a533123445452978dd2227a94ac6db11394a4e75e87bea523078c4494f2b9f463caa947c42911494a3621688a4a51711a445352898aee223a943c573111d4a162bd888ea507044444752818c6a224a93fc633112549f6089888ea4f70acc44f52799d6e0baa93bc2b9113d49d615b889ea4e7043c4475271805a2232937c02511193aae75584e4a4db1b5c44e526b8daa22728e3ce97238d49a6447876f24cf164c2bc5265836e184c44a5263911e0d5486c5261914a20643eb90b2a4bf38c43f888aca4bb1b8c44f525b811e496602180d4a4af1bdc4065255914e204c4405253814202bc74f52519d6e1c62927c22f11514936452849924970fec8f151c79d1a471a7d1cfa31151492645388151dfd491e30090a69d4f3a9c4bd5199a3322c22922d1991615490e8cc8b0ca4832d6c5af523f96b62d8291ecb5b16b948ee5c18b86a4732e0c5c4523797062e128cbd197172d48d68cb8b98a467465c5ca5193a32631328cad19518e946468c88c9ca31f463c656518da31a32d28b2d16519b1456e8ad8ce0a2b345646785231a3322c3a917d199162148b65ad8b62a4572d6c5b2522996b62d9a913cb83171548965c18b8ca4472e0c5c75221a32e2e6a90fd197173948768c98c4ea437464c6285219a32a31da90bd19518f148568c88c9ea427463c6575211a31a32da907d199162548368cb8b9ea41745646794ee99dd22a72904d16519b5481e8ad8ce29dcb3b9455a52058ba6172c7525203829a055475152019b52366c06d4fa387fa3e8c45251ff914a1cf432f8856a3fb0f5c1ec8ea2a3f736ac1b68e9ea3f31aec3df51f3912202f48f951f7a1fe08928fac89101ba47ce0f98190a3e33da41f28852a3df224c0f090011ed2214a8f6c73b126a3f448ee51eb8bf620028f4cef50a1e03548f3c04111194796449809b1ef1478e21588a4a3bf021c06a51dd884a22928e2c5ff100146a68d4888f238a113448991dd063e04b439591df1126204c8f0888b1fba1e3c706884b23c617fc4004e0d9126) (ReplayFast.packedGroup 6 0x4b4044901920f6055c77585e50bfe093447a88a8a7bf1a0c2f353dd912e39dc75f85d9033a480a9edc4c511594f5e2948ea09f7f22447df8eff27ad47e675e91f89f7f229c9278895114a224c7db86591f1a225c7df88611f2a4f663e8882d21654f5e9e4888f011241ec77588a7249e22544528f85115223d4116824d112e17fc7c68fcd0bca17a4430889f1c3e017c7f3888d125a16d486f87d11f814f56851892d256945e60a99178a7a7011c7f680d4a7a33fb489b53cf836245426f5cdeb24e94f3634192a4a7973bac2f253c9825a3bfc44753c781663a7a9e2c88f1dea023c94393c389ae22329e0d0dd212545a629491691d3d4eae2e293aaa75b3ce47a58f5315324eb29dfc08920f54ef6600829b17fd4eee1b388aaa7730c449b553a789fe1444750539d913e4e749d388f7216936866d0909aa76f3a5488c53b5957e2aac9d9caa322922a8279ecbdf17e6303c91b8c3d1e7a48c464692451876465c6048c0b18022ffc5f7829b17b23a7c5e9828517a13eae7338faaa76331ec63e835f06c63a7a9d7c04726464aea9d6caab1e9e2a8c7a3864313ee3a9a9d5c5bd1d494ea635b925ca74f227c93d90cd04b24e729d2ce9f24a606d484d53a1a4a64e829d1c72b0e6646929d0c40721354e7e0db81b125994e7605480a5233e494a9cdccc123fa32fa9ccc89703623bec849809521b94e5e4478ea1234a13fc860539581b64e34852889ca72722a49c8c22d112d4e3e39b9110a71b036c46580dca717229439592b71cae1e8a9c4c893111e1ccc3958ea120124a9c70a92c2a70f469444b8ea1036214fc84953858a9214fc75053839eb22c7a708d2b91c224ab29c0c25511ea09329b9c89f182e4df49b9537f8a76150c456537d977e097c5e0537b9dea4a1a9bcd1c504994dde047888ca6eb399c7505373979248dc5ef8c3d17e63cf46049231232e323461d9244a1a33c448688896a6e3223c87f927ca6df225488f8ea10c224aba6a7c25b20193476785909b1a3a353c455536d8bae1754752536b84b249e29b4c73d211d3dae7b5889ca6cf223c26b8503250d36667f88d9920e54d9644e84d709be223444f8f03808a3c0a9b1c8a9046a4b429b0ce591e354d7e5649205158d45ce45f815922e54d764498895087a06c48758f1907e20fcc87990071e1e4d6e69c8da91d3d4d6644791a521814d5e0649016a6ab330465f83dd07b622aa9a9c6f525ed4d464ba804912ed4d3e58a9167162d4d36660904f197d4d2e551817315414d261f7826120194c6e1f7931aa29709d48a5534781923c628ebd28723ae1792989c5ed1dc24c4a9a2ca2901e2289a9a1cbd305022f42791c7a3126e1e7a842d085113d3eae7078faa9e633cc479153418fba227299fd0f320794cf688f882f22e14cce70f85cf26654cee6af8fb4a673227426486b724d54cde88b85e4a6671f54999533583663c62999c7db1d494cc60d99106a30f142c8c3532f89b61792996d0f311294cae75286090b924aca742d0a31d0a3f3a994c8a50e8641f2993c4db20894c966d49006a6470ecc1d68ea2a6430f3498fc26b20194c7683e889ca637098493c53198de6227a8c1d1c7100d3cc6798823ca29b45348c18ea2a62f1b3436288aca62b173c2f453138b9e3a92982c8971f1246fc98253119b1e3a7a987c1d51e1d4c365f18bdf1daa2fdc5f98c0d181248dc8cb8c3d18763cf49228c8d24614c2e2019098a37f1a548df5303a6062242984c7d110123a2495b5307886222a2982c60125654c0e87992bca60310d445452ff808a223297ec08101323a7a97dc40323c54be6452920106124a3a97bc79f1cae3c6a97ac31d0e7e2292908cbed180d46365f68c02a47f2f145ea4ec5978a2f6a81ad0351d8948ce9198ec4a32b465491f5031965a48fa91ecb2d247946668cc8b1aa4332aec5665213a4262b4a910cabb15a53cee54a8aa69e9f2a545565165a2ca3d3a7a3cf471e9d3b1e7638f3b244240d681a9025a04a46568ca92192062463e8c79213a4263d467a8918ca39b393c8e64f519ea2459490851f98fb247e28b2cedd22c93b5e44088a69d4f3a9c76b4f419d4e3d0276dcea71db53ce67538f389d8f3a9c7634f3b9d4e3cea910cea7244140d67539034a04b3a9c81251959d4e465290ccea7243140c67539030a31f3a9c8c752139d4e484a8c6cea723193d467538f50a4233a9c90851659d4e4592898cea72261482675392089dbb3a9c76e52f38f0a1552978c7f90dc14bbe3fc86c2a5db1fe42ed52eb90e621c2974c3df00414b9e20582709e6311242234f37889203fa76fc86f106d3b6e76d8ede9e733b6c5184f419e823ce2898d131145948269048a2c9daf3b5c5164f399dae28ca76eced71db9482e9058cfa9a4f482c67c4ecf998e3b3a7abccc51d9d485690a8cbca46348c465e521ba4363d5a917d22f1ead3cf690d8c849a3f304c68f520f9826483a76acc11241d3cfe5f38bfa9def2f945fd522397ce2ff2761cec3179d48a69149222a43f48a490f5033a066487a7a4cb2516793d365928b3e9d5f2b747574ee59dca2b127a1cf431e993b7e76f8f48a26344c45094ed79dae284a904ced724113cd64a78f34a40f25349035243929e481a8c8d1911975487690e92429eaf48746435245a43a32028c9d19318fd490e8c98c829daf3b5c4fd4edb9dae)))) (q (q (ReplayFast.packedGroup 6 0x3e7437b91c50fa61f647528e2725023f6494783f9115150fe45380891126021c44685af0bda225c9f48f9d287e51048ee868322a9436645393e1112250ec3b89435287a06aca1c8089112604b49f88087111a16bc2f284d721b201ec045942d20f250640799441914e02244498087111a16bc44b8ef5025a50fc12888a9045e2254300904b10f24a02a1fc499115150f69f0812d049a126445450d7a1ae38a42f3543ba87202244498087111a16bc453807b011604b4a1a92a3104250ec0d593f10bca135ca1e83090636506444e86f7112e47143e99312a87b50e4043888d114e04b404488930b5e50d4045807b287606ac2f284d727e24a8c41088131fb250f4a1f8897283251048f192c51b52061c06b5441893222a2a1fc1ab26261f4c37b91c4a87b22748d08499115150ee096824d093222a2a19c7d30fb23a92a1cd439025a4e6444e81ab2866431c453812d282e1bdc8e287d30fb24742a1cc12d049a12644545433825a4e6444e88a7286650e4251831901aa1bdc0c391c50fba4b147ec92a2a87350cc0969399113a06ac86394350dee47143e987d928720c2419083130f3a446c8e888a91d263bac2b484991d4a419c83d825121fe3cb49278235112e03a444a8fc10c1e4b3aa1cd433025a4e6444e88a70dee47143ec87d303564fa47ce90c7286a03540208181111a50e495193f121e216bc7ec84d726264be4833907b112e039c7965439914e405c7ec92a2a86704b41268499115150d6096889f286a225ca198089010e224c44685af265e06ac12a822d115150cea1a8897114e04b444f93992866227418c830906420c4c87f876b0de21e749d4888d287206ac8e290c70fa650eca1b90f11dd615a4858543b8836383c128543984aa08b445454379126054c80b53a9913e136c9d45435825a227ca1a8089010e224c44685af265e06ac1268499115150d6453889f273222743b58fcd0de2446c7ec88a910c2126412681ab238a1f4c3ec8ea5262616a42d69016a8674e6444e889f01aa010444684db0ed64ea2a18cbbf0d7a2f02a17c7d90d764a4aa16c89d076a011c06b8da728574b1c47b8feea85330045ff829f052a22aaa13c3ab1d4542fe18490bea733011c9cc5425924e4a02995d32b112d508e0799078a843100c84d541f845e2252a0ece8920ed506e5e9827d17a1506679690ff2505505e77587712815505631792a2a827496c44e4ef38a3e3bcaa08c3eb26d5503e87f9066a81b4f2c2f2940b8ae241eaa04cf7f2409501e6e994059be63a8aa01d07b11da0462979cda921314f76858907b25db351c7965067a162234c93e52eb863622729ccc31b01a93cb619e83511d3d4fe643093929c1f08b445453e1914e22949f087711c1e224c40992a2a803369c74f53ff84ce49ba707ce0f114e4f843b888a511224ffc4078811280204e40968137111e4f1488d90191df6055c0a993c3111a135c83f92870bce39b49d386831d3638ac7018eb90e56393c44b93f91e5a4e643d18e07037a20bc43a92eb1c323eac83392ed0d464f743508ea50b764ac2a00c8a5114e4ffc4488e0f27c209540d5940125e6223aa00c08920323bec0ab81530302223406a80dd1b1236746a18e9f067a4cbc44f53ff914e4f843b892a2a7fb398c3be8c0118f64c329fdcc01053a2ffa9fcc895112e06c49e28efaa7ef494c06d53f59d763a7a9e6c9f50a3e27da9f9c6810c793efe5988fbea7432254929909b080e3a7a9f3c54927cd383e45393e10ee22294707889310264a8a707c8a9045a225c47a88a727c21dc44528e0f1122446c9d093f3279a093409c93c520324f7e0ab8153111a135c9ef907ea79b06ac9e190191dea023c44684d727994fce0968089049a40640d593c2a743223c0968089049a40640d5815703024f2c06a80dd216236246ce8d3f1b623a7a9f6d0731bae3a8a707c8a70ee24a8a9e4cb2116694ea644f86f1275144060da91009f7f490491d8ec8a7c3229445393e11f7e224c4098efe9f7f229c9f08fbf112222949798139025a04dc9e492e11026203c408876f22364f1480c8efb02ae054c9e1888d0bf2135c83f85e7250e39b470186831d364e9c44b872b25be06f479687a310ea4bac3c08fab1cae4bb435193dd0d423a9471292b0a5e7229c12a85ff27861dbc9248eff22364954883880f1022406477a8089012a023c9e2888d0b0e135c2f285e9254a16ac70186831d3639b475288970fa243ac0de93e710123cb43f98e89238e21dc97592f30d46154c3508e0f25614f867df8891114a229c447812d04aa17fc9f093ed1126204c7c988a90ed6227c9f8907b21b23bd40458087111a16bc2f68f3324fe19fc32c8897112a03bc87f916727414fc69e5805f27df16bc44653eda7c2229c2ff888f025a2294044907b1dd64fa43b58f85113a227c89b805f060e0c444469371112e4f2c2f481570b6a40647e087d110123a2486f53e18bfe223c09688a527c2495444953e1911e229c044907b25464f2c0ab9018a7d31bdc9f44fbf912222944538fbf27c222a447a822d112e1dbc88d93eb9026224c9f590191dea022404793c5111a3aa426b85ff279b4f342f453eb82ae054c9e1888d0bfe135c1268ea90bce04b4341907ea7d31f748e253e7a1ba14fc9f2ceb91d414f8e75f9202a787055c0a993c30bc94f864098893111e) (q (ReplayFast.packedGroup 6 0x2292a8bc401251954566468ecf19164642a89cbd30d962f42a88c8950c024aba717c315234138b67168e2f0bd9543e1158256aa1b225c3008f86aa170d2483d5509a9d20f949515507912a1a5444b5505a86e2232a81c8972a031a5444a83fb115153fe3168f18a6c33f1c9444e099c124d843cf4fb59aba3ed2a7ed02f111e4e9c9cb8769250d538e944945929c53d567e8841d21453abe02191029cd7227c379913b24ba39ac3598ea0a75b22a445384311f02379c945530d811e037aa1ec8a708620f2c81c5351a6a250f2a55ccb929564c329fed4ab19724ff29b9ccb929564dca79ed4ab19723cf2a18d43126a24eb290ed4ab24393b1ea1893511d8d4096a1893512049463e9a89431231d3d46a1893511ea13b967728eae9d4f4d447534f41a6a23d02898d351226148269a892089dbb4d4476e5213a6a250c49094f4fa8623d3a8b2d35122c93b6e76d8f549e734d4479c522fa95648ba8cad43126a2465290dd4ab2435485665c92149e7750c479d5231997248c28c8ccb923214916a559244a32752ac8c95035a6a250c481a54fba8622a62a7cd43115353ba67748ab2a9ef3edc1285485a90a224aa7ad2a90cfe17b2a79c34d06964a8aa78c1ab1f3953be18e92e4a9db223c9b890ff0ee2419c9d454eba23e45c2a74d2e107da2292a73cef50a1e405aa72cfa308264adaa71c79d1c9e1e843999374a9c3012444854df846a22a2a6ed265042e51daa6dcfc1112d536600988aaa9af17fc2f654d59ed221ec7c48fe0a9a7141432b92a6a9a3223c8d292c2a847223c94194232805533e452872f0cbe53364178f6ca1bf22943e8882b21bd529ea5388a69e633cc411d54cb8b9a171c45654c980be0d5483d54719dd6136ca38907aa98f3e8c7c054c5867e43baa61c43308d93ed66f98fb4a983224c1f29106a97f225c9658929259952f69d4888ca977099c35c889ca97310c47514d2b9a5622aaa5bcfbb112951eea3d8601112552d63599250a96748d47b0918da8764632a58cd591d45525e45291a1061e525aa57cef51dd615ac93954ad8ec63d0e431911a9dcf223c3b792c31f561e8a932c1bd24ca225a772cee9156e3b9276dd3511db6290c5208ee71e8550ee60a943b182d52ae62e94ab113a4bd462f54ab98ba1cec62f4ee99dd250c6a18888d11222a440ad8a8ea8632a442db8a8ea6a34d444484f439e723d0a9bed37d28622272a54c5ad0b523c62a44c3f12911502e775940aa94f0f947f954a5a57a233c78454a381e6153474f8eb91fb9528647d928ca91f06d4a47549f808e0c5c06f549d914e3e24945549b9d063a92a4cc15103d5525e1828e9ea92b2efc1338bc0a01b057480651f7a3ee225aa49c31b2589524645383551fe5523e050909aa91b066444b548b8d2a1ac2794c0d501ba36746a18e9ea5df4bbc4148f28a91305546a7c3b31a9d521e90c9198a90b025c80b54839a7e426aa40c88d28ff0974937527ba16a23dc93d547d8b2e1e7270bca290a9a289a709ce131c2e402aa3dd2650c023c62a3bd477112d51e6452920106124262a3bcfc1256551d69d592aca66b053499a54739bb63c3aa38c355113d51be11a88a8a8db097c44e546988023c3a9f0c82d256d4fae30592a6a86b229ca1a888f0ede22449f581ab286a229c9f092a31fb251a409c8137047e0914a3688931026519c44e8f9d0dee4b14190879ca8cf0c6c8d0546d911e229c88d92a303564f0c9e29017282a208c410863128d64f2c83085ed2586223444f86830082225c937826904ba4f9c44e92d50dee48143e991c4a8d350d4447911b11224fac0d593e128d2227486386f71d2647143ec87d328da224c7ca9313112e519c454546d914e474426b888d25463f649e1808f202e505498988a928ce225aa34d3e1114e50d49518fd9223622449f581ab063651a4449881323421264454546b89ae16bc2f25469a7323bd418d888f1f22223426b92a50bd21a0c44b88a928cf126482853eba86a223c453876f286a22449f093eb112e519c24c88a8a8cf094c11688a8a8cb378c90153eb914e446c9518863115212641268fd304a604e49f5889d28ba5194449882320d21bdc72754659152229c88d886325463f649e293df202e208c31490691cb2518e72b9028a7bf4f7c44753eb91521264453888f25463f6488d831b27d64682a13c3b1284d51868a5942aa8bf1264454545d8f4224c43d1545b82a23c62a2cd2871c164a22a2bc88f09ae41fc9438e67274d515694392891c16399c8405453911e135c2879286a8a347f47c053a5912a0db41b593a4a89f1494958544d813e3a7a9c8d0772721512e5e988f917a151265df826d1781511e8d292a4a88b1264a21c22f04a150b61158250a2ab2c549328b16a87b3ce45148a270a9250f2a20ca290a8e289a9c1d23b15a249049c18b30a7d331ec63e943f86da0dac74f50d993ea02c44fb543d941e3d04a1e89f4a877300447e8bfea7af0ebc7514e11a57238449eb53f1811e224aa1eca0f1e823ce44fb8a271ff23bcaa1ad3e1025a2244a1a94390112022c043807b112622342d7943d03564fc42f285ed09ae50ec184831b2832227437b8897238a50ce2e785c9286550ee45393e1112250eca1a943d035650e40448893025a4fc4043888d0b5e179426b85ed00f6022c77a90d9287e50648638e9727d2) (ReplayFast.packedGroup 6 0x5836317960d266e164c4478139277d4cde09c824d0bfe4cdab06ceeb279617942fd960ca403480418491e2ac1f2294453960f2c22165c2c9888f0272022419f95e506a642c49cc95f1113a0104a5e5611827209342ff85e509be136c447888d067e0d4c0a9905d03d642c46a38e9f292e366c7ce889cac1f3bac9e585e50bf6583609c824cac173a7489d5609808251ac4465607886622a29e8c089271a350c9e85603862202541a7936aac034f9c96b547189ae51c2af7d5ef1026229c09c96012c060932b02cfc10bcd580e24a88a8ac03204c45381392bde2064317862929ae17fcb0088952c06225c7e0882d0fa222a44048495238e41dc12856039026229c09c95ef20a622a2b00c1391026229caf788a928871254a2155ff892a22a2afec56920f557ee90295daabf3229ca6a8fe1233b10d4a3b5089914e128484455f38fba2002af7c813114e165c35781390c5e187431485e51dd657dcaf795f3111a53e406e8d9d0b26223c83d90b1233a0d4cab655f78112417444795f5a8d62232af7c6af0c5e204c45385e5027257bc44695f3a8d651c2af7c6af0c5e53a440988a70b2e179477581392bde4a2c7f088ff113e137c44790b106a60cfca7c95f181ba3674ab655ef9026229c24a88a8abdb43947f654f980822242767c88f200a5342a5cd2d1253a1014a5c540dabca50328c8d1911d9d3ba67748ac29db73b6ca7c4ef393ea27dc86c8ef3112957ae3bf8781115957a60e281b12501579e2db888d02be16cc44955e58ee20d6c4535419a832223a9aec43b26b9528e07494a2a8e351c444754558f0e51528b9d17311214ebe9d78890a6134c2445255e3a35e224aae8c0412ba15676ace88a8ab83570444755bfab7e223aacfc0892b3d3e7e7cf88929bf716546fd55e189323f52a56d4ad114d4cd699a8892a993532444754d3a9a6224a9e2c0892789504618794109eab011c4485467a8ce2292ad0c0952b414b869708f54aacf559c4525489879a5222a52d4a511214f2e2ff93caa0cf419c44755df887211b2aeed16722a1576e44b822d086a4542776c1371dd9576679a8017248556565f78bf12b2a2faaaebc8a519ca204caeaccf71a4d574e45283fb217a4272ae8d4e1008e416c44e524b914a0c6492555cf87f65722ae6c8a5094655c2ae5ce51216557264098fd723c5567611b959cab8f4a744799298ab8b34b445555c3876a0c549624fc98efa3f22ae0c50f09b24a1a8c0d4492302227aadfc58d0a0a4a1aadec5930eda1e72addc891008e56e60b883ad1ff556de77a80892ab156d67eb845323163e32ad9c88f0b1e4a1aad8cfd7231656acad3840f1f9d3f5ea748fd6ab5f1dbc93e55ad9f464ad2ad5cfa32316569aad4c65b0d61569e45482351eed569644f876b275145e68bc8890ab472c549328b16a81f503c4474d9d81aa367406e554d912a06c4aa655a186260fac93c533fa67e22527d6ce5b1f5a4abaacfc8931dea021c9f7927eab3b0fec7c0553daa7a3a82acdc8bf24e156667f190feab2f3e8c20c8fceab2b2fa4a25923eab27225488f92aa9e2f223478b926f257e00fc69488aaa907351ca4155919dd61792ac7cc3b2a5d5636453875f223546ee77585e69c17382c8dd553daa7a224a778c0e91de1562e7b2952f187656268cb8f6328763012a75c8952afa19fca7552e7a5ce0f42ac3c3fb085d56160a98157265e2232ac1c8611d4956060a98890aaff101c94d557d914e1d7c7a1557b90c2546aabcc1991efd4ae688f92b89ee316bc7b8511da23a223aabbc88d02a6017c022825d012e49baabacf03112136866d18da09e073c0c44e54ef914a53bc9625573911e16349b35571914a0c64962556f8dee2002ab6cd3f1d3d55ae8f385e69c3b3a0470e8ea49cb74ab472d92ae9bf740141bb8e4ea4d749ac6fd9294aad3229c3b7911aaacf4ad449592b6aacb378c6ef8f80aab3223c2c99558aac7494c7f680d6aac33bac02f85e50b6a2232aafc88f20f642c41a990fe9b374b146cd928c9fb33f64409928caabb1dbc3d1555b8ede223aaacc76f250d486e76a8c0d246e30f460491971876486c60292351872487490a8c8d2047323c644902323253ade1f5830b068209a475b55579b6636dc84155559452289ca2090dd112d3dfe9af951f1efd521e91d923916d648f49e494869ff328a47fc8a26aaa7322c8c88cc2aaa3223479a801b248553ee4fa80a313ed3d4e7a994faaa9f04b409c9288aa9b494c84d554b9b5e36ac841500d84d64032aa4c26d11194f2656485d1158d4556906922516d6409c8aa93c8aa5f30f490d92452a5d54fea9f8bd2aa8f223c2c79366aa8b141c750554383763c62aa0cd391a8240eaa9fc6cf17a14b2639587331d4137c66f892c8aa7b3e54706553ba8de1a941274f25913a227c12f8f24aa73515c44655379126054ca425535a1e654ce0d98f0ea88f223c9d39446a2fb229432c917ca6fb224c2d7850f2a52249c93f5449a8924df44465531810a3a7aa97cc8d246154b67d19170aa572a8c9d58aa0a3cf16cc2d791e72575477e02091deaa53224c2d7850f2501549e39d87372131546e449951b1d49549607590daaa471dbc2c9879ca69f2c5458b934f0c1a225aa90c6032551547e5648ac72a3b17440ce8896aa373e5430492a8aa33225c417882d234a3f04a5f53d5a7aa))) (q (ReplayFast.packedGroup 6 0x51ac7fd889f111a378c8068d8b1d4635840478f149b174a344468fa31b364b144538ec1011e07ac9378f1503ea362c6a488951d3e4eac75d92ab2b2650e4ab88ee6ac773e8ca37963a9efb3e8c44882532576411ca3781552c7707fcb1d8895255a53ae76093aa9c6342acb0488912bde18c4317861d0c5253a424f8e311fe645b4236882129d622a424f8891251a3e8c21a843107ee0fec23d889724062254128910d04a63fec9e594d720c24c4ca35889f0b8a2234956900d0ce63a8c9618d6102123c52a75c49f076a2274a759111115210cc7be91e308f644347ce54eba9d610c445454eb8756509c90181bf29d607ac446808328a538c685588912bde18c4a7490052c5e38c2a75c1bf29d538c624f879d211e1bd437b928728a6227c44e8eeb111a0cec12e81531da6525a855c8912bde18c44098847114e127c8558ff5200a423cb179453271e1e74446889d00820ed418d8f00a15718a444890ab0bfe204c4538845107a2064317861d29ae4f0ca358801101217948e3888d1c6238cc26f8041113e0f2c1e690d7275a3fec87992ab1c3641946fc8e0120ea3c029d6c3b50dee227286bc8912c763fec1da86f7113942aeb048813114e127c422883d108e206444895ef0c6218bc30e862929d2094ca3790ab1fea3f846f490d7113e57449d6963b02aa0ec495d50d791220f34b1d93ad008e0104a70889d111a1bdc26b926d1016179c86b8e8b23814eb644890471e1258fe0a69426a1572244802908f2c5e514c9c7888d113a054c7d9563ba1e645249565609912258242fd93c2ac1318a4af7962b1026211440c862f29d258242fd963b1dfa227ab1dc8910bf61ac4a6f88a7093e58ec8558ffb2c7e2274a44889d10024f2ca3586ff111a0974865907308324eb2b1fc6f7100142ae1da8f9d113958ee44885fb114e4aec784841707620ed41d593ad113a3a8c8798eb5112a431c8df909eac1322442fd9608ac633bacb185633876243cab15d62b2c66229c44895ef0c5e18a4a7485fb0d62127ca6f963b21564a34a8088972c7a227c82c88a8ac7b137c82250ab87620eac20a817f03064eb475190ab2a0f06e40d99506a157229c0f58f0f0d2a46fc7f08fe32156424ab1dc8a7093e224412b80cf2c760ec41d584152c7a3c249d690f31d4622546ae8d5f0d2a46fc8a8563da75a480ab1dc89127864aeab1cd1bf251558ceb1595ef2c660c6c44e5637aaee227ab19c73b063258cab1ace03218158ce3b79110a8eb51d444a5631a00a042c943562fa00a58b67cc834b250d58aea7488912c564b142fd83b51f3a2272b15c499115137d696b8df5212558a68a88dbb25ad589e5f5944b17d157de400932f9d062012873c5fb2b21588e8799006abdf57bcb1188a5093222a2b07d6131119588675894ca9b13223c044831326e1589644b8e7510c251dab11d5ef2c4653a4b12928d1f46366c9628d89111e04e412685ff22de0944b10960f113e18bc30e86292b22448c873932f23b6419c94180831e59476e44780e901e63cb474f8d8f20f54cbe99792cea1cf04e4b07889f1b1257bca7496251b36448c447916f0c3a229cb0e949111fe402c83d928321ce03cc8ed56259b12588c09c95ef049a583c44f862f0c3a18a4a7488910306061c4478139114a09342ff95910112419c0f58d472c4a57dc83d91e306123cb2b12c88f1b3a3cb4ac8907aac472244b1196212bde22941da96251139588ea7495ef2c462274b1096258dee47aab11c8a506364b12b10d6210bf618bcac896230272583c44f8d891fa253a4af78d9b22463a1c73d862f2626225a891c88f22463cb41a88083281d588e7e894e92bde22949468fa30c3a18a48b792ad07f622a2b10cfd129d257bc9468fa31cf604e4317861d0c5209448b79621249e4ab2b10c24d0bfe3a1c989889720a222a26c4c1391b12164c82888a8a9d702140f54d89827236242ff85930499587eb0f88a69b13583c44f862f0c3a53a46c4961d29d5587e1a38ff2ac3b229ca6a88ff293953ae8b7900b0ab217928b7c1390d524cdea3782509b1318bc30e85e50ab2164c2c7905f28de402c8c5961b90f650d2997c821112e493c40491c720ed58369258894a387225c43191c2ac1f04e4af7862f2c1e5834446932f0bfe17ec126560d8c52187431795ef2c1a2254452905d0272586ca2288a8ac3704e42c985972c3642c4b09907aac1b18a430e862f20ba04e4b0685930b2e586c858961320f55836a7486290c3a18bcaf7960d2c1e362482e8139049a17fca6b93cb04a24cdc830946f22de4144454516f8ed6208444b8fc12162543444b882322de462c43d9435223e53ac74892aea2df42c46d8888f223645bc1a98ea11d724efa6c4c139114a3624a2288a89b13417409c85930b2e586c6c4909d0412478ab0dceeb0bf617926c4c8a5062642c483d8db12be2010444856139b6253e4b098d8901a958661da92baac1f583c452561786263ca2b07c4991151585635f888cac1b57bc45288a7093e229caf7862f0c3a18a4a74960d1fe62244b0a8593111e0d54b0756159fe604e412685ff0bca583c26f9491111d54c604e9530abef3e8c09c825128de09342ff852f22e222440f881832bee07aab06d4e92bde18bc30e86292c1a0ab4b078890ac2753e4af8561187f2478a9dfd0b1111e557c74f80e92015) (q (ReplayFast.packedGroup 6 0x59ae09c96658dea1e72b33c43b21dd597eb2f8890acd33a8429f8897045a10d48495663a8862252b2fd65f2cc6189c3b684df250d598eb2f964b07ca3da4b31966909be1db49435601845a22a2b34c62d09be1db494496692c02094c2ff85e4ac0312544545669914a428c9d192dd112d598eb31965f07ca22941f98fd103ae07743e887d70fba2274b349601008e4aeab00d0710bfe08fc26f92870bd21dcc9028fc12c02225ab34cfd10c5a435c95d85ff2cd1598eb2f83e5114a077c7b496612cc61f7444e96670bfe5994316966989be1792b33c3e5114a07740ef8f852ca1599626f876d250d598e4528f8521455986b2583e5114a196444a94431151597eb2583e5114a3da409c965f0cb22254a2188a8acbf04e4452965f049a17fc26f85e50bd222a42d8944320a6225444b8fc10fa220b4859565f892a22a2a54ce971d264acaa5ac88f254a52d48d2505b9f8e52d2a70d4e10082435c44685af20b541b644a900711e641b2934c88d1e2a3464a6c55119a7e424ab27ce9b259d59663b991a4ac973da41f288a50cc6592c85196590fba2272b2cc8912cb222541f881d71ed20f9445286632c963f3c7d1964f04823c3c8798ec102fa17fca888e8503ba077c9348f950bca469e775947109be22348d3926ea4d33da41f281df114a198cb2588912c9e075cb2c8fcf1f460904787889507e243cc7608fe70bfe49a477594a90bc949a6448964f03ae3da41f288a50cc6592c7e78fa32cb20904787889507e243cc84d951107e6077c858907b2ada116c6f7564f87ca2294331964b03ba593cb28889cac9f0f9445286632c963da43ee90a2aa233da41f288a50cc6592c7e78fa325c259640eb81dd0486091c84d80bd2575592eb2c964b07ca07741f981df07e254444528737113a593c12382430e661cac82088951122594ca78804724a64aec75d8fd10bf63bf4096889f0496223c19d83cb20124e1c93490eeaa230f9439e88a4a9bf3bac860564da2a2424c7da956d091d597619d889eacb739b49675659acb222741f288a50cc63da439b907cacb35964b2583e5114a198c0ee81df07e23da4b2d965d1122165cb26964f008e09049708fcf1ff622a47da8495298d593e820964eacbb596cb2c964b07ca229433181d703ba0fcc0ef83f11ed2597412094df22a209242cb938d2c9e030c82090a31f9e1f5c7f491850b262244a7582072ada223ca88927d01460cfc9e9565dacb659641f285972c99537e34a94df22a15936452866303ba077cb26964eacb70f94452866303ae592cb2d965d28de17ec358565da2a21a542fd86b0acb7596c1f88fb52cb20f9445281df2cba1cf497a964eacbb0f94452866303ba3da485188a52caa3fa2b2dd6592c960f94452866303ae07741f981df1ed2596c35888910bfe22947c29650acb72294331946f0d2a424c4548495298e4a747e7956d0e7a4e32b2cd64b07ca229433181d703ba0fc47b48243048e596444e8891294a596c8a88fb52cba011c95d565d9fa242cc12594c6acb70f94452866302721a542fd86b0aca322449709650aadb36d46d1956cacb30f9445286631ed21cdc83e56578c7a01049f7564bac9622741f288a50cc63da4452873720f9592e1f288a50cc6592c12382430272112c4549657237e44343585657912a10c40ee83f12ca7224487994a4ac970f9445286631ed2592c44e873720f9592e1f288a50cc6592c12081df2ca6593c2cb85fb29be1ac2b2ac0471121594e1f288a50cc60774b265651808e4aeab26c8a52082232c97092baac97114422583e5114a198c1f981df1ed2592cb03939524a622548df96492c9a2274b2780c32be2164c93e564f81aa011c448564d914a198c39b907cac970f9445286630896165cb249307237e22540eb83f11ed2224487990fd1e1d592635885ff04ad590e7e78fa32c85591e2cb9368ac8b08d44545643912a494c84d4f719ee2224ab0cc891008a5862b20c31923bd41d602080d49c3740141a58e1a9c033bacab08fc10bd1386e44088a6a9d753ac8a453ad914e10cc19c8fe0a1af143c020888c9c6755bc44e54398ed6222aa39cfb528e540363b5911aab0f0c64ac355d19ff607cc06e54bd8082011ca5e552589be4a1aa5ed4bd1139354e44b81b12126354ca925491914a0ed484c54f1808e03627bec89303624b7c8f291b0abcb13ec27e9577112549ee44f8ded1bee49ea837d27f20de3f5c4535005a00a57944474e45837207aa718c5ff0bc942ae0078015115553a6a748499115153a6a74862f0c6257bc44890ab1c6239147be94ef29e252443b79286a92338c4a74862f0c6257bc44890ab1c8a3df4410861d0c52135c446889102a653bc1da889d0e76478c1d894910bfe4434b1d80411e115246a7783b51f3a2272a78c891076a2274b04812d29e209327bec8a7093e3fcc94594ef200a0ed444e87290e761ce49e28f7d292246dcae8889e9efb514ca68888d112e054c21d81eb0372509a718d0ab2c122244af786310c5e53a4718804700825744446889f1efa229c24f8ff329224014a294f7d913a22446c584a32ae204dc0c3824c9c6338c424c88a89c63582471888a71042208c85595ef0c6218bc30e862929d23df4af788a711220ed444e8d8b2c1240347e94d8b8ede4442806c5ff1f393df6448928d1efa17fc9e593c320c2) (ReplayFast.packedGroup 6 0x22341bd8f7128a6442c03d9398a6b757d4453849b239204dc45283190dee1bfc37a889d113e0ed402394672cbe59dc7818fd707c622347b8935aabeb126c8e488912bea59844528319026e1bdc37f86f5113a227c1da804728ce597cb3b8f0320e63f5c44682591ee24d6aafad661114a0c6424d91c9112604dc37b86ff0dea227cb3b88912cab227445283b5008e597c83983fb04b2225432b935aacc3472444981372cc2595437b889cacab59548e48893026e57d49f7967d111a14249cc8890acfb5954b3e831900863c02b3ec3b511214fbeb2a83192392224c40993ef24fd57d6b2a83192392224c4098ef524fe4fbe44883b5008e3c049f75655a392224c409849b026e1e5c3c996551dea59848518e851f9e4a9c93f8fa31cfa3884752888b23164fe47bb91750b5e2232b30c49b0cb2198c44a822f04a159568e48893026e5954332889122721bdc44e5655a392224c40981370f2e1bdc44e831721463f44b2a80d51e023dc444651c9a3920c5c37b889ca393472437f86f5113e1bdcb3088a92bea1e6c3c9967d112159fe12886952c9159f644e8137293e59f41a396032cd20dec885956d1a86419c9e1967983d6592c78c567d913a229409b92a324aa3f5cb3e936b1f3e59a49e19678acfb3f5c44e813722724d9c9fa888cabeb59843cd8793026e0c6437b86f5113a227cafa834911220ed4781939926ce2232afac13711524724afa83190dfe1e4cb3a86f7113a0dec18c813704a2120421783b5112157d637a889f0dee227437f8319239259843c995092bea223c9b59678abeb1bdc44e95f52cf70ed44485679826e223c1a4906706f655b4a4f8890acef0cdc1ae837aabeb1e4ca8485fb0dea227c37b83192cc222449e18f032bea405ab3acfd707ca4a8a777c5ff076a3bbab39c505202d59c61e58ea2a82b579ca0a9016a393126c45456618f361e4c9e254dfa8ce224295cc895105e38f471b865f25714e1e37b889ca73b2254929933e9bd737ac866536b86220d449b5566facde2464989566f8bd217947408fc0acb3223c943965920e155ae2ff85e30bba55aa98ed5ef0d6159463ee889d008e2242b34c5ff0bf60932b01c3f32c053e9e77584d71f4e41ea9fac893011e50dab2bcbd9232e2fd46044e439fa221149625663911e021c83d503f8e7640fa9c8c22f272144fe2fd86b09f7b19547de535b81aa4d6c06b4fd79fae44fab2fc8a506365242820c0f32be14e0e44b8b6927924e0aae2c88f0eda549285ac89f219a42d416395c4ac970f94452964b2082223cb2f812d0cb22254a2188a8acbf4104447812d2cbd596e44b8fc12cb651da7b4c8971152576c21a8fb51f01597e1f288a503be597c7c28890acbf597c2ff90412c960f9445281df1ed23db4b3188a9092a41447218251112e51bcb2b85b11f2a16bca3b888d1d26532487d889eacaf17fc85188a50fae4c4ab2fd64b049a1254454504187ca077c820965f11223e14452565fa082592c1f288a52cbe196444a94431151597e820965f113e592c1f288a503ba0fcc0ef8f6911223db445494432cae225428285150a02143c86b882f1b3a0374750903b1a824fd2b2bd663092a4144a218e43049a094444b88950bfe51bc417863d1f2a16bc2e7888d259e17a48d28eeb0abe595c928826d24dd390e24a905128864122820d0411121599e7c4843520154106b2f889f07ca075c0ee81df2082599c452872b2c9a1cdc44e8e43025a04e4a0090c12cd222a2b26c75d2011500677584d725ff4bfca4056699cc24694b345667a082599cb2f889f07ca22940eb81dd07e6077c1f88f692802069c0d4964d25c222947b6882d105e04a43ae876920123a8483e8605113a18f4b2b8ffb1f2a16bc760888d2076520412e8d191ac2016c75188ab22960b1c7f8519d9f124672b26cf6d1f46091411f85ff112a3c3c84d90f31d8222a4218964d26123f9c7ca8ee0a8034104b33964b07ca07747b4940104a659444548f6d114a08bc1168895112e20bc300875d2012595c95d565187ca599c97088a4a80312544545041acbe227c1f288a503ba0fcc0ef90411ed20f940ef83f303ba597c44f966728022294b28931ca80304e445290410bfe41f444e804728d65204abb8eeb279618b49435041827204b439b9453113a2234022825d290240ec77592870a0a04dc82094f10e563504a7190091ffe3aeca00566787ca22943328137026a04b432c88951122189c09c965f113e07741f981df07e2599c802875d0ed259bc425873720821cac3c7889d29e24e742ff8800a73b494c448889f294a594c0b481fd079610e49ce938729bd599e4489287271e3bac44e804728a65202b37c3e5114a592c32c88951122188cb2f889f03ae07741f983f11ed240143b7966f112e599c95a8fa32cc2472424a88a8accf22447e887dd113a011c95d8fe9048a43cc1e59666acdf0f9445288911ed259bc95a8fd10fa21f5c3ee889d008e3f04a6b92baacdf1dbc802889511220fcc1f88fa32cc259bc24a88a8acdf094c11788a8acc3225411f82451e1e426c8799253079659b621c90eeacbf597cb36812d2cc159b6b2f812d2cda592c1f281df1ed259bcb3888a51eda598c44b85ff09be17942ff93151f29598e4169663115159c6b25824d092a22a2b37c8a51f0a2242b36d65f2c9622a424a812d20a1))))) (q (q (q (ReplayFast.packedGroup 6 0x1f743e88891113a0114b5796c904a641348a490f321ed5b262ff9312ad875b0cb64915cad3f2fcc5ec8c0f2d3d5b2677586f5201a127c886967ead8f04e42cb8250ad8b053c0ac8ea2ad873bd428296c3025a41ea8c1c30f23054036453876b277d42ae1ed90aaad875b0c44a812d20195b0e09696c2a77f229c8c5911aa94352848f1500d89fa143480286f5115245742828ef5093209442cb947d201a4efc39e874108a25842b61d15d200a1bd4454944528fa403439e874108a24932b3eca29268a59f2b5cc4951151526e37a879d11521dac24a88a6a5cf18ac2f24dd19cca5a2a8c1c26320054efeaaf907b112e40141a9833f0d2a1804b5e93be9d0f3a1c8c1567f900a59fc40056b78fa62272997c5ff265e47128aecef522ba40143b588a72d6e1284099940b04ae17fc77e90fb2cff3a0c87856b789fa4574724872d1d721dac45390052d6e165c37a8509124214142868ef51e464bdc4548fc9092a43bc7f08d931eee4a746f38fd72c96376c7b68ea321060f8c44a967f221a522c6e892e6acff4dc4b3f8896a2bb5adc37a8509111a141477a900d22ba1284099834b04ae532483d85ff1dd6424488c85e9275a16c474e8efd293643ea8aed6b7201a165c37a89210a1a13f4b5d87a11c9e51f4b5e8fc91d421cf43a088a91eee4a7475d8e67114a0fdc1fc83fb112a4574886948b2d724b147e88efcad730f841f190ff1d3e424c96a81c9280940362cb86f50a0a143427e8ef5201a4a8c92a8fd70c56229484896bd094604cc12b907b06ea390cb5c56bd8f42393c7328ea0a01b403445356b7ad6e5af43b588a7092a22a2b60c5ff28195afe24d88a8ad7b5aec454849924aa2292b5dc49511515ae637a91c4ad6f04b41284d5b8e721d048d0889c9e43592c7dd4d939fc2372c87752e79b8222349738d631ace4b540818d92a5cf3704446909322a2040c6b28d93a57e3c5446082ab1b260f3c9738f209ba3579c6e88fbb1d4635666ac8d5b22a15ad61aa90d2ad67579c0a9928112424aa2b58c8a723163e32b57c88d04ca056493751d380fe474ab2bc5b50b563a92a97d1c917c62f7c5fc8c0d246e347ca9794ab1876589cb2b56ada1e64c92b55c1b12d53224c0448f18ad4f22745f593432b453be60d88ef8ad4b1cdc95a5325a64a3c3ab51c73720f95a865ec969f97de562e8e4958aad3b164c35854b3a42252caac5cc0b2b1544b644b81bb2b1f225c0739092a8933bac26d9123113d568e76d8ee51dd24d3c8c091c915b2485c5918b391e9a487c7618ab715622b0456a902b16422cd4915920d1d9a2f3479f8f4f157e2b447ac8b1f166248b48168ecb17962f8c5fb88912b4648ec7648bc917be2fcc6078d1f28922f64a1d8bef2b1d568e9a795a2a8933b6c7748ee5239246049a78f4915b2485c5918b39243e3b0c77b8ab715622b0456a902b16422cd4915920d1d9a2f345f08bf7241e22447a78abf15a23d6458f8b31245a40b47658bcb17ba2fcc60792372a5e30ec8cb8c0b17de2f645e48ec92476568e9209031168246649a58f3b243150aea15889c9dcb3ba456f8ee49dd33b6c55b8ee8a69f4d3cad18892a303460444e9449225a227ab4dc5b1103249fab4cd2bb1f8a509ab4bc8470e76478ab4ac49911513b6e76d949594d604e4534512da25a52544465693a83644ac0708e9ea9a7224c30094d29ed7227412e83a922963dac7f782c7007a22aab48c6ff1ed55a3e98f8ea2ad1b3f5c409928aad17395c75051bb8b9246eab44c87b29395a1e453886122355a1644b8601234a402ab41cf35003a490ab40cc7b1f9231f2b3ec551112d596e56f902aa8972f8c5fb8bf917d2512c5ee5553a48a464c6469552a7730fe47bb51759d263a929c9c863272559ce77a9672a85f20842dc942ea363026c8d8531987964c644005451a8a222a2aa4c6bd2a914d6e1e585e509b6227aac7cc09180a3d947b1958e9b9b1bfca914f7d912e224c8838f7d23ca43fc90184432125422626b8d398b6a1792a92c88f0eee5492714ce291c4617b29d6c5e51c3e17a2afac8a70eea207c95151c9986e1bfc61a5661a60e06748a85311a12e4c42a9ac3b1112a54d4a135655acaa22a26cacd9524a6035ab2ac8912caa1bdc44e5655acaa59848e488932bea229c09b83b5114a1964331944311295956b3095f5114e126c8e48893026e1bdc44e8317059e011c83986f5113e0d1cb3b825906f6595488586590cca225405080d6acc34724afa88a7026e598437b889d062e0b3c02393ad20e63f5c6c98d390dea227a69cc89d09360d1c781837b111a442c7b891391a72035a9d6d5f52cc2472444988a7275a0d2c84453ad8f361e4ca29888d00823c02844d6612bea229c24d879b026e422437b93ad1fc2227421a8431059e011c44b837b20e611e423f8dcd2cfe4e7437a8259113d5986b30935b2392224cafa88a709361e5c3cd8793026e3f4497095672146206440d86f7113a0c5c16786f5113e0d1c82c967706f6225c1b09175293e4ee474f92531d662254417882d0c023a84b2d946f2cfd45d61b0917520f2514c4465661acc24fbe1da9386acc30c64afa849b026e598421783fb112a1e6c9f786f5113d4fbe453849b068e41647f0889708f659fab30d5f5114e0f8c7eb83192392224c24d879b0f2604dc37b86ff0dea227444f8f03068e) (ReplayFast.packedGroup 6 0x4d4c44f835509fa2484b7888130a0a017ca85873d299204e478b889d23065ad424f959b076a011497f825311525acc0bd8f131ee5434e448959b2de23bd42829353113e1424446805f09fa2484a85873d10265ac47c692a3200a3f7483d90d31d7204e40938131115234cc78b8499113a4434129957725fe069caf396b329ea225caee90ff24f60c3c7b596c4ab375bc477a850526a6227c284888d00be13f4490950b0e7a204c2cb959b06aa5ad42fd913f1e2e22748c18891111a017c77a96f52aee011497f95e71f5a3dce44b90ff1d723dcc78d4f178fba1bdc97b885ca227444c6e887a2ab375bc44098ed7200a3bd4284850526a6227c446805f025a41eaaeed5dd112d34d63ee86f723d5542e099950a9a67223402f8d331a6a03b469480e51d3e09a4acd8f16a77322a421a93b8ade3142428293532de23bd4446889f00be0d54096907aade35bc424c88a8ade304b44488509111a4d4c44f805f0a0a3bd4b78907aadcf1bdc99756f1ade24d4c44f89210a0a3bd412b8eef04a217fc4548351200a229c2cb90672c92522c44b90ff07f2366c7ec90992dce444c6cb95b0ade32244b78849911515bc6b788509111a4d4c44f85051dea094c7778895114e22a41fd8f49201a5bcc95196b1200a420c7f1948321a55bc6b78850926a6227c49085050a1a13f477a9693093222a2b49c8a70b2e2254446805f0bf644fcb7a96932a023f6494690992dce3e3433795b12d663f2497f93870f3d520e6da94831d3d5666ada928cad2717ecb7a88972d26434c45388a907f63d2480696f32d625662b49c8a7200a0cf41a88ed722363f5c8c58d9b2d255bd69f794f2ade74a346c69098ade314244469353113e017c2828ef502660d2483d56ef9fbe243487756df982e227c6e393fb27365b7ab76c26b24dd5a4e44b969323ed5b7690c8ec923325b3491e8bdf24665b726dccdb917fd5bae9e5907a9aaf355c4484fbfad9e3efcb6656e988060c1484c569383863a7a698cbe317ee2f7c5f98c0f241e54bcac58bff17de34c4b498bd8adcf1d0439e9098aa2b49148c99514adcb4b546b190929aaf01146ab56e397be4f92b70d6cf15be3d62b6fd52f1ead5b765fc93e4aa433a947ca9520adb722349218f350022005c45553e59d8a2fd48c0967d981e59f2b41d68311194cf644a933d1d4159f668f958a9d233a448b84ef1944e3bc4b3e93e4adb335746af9150adaf0f842175303a2e64c0ab6ad2352d955b4e81696d19d96536a9b6cac926da2b1a90dc89d17d245fc90d4f49902622941fd8fd89de328a47788a26a4372fccb50526982f649a27a9c8a70ed64a8aacacf592d9d4e0e7538f46aaf32b24abc8ac6ab473a9c7a395a2a2bb36d46dd95a6a01b0fec84c55d99d925b32755c4cb1d5544aea4d8ac121ee485c8268b391fb63d047a5949515562afc56b902b22922cd481392251d9a49845688f592d9e2cc492092271d96536c5f18bf71dca48a47618f3f111a3a9c7a38f3b290e3b24b668bdf17e6303c68f958b17de2f64762912b2bb240d2824d24f045a4122b5fd67d144d4efe90c91989c4b0fec7ec51bba13e201aa79cfd110013eb62f6866d255138be71788a4aafb3bacb5756c3912a447c4199170a3233b145fa91811812562460296c7246a4914b658c8d2326322c6649190a6a74d4c09996c306963bd4282907b1dd6128437a96692cfd5b0eb6188a9045a225c11788950c024d4c24d946f02662484282850d09fa3bd4abe8ea11f5a447c75c90291d2253cc83d8eeb2cd25a1e2f293151f2953ce44b88a70a0a3bd4802834529e65a1c31588211d4a46ec71290b11de24b3a724c22f112a399c724549192421ce43a0852d113a52447d19028a6eb08bc44a8ea1223e518a9a9c6f52d864d4c77588a911ea4dd409c96692cfd4d4e37a96c31242141428684fd1dea22a411a822d045e225c44a860126ea04e4298852b20f642c48b890050f4e395c75085511c9339948255375845a225c11788950c0208d437a89210a1a13f49ba8e490e5a14649a95375845e2254b5e87a11c9e4dd48255353a6a645c2b61cef50a0a5b0c9df834b026641ecb5f86f520194efe9df88a522ba229c8c58f92a69f4d3c9c15181a3025652a4ad4951ea547268e4921aa90f4d3ca4354aba39252aa9fed1c927f94dce8e493729e7b472479e5431a92a50c2763d34f292a46047635025a69e5254812518fa92a463a7a8d4951ea1484ea4a9212a2cb52548b24f47a92a3d1a91fd181247d48be8e4922e9d8b46047625195a69e52548ca5035a69e525481a4ec3a3023b0a8ccd34f23313b96772934f1e913d369a78ee51e995b3e9a78b1ead9b46045e456cba39230e2774cee915b13b6e76d8ab0a1ef3ba456d5149a69e2c82826d34f1645536e8c08bcaa4c346045e656c7a39230eab5dd1c91879526e76d8aaea29f3f5c1f292a8a77f5b0c8ae93bf0266453c24e86f5201b3bacb34967ea29f3bac453918b1f1a18ac9e59045229d4efeb6185051dea4efc1a5813320f55b260228ffaa77f5b0c8ae85051dea4efc802813320f55b0e8ae96c32d923bac806949b2d765b1aa4dc8a5201a1cf449084fd29364d4c454910d24c2559c21a85e90fa2536ab64d15d2d86229480684fd115210d444b843112221cf4284888d12423bd4b6393531eda4984ab3862b0c36)) (q (ReplayFast.packedGroup 6 0x55b6ab6929a9c9b55b496a571f9b4e3ffab83d701254551fe021947eae2f36ac6da927c9e3b34a478e571d8ed65992a47d48f11293bc618493f6ae435c8424a88a89c2f385c77855d19fa25944ae85721ae4212644545721ae42322456f88a52e3a5c5c453915b19ca33d4b83889311222e845948ee5156e3bd4454916111ea349c664971f1fae393477d9019101e54dc93295e7029a0554446939b1efe140c27d8f571dd2290cb409217209a2ce48c3934525be3ce444a8b411e96450cb8c8fdb292a526c555922915822afc7618ad52cb62b448a491551eb22cd476696cf204e49845989241244e3b2ca6d8be3244652bc5b5923b1d925b345ef8bf927ca48cc91e919924323cec7a39209240e04b42538e3104a952be44a865f043e3d0c99e867b0cee446c2f39005295d461eb8e888d11ea225c7a191872e3a223428195e72e2e5c1c449889125da56140969702a5db3ae4b8b8ef5113e04b412a906725da5bae12296eaae3f5c5c453971d2e0e224c4488ef51f1a4a8c7e68eff113e5c7c44a933303623c64af3812d2e094cceb8b889f115223d444b8861266604b412a5333914a1cf4b83889311223bd42ff824526665034af295772cae437c7ee5721893622a2b8fc8a5299e197c7ee93292bca2272b8ed717114e5c1c77a9435025a462cada911b202e40142b795e720f64f2c12a84731151563e3b586f528f95c5639c9110ae37227c60b94292a5d444e802879cae332a8ca758aa0ae2f5c5c24c88a8ae2730045ff93fb053e0a548a6526d8fa6200a79ecc17241e4e6c7ab889f27d23cf2745cf4b29294f8645287d527c1495e37b92571d164a5694a891524d957fe9de952eae2f22a4b8397172bfe3bd444897132e323f5c96f9437112e223445388a5101e199c39e85fb261259bab8cc8a52e2e57fc77a88912e0e229cb89866709361cf444985972e323f348518fcf113e5794abb92f70a06142c36991130bf63e34b8d97152316563ab8dc5970cce17ec7c686b10cea5c52b8cc8a51a6a227294fc155240643cc2028f0e9d1f05ec83653e3833a4f8a999d005113a229477a907b28164474ac88e010bd2223499984b109564ad4747929eae2f5c1c44988911dea57fc45388a50bf65c5c80c8efb04964f42b8bd5ff114a3b5c2fd8ef511225c1cb898d35113a011ca30d00504960924a0585e52bce47d4b54558f913a011c4499335112e06c411b8f192b1e424c8a895e701de038c0758197033a5c047f69203264604aca3057158bd212b42f6570f914a19740fc812d27295c4e2fd97131fae2294b87873d0b2e225432e95ff2e0e224c4488ef52916225c12590172a6e22a4af393c3111a126c2f297010f46512488d8eb91cca461ab89c5fb114a57fc44a970f0e7a197477a824b2e2159ae3b5966aae1f5c3c45295ff112a19742fd88911dea04b47c297119dae3e34802940b275a17a474d8fe6ae1f3bd4448970711262294aff88a70bf604b480c8efb27a3561444f95e71a6a439c44e93c320f60cf49e8570da07e1cdca15521b97fe54baad1cf391e96525450780b31b4e27dc5e895a2a307460c9f25033913a2da4a4d8ac121ee225c9e48ad51ebe413459c8fdb241a3b349308f411e9652545558abf15a23d748a48b35204e40b476594db28963b948198ec317d23cfc9a78ec92d9a2f7c9f28bf32466303c91e8d1f2332486479d8f471d4e28a4513854f0a96486ab53cf572d4e3a8a79ed6df1e7a3a8ab85cda728553f7e4888fdeae1322947d181f51fd24ad29c1d3831e75460e8c192329a6742c419f959aa2d327d44fb80b322d134fe858907b067e34fab58c8a50e6e5ac2b83d707092a22a2b83c12d2e0d3d0e453875b1e855c1e4539707114a204c9a98f8d231634cc33194349a67229c452881325461dac44f856f200a4d4c4488ef52d4622740238f8501aa36748518e8506221f5c6999371112e505cb0256a3ad462292b83c49911515c16b80822b2e0717fc12a5701a00a564483d56ffa71a02849e956fda1e63a8c0e08f0eadf7066475156f9840a0362b7bd00506961e9ab49d07b26e2380444b55b18ed6222a69fd38d1a7e4f4a699cef512362234951805f200a41ea7b9c309062643faacdd07500820c4caf8516993ea27dc9e694fb22d13c5e9f48eb32d015ace7a396b2ade3352474f54a387c609a41899278a307466491e56b3a4663cec9df923ca32f465cb6350d39e8e3cea9a9cef50a0a4d4c28490d3113e223402f8355025a41eab58c8a50fba1bdc97b9566a1a7434c4528509111a4d4c44f805f124213f477a88a710264ca444e873d21fa3a1478387d711225ac402292ff029e5accabb96af1f2655ec9518897200a3f747db9167299e57747b7927b1d454dd67e092ccaa1b4c2498956b590323eea869d0d3115152460228f00a1a73bd42829353113e142444690d3114e04b4a6450d3a1a608bc44a822d112e3bd42829353113e1424446805f2a1651bc490850d09fa52441aa94c92d6a04e4a868ea126ea1cb43d1879f10fa1bdc825889d2306528aa48c4991dea14149a9889f0a12223402f950b21a62244a489005025a41eaa48c22f112a229c490850d09fa4a8c88d9255272652449ba911f0f4e40a49f78fa31fb1434e77a85090a0a4d4c44f90d3114e223409694c8a00709a480150d391223bd4284888d21a6) (q (ReplayFast.packedGroup 6 0x454496a8ea524ca03c471492a0ac6f3f047e697252c6d481e903924f0bfe17eca57534397c62fdc907939b1eae2f7cb6f8bf31d46303c9a196a0a40f503490488a72e7e5c8445488f50e7a481c74290fd2d46428c7e7889d0fae2244a728893254e3e4c3238fcd230e49fc7b8957b21a2429c44f95e7111a225c0f9943b212602640779642a9cb22a4a06973f0e7a481c851920911ea3a14b51889d1fa21f5ca7288970362224445392a3230e5cdc802915125f23c92903d20919ea33948ad91611a4e22a424d940d114e3bfc521973f0e7a332447a8adf0cca199c32f889316522e844488ab716863b949a5949b158243dc90b904d16723f6c9148ec3240e3f443e887d70fba4d7c44e8beb15aa40ac8a49155166a3b3481392611e7e539444b8b6b268a06c48168f391d963d2ca6d949515562afc5688f592d9e2cc4920923b1d925b34b358255034e06a46a9958b1eae330465f846f08ea0f6c68e90929aa7225c0d888f518f6354c23b8f0aab17526c5608ad52056452459a902716d640b476594db1486225c9a28f391e9652545558abf15a23d64b678b31248248ec76490f7242e413459c8fdb22aa3b349308ee524523b0c79f8c892b161bd43b585330f39562eb668bdf17e62f8c5fb8c0f241e562c5f78bd917a22f4c141941b113e4dccb8d912317fe038c152808924f959ae44b81b11122126c6448cc911ea0914b3596a7294a3c2c94f815508ee31ecb6f54e591224a8c7e09313200a4be42f4520791222e8459488930936322466488f5256a3bf440488011f463a2437b9207112e06c4787889711ea224c0d894e4ad4f05bc0b488970362126c6448cc911ea049c0988d532e363d5c65f935508de03ac8494d5398f631f4238836f1aa5481e44f8891113a55dc37f8eff1486229c56f93c91c024a8c7c69725200a1e2443086831f821a1c63e965714523af49498b690bca3ce412f84af09523d2c6f59207292a43cc8988f0f1e8e06cc9cd96a6a9cb52bc0bd96a8acdf3af49af540d915223d4a0685ff0bf652baa06d73f281a225432f873d24124c2444a88a71026224c4078fd72cde225ca728fd110721f74448889d2a6e04b404496511f3e3bec93295930dea227c9b5970b2786503ab85c89d060e5c2c06f5593914e204c4498fd71f3e0224096888d2e7e22a424d880f10222014af388950cbe1cf4b9293c3238e5c04ac9911b1cca1e9aa72c891114e204c44988a910021bdc44e8efd113e55dcb9f865f0e7a5394404880f2cde225c47a8fd72e4a474474b8eeb09ae3a9475a812d289235f40448f9f008e0c1c77d90b102aa037c10e91fd2ad9503645488f5281a17fc2fd94ae9df313442e685e6a81b4824453881311265cfc39e880f1fae503432f93092cde3be444b540da412229c40988932e7e22a439e88f5101e3f5ca0693092cde225c0d890eb11224a7c6e1843f1efa45442038da11be64a6ab37cfd72cde4c4c44695e729095036453881311265cfc39e880f1fae199c42188911dfa2024400940d1df2225aa06cfd72a6e223444f966f0fea22a424d86f711265cfc453889d11ea04b412a8089220214cc7cf936b2bce4f0ca0696eb22361e8c79691fb231655fa782c5ed112e06c41158f0527c64542904c49511513b6604b815322514cc60a693309a3b03ac68e5131a2623b6490452f9abce24644469577008a227c88b824525753c169898897045606c4b9bc5ed26265cda977cfd725dd518676090f2a8173bac83d940b0b1e1e8a8a1d14324c15cfeb9f88a5093222a286fd2d51e4b48142f4573fae7e1264454573fae7e02244488f25025a437c4539187254650d469a85fb1f0a2274b8880470cc61974a308894a1bf1254454572ba34e34fab9fd73f114a12644545421815e5082b9fd73f114e224c4488f25025a5c848c3943504925cac331927f21be579c446804123be4aec81f8fd11e0957c674492b4ae7f1254454543b911a017c97f4f259e4a17fc2fd94af11ea22a2792cf25114e3f5c096889128760224b9f90171ef254dcaf393c32b0a22342f2889f1f4e505c833833d06a2446c6a395f11d3e462c0c2943527a24be2b9fcf25114e204c4528499115150ee79288a71126204c452849911513c9624a88a8a5df392c9778f24aac71254454573dae7a011cb7f807b2ac5347e0a681b91e31483e9078d1f28763032affc89f182e57fa931ceeb09b6498c44f573d9afe360404593d2ae773a6c7525739a79a3a84b56c9f50a5227da8fbc89522a247dc6f696acae6f48148a857358dee1f64400573181124e6444e97312a121bdca9b94f3111a4be4a2457339dfa227a91acec523022fd46058c052b1248d4aa9d6c72d96554ab98ceeb200a15c483d572fabce51c42f2572d911a021c69f572b91265c84210866323be437c44657298fba1bdc405526d8dee49b2b93d0e91d3e581c8fb57258bd224642f657238bda19fc94050df912616bc409927eabcb1d643b28ea0ae0b4e6c75a934ca667164c3b784d70afd5c0e3e887d725db595c9894e318b563b8292bd2571139504e81f873728255b761e590b4a6db225c5b4936d24765b72a57c12d04a9596e802940aa28748347664fbf9eb23efca9756b39d4e5aca8c3d18b089a3e32778cd7d1de1486e77c88929e773d1c7648f3b2d9a48648c1cbdf230536b660a8dad2435) (ReplayFast.packedGroup 6 0x51e43b7940eae63224caf385fb278617940969730a43742dc97988911126225c45385ff2436229432e889503620224b558efb2bce4f0c0969706a437224444b88a724362254b558895112e08ac4498155112e225476c888d036217fc6fa941123c9486e85b92f31122225c45388930cb6022432e85ff048e4e6444e86f7218e5cd499791d12e62505c9e19509202d42deb9f90b7025a0942a72cad12442547c9d990d2a16f225c11688a8a5e7224c9798895112e229c85b94e50112486cb558fd72bce4a8c2fd812d2e0142de97988951122224c45390b7295e0224782c8a50e7a224c44b81b125be3f7477d95e72b6a428c2fd87d71e0952be85b88931122225c97988951db22234a5780891125504644b95b52e4a45440cc9410a95f224c44a88970362229c68f92df07d256d42fd924f22a25c94a08c19d28d142de9798895112e5cfc096942ca5e7225c44992f3011242dc2fd8897112622449798089216e504445394af114a224c044812d1f0a4f5480e93d11df552be44b889311224bcc04490b728225cfca5786b1025a59149cc8257113a1bdc8e254af9122224c9798089282204e49cc889d0dee2002979d2f30bf652bc39e88a52e7e224497a8739113a0ed496294111fae3b5c3c78800a5e75cfc97985ff025a0932979c893112e2244a57873d114a5cfc97a8739113a0ed496283eb1fae5044044812d008e4bcc87f8eff1dfa481aa57d4af0bf652bc2ff973f025a0932a57c893112e52bc7eb88912a6e2234b5094111152362445280891f3e4b5c7b08183224d36264538d891152224c44b94af1fae2244a9b888d2d425044b7a933901123e7c96b8f61224f471444f9655224d4ce6b7a88a91126225ca9b888d2e7e4b1499c889f01123e7cab89126a6731bd4ac783152671362644b973f115204b482854afa95e17ec6c4941110ba22a441694af112e229c76b8eff1ea6401444f92092962091c404941720f655848e84d89912250449ea96f524123622a57c12d295d5a8644b973f0272165c82888a8a82350442fd94110bfe5cfc096824ca82350447eb8fd11122224c44b973f2a6e2234b5080891f3e579c09685e5289251e4b288d9cad43224c04496a11152224c4488fd128223f5c2cb88972a6e223480b95e7278656142f2889f1dd6542c89356b78e7a53ba893d5e70bca224c09692d72d8251240c097152e1550464488893112e504404488a71dae3e3477f8f53025a401444f9707282e49f488e91270bd203bc4468e9b27a65adcb2b5411a822229439e9209025a5c42a08c89301125042904c089112550467e888911126225c6c487dd113a04b4b288ed71dfe3d84802889f282248226c4c8971152224cb9f812d1dae3bfcb8390052bce362480b909907f2503aa72c893011242dab50c8972e7e22a40969050a95f5cfc44b905111514bce18492f301bd543e0968256ab5f0fa496251339d460ea41fb842ea16f229cb9f9435025a42dc128821704363de47eb9133200a56bab90c897112606c4b9f822b2e42543a892c895114a100c89290989beb05ec6fa4e29ae7e04b4a874df5912a37d478752d7ae7e04b482654b1ae7e08b409682569ec3229cac290191f99503e7eb83eb1f9a503c44f518d9ec648c4646921d2dab5b548c68f609beb225c201840121fe37d4a5892d6a30f50fc94e52e58dfe0de43ce52f5a5ea4b928a4d43f1d663f22826c22d04ad5b1e2028ea2ad773a7c9f495fea42f19d488d4f5f86260fac8f1547fa8fe2232b65cfd71fa221149465215914a1974b51522fa45e4852918d22f24613d867b096caa1ef43dc7af4ee99dd2485a7a7d0f7242d3b6e76d8ac0a937526c5605165a2ca3d3a7a3cf471e9d3d967b296ba9ec73d8cb634f5f9ebe413290bd21720993d767ae9148a05740ac8a452698bfe3c22afccfd72bf15c063b79700adbf36fcb6f4d6b9ad649a2b24d64904a152e6a5c88a8a53f4a7c44a4e2589323892b61ce3d2d85416e71b905a9b130c246c451afa35e224aaa9d5531121347e68f8892a25344a444954138e7a504a931c4d724c53f768948892add35ba4452550baa16223a806d00d11495a5e7eb9696a893135ca24569bad36224aa39cdbd28e54c76314931ca0df41bc44956259ce25892b15d62b11495b3e0228890a8ab1e34a2a4d318bfe06b27e5cfd71f954bbe73f92ee9e3b351478e56efadde229aa50d4a11149571eae388a89c873f5c721536b81164daab0ecfd72c3944068808892a2db40148b64db98fae2002b4fd0f31fd15aaeb558892a83722745f5941b2d3d4eee9dd8e9ea95752ac6dc8d30a8972fdca258bea9eb73d6cb675261abe622729b7c73d2b1d4ae695c936ea46f48dcb5d4ecd9d9a4982b1bcbdf17b22f845fc8bf32cfb2fbcb3e55f38dee57cab9fd73f114a12644545207a0ce227aa06d3fb2a5d5a667e29699284e45ca8d7c657235d554e0a99618a9671ce42c78d8aa8d3225487994691d455cfeb9f849911515626ac494b32aa54826b85940eae4304046fa573fae7e5c8490488a7281a481c44a865f299e2244b1b8893254e18147ee92a2ac6f5cfc90388950cbe50349ec88a911ea58dc2ff85fb025a0952b1bd73f281a481c44a88a911ea197c39e90a30fae4ca444e94cf241258dc44b88a72e7e5c848c392a31f1a3f347ee889f0a2e55dcb9292051d36)))) (q (q (ReplayFast.packedGroup 6 0x227444a88a9260e594c1208f52ad53380433385971126225439e91372e7e423cb548155274a225c0d8822b1e0a11b48f291f69e0b22544498897045606c4b9f913702aa0f941f981d91e0a47dc87753a58bf6054c4468155029a579c35885ed115251bc2e7970323e211b49ad920310121014a28549f8bca04b4a3856a99c02165c39e9137211e199c44988952e7e02247cf96a9200247bc7eb83f107e64b84994965121fa4aec7fd889d0bfe07cc0f690f31d823f9c09686b1275a22a4ad3949f274a502a700c12d1c015caeb2892ba9c035cfc70088972e564144454572b912602247c28e01226e5cac44b889301125cfc8008f9f22523f5c1f883f3112a4f5432e88a91f9e08b421a8fa31eee531cb288fe9272a3ed4726570fa00a0cfc1a994bd1e515cae449808902a62234a3895e70bf61792700c893011244dcb9f8e01025a09342ff972b2bce054c44694710bc95cae44991371c0204b4b9f824d0bfe02247c2825120023e7c78c8fd72be62274023938d03de22549ea87d11b1a3bacb954e01a26e3804449812d0112054c44694712bce17ec2f24e01912602240968f85226e40047cf8fd71c021174b8788950cba1a549ea8e851c515c3e89b8893011204b4b8786ab1e325cfcae8950f23ea07b402392bd1f3a2272ae8d137112602240968f9f2e1e1aac78c95d11fae40047c2865d266a0fcc1f8973f04824bcab87cf191f0a57448f74e01912644dc0448f1924ca3e7c1f98fd7200204b47c28e012e7e5c3c44a865d0d2a4f5474294c511515c3e44991371f3e3f5c0448f1920025c3c449913701124cd478c8f9f07e60fc47eb9001025a3e14b9f95d1282e3f5445454178bf6090497954c58fae59448ce94c51e514f468778de71f014bce45492b51f464bcc7a9c43108664e72700c893011238040968f849c03224c0449137025a380444a8f532bce054c44694710bf617927a9c6950cba224c0968089226e40047cf9019203a117c7428e298bf65a743eb907b1f823bac2f44e01912604b404491371c02579c0a9888d28e217ec2f24e01912644dc0448f19025a17ecae891ef0d5a22a41178893226e022499a973f20023e7c78c83f108a640649798fd10fa25744b2887dd025e3fec44e971d21e6227c7608e012e065202979d2b51f4651444045137a26e224c4489537111a4bcc7148f53011204b47cf95e727a2165c33385fb114e5c942f286b1282e485a9e8ce290bf6224c44891371f3e02247a9812d1ef24f4471451819f825c92762cec5230144de71485fb025a44dc7eb8f8f25e622a471492a3200a3bfc7e6889f1ea65cfc4498fd5223a2254446865d29161e447d393d51d0a36362f285e91cfa3f0289bcf8f25e6229c7148fd71f1a218495190051dfe56d47e6889f1ea62244b9f88930482091c89b8fe3223a4bd46c6888d2e06202495a8e8901125a4a7c7cf8f0bf638a27c7c893114e4bcc7eb8f53083e22447c7886121ce46dc044812d008e01047c292ed1119439e45490e7025a5612873c89325e622447148f53083e3f5c7e6889f2cea3e3c77f9005226f17fc1238d35223a227444691372e4a165c33386750d614bb644e925723f24bb292bc89d0fa6495a7a9c893112222944538e292e7e3d4ca9b888d0112519c0968f9f113a569487393dd8bf65bd2873c8932bce3de4b9f8d9b0bf6439c9e193dc9ea7224c44888a525e638a47eb96751ea63bfc802889f1b2e0224096939920f622742fd86f71c021f4c4004d979152365c09695859c52165cb9f8fd504ae225487485fb2b51365e4498e29112222941238eef1b2e0224ac24d97912222947778e29048e09040d485ff1126229c9798fd72cea3e3cada8f531dfe4014430889f223a2234b9286751b2e520c04493992d822274b739656a907165cad44d979152229444983eb2e7e2254806908307f6365ca418f8120ce4a0c6bd81d326220174787836921b542dea0d96ba9c5304b4714553382c654ca7b3c893029a3c646af92bc9c535cfc1288e291ece42dc32f924f112942de45388932e7e0934a1a8089231656d485b95e71f3d3d9e449808911225cfc449824d0bfe229c45296f519ce2ca497993c915be3ba459c8cc90352069c1288ba119ea3d9c7729585156e3f5c1f58f8f2cea493c77f8fcd10c240143b39417112a2d0445491611486227c60b907b24fa385c78b93ad1fb6414469395611c023ce49148b69269a54ac9978e8b1d8648347ab949b0dee1e4c5558ecd15aa22745f58c89157e3cfc815934f166a576481396d3295538a6448973f1126093497985ff04a238a404488a72be622747a1946f1ec23e1444f95771c625c942e7970310123fdc9cc88a9045e2254748880f1022471c95c4e2991260224448973f049a17fc45388a52dea4bcc12895851fae56d492794351d222252ac2c5ff11265cfc7bc90171b36579c9e1958527964f7444f4e91914e3d0ca378f8d2546493c77f8fcd200a1d9ca0b889f20f6447c2f48e010cfe3a449575731a9424a347ce889ca437368c24750b7ad82446a8c3d1fd230d4bce44b92f3216e486cb9888a50cba38a444a57319122229c90d90b72e6217ec44b88952d56224c0aa814d112e225476c888d036208aca0894692e424b7ab98d0b70bf62244b7a8891216e4bcc32d8893112e229c32e97311f3e0224b9f812d2a12) (q (ReplayFast.packedGroup 6 0x3d244544e9d825a224474e94170bf64b5cb5b91df2b3e22349cc85af113a5694ac8936920f6500c8f49332a6d340141aa8ed6ad6f3a74a0b85fb25ae4f742cb913f21d2095cb5b85af111a4da4a05876f111647dc44e94912bc220128fbd2d70dee431caf0d32f1d263e52a05c5fb211e567c83d508fa5ae3bac02f908d2cfd4da680296f71dae4da496256b7a5ae165c89f90e904ae4f749a994170bf649fc31e93cb24ca5adcacf970120f654249e181eaad6f165c80296f71dae5adc84751c19c4e470274ec891282e17ec96b8e9d28160c6418d903f2b3e22749ee86f71c9a5784af385af111a010495d967f265e596c8fb8f94abc322742fd92d722762234a1792572625502e74e94170bf64b5c9a9874127ba165c89f940b115243a4a8088952bc23dccaf385b10b5216bc446804125e6227418a83052b1e227c12e943b00be3b4c97e8f2d2aae457493a8dcd25054bce97995f32b313dce31e866d29ad3a76a0b85fb112e4bd474e831906260c6c184959f1ee6227437b8e4d26e242c483394ed200a3bac44f94bd1dae179492e80dd067e579c35c8e9f1a8240da74ec897282e17ec96b93530b2e44fc87482571d3a579c2d7888d2e3a227437b90c72cfe4cbc4548eeb1f2a3a4ca1c8f8d1116227c21a965b0ede3f8c6c7808128315c7696b92f5111a010489f8897062a0c14187971d113e097402f95771da64a9ca0c91672e4e3bfa74ec5970bf6033418c831b2e0238ceb8a889ca82f04b496b88130bf6505c7198890a82f2244a0b92d710263f5c2fd93dd1b364a34a80969d0636227437b83131d3a16bc7c7888d21fe021c95e90b09d3b4b5ca0b93dd1fae204c94695011d3a17ec358831b113a165c98e969d1b364bd4410921722762234ad292572b223f048b192cf1dea476c8584e9d8c02225471288a8a277424404390b120f636c4acd4f8f90263f5c94695011f46185c2fd96251f2a3e3c71288a89f1f455c74690c69c673f5c7195417a82e4b5c44888131fae17ec719d1a11c8638caa0bc12d25ae505c2d7888d1122185caf38897102620847eb85fb1f1e0c64189831b207e0c247b980870082227406e93dd1c9a4a347fd93712162419c7d18205200a3bac44f8895222244ec2f485890b323a747028f95275643e4955852724bd3e3e2fd85971f1e0c6c44e4f8fa5ae1bdcb3f83192e2a0334b2d5417912e485c96b85fb282e224290bc5fb0bca3bac0968319063640fc1848f73113a393494190b120f2021c19e95a51119505eb7a95d0a98b53ccab852f3a13e431a8abd15711294c9e2d79326a57b3bacb3f51f58bca3bac96b946b015e0284796907aaa1f3f5c94055d19fae204c9624e2980863c0294ad2951139393637b9522a72b5404ad351298fba22749cc88909e3b566c4485613911a42c4b09907aa5d3459c44b54398dea50e474988049c471df47bb823711513c7e30092a6adef401422f92a2abcb56d4a2890c69bab4b146ea91e2ab87570c4525637ada25764b1b515b9f46540495b5161a2c2456a8fed613216143de56a90f6ac230c24b08525b8636496aa3dc33f222f10cc7f0572fa406405a9dad3b5269d4636908918caa6f2b24563951f2df54b9697a92e4ae673a8c1e59732abbf0f2caef52d791225cfc96b9137825a59a296bc12d25ae22944498089226e0f94a9b972f11193e9e6dd8fa72505480690088a4a5af4b5c44850df861e10bab85c8a9287e3a7c2199298a39f0c148e74fa79dd617928c4d18911253c8e26f8d8ca25b36149f4941aa78f51fc44f54fb93ea27dca7d93c6a3ef218444556a99b4636a4ad34e018ada17927cfc89d2c063fb474f82791ff94b5e96b973f1f3e225c454812d20a14b5e7cf889711524b5c2fd91371c02224ca9b888d048e0224b97d72f202d376e7bb8ddb25393806449973f1c023e7c44b8fd72d5244dc1f288a923ee10d48ff865f0e7a3a148f892e107e64ca4847822d225a4614a1f910b1e464b5c44f973f112e22a47d3812d20a13e9e449889d2aee5cfc4548897045a44341f982470fae225c21a80892ca23e9cb8590ff21bd47de09c859720a13e7e7cf9537111a04b48fb86f52e7e136cb348db91dfa43ec3e891d09f3f04b47008fd72d52224c89b83e50cbe1cf48f88e8523ee5cfc7cf908f222e59a46c64f9f9c023f5cb548893226e0f94454865f2652227439e91f10fae533c74290fd25c20fcc1f891f70dea5cfc2cb858f22de3f04b34944320a643ec7cf888d2aee025c0a980451e3251ec7fd8d5f29d647f4957852b0a2e5794b7b911724fa17ac88c925d1a8e3a541338f1f1fce40dc0e68e231a324ba478e56f7911a22a47eb84512dee4a64a1f8fc91a92494413390369f3f3804b54865f1fae224c89b83e50e7a47c43eb8e852e7e59a47e09724a3ef04b4449913723ee54dc446973f1f3e579c044929e9f3f3e7c8fbd6a91c02197c44991370e7a47c43eb83e51fae3a147e096a3025a47da85bcbeb17c62fdc9078bdf216d502e2fd948aa3ef224c44f889d2aee5cfcb349724a16f4fa485b51e59b323a7a782cdb724e95aa609696a9112a44dca2188a8a53f51c49d2d6690bc95b1e45496c728a15aa644991371c025aa49d28153111a579c33385970bf61ac4454946f260e4a7c0e7949ea74b3e7cb548e01112644dc33383e51fae43f41f983f12d46) (ReplayFast.packedGroup 6 0x47d2a0cc3b5113a1bcca7957278caa225433197272832403445451f5a34a47d2a0cc663114a126445457278cc62294356831b113a5c9c24f88a72ab65062b93c663114a0c6c44e8319207e224432a88950d5a1aacb93955b114e3e3437b90ff2b7a227c1e583cd28d62004b9a967f21e622343e9856b00824c0c7fd82412bce5b1498984011ede225cb6595e8a1ff198c452831b113a1ab4b9386f7200a1aac447812d21fe227c8b5967ea1ff223c0968663114a1ab4b9390050636227418486ab0dee2004b3f97350fa63bacb3190ff111a460444b4f8d8cc622943568655112a5c9caad88a7200a22447f9840f1f19556eada955aae4f0c6c44e8319207e44427c6c6ad2bc2224c331890d2cbe42648a9889d207e3e34b9390ef200a5062b93d5b51c9a223a7c6d5e1112619541f083e3115250e61178f529e77225ca2093c91e75497626f925ca2e745cc95d571d8b5e3cca8cdc35d233552f66a4909aa9db0d3c74f5067886640e619d9038a6e3223c750875d29a1457e8af88a4ab3349948834dcdacae3e549fa888ca7073ce47458edb15aa40ac5558abf15a2565459b9027245a2d04599919921b24e0a79dcb691e723a2c76d90f715aa40ac59d8aab157e2b44aca8b37245648347668f4d243e3b0c598922d205a5b445f19223289622545a190d9269e3a9c79d545b9d3e54c40df945a9fbf229c7ef8ff2aaaf1bd4ade52efa5de3e92aa2c4f92a893e867d088a6ad67229c8df8fe0a8135234a045361a6c2223aa0dcf411d163b6c56a902b166a409c81696d115562afc56895951662490491d95d917be3ba459c8fdb241a3b34772921f1d862f8c911944b241e506c9f295552d654bf642692c4ac6b4194b1a88aca6c346949b05635ac6a17ba862c84723c54d6e453935b1fe54bce97990c5114e56d444785fb27862242796d0812529563e4638f78a18b127444895e125e6431444785fb278558361e5963d113d431696b8089025e4314330866301aa22440c29570a5e722a4af092f30946405c33186552c194bce25188912bc24bcc9ee9570a5e74bcc044808f111a01fc04a8ef51092197442788952b1e474c75c888f09ae578487588970b2653f2ac7d58f200a0ce476b558f8bf6563c4538f2d25fa1bfc4004f2da21622a297ec49d063204dc1bd558f911e135caac52f38112223c047888d09ae188c2fd85e4a523474c74f81bf25213aae37c84d51d5553feaf38ef529fd4f069e088969ee7128c09b8256abc30f9445395b5111e1dbca8451f7a21622a270fd6b71c3e4182a95d52b112a4d2c448540b82ce2242b71d2332dc54cce4468041003240eaa01c4d70a064302a04d51d281151ce6f994731d455ade26f85e8a91b1744a46544b97c6512a8e7c3a9239d524e45283b529255bde7eb96f6a82f579c45292e125753c4e3008895045e3c4ab49c6551e914c2e4528309261547d630592a0ab071bdc2d485b1209e2012b7cc8951d4643ccb7c55fd9dd657f29cacfd72c964a9a6e7c8912576411c6e790f2ab230d2cac85499837e5262941c3e12c963f5c218843521e6225c78992a6ab2340141aa908d0f4150beaf7863cab4b3f5cb25927eadf3071c8364f499fae592c78f501b84c6406a89dd64b254d4e0e9c19218a36f494c99f55a98b2e46fcad456ed911a0564b7656fbaa3a5bea8f3d1e711214dbe77a808924fd496618d9258a6d3350406e50a7912a494c74f90a7291e4aa2722c1511c894c1621a9304adbf22a48b08f172dbe349aa0cd2f5218a444287fd0ff28313a6648788a8a7ff181444a508f8d924a52ad8d501248d43fe045835120f55066a0c90ff00f642c2b80c8a907f6427a74ecfd10dfe2002adad2d72b6a16bc44688910b52579c74e88a50cc6204c2fd96a3113a0114b80943b113e56c437a876b1c363f9c84793ff1d31386e96b92f50e7a4782847d2d70b5e423c4465701a5ae2294331959ea7b34f6445255b5825a4b5c74e88a5102656d433196a3113a17ecb8090051c364da4445889f10c24dbc7aa85ed0b9219fc7f392a925ea46dab80d70125ae3a74452881322763d2483d5701ab6a4b5c74e88a50cc6204c2fd969d2e025be42f74f498bf63bac2f2513ba5ae2294331959eab6b04b42fd95b50bca5c0696b8e9d114a204c33196a3113a15b426b84df24fe227cabb8890ab6b4b5c74e88a51026225cada85fb2e02495433196a3113a44ec83d955f1c360d5444f936f1eaa3672adad2d71d3a229433188132b3d5be696b866d0cea18f42b7888aae2f19b431e513b9dd6179274ed73f1d395086a1088949d3b4b5c74e86610cc61954448889527ba44ecaf385af111a01040438ffb2e2e5be484c57179d3a44ecaf392d711224f7433085af111a01047fd8655112a198c97a90c506260c6c184889d1c9a04b404390e501ba3a7c10281fd2e2e4a34ada8f76a27704b496b8e9d11224f7432a88950cc644ec80688a8a27744ec77a92d71e923a740449281010e2234045807b0bf64bd4862831b0612495c44e90792b4a50bc726833d2b22508c94194191b6a36ec44b93951f821824ac192caa2774b5c74e88910caa225433085fb2732227489d91df01b622348fa95a4a2774b5c74e88910cc24e6444e866327ba51e47a485fb25ea43141898e4d2276223492b95a526d25a4a7a4d2d71d3a22449ee8655112a))) (q (ReplayFast.packedGroup 6 0x224444683b52921504630088a527aa559c4098819105a22a4afc82350d2a09428dcd1b9111d38ee2808e3aad4b5a944524eab8bfa3aaa748ce9111253d7e7af88a4a9175c9ca4556bf9c725afa709c8a70ede4a8aa64c593111e021c09c94c92b6a229a933d5b5111e1dbc9334f2f914e3e247974f3da8963cf2b87c3552e1d5cc62ff97309f4f36bc7d34d3f9a7e223a6b5c17d1ad55486a9088929bef37b46fb5291a522224a71dce3b1c2544b66be912ca8b7516c44955b1a1d256c27b3cf67112143e687c88929d57162c755519ba33622a28c0d18111193a46b938f1e9ab71cf46ad547ba8f6229aaefc33b2bbd5a66b4c8890ad8738dcb61548b8bf6522a82dce3b20b544feb93913eabfb04e4afe56899fae5a22778cd831de13ef67de8892ab2f4bd4acb5559ab6a5562abbd5b5114d5afe71e96bea3c34b5c97a873d23c138767468e1cae5b5cfcb964fb19fa23ec2b96c933113a225496b972d0cb2195c452831b23c15cb644a88972e5a55dc96b86011d21593e8658ffa9d2304b4499889d1fa24b5c74888a51db23f5c9538ef5215e246c92c888c9d2304b43ff889725ae3a443e8825128de36342d78f95111a593c0438561025a5042b96c933113a1ffc96b97272b6a1a5409688a70d625cb47a48ef5123615944469411a9921bd444f572dab6a229c96b8fd10b2e3b643e888911b1a16bc77585692e593b66452831b23b955de3fd87ff1266227444892d70b5e55dc87d889ea83b3a34a0e56aba766224295ccab71db53a469a988a6ac1f04dc8f454a59122529495d8d6126453f1644880451f8a4c8c95d4e01911a016c97f4ff78ede38c2a7bd3bd23214d4e96b95b510265584096824d26a617fc96b88132ac204b4a7b88972b6a38c4445825110c222a49279049112a19647fb8f951c0218f29a9c76f1c63223c096888f25ae204cab095b51c620944445924f112a1964454904927f24a8c12685ff1fee3e5431e93cb1dea4d4c858907b253e583a7fbc6590fa220b44048e8d272138c644792d710265584718812d2cd138c6447812d111e4b5c802876b113e38c42f285af111a017c043907a9c63223c96b88132ac238c432c8895111e56d4128822f115138c6718888ea9ef56d4a7b4e31a5ae204cacf965aa95752ac24a88a89ec3135cb2b85e4a9575cfc447876f25455586b9f888f115212543b792a2ae573f44b9556a58fba5a92710d27f1c424a9a70bc13925ea14d406a51a9a35211b2b5fd6bf242e223a6cbcd97115535ee7698e9eadcf51bc11691c2a15f14148575483911e1dbcad94d97911a227401e92c11a363fba857d353111d3856961888b1c2a42baac2cf571a4e4582976c08724b1439ea5091e3113a1cec6c5527b849a49ec12a511da71e22727e6d5ad113d5bc61178252aa2b48447b196d52a29593eb27900aaa23350ca884feba5ae223c449911723a64f0c80b50a5a14a3faaa51c09129453f7e4538fdf03d60d3cb785623a4a6588a92fd00506aa514a81ad233206a51045b552ab9fae57847e750f9829a06cc78c4e99911e137c81fc88f0eda538a947d1e924fd573644888a7114a4f74aad92a31fae573444e949306364a3c48788a8ab9b224445293dd114a229caad92a31fae17ec37b95cd0f3a47ac81f8e9923d949de3958733288d348e47a88a8a4f723d44544df7913e37dc93d8d2324ee0b1c16588aaa81b227c60b940c9c0b283c86c918ea3b72ca4b258b26a42f28a49c28a26a57b04dc24d9050aa87224c03f95429f1f59f47ab518184d2024493753db898e4f6ab3ecbe117b22fdcb3e527984d2024493c55cf8632125cae7516b97ea2fccb138bd8ab4f0dacad35303911e1db437884df239943fe72794d0a72f1da4b8451018f063ddaa1cc0a121a95be644a88a509220fec219843125f6457c8f190bd07620eac18996f91d3d545e45294272a2e3a8a81fd1111f3a4bd494757098e6244426d6c33b1b594cd63988fb3113956b619d846caa4756d4a91888eae4f5c9c44852fb914a0c2497d5249a00a3e2443e8fe0a3eb2254115935cae4f5c9c96b888f11261aac9e191f4a4af395c95a51f5a3ea2294333865d2e4e1ab43558895114a4b5c447889324ae3f5c92483f307e256b4aad93c51e324cd40da8def2e1222a2ad6c8a5112a495c44992d7111e49241f883f31fae56b49e28f19266a06d44548def2e135c2439b903f1f0a2274a78824723e537be09b913924c15c2624a822f114a1e8ca1f95f3113a011cadd97091bde3a8aad6c8a925ae223c3b6889f11262254ad694390866101c8e99146ab5b125444a822f200a229487795f30796227487980472b763a8c7f481b310023c3c3c795aca4af4b5c447889321d6225c92b93f5202e440444693c5012a135c80287690eba4e5c75c8e9f1152445e4538495222d495eaad8f8ca3eb5c9c44992d7111e1aac9e186ad2e4e224c8fa955b2bc24f1480b4f8da5ae223c44993c52786405a8fad7271126578496b888f0d56229c24f96f523ea3e3444a865d258a0c6c9fa889d24ae2232b38c3cd2ce13e36b9388932bc2229c24f86ab2dea47d496b888f27ea22347c6889d24af422486384d724ae47427c6c49f2e4e224caf0831b085e0fec45451f590a253ba8dcc8971c2653443b18ea0ae4f224433188a52e4e0ed444e86ab1f39384e44b8e132372) (q (ReplayFast.packedGroup 6 0x556c80e888b1dae56d444797270b265a74b51901b111a47dc449926725ca3a748909365112147deada888f0b263e2444b91f71b0236140dd93c129fe4b0a933c2470bfe090412495e72822556c80d888d2e4e56d4447969d203a229444988910352499c77a90af1bdd499e02288932b6a223c2c98ed7114a222c7c488972c5e55649339525254e3bac8d18e6d113e459caee83cd1bda4e2412e909321463db493a8d2f01ea3fa4ad58d732299406eada888f09ae551c44895591dea44e28fbc8a528263db4ad5837323ee0fcc04e901aa03b579c452881311264064aad95b5111e164c9e25411aab6504445295e7048e5c9c2ff901d1dea56d4447969d2ab2499c26b8679111a222c40993f0a03b229480e9341114a56d4447901d20321f4476b88911b1a011c8d35411914a2244ada888f048e1dbc4478f850b264e8c77a92c2a6df3fb496f57179126474c80053d7ab6a223c18d83191c9a22728e7d1cf27ad37a61248de92e2e4dba6f4d5b5114e091c12486f5113e423412097270bfe4b5c7eb88191fea3f846f483cd1122504485785972b521cf4b2488952c0e43ccab7889d26d6494c80390ed112e4084a86556f8fba55baa08d5b504921bd444f8fd728224164454536fab6a229c12397270bfe4b5c9b795fd2b4a42bc448947b25ea107c83e889d0bca4f2c2b68d3ea8f7035437b8f55113957f6b93936f2b6a229c12382490dea227c84682410bfe4b5c7f994d7079a17949e594092bfa41ecb24856d24fe18f4932866d2bb622a2b8bd5b50bfe55dcb8b889728f6227c82c88a8a8f71bd46dc55778fae5c9c9b795b5114e091c96b95a50bfe17949e588010ada423483d57178fae5c9c9b795b5114e090412385ff25ae3ef42f293cb10024234afe907b2c9215b4b8b54119152504409688970bfe4b5c93982512e4e56d444895771fae2064a3d973d262622743e8956eaaef225c12895772b6a50442ff8db10fae1f449894db1a6de36c4a7c949f111936c69b780d501ba4bd4851841f062651ec9295273845e08b4a0854cda59253326a3ceeb03d635246a38f1509ae49caa08c12d282139763ce8e5d0f3d5046a08973f1b625c9c12685ff0bca4b5c44b9353114e36c4b938f87114a2254448973f049a17fc99b865728221804775926328e2223402091df06263e5cacd90411b760cfc80590632cc653542b697229f2f3bac08c90b106aa3e5a931ceeb25ae225c9a988a71b625c9c7c388a5112a2244b9f8251049a069c2ff93372822180477a8089010e4a044468fd709ae136c931889f020e3544b0e8fe126b6402c7d394232c223cc26d8d2d7112a225c30094111b6242bca179613113a2244b9f9353114e3e1c452914f2cd2179499b9137253e596c44696412e2936c6b9f9353114e3e1c96b88972822229444a86012cd217947759137253e22346d8856d236936c6858907b1b623c728dad2d7112a225c300941122c650bcb9f9353114e3e1c4529613226e4a7c44696690bca596c44e94f9236a4bd418c9110ac27225c44a941126a6229cb9f8f87114a4b5c300914f2c253a1e7438ea4ac27519c44851379dea02248b14f87ae7e50447c39136a2af44a442e5137acd217b27dec5fb0bd93e1e44a92d70cb25cfc9a988a72822225c3008f871f7a3f048b191af105a1f4477a913722ae17eca4591c70bca57f4846880ca26f3bd489b824d253e17949e596129f7b4d4c4538f87112a5cfca0888971f8220b43e896691f7a4c74044949f11193ef63e892d7112a1964b9f889704a25074404531d812e4b5c32c869529f24c74a458e1710b93e1e44a92d70cb25cfc9a988a72822225c30088191f0e3ef431e8ed90112522c2fd8565293e17944468eeb23fa57f27c3d2d71032196445386010c7a3b6477a9137049a4a7c2f293cb111a15b48fe9662a85f50bc8b15353ae7e04b4ada9353114a504444b8f87112246c4044824d2732227437b8f42a36356d496b889511223e1c9a988a52822225c30091b125023bd49cc889d0dee09347a1c5ff2e6a3d0a8d8d2d71042225cada889128224d4c7eb9493113a1bdc1268f438bfe4cbc9894f87ab6a4d4c452941125ae225444b86010cae46bc76c95ef04a23f5c411824d266e5cc47d191711152447c1fc8e491d763e1c8e18f432362564493e4ed98cae42bc31e51afa15e46bab09c56d2c255046b9f9410ae5b225444b8601295250747ca552d8cae42bc9ca56418082021c44a92d70632590406f91e30cae146ca965411825a504496b8895112e180499b972d2cd24b5cb7bcf9529522012b96c12d282259a4afb540b9542502c551552b9cde39d4a95516b97be45aa8d5cf151b3a46ac06e4d97858e365a99bc695266d4f8683e93e110323a92a08d73f28225cb437b889d114e4d4c45288a711220ed4b7b8ed8ae5b5044b9f972d114e1bd444f86f7113a4d4c45286ff25ae579c2d485b10b5e3d24448888d2876363c47d830500be0974022961901023fc474f92c124ea17fc0d381a91a3636cc6db8809233e413c454823325395046096908d25ae504497a86f7113a47847a488a4a11b0d548465411ae7e5cb444b889525ae504444894690bfe16bc44692ed2e4209442cb948aae4351bcb9052eda5da4b7e37b889cae4316c444b88950c02195c404941d1f2a3a4ca3b5469a5ae4fbc8f34f498b5e) (ReplayFast.packedGroup 6 0x227c12e84d71dd617fcb4e86ff114e4754856834f271a569494591bf260e42c4992817b20aa060cb628e9521a14c9644a889d008a097476992c11a9e3a7c8798d99264a359c991508d913a01140bd81832d8a3a5481e50b1912a2274022825d09ae3baca0096af24a6060cb62933f1d2b37847f8538d9dea42bc9c69270a03b092412082472e4e17fcaf3901d114e3a5445290b10b5e224444681a9034e4234af9889d24ea59fc37a889f2992097489f93491a4a4c247c2878f1c364dea692d67f0dfe17a444885af111a227402285b12bce43c47ca8fc1101244f47608fe91fe243cc6f288951d4646fcb6c5349911a227437a889f04ba1bfc4488045114e0ecc1e693491b2652447fd8d991fe23fd48878d25237e581cacb93111a4235c445588951d3e40ec05a94bca4eb22442d7888d114a57cc44e8045114e579cb938eeb2cc65a7426f91a724ea227c77a86ff1d3a0974afb8ffb1da64b047ca88a91a3235847608d2d079a4c7c6c99015216a4e548df8435112a225c1f78e9f080e02dc9234d2da1e63a8c44a91bf2ac949d677588910b5e223445295f3113a01142d485b1114e579cb9385932d3a137c8d3889f210a3bd412e83cb079a49d49608d2d1cfa432c6b991771151432e404913d21963fa26b9d04f0ff635ca8bbc04525ea1cac399878f1c363c0496194d126464e1444b84352dc935ce453972721464adc7eb8fa31fc24d8c8df8d73112a45dc99f4e7dabee39f2846d0b1112216bc74a88a5203a229caf382470bfe57cc44e908d1f323642846c88d008a4014b3f86f5211a227cadf833b29924a1c77a903b271b4e346a093d29b2342c444885af111a3a5445285ff2be622740229005203a229caf382490482091cb938eeb1b22223c19f908d06a6386c043947d2355364677588910b5e223445285ff2be622740229005114e579c2c9969d09be469c44f8d91067623fc12e8ed325823a7ca8192f50e7a3abc84e8895237e5aa2a81c8910b5e223444e8045114a229c2ff93090f3a3e5437f8ec11b324c8c0bf92e11ace4a2c8df9324a1633a5480e88a70492090412397270bfe2244858900525ae223c45285ff0b2657cc44e95031f320d0c1a383392c5e227c77a80470dea3e1479487a8aa07227496b888f0b26401444988a52bce540c94394e31dea011c37a90171f0a227c1f987a306763ca2a81c89d2bce246426f888d113e023ca004f29a5ae223c44995e7250e4a2477a94ff1cce405c79495451cae4aaa73ed5e7100220147e887dd1fd2474477589191bbd42c644892d7111e224c45295e72be6227485886ff10022014afb8e7d23a2246426f888d113e023ca0050b1914a57cc44e889125ae223c44988a72bce42c440088052bee3f4473e91d11dd6246426f888d113e011412e94891fd2377e6f590caa1632294af9889d25ae223c2c988911126229caf397270dea227ca4490b1111a135c8449725281222a46ef94fd1f821cac9844ddf914e224ca4488a52e4e225caed81b920b210d40e98fd721de3e148f78f6d0796011ca638ea31bbe3fa2858c8a51126504c37a889f114a57cc44e825d008a229c449948925ae223c2c995e72e4e22a48588fd11fd23c047f88d991bca540c7eb83f32b2e4f448798ea3112a516c6af8d5d291658a2a81c893202e445ca9850b1914a229c449972723e24fd2b85ce89216556f637b889ca7a322a4453843127a14b1e1e6889e9e93416444b4e959d2a092480e88a725be1bdc44e86ff2bce3d2444992d720025784447859311224f147778047200a22a4963842f222e3694b8b52df86364b7a74ad01d114e579c1248241048e17fc74a92f506320c6c1848313113a5cd486395f7112247447758919111a0104ade90011e2a560cb858e9f23563acc6a2947d0b2e42c43b4913f0f3e3f24a81570b9152229c2198f81253a103c6d59116ab7b0c6418d889d06260c2497a88a7010e023c03e888f11263a7cade85932b06227c3cf833b2e1622a420791169d2b407445395e70bfe3a5444992d72002223c047888d09ae422440295f723a13a5680e82490482091c2ff967f0b6216a42d795e70bc23bac448888d0082229ca798801100a57dc7fd8e43209e3a947608e951ea6223cb318087200a0d54937889f29764a5a7a9ceeb1152223402088a723d2137c44f91811ea64c14b6b889507f64b427a9c8a91f0255941fd88951ea63a44a45858d1f213d4e45388972db241641f08ea2adaf4c1423c96d71ea5540e454929d26c610d4a81501d849217fc80e901b0b6216a49eb926729e6201499795d11d4a3a4caad888aa7af4bd49eb52678dee50467a4889caab356d444791e925ea4f5a80dd01d2b6a223caf388932bc2405c77a901b111a135caac501b912657849fa8890a03b2294ada888f2bce092412082472e4e17fcaad901d1116406c44e94110b265a7493392f525ca428c7b6955d2aae3f44ad58e5728ae227c44888a9111a06a40d3804706e20dbc12e8fe91fe234844558e0100b6363c769943ea4cf56d444785931dae22944458f8924ce2244a918f6d0e561ccc7c28ef5278a3854953552391223f44ada888f0b2620fca91955d2922395ca9c5267914a17fc85190b30e7a3e8c7c088090fea1fbc7ca8f611122224c8fbcf911119406e45287dd0dee4712a08c8a50bfe091c12082492822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e34af3888d24ca17fc2fd84d72c92179ca718e2b1c0e47c444b88a927ef08b424a8252a3e341fc44784d70bce380c2a291a50ce6581493b88a91056557424a96f11cb257ac44a85c1256159262508fd2a67b225432f933c9f1f3d749e48ad09cef332473b953f269a3e3ab87c89d062a0ed49b253eba7d6224a89bd4ab2aed376695d8dd91e11585eb0b80d4a2f72adc55f4dc58bfe17ec1275505a15e4b5c4478ef50a0654126dec12d2aed374e4548499221a229c45483f7093210d47c08dd31b7a3714a28917b226d591e97a906ea26f22a424c909925be20128bdc8a711520fdc24c84351f0237746e98dbd1b8a5144b9490fb113a227c18d8f552855372639e9664ad6b224c32c96b4aac31254ab088a6a06b229c1e590149dbb3b748699219233248f481a52d3834e08c41294d2d8c025662803d24f2aed38c67fb8e312ac23f44951888b200e462c69690a32b9642cc96990092726218c42f8e6d1b9155deabb82569b9322a46e98fa325ea143c4468ef5211a443409a87372a9e44f4a7c889d1dd6137c74483dd113e3e5412e947f0bda49c46e4917a9a5b222c71885150a02108c8468139026e5af49f78890a11b47a444852d3a316572c85990091f464e4c7c0517b9152225c11696fb28a23e047bb800f002a359c1ed917b25a545d62ff932f22ea2012803d7271122196444a924f1c623bd430f85010a1e145486b888d04a617fc9e590610bca227c2b18251026e4e3cb5e889d0dfe4bfc12e817b030641cc93880bf200e42346a48deb06764dbaae5d5cb21455b66879889521d246fcb6c8d2cae6f223c80085fb278544ee7eb913aa48f22941fd90bd248d519644892bb28ca411a837cf7325be1e727b9c4a31ee604dcabbd01d04a158b6802962c9a8f02146a352e98c1a4ba2ae8c30907f210ba6f4d5311d3e526475155a184d20d3cad050a9811242a49e2501da03a224271ac6ef101a38d43d0501da03a092412397270bfe37a4ada888f0bca17b49e5906109ae227c446955b2ba2222cabb906f27ea5cdc0a9906f2ab656d444785932ab218f493293c503d55cde449955924fd55de74d95b5111e5a8c44e9577251e4aa497a8e271fcd55deada888f0b26556c4468153278a4bfaae8cfd72ba2229440993f4aba33f5c9ee93f527ae5742837d5e120de5564449559f912642bc93f5113912654c4a1b4de9914e40741248241048e5c9c2ff8de92226567cabb90571fc2227cb1e8db92bee47044479737226e591cb875577ab3e407412082472e4e17fc7eb95772c7a227cb2488932bc25a8c44e91f12826223426b85e4a3e33f5c8f88e850fae17fc2f293cb2e6e4f0c26b81d325fd5be62b585e4ac93164c7eb95a51dea14048f490af1f0a107c83e8f6d113a44e497b55779fae4074b9385ff111e4b5cabb964b23824aa2acfd01d0bfe567a947d28f1125567e40095f70fae4c4c44b8435115147062f688052bee4702889cde9114e40741248241048e5c9c889959f2c9246fcb039307112a5be444792d727ee3bd483c95a525f55be61248241048e5c9cacf9649237e225498388a5203a5be4af0914f20de0f8444991e921e6103c86856f98492090412397272b3e59248df96f911514fde452901d0492090412397270bfe4fdca33889d10025b04a6291ed0f394fde96b88952bc241bc1f183e1215e4fdc207939cab3f3e2480e8249048e5c9c2ff86a90b26165cacf889d2e6a3e9c7de8451279641ea7dec88f25ae17fc7de920127962014afb955f1d2e4caa7d3c593111e4b5c452901d0492091cb9385ff1dea56947778fa71b3641e2889c8a5114e407412482472e4e17fc889969d0d62223c2cb92d7293e3bd404395a5111a415c993889ea93f223ca4f888d212234ccb315113914a37a4453901d0492091cb9385ff0d52444c44e90452bc23e2c4495045914a229c82b8fe1113e401482294191f324b1497a91109f171aa4452901d0492090412397271fae578483783e31c1a3bd48578f8b25ea420406a8ebb030e4bd406d88a528f2549ca809101aa223a7a7c5d727203a578483790af1dea3f5c70682490482091c2ff8f8b20ea47a4446949f111d3e2e20783191f16440478d5113914a444caf0906f2162224a889c8a5076a4b14ae18fe125ea444a6f4c8a7203a092412397270bfe1bd437b889f113a37a445290ad2b3e5bfc82b95a521633bd48579398ab3f2294b4e86b1111e165c9cc94931fae567ab7fd727237e581c44a96ff2b4a519ab7fcef5215e5bfa856c8a511265784a334de98dee227437a889f114e40741248241048e5c9c2ff8de9111e5a748568893291242c4446804502a6504c9ae905723e21f5c3e885e52e6e074c8d35057a0ae229a9aec89302a646fcb03930726ba225444b90f31fd247bc8ad809d236d42c644784d70bc942b680e8de9111e17fc2f284d7111a40746f4888f0bfe5c9c12382490bca135c775969d0dee227437a889f0dfe229c120825d008a42b4b0694d7079a23fc85891a71da6432c77a8e970ff656947f091bf2c0e2254879930f1f4637847f88fff076a4bd495b4de19dea1bdc44e80451b4a3784a988e9f1d465a6c6c78eb51e0242e475283b50e7a4c22987d1bf261e4e32858c89d008a229c0a9817b03065b147f88de11bba3e049c6d1bf2c0e43449c69162a15b1bdc44e80450dea) (ReplayFast.packedGroup 6 0x49caa18cdbd28614e9e9d39272a6cf56d49b35365a6ca49ca9d1d3a324e54e26ada9388a72b56d48eb4ec79b7a3b1a812cdbd2049463e6de918e9ea336f47a852139b7a484a8cacdbd232952f677f9272a3b3476493951cdab6a47328d1d1a324e547a68f49272a34b46949394d219d5249ca86ed0dd24e541feada907ea0bf417c9395071ab6a41c2834d5b520d141ae8359272a0cb41949395061a0c249ca817d5b5205d403e8079272a02356d48085009a01249ca988c4d524e5565e2699272a58756d49614fc79f8e49ca952d5b525494dee2c892729c37137c9394d258ed249ca9a4c75d24e553263b69272a4eb1d8c9394e958eee49ca82ac76f24e54c9648b9272a71b135c9394d8f8ad649cab4dc50724e5378628a9272a61f161c93950cb924a49ca8dbc58f24e5456e2c99272a3df159c93951a78ac649ca9aec58d24e55bfe48f9272a15b14049394f1b89f249caa3cc4ff24e5506628192729f17143c9395045ab6a03f2941c54724e53da62a092729c2b14e493951738ab249cab8ac55b24e54cb62a492729e0f157c93954178aba49ca9acc55724e55c2e2a29272ab7f14f493950c1ab6a4302944d5b525113f16ada9286a50b56d49424f9b9f3649caaccd5991125579612586a72dea4f5c8ee55af876256ba7b3d505215e0f9444952aba7de3f529a3c04127de3f52ab1d2f50e6e478ab9bd5b528a53f5696f8f00a4bb49cc92e889eaab749cc26f85e4a39756d48e59272a1cf439c939507ba4ca41ea9e3d2731dd6137c9e34f5b9eb64f2490c504d826e407434a88971152126c8265573a4e616344489573114a556c70392731dfe49ccaad88911faa224c2fd93c32e6e5c9c80e9573114a163470390a31fa24aec06590172ac649cc2c697270bf61ac47ea8893112255cc452901d2e6e556c9e190e92aee4d1c97092ab07e2074c95d8fa31ece011caf2889caab749cc2c697271faa556c2fd86b121d23f14abb95bf26ad5a361e68ea2ab7f49cc2c697270bf61ac4ab988a5203a5cdcaad90e91f8a55dc97080d125753f1645384951151556e9398fd5112622442fd93c2ae6f55cc39e88a4aae749ccada88912e4e16347ea88932ae6229c24f85fb0d6243a4abb80c92e6d55ceada92731faa224c448901d0ede17ecab996f522f222327ead2731faa229c2c6955b10265732aadcfd5114e556c76b8fd59faa12544544fd5ab6a49cc857858d1faa571444f4fd5ae4e3f544528fc50b5e223444880410bf6579c80e92bb1fa256fc760930707963e54b46970b227956fe93995b50b1a42bc7ea88a51f8a16bc44688910082579c80e92bb1e1244fcadf87430e6a1cbc44e825d294a0eccb6c93591dd64b02adfd2732e4e16347ea8fc50b5e223444880412bce407495d8fd11e1244fcadf94171e0e415c7f991bf079a4cb2adfd5b524e63f14af38fd5114a5c9c80e90af0b1a4014b1895bf09ae22342fd962d09be2244b8a889f00821cf444e930904ba3e549608ec129493f162fd92732e4e42bcad28fd5114a40742c686b128de58f444f88911f8a3f443e887d728d617b4989888d240a01048b990572bba204c31e5173a60e46fc8b988949f8b49ccada97270b1a1ac47ea88a5203a42bc4008fc51e0e204c7fb87350e5e385431e4fc5a4e651ac44685ed112258f444f95a52276458c9e19057260e46fc44a8fc50dee227289dc66d112e41644545661acc2225a7ead27311225c9c80e90af0b1a17ec89f946f1faa55dc06880d322763da495d91dd23ce4a0c780946b11194a0e93985fb215e5c9c40093c3108a49fa7b4c5fb2de944eea37913b07c256947e592e923ce3c242068f689fab49cc2c6913f28de17ec4489727203a42bc34a9501112a22a47ea8fd72bc256949418e2123ce16c484f8fd127de200a7ead2730b1a44fc4548695112a5404448901d0bf63f5406996f5085d46a68d48ff2acc7127c39b88a49a67224c883928b293a499410b92b2a07f56d481f52d791225c9c80e90a320fa4b5a848d0051f1221f48775327ab6a49cc44b94d1234a186c805549fa5ea3f5c7d1883b23c553b625081372aed56b623695ad29d942d6929834f2169557e93995b50eda1bd48e6503f8dea40fa900c1372aed41ee3008f789f7b427483a8da921753e9eaf081eaa14b0c6485256f78d6a4a4ab49d5e1085d36f6ada8a40a4e7223cadad5b51151536668d8d7929b156d6ada88a7092a49cc6de56538fba22743e895e70b5e3fa4879957d1b19370602180d89fcf08acabb4e73914a39cc73888191fcd4ebe9d78dc12ca53b862d48ee0a1bf57ccb7a90df113951867ca94611ff559d698988190c795b0637a84df2cfd390e116843521295cfeb2a831909465cfc72191eb26f15cfeb2a88912e7e128c18c95b5111e5b04962876f112e128cabb946f2b6a223c9519675249e224c44a88a92c1e5a4c3009381251e17fcafb96f6ad83128c7e891eb26f15cfe2519577045a22a2947c8932b6a223ca12928eab6b56d4b9f812d04a249cc45450d195be40aa83cc89321d6231c8c45403a806223a96bcfb11139381e703881325ae223c7eb876f2a8e4fd44465019911e55747d78ee69c0f381c80c51f1ae4e1ac2703c5fb10263f5caad8f8ca033204c96b888f203250d48c59568a033204c96b888f1126203c4088fd710fe4f1480c93f51ef2)) (q (ReplayFast.packedGroup 6 0x58ac9554eef84a63bbc96294ef20dd4aae88d95ef2e6e22348288fd7231650d44488d5b00824aac3ce5051893222a26e4d4c91b9158e6b1c88a6a57f535c1294fdf9dd6386c9c6889f111a415c21884332a623f7c75194992b423a7a7efc88d2a6205741e6826b1fbe4afaafcc8a506123d7c74f52ad914e53547eb86312bde4ddc44b861d20164ab4afc5377a0b2571444f52ad914a206c8d2882b0c521f44a27c8a527464ada7b4c495045e55da9fcc8912c5e4fe4a84946f2116348c1265509aaee125445453f9a7f2542445288131126475c73e8fd72b322044407962f10f65a5444a901d1d1a3da4a379577092a22a2746d51920a622a27b4c8951152414c44b947720164acc3e895f71ed238548d285c710121bf437788ad1d1a513aa84d62f27f221ec7eb969523ae127cabb946f2a12204c4078849107a211444988911cfa2024acc92ad1d1a4b74a3b5509912258bc24f93f91fae55dc43d9695112a475cb7a92c52a12224c9bb92df2cfe45cc82588a8a6ef4bd482a92df0f3954269fc8fd72c5e127c8eb96f5258a4bd4abb946f21160934b988fa32d2a542441186290c3a57bc8b886311dcd54268eb8e7d2c5e4fe424f95771fae51bc84595092dea4b1480092df26f2201473d91d1271a4ddaa84cfd7093e5bd496292df2bed4fe6b4a889520aa475ca55888b2aee4fe48ab88a52a12224c9be888d11225bd48288f952bee1bdc44e80451fa94146449905125ea47a49475051912617948289425a84a49fa828d0b1234e362c44e5509a0aa455c4529509295655dca37908b049a222c9fc91d71152414444b9703113a1bdc4488f432bee3732b81d4931121455ea55957722ae08b445450a9a71a22328abc89723ae5a54a55957720aa222c9fc93931ef6224c8ab95e7112257cc854889d0fa25c0c7918d8d111a227c0479400a15358bcb4a91572bce475ca55957720aa222c9fc93931ef6224c44a889121523e1480093d4a153415444b888b1dea3e34b92808f11193e362f0917d8d064a928abc89723ae52acabb905511164fe49c9946f211609347bd88932796455c4488e7d2be63bf42f2889d113e4e3497f808f1119455e3eb87d126253dee44a8fb70cb2225c3008f7b1db218f477a908d20124bd4417915722f93dee44a865928de5cb47bd8f94ad2b58bcb4a915b288622a2b4ad055200e3f5c8eb96951f1a2242803d4ab200d5a56b178fd71026229424f90e707f622a2b17d05523ae52f4ab48fd7231658bcb4a943522b6422c85488132b9942a644990a92312505444b86750bd95a5682a94bd1fae46dc9b3888d2d2a224c047943711215a56ab9962f297a204c4529445115158beab4918b297a3f5c82a91d72c5e204cb4a943522b63e344485695ac5e52f44098fd720aa46dc9b3888d27ea2242b17c8a52c5e51bcb4a9576ac5f2294ab4918b297a3f5c82a91d7211650d4a5991b726ce2274446962f104657d444995032d92126445456c9914a46dc82a9367111a2254a5095771f464fe4b649108ac5f55a48c5908b286a46dc82a9367111a52cc44e88a5112a52f47eb91d72c5e5284abb8fa327f24e4c88f8e352b6a540c95896c9a756224473e96f52d9156d6ab4918b211650d444a9393223e224c45486572051540e7eb861d2a0538d68db905526ce22347eb88211cf63a044498e352a0646dc82a9367111a56d498894b3113a225495888911cfa5bd4a8280451ab638b47fd92c32aba170c70c9634ac5f229424c88a8aa075664932958ea1175c9c8ad908aa3af17fc2fd96691a46095276ed5e72c0949ce4539669092a22a299ed5bf2e164cf2b60d6c124e536f66de8edd24e556d6ada91d6a90756d4a4156f9adf249ca846d08d24e558d6ada963524e54066ada9018ae1f5c3c939555daaba49caa01d5b528053d867b09272a3571dbc93951d5a3aa49ca844d08924e55b9eb7392729c27384c9395277ab6a49dab07d60f24e538166de8e049d3356d474c5385a70a49caa70d4e124e55516aa29272a8fb137c939560dac1a49ca755ceab24e54e5e9cb9272a7a742249394e1f9c3e49cab5bd6b724e546e6ada91b89c7738ec9395361ab6a4d8287fd5b521fd4f069e09272a70736f49c15371ab6a4dc279dcdbd1e7649caa0dd2731b7a506a90bd21724e54c0eada9302aaaf555c9394e4d9c9a49ca9e1d3c324e536469e19272a9cb36f4a724f239e4649ca869cdbd21a53d1e6de8f469d1736f474554b3a96649caad1cdbd2b4540ce6de9032a25736f489555f5abea49caab4d56924e552b6a569272a9a7534c9395525ab6a5492b4ed69d24e55a16b429272ace759cc9395401a80249caae2d5b52b89416e82d9272a96b56d4a5a4eff9dfe49ca86bd0d724e55936b269272acb356d4b2c5631ac6249caad9d5b52b653b3eada8eceab8356d4ae051c3a38649cab15d62b24e53aa67549272ac7b58f49394d8b9b1649caa74d4e924e55826b0492729ff33fe493954e3ab6a538a8bbd55d24e537ee6fd9272aa5354a49395547ab6a551aa8cd51924e54df69be9272aaab55549395447ab6a511aa7ed5b529f935ce7549272a9cf539c93954d1ab6a5342773d5b51dcd4a1eada9286a6a34d449395441a88249ca73ed3c324e55156ada9454a8b356d4a2c53e7a7ce49caa35d46b24e54f7eada93dea8a756d4a29537fa6fe) (q (ReplayFast.packedGroup 6 0x49fc70685e50bda227c77a8de11b1e469c445849f23e23e24a7a90e9112e55dca768d552bba04d4b5e819703361bdc44e8f6b1c520ebcb7d4ed7a8d6224aa2fc5fb28be22a476b92f322b647c487495e125565744aab900520aa5acc44a83fb085e523c97a831325be3a7c3cf96072b4d555e9559557113e3b5c979915b23e257849e296392a0e4a34217938f25d5541e8ad95e107ee0fec44a91bf2a0e59c42365639a556555c44f95e12ba23b5c8ad91f121d255cc19d834f2c723a7c9eb8457258a5a4c69a9501113a54447aa80d8aaaf4bccaf095571dfa4bd497e5639a1d2578447f833b069e58e474f889507f6523a955d6f511213b5e8ad88a720aa4f1497988a720aa3b5c95595e1112239f480b55879c361792844cd6720754bce44892f3114e17ec8ad91f121d253b2979c8a9092e17ec97995e1211244f4ac38895209a5a72844c3192ae617ec97981371f222234844938d23a23a247418fa722b656dc7c28e0710b93e9e09b973eaa0f57848d99737111a0544a838fa6a31722a421a959c9f133e248c588a6a27f3f54b7a8890a83f225c495881b283e20f489f82531fa64c9c454822f272240a444a8dff1cb21804290879f25661bf437794caa83f204c45388191fae507c7e887dd0fa2224444e80472116373c8b6961f11521e7411787ff23e2094ab0fd61f222a227ca3e95c11f8a2234a8291049b9f373c760932aa1171f4444b88950c0251daa0fc92b256e206c993941f2116094a993d3271c764d24750541f905e507c45455ef8c3a18c4af7862920a2229440c88132cea17fc2fd950d1e0a094ca3792ad113a1cdcb9487dd256e58047449476a55b57bc82888a5102659d42fd85ff2a1a094ca3786312b8a227c40c8891225e3f1480292ad1151543682888a51026229c24a88a8aceb414445286290c5e18c4af788131fae59d440c950d112e4ddc4545675abde18c4ae2889f20a2229440988a71036206430e862f1fae1cac39b889d2cea3c1482b85e5271a223404793c702ba054445493770862225c75191a51d7e4dd2b3ac4951151417682888a50e7a4172897d38d111a023c0a99400a0bb417482895ef114a204c3188fd726ee22a282ed05d20a218a495b912f28de229440988a70c62187431788a90fa2125444b957304a617fcb3a505da0a2229440988a7115212547eb862f0c6257bc3149051114a206440d8813225e20ec82e946f2ae6229c30e8f0504a617fc98488971f824b348d28e5729da1e8c78385e4a0bb4ddc454512fa25e225caf79051114a204c3188fd726ee22a2782c8a71fae3c12897d5ef0c5241444528813114e206c40c86310c3a3f5c897905d1d6e3c16b0e9249113e386c7e24eb7914e1254454505d914e41744528eb7256e3c143e894769e0b4ddc4544eb7914e1cbc76791a51fc2402c21a88a8a25f3f5c89793771151417624a88a8a25f229441c88a7225e5ae482e512fa01651dc41591a4a0bb3f5c92494d529a258b49c556cba0ae227a828d0512d964aac314861d0c5e04dc82e94ed114e204cb9f505da71a223482e8319026e51bca7c8fa301aa037c10188e722e1414695590510c5e17942ff85fb1fa55b2e95590510c5e5b2c2f285ff0bf63f4ab65d05125563f5cb658813225d5b2e82892ab1fae5b2c180842f1d6e17fc2fd8fd29d6f5bd444856cb914e386c44f905125563f5caf7961f0c6258b483183cb079a4e344468eeb2d963adc44e8f050dee2002782c5ff0bf63f4a75bc89f1d6e0c54164825d085e3c141d48de8a5574144af786310c3a3f5cae2889f25564b0c860900520aa3bac9c69063114e22347c48e2b0dfe1bdc44e825d1e0a380c8868fdf29425b3c44895812dea437c6a391e49fbf57bc31892ab2586415445390c120a23f5c45483f707f23f7a701d46f25ba402a715d5ef0c624aac9619055114e414480290631f12430430e862f1fae38ac2ef92cd26ee22a2715cfd7100257dc73d9313112e4ddc45452ababde41443178fd725564014783905520c617942f388910bfa38ac8868e032e1258248de8e190f3e46b497a90c49c3338647e151bd901646f4b6556099fae1874af7862920a24aac82a900520c63c1c31785e50bce2244886970928de17fcb048e472c563f441da889d24d646b4b4b526b90161e7c9358fab1cfe471c95796f1115158ae7eb86312bde18a482892ab20aa401483195c5113e229c783862f22da1794448910d2e1259a42ff83cb1c8e58ac3cf8fab28ca20f481488a8a8cb4b1494680cf28c958ae7eb884729dd5c269f791ad25be10ba955d5ef2556206c8288fd72e122274a4988909e0b227c19d8f04a5573f5c31895ef2556229cae2889f20a2415cb15884725ea375496297371c8a0f34a744e45a78a2234722889721fe4fbc448562babde4144b9b879d2c5622349c792df113a38a41da8890ac571e747eb911125be22748d088909c8b10ec7228ea2a5574aac44b962b045a22a2b15d5ef20a2204c7eb962b1dde2242b15c8132c554aae95595ef1046204c82886311fae53447738895115241bc117924d1c4a10cc9714ee7915257bca45881320a23f5c773822f1dde2242773d5ef2916208c31894d10c52204c828861d0c5e3f5c773949f1ca645c48148673257d3b9e77391771cae40a47778890a0df22a4841924d0f064bd43d152ab9026) (ReplayFast.packedGroup 6 0x458e8449150abcb04e47f3505d8c02417476c51afa35e224aac4cc0b247e5622826caa3154205dc448521d9ec65b5490e55899eca5622a26c0ab28994f7663e8c7b06d622a27d4c9f5015a27da8f8d531228d54cea9988949ac7358ca034f5ba4423d6a7f2c0411fc9463603f80a129e1487690e918ca5cf023c0a98f192c9607aab11c895087610f4b1154b99f9252e296bd737111947ce44985af1f1649faab9c5fb2ae647cc96b915b25ce227c7eb946b111a5c9c8f8901d1f52579c315889100823c249ee91e7114a3f447ce88131036227445383b31152416424a88970d2a2254879943d200a4e2c7674fa9a3e25c9c8ad85fb2ae647cc7d492e7113e3f5c826946b111a17b4af291632382224492a88a5102644ea92ac6f7113a010cb7a8fd4abcb17ec2f685e52e4e456cab991f325ce227ca3588911b1e3bd42fd8fa923e23f5c44680412bca204caf99255113a58f49e3814f1e924bd44208f851002092c7809057260e4c8a7a4d30911523f047a455e5914a58f445395e52ab14b5e2fd957325ae2294b2a90b2a5cf386c97395c4a16751ac44695f32cfe200470d8fd121d2227a96bd1f32ae658f4453813710265cfa7d4c81910422294b1e88a6a0fb367c85d50e9913a097402182c9062e41ca8f9c89123e643a4b9388a50e6e41f29dfd0d3277d454e1fb83ab22a543a687491f3ac7a384a874c8a50bf655cca35888d113a0114826972722b647c480e90e923e63bd403e80911f524a9c97492bb1fa24b5c85988010f1e4e2432288a91d764e828f9c89d0bf647c48749727203a384cab9946b111a011482691f32bce053c2f68fad25524ba4b30932302b243a482396d9049654228f9c5fb2e4e4074ab9946b278e17948f38fb123e541362fd957328d62234b93945f2bde224473e808f209a407444e9179278e3f448f9d13d21663a6674490f0a09b517c45287370fba428aab9c8911126517c45285fb2ae622548268e99114d55ce2fd88931cfa517c45297272ae64bd48f980c7019e091c95d92e1202d47ce449945f114a47cc74c88a6a3e73da445455738bf6224c73e945f2e4e55cc047888d23e6407495d8fd1242a04e49e293d310021e3c9845215a8be229490a8f69115147ce062889328be22948f992159d32229a8f9cf69115155ce2fd88931cfa517c4529573008e57cc44e5573aae6035406c824723e63c62811c43121dd46368c69023245d3a6682a915b1c0e4a8a8f8c5fb22b647c2a45c8a5105e1cac95b504da8be2294826915b2916227c37a8e98a9175c9ca2f88a52916485444e87370fba428a90ad48b28be4854b068890a8b31e3ca2c560dac1a2234b93945f203a522c74e92f521463f448bc4e9da91255ccb01960d111a0974021972728be456c454849523e24074a458e9d237e42cc7e89178a37f46fc34a90e928be22947d194c71bba461274ed42b1d3a3ff2b06d72728be22948ad88a9092a47c48df869521d2522cab9960d27aa42cc97a87371f4620b4a639185113a2244b01804729123774a1593d3a71a4f4c8e8913c9bbb43a46ee8d9f2d52457496a96e528095aa68e996a929e15836a2f948b2c1a485444e560d9fa2407444880471cfa4aeab43cfe11f325a1aa45d04d1fae517c452915b23e246fc45484952916415c44f86f51d31522ea2f88a522b6381c448504da2b641348f8563da2b617eca2f8893203a58f4a35888d29162254b0695e723ce22447d98fd10082227498c9698ac1b517c44997270bf647c4874849f2aee04a409a963d0bca386c44f83cd0bda51ac446960d1fae113cad2914f1f5a363caee88972c66591ca04819b032e5cd47b5560dac7a17ec2f28e1b113e0f34b06948b112a517c449946b111a127c83090572c0e5bbca808897086a22a2a80c5fb23e243a4a80933f1121522e2fd91f121d2517c4499727093e4074830948b237e225c6e993dd0bca17b470d96cb2c67225c1f0914f2df657729eed45f1126479c9ee8890ac7b17ec8f890e928be224c24f901d20c258f4af391e71f662274b198895237e56c420695831f0158cea2f88932c7a4074af385af111a22440208f090bf6479c7d9889d0b6216a48f890e9093e58cc76093071f2a5084206909f24d95086a2f88932c7a224480e91e72bce16bc44680411e1258cc983849f20c24a2ab1ec5fb23e243a4ab9945f11265c9c24f90612c7a227ca1091632552453c77a8f8b111a40e4ad888952dde45b4b2394f901b156c62fd91f1237e4a2ab77c0af2ddd40e6b039038a84358f444f85fb23e2517c449849f2842225c34a95b127ae2252b77d25321760c4c801c34f20054f5e83093d71f72494aa10d63d113e17ec8f890e92ae6517c4499727093e418433893d71f725aa4a1091bf25165bbcad290051dea591c06c90d711215aa68749253112a46fcb5491009f730d3c7dc5421a8be224cb9390612ae617ec8f890e92c7a227c97493d7284210d44544dc186363702a10d421112a127c94596ef1fae0f8c92f90a71d3e2234207943911214f5e830960706765bba830d45f112641849eb88131dae22747eb849f28ce224276bd45f112641849eb88131fae17ec76b888d11220104ab88e4d227e598c8f691eaaae31274a6293ef2ae14186a2f88930bf6407444896f523cd4f5ea2f88932e4e17ec76b957327ae223480e92a920c2)))) (q (q (ReplayFast.packedGroup 6 0x195c5079431157e224432c88a5049a04e409b86011f5e51bc7c58627111a2c9c6fd905511524a2411692cf0bbe4954b5e4dfb91222adc7d7946f1bf64b3c11688a89bf722944538139026e470444f8f8920ae0f849e494411e723a2c95c90f715aa3e3c59d8fdb15a22b7caca8b37204e48947668b312482489cb68944b2d5a3a9c71f8e372d023d349148ec32446305c6448ce70b9a1a1c5b4934f2bb22f7c8b58c0f246e37ec87783cb19925aac8699219233248f491993e519ee38fc71b96811c7a305c8b08f2f1a4e21d48c88f5725e230046608cbf0fee3c9a6fdc88d268e37ea825cfaf209622a27f0d0c12586178480290551fc2418ca8750438c023ebc8218f95283a39429aec13926ba0932728d46f23ce22a411692cf0bba44f2821c8910c023ebca379119215e3e2c86b888d208639447c490711e42396c9d58f0902a63eecab9961a9ca3412c45450439f5e410c82588a8a08744647c5888d11223ebc8388f2110423eec454918722f239247298fd1208635cc82a93ef0f49394e7298e5120513c867c488a72ae6093409c91c11e4141c67c491191bc242b47d790092726229cab9824d02724d84790c89f2c3a3c8482b51198c024464af14e0fa8de383c96754638f2620027d7d57304a539266f08e491f5e518c8044f73914a0f9494651379fae45b4a739286ae3b3e2cb8e5475840251d276ccb292bde2c9a7dbd46f045a412c805950311253a564538e1b1d2a4a228c3d1871f6e0f94af78efe9f6f461c25195731f6e3f4c2ff8ed928d6223276cd187026e0c647c888909f6f46dc7db51738bd245cc9675049abde17fc88685e32de2412476c88949f6f461c25195731f6e17fc7e94fb79152461c7db83fb112a44dc44b905d0c02195c8578f73113e386c8389659262a17a433996c31f293dce8c38fb7226e3dcc8c3889111520fec44a889720ba16bc4468f030cae51bcb9690c6a26f22a4ab992bc9f6f461c2518319026e5954217966929e54c360f7930c9e8b4fbc7a25187914a461c32c88952bde3edc09b9137045e22a27dbc8a5230e04dc32c88952ae6229ca2188a8a30f461c45394ed1f6e08b44544fb7a8de461c453964b09423edc2ff91f72bde225c8e1889520ba18049ec85b12d0e467445451c3845e22a27dbd187114e55ccb2451f7a30e229cab981372c9217fc44895ef23ed461eab995ef230e04dc4488eff2c9217fc8fbd0a528d647da8c3d5ef2956461c09c957702722294ab995ef1f6e225c12691c320ba401c44a51c38bfe3edca3795ef0c32470cb128f7b045e22a28c3d5ef2956461c30c8da528de3edcb128f95112e42bc45295ef1dfe3a14b2587350e5e46e26d2d5ef29da3bfa8c3d1871f6e225c82e8895045e22a28c3d5ef29da3bfa8dcd1b924925342731cad52055398673090c0a43b484490e5119abde18f2aa0d53d2a820852a9ecd491a7a40ea781c89d062a3c0ab13d6ef063204dc84e4f3fa75605cc44a5223a4463cfcb138be09d6b08bc90053b7a34a4302a09ce6f1ced438e09b90e2a4ef4e8c93b954f282622329f9d3f325853a6e6f090ad1f924b243d14f239dea023ca36d0a921815c062d49700a77f409c9168b4116664d2c9df5739ae72436444a5549aa9251b2af8c7d12be22022b0acf6111193c0e44e83b51e054d8670d9360a97752ecb0a4e1f968607ec5a052a39fae4a8c80e85ff0fa2387c44f8e1b1e46225c74d889307e24edc75a953d0ff646aca7682510272532488c879d0f42398c9648eb3115210d48c351ab845a22a2a9ec5ff21f54ede3e887d70bfe3a9444f8e1b29921bd49db90fa9c4f386c8e890fa9d37386c37a967e9c3f3f443ee942b113a1f4470f8fd725461f5c73c8ea51d6a3a6c44b8e27112a54841f8953d2356367c6d282791d4610ecb008f76aa7b3f443ee942b2bce54f47f483cb219146ae73c8e9b1c4e3f5c95187d70fa22254a9087dd113a44bc7528fd12856387c2ff85eb0b960fc444b88a9235606ec87490351d3d389e7eb92a31cf23a6c44b87d70fa23a9475a8fd10fba50ac44e81a70352387c80e942d045604a47139253067610f48778d93079643cc7518fe92296579c07c92d50b96535a713cfd7254639e474d88970fae1f4475287dd113a17fc713912f03624b9c44696570bd6172caed88a89c4f224c7ca94d72b3e389c87094f0ab3f224c332959eaa43224c32c9520aa7b3f443ee942b113a1f44af396571fd222346f2825d011e3a8c839926f08760a9c8774e9b8fae1f4475287dd113a17fc9d68ee1225e224a73ccfd10fba50ac44e87d11c3e3f5c95187d70bfe39e47608e9b2a7a224ca35888d04ba41cc37f88052cfe413c74b8ee31152535caf38fe9278e4b046f28ef51ac23a8c1e6973b26c6405485d53639152224c6cf8da526c64b44a3b86151e195cee1168435202a427c6d290baaa7b1f7444e87d107e244bc2f48d8d240a225c8d590e983a206e48648fe8a357576c4544e9b9fa21f7444e85ff1d263a6c40286ff20e60974b92888c9c3f3f5c3eb85ff11221f4470f889f2356222c874888d1ec23a6cb9250e991161f7444e87d11fa20974874907322ae1bfc09c88050f3a1e84a718e4f1d26212c3998e65225e54f270fd6b71c3e5cec8ec52a3914e46ac9514d959b2a03527add02d244e2dac9208f5b1661470670d94c92511) (q (ReplayFast.packedGroup 6 0x41fc8a385ff112251ac4468e5f24ea4e4c80e889704563abc44f8ebb1c7238f488d942d027257a41a3962708da42bc1e583cd2586545c9c296e4abd33f5c87383fb115141fe4488eaf113e225c453905720fe104420e841f07c208ac8a395e92bce16a42d785b1213e22340208ffb21e63b047ca87d11e02202a83fc8a71d5e227c44b905723b63b941f083e3203a50b409c8cf7174208ac2ff8b6b228e5afc79c8e8b11222adc9a58edb15562b7c55f8f4f15ae434459c8b35243e48ac761920d1d9a488caf495e70b5e16c4abc8ad12b2a2cc4916902d2da241fc9a4904b1686490491d95d91fce43cc73681c11ba63a8a7f3cc8919ce33247578e392dbd412e9a491470b5e22342d895e71122225c1158ebb20965c047f391511be656727f3c1c303f63a7c18493471eea201a825c891112e451c75d90f31cda070c0e08e9f284e4c2a736c89122a2424c996928925863bac77a90d71e2a3fec6b29426a0ff229c44b822b29d957a64538eaf113e225c82b83e31fae4074a168139045653b444b822b228e3aec71c8e41269257a477a90af21ae494c84180d91f924bd496f87a4abd3225c71c8e3d258657a483f4e5f912e451c757889f1d76397c7368e652096127c7f381392e6e4b0c4468ef5215e589cb778dc128ba2272825d04b228e229c45495cf1dfd412e8a388a91de2412c1fd8e651cbe229c77f88132b92528497a889d0dee1e9a7ecc8a71fb23bfa825cfd71dfd451eab991472096229c93a8ef1288a225c83c8fd71c2541e683c90a92311511644994452dfe06d482588a724ea5c2c7098fd7274951164499573228e412c77888a724ea0faca22888d271a462444b88632ad14626a16918902723bd47e25445a28e224c1f5904b114e41e444b88632ad15bfe75d8e9f2dfe511444656ffa28e412c77888a724ea4e34b7f88971fce04e47e28ef51fc2384a778c499115151168259445112e41e47eb8e12adff5c2c82588a724ea451c73492891dea04e4b7f8ef0a88b412ca5651efa3de4e92825c8a91126412c44b91472ae6511409c92cb111a0f949fa8890a09722a4449914720962234115849f1fce04e496583e521d606c471c8e3d086a41fc449946d2311451e4499147112e06c4b4a88a71dfe49d47eb911b1cda4e92b4ac8932ae6451c44b88a92d2a08ac0d88ebb27ee10d424a95db1a6e424c6b4932d1a5e352c94995e72786535c69881af1e6e411469d951123120fc4b7d84052aca0852949c8932ae6451c44b822b036222a421a9093265a5a5409c8f191dea4d2496153c38bfe4f0a7f1d005068e4442aa6d2b527aa553283fd3852125451e8a388a8a74b224c7bc91071dea231c85492a4a3df224c7bc91072bce51b409c91ef2749451e4499573228e5a5409c93491c7a38e472093711dea06c4b85907f111a3c640a98890a9734d2471c8e4129715a567f3944309365a544535147a95a224cab9944302724b2c446914702a62242a5cd4b90f45408e1e59022a5975c2c9a4907ea8db3bd4463946ca28f224cab9944302725c2c7918ebb112655cc80b9147080e0fc47eb8f190366510c11784951f5e17fc09c92cb114a3abc7f184510862113c7518ebf1f821f5c75a81392e16227c9a4902f20fe3bac2f0888d2526552493790cd2d9e1bfc44e87370f393f8eb858e391c823f8c8508f7728a23f246cf934920fe4e3c3d0913d2d222232965d573045e5c2c757889f1c7238f49658f891cbe399443188a7092a510c7d7813929a241fc9448ef51dd64e7ca7f889d28fe579ca6b54ff914e55cca21813928b94e7e45384951d76535caf39147080e4282965c8932e164b2c9cf94ff114e12548b792851e463c62942c22f29fe229c24a8faf2bce535aa7fd70b11264e7c965822f1c7238f493a94ad092a3ebc8b794d129fe535a691c1391a460952aa6cfa32a993f1e9c68e689d5f3abc71e8e411c7255cc7e39285112e4d8409c824ca50b3f1cab98eaf0456094a7e3cfc71c3617fc2f2558daae608ac1294eaf9d5e56327e3ceaf1f8e5636ac6849511513f1e70d8eaf1f8e224caaf905f045e22a27e3ce1b1d5e38f47208fc7250a579444b970b1cd23a547c794fea50b386c71e8e411f8e38e49b08897045606c4a7f9525250a229c9c29093086a22a2734d70b25493abe757924f24014e4e409888a9d5f126c45455ed808657b47574dfb90263bfa7f0cfd723115636ac68e6d1d293536b858d4ca3e347c444950a1915208bc850504b91260f9483c4f8faae638e471e8e410362225c9b08139288622a274ac8a71d2a04e49fc4d4d9c3638f47208fc71c7235349b051c1893e22926a6d6ff25495c9e1f288a4a08718047d78e0f208608bc4544e0f8b9e383a821cb410c024f24a208f391d164ae487b8f4d15aa3ebca3790432e4e195c32c8ba1049a283c55b88a519ce04e46a68137026a50c46448abf15be47045688f8f2b2a227c60b8b3b166e3f6c8139229244a3b0c766922320963e247f090ad1f1637843138dfb2d022c9c8048b311d764e4c7328e69205e49044538cf720ae22a48b08c012622565c91383e3045a08c469396d129f62da4967934f28963a9c2e395d9181a2f7ca979237232248cc91e91992432434c7a88aa315425b6c32185c31d623ab44564fe19f1251bc7f092cf045a22a26fdce371c7e5c9c5d09441156e) (ReplayFast.packedGroup 6 0x227c72f958327d6436c9cb87dd1c821cdc37b95ed0f3e395c8048e391d41436e24a822f2bce16a42d89201113e38f4ae981372b064fac72f889d21b657ec2ff85e30ffe4ebc7608ea528b2559c41590091c723f146928ea0abf7436c4488495045e16bc44695e70b5216c4900889f113a0974add8e3d2ba604dcac193eb0082397cafd965328fe3b8c7ff5459a8b24b22771c495113e3b8c404904f1d124b44ab38d9f1bed3b8e4468809209e427c77192d1086641f497f547f913e4bd4063956728fe35dc77188089aef3a2440456538dfe224424a822f0b5e223444e825d025204d402095e71fa23ec43e88fe91e023fc40d38f9502de031c7608e012ca622ac44b8d771af210d424755fba1b6579c44e95bb092a08bc44885b10b5e2234900889f1c7a574c09b958327d6010472f8fa3080e37dcab38fd10fa23fa47808f9503ea031c76094012ca657ec2f44df7911a227c12e812900824bd439587330f1e3c047ff90091f8a4b0c83483b31dd64e1444b9181258210d4b188d1b1bed436e44e8495045e2244af385af111a480444f8e3d2ba604dcac193eb025204d40208fef21b63e8ca5187fd1f621f447f48f951dc63b048c092ff21e6031c1e692a31a9d528e72f95670e564b2480488011c7317fc2f1958d218256fc44b4fef900a202c7e8956aa1b722742d785b10b52579c827909f25a210cc21893af0bfe436c7f780c71c723b8ca3f50db8bfe3f444004fef911a227412e889100823fec7f78d9f1aee42ec70090daa7d716bc4468891008216c42d495e707f63f8c44e95bb076a0c6cab58ffb1faa10bc0b1880507c24fac7514fe3a72e1cdcb9486f71fc61e7c82792d129464522ac1c891092a08bc2d7888d008216c4af388a507f6597c44e86f72b064aecb4c8fd108625c044055583aba604dc24a8891114a0fecb2f889d0dee38f49cb95e7045e16bc4469201113e397c2ff958325a2462c7c088971f1210cc21896ef25f60f8c1f0939d22921e7cb4b90810e52190471d55d3aae6510a97dc3fb111a010497d915f217605fca13903b1ace085285fd0bf2ba5390637b88a50fba200271ed5730272510a71cc31b114a1f4440051478b5e22342d8967f0bd249543ca8fc1114a4c2431095f0a40355cc90081392885480624a822f1c364804aaf53eb8862427a6bdc89f0dfe433c6f583cd21e558c619d96311af5558ea92889ea12f425ca9e903b1a82426ab4bc72921025a5cab190092c964faaaf6c8a50e6e559a72fce5f2bda04e48a38e391c7a390496590af26e14b2e72f92cb114e218cab452cbabda04dc9a48e391c8204e471e8e5f228e4dc477a92cb114a3f1c4468ef111520fec75d90bd1b822274117934902724444a93910d1f394b2eaf681372bda4b2c757889d0e6e04e437b8e5ca597451c6fd849511513abeaf68e5f02723abc44f889125962234881814f1a6f38e471e8e4126e240bc77a9400a207451caf688911cbe3abc44f970b1c7a440c69b8ef52c9a5004aa74d37abda04e472f8e391c7a39049b85103abda04dc44895ed220604e411f8e5f228e37ec965888d02b2060c0bd80411d5e227c12e81a724ea34dc2ff970b1d7638e471e8e4126924dc481788a9285a3bd4775927102524b94b6284051be202fc85a92792922113cb6388049be3036410a8d491fd942d6757889f1d7602a485a52e5a28e37ec757889f1d760f2c21892e521de53c41a79252a207440c7d752e5a28e37ec757889f07964d2497a92e51be252e28adc0451121440e11788a8a4eb49d44318813111537ee6fd88a69b2b061c6ca55ed9cbe5c2c8a38ebb269250b47e3888d2bda22748a38e5f26923f1c446970b285a3aec4488041220643948ad8ef51b3a3a7c18988a5295a22a424a822f1b8a4dbc3ee8800a2b7397c8ad88a710c655a28adce3d1cbe38e4720937122b6510c4544fc79f163f1a9b7c04121ca4dba93cceaf113e3aec06c9253069e49e2730c8a710263bfa72fd1471cbe22347c5938d1cc2407409c9573288622a272fd1471cbe3e2c9c68e6102724074ab994431151397e80e95731cbe04e4a2188a89cbf397c4544df7912e5b9496a8ea3032a37da72fceaf113e397c452889704564074a76904b0e6e227412e8ebb2c4e57a497a9103025204d49a495731c7238f421a93f726363bd49e290bb1cc24b0c77593851cce424c96a87a1038a35a437f8f331ffa579c13d82731a564b0298dc89d1d5e227c80e8ebb112e08aca76962701b2494c1a7931b092a10d49a491471c7238f46ac91cd25121bfc9c2907321264b546b181f71f01356644e8eaf113e407475d8897045653b4b1380d924a60d3c98d8495086a4d2471c8e411dd64f1c6ac93ed1f92388cae381f7041251ccaed504b912e08ac80e94ed269257a4ab98e5f228e3abc44f8ebb1c7238f472088a9086a1254a2193f7026a04a48258ef50f461e747e491cb1c461bfcae38eeb1f4635b4ab38fd10dee227412e907324e23fc4a6c8feca0974d249618e670f45589e9a48e5f114a451c8db873d285a399c3d14e619cc23f12af4c04111214fb69f686ff0f414fb67fe8deb27d950b685791b72585407672f88a5228e229c4098efe9cbf225c72f822b1de255cc1294e5f9de2397a9c9c159263d41fea35888c9cbf225c72f907f2ad210d4454507f9cbe41fc93a888b1fae))) (q (ReplayFast.packedGroup 6 0x224497b91ab111a455c1f293f4a2af39849fc88a6a35746ac44e91d72be546ae6ce889123560ed48ab900520aa529c83188a7089e46b418d842ea2af22a444883b51b3a39848ab92f72a8e4e6498083e52ba2475c9fc8feb23a63bf4b2e53019cc24fe445351ab9cc255dc9fc88a6aaef127cabb525b9a86229a8abcd9d28be211477f849f049a1f5c2ff82510fba1f4444e915724b622347db91ab112d455e4228d9d28be398477f849f049a09448ab87d128de1f5c2ff92f71b92227c6a18f892602225c7db94dd1d1a2232980c84526023bfa97bc8911b3a517c97b824d0bfe47a418d95f3113947a6128824d23d24c3444a9601112e1964af78eff22325874454530dabde3bfc128824d0bfe51ac44692e700824c326cec8a91b3a383cab988930cb2510c44a4d9d912655cc97b8d9d112e37ec82988a8a5ef127c6fd4d9d9b3a224c6fd92f724fe496445452f79b3a224cab98dfb25ee20f442295d3112a578c30088a920a63eec9c88dc5282220027ddc893108a3eec70e94a928de37144009411abe650427ddc80b2e525042ae9c8931bf6574c4544d9d91264bdc8f48890a5ef4bdc3ee831b11394bde96f8e6108424bd444992f7107a36743158fbb0f3a38244548d8f20523f627ddc8930c56398421092f52196469c3d388a91c923f666e285e49b3b3674af188951126108420c84231fb255cca2188a89b3b224c44884232bce16bc4468041257617fc40052f79126108420c84231fb24bd442e92f724fe496445452f79122398444984210832108c7ec92f51dea42bc8568de121ae4bdc6ce90cb234e0c4c3d38e571152404492c8e491d763eec8534e619cc2423444995731ece59242ff813726f217949c69655111a20040479128a6f355cc9bc8897257a22a29bcd08d11263984ab995e72002023c44685b5271a59242ff95fb2caa57da7b3d1b7063222447b393792e1e4b6c8029286a5b722a4730908d11260f9424e889126f222741da842f07f20fdc7b392db008e357a96dc89307ca530496d814d2ac6474a6afc89126f25c3c7b388a9211a224c73083e5093a3f1444e83b5085e0fe41fb8d5f240610c47fb90629abf22441da8f67211a224c73083e51ff6357cab19716a6f304dc3ee91d70dee20027b3ce611ece22428b8c2532de251bc8b84e8d91260f94ac794c0a11b423442296551d1a17fc4004e8d9cc21274b1e8137049942367308137211a196444a95d31151423609b91871cc255cc18c908d254e3a3444b905311513a363008e8d1129398673084a3026e3bfc422965526f13986a2f8e611125383e4248efea58f0c6479f568f8b6257ec70d889f1f2a3b042d7888d2bce5a3c2d88f952bf63b0470d92c71d4553ae18c8f3e9cef22745f48e769e7f229447491d7062e57cc44e54c389260ce4a6150779126199492c959e9d9f49647dd56858bfe1f5c4004e8d826e22a41178eff094255cc1285601ac0255daabacfd12ae934e69c68d389f6f4e34afd4db9a15e56ca776c73d0e6e227444880470dea53247768db89c4f39a493b4eed9dda1e649e24db99c36538c09c91d72bee36e47134f9fa1b245a444a50fb9682506aa8ed573112e17fc9fb88a89a87127c1f29056acf339f43ca878f0dfe225c399872b0e7a1cdc97a8e39008e580c94493c528b24e1406c96791d76350c0dc8e9f25ba369cb868ffd2646097421d888d25aa5474b924f1f9e3e224ab0ec22f28de55cc82985ff092a2244af385af2e5a2234020961d24b2461cb25808f27f207ac87d8fef2e52227c37f889d20ae40eca9e825d291210c42198d671f3e3a8ab0ec5af111a55cc829822f28de5cb430085b10bfe125440d881321f63fbc44f86ef0dfa58747db8e8d2d0a4acc70a90290a4a532a784c891112616bc446804124b2206c44a86010b621254ab995e723ce5cac7848ecf049e41dc79f94eb1c1e0ec48d2882f289d3b3e448957327ee579cb95889323ce16bc446804124b218ac409881b1fae125409c95c5113e3b3caf6946f1e0a507a767c88d0e6e1cac9d1889d1d9e430412e943d1dd6529496055ed8272571444f85af111a16c42d495ed113a0ed4a4592b7234a20b4a8c90c11f2a178c749913cabdb04dc09c84952e52413caf684171fc557b6af693e11f463e0ca8c5077912a51bc30b881b20ee396c41691a51c1e3e5292cc89324b238f444a5259912212544498601254e4964852960ea4b3224c30092a729a6496444e87371126180495390ad2ae616c43ee86f710ba4bdc400882d02724d642ff951b1c1e093a92cd0ad1dea22442d7888d0b62579c9e392590bfe58647d890a32b964e8c7c2964d2a9d4966afd87d127b220b477e925910ba227c09c8d37259157ee7e085e89bc7386c81f4d4d9a9a55149f54db5aae6592299dd4cf2a8950269c694fc9b9346dc6e455859afe55cc24a90db0fa2224412882530bfe1f5c3ee889d2ca24a8c0638e391e315996a649664a16f361c6bf90b72b093c661f8964b0866363473e93ad0bd2225c78c8fe91d4a502468f8ec125aa3a8c99d8db51bc6123a71cce1b225e227a9e7cd8d0bd2225ca0493cea1b73f5c1f292b4a8a3125421985ff2be23634a288808a3ab3e6c8d191d50f394fae70d9658a4033a7c75c938d29f9558e24a91172ac65a3621995df2d1a11b271ed5d3026e38f424a822f2402) (q (ReplayFast.packedGroup 6 0x22a411783fb27d610d46e990bd2a964f446c996fca17b2254452849f2b1a0fec11790bd203e426c0bf81c326165bcc74f53eb91222254a9388a711524fac452849f07f6597c44e8ce719ee45846938c89112e55dca8a8c7b18fa4f743c1836d217a502444680412176036418993971e2d5456a538b431122229456f8ab7112a4d2ca4d8f4f141e43647a08e8b15562afc56b902b16763f6c5b4920d1d9a225ca2093c9270640b4b68944b15a2565475390d3243246645999241247657648b58c0f17be3d349148ec32446549c453849f07f6597c5f4889d28263ceca8a53ebaae6229444a83fb093e476cb9896f0aa2b529c44888a5093e22541fd965f17d222741178e5f168633247ab8cc1197e1fbc1eb953511262c9c7ca923d24663b146058f652a2a48fca89900927d64a0444f8c1729ee491aa9ac8a5112a0fec117849f2a6a3dcaabbc8a5115208bc09c9576aa4f549c92750e3a1c6492c6ca900caa4f04dcb9f88a4a49f224445294ab20aa22a492783fb2cbe2274a93905f2221549e37b88a507f6549c88694f2a1cb439485f4ff5826e37ecb9f88a4a88f511c86594fc9cc32b44b7054a7aae62e82791cde1215a5a028c1d2192896460a9c5d005068e4e2c8344e119c222252944c89324ca56648f795e725115b8691696e116614b5e97a878f29224b5ab07d2c72c1d5a2e45292c92d4a1bdc9cb968b0f3d4bde7038efe9c1b054ca04888caa53381c945540391264e34a0195290b5e4a2633e85e69c7738fc71d538791520fec117919b297938a67149386abbf577c74f537fa6fe4a229c7cfc5271e38e444e545f9152517c70694c9113e34949a49055200a4bdc2488f23294e39847cd8ff51f7243bc80a841107c210c421a88971d9e2254117939d11213b3e32c8ece9cc322a4a2f94a7200a398482a93491a4a532444f8e0d1e464bdcb1e84911b3a04e4a0b889d0dee57ccb94879f0bfe44349fb946f045e225432c972d2bc5505e97b8e6128be532444f88a9200a41549a48d251c1a3c8cb1e84911b3a04e4a0b841d083e10441f1844f1e26225c9fb822d0bfe3ddca359149111a38a43cf4f13a5ee22a4a2f9417089e0f8c208841f083a3984a64889f079a0f2ca53900520aa4d246928e0d1e4612446ce81391e265c74b0c888d1b1e38a43cf967f229217fc6ab92989e274bdca64889f079a0f2c8029055269234947068f230c023c4c44a90f31121505e97b94c9113e0f341e5900520aa4d246928e0d1e46416444b94170c023c4c44a90f31121505e82a92f72992227c82c88970922415ca539005269234947068f232e3a2234b0c94171b1e599ca3788910636010c88683b5085e3c04b3f5619ae3a223497b8f332bce38f4b0c8891112a17fc1da80410cb23c7c7ea88451001529e8028e6120aa4d2469294c9113e383479192f72c7a12446ce813907ca529c7d08d432046445c1e69499113a4bdc1f28491252a57441da8890a933225caf786f72be65ca43cf85ff221a5bc4a3788950cb21804724972d0c794a568e983e509220c6cb018e9f252a10bc1fb847b1d464434a4c907ea52b0ed44484f23a5ee12446ce81391cc2224c1f294a71f42350c8119117079a225c7918ea11d724a5418d91d3236644ca94aceb9113a1bdc3ee879f1caa224494a911311193c8e97b889307ca12446ce81391c7e3accadf940923de2234932966728de4434af9889d25ee224c1f284911b3a04e479195a123663a7c8e795d09c1b532444f934920aa401497b84910e6e4b2444e8eb31c1a224c1f29603222e3a7cb3d95d09c1b4bdc9a492c91d661cdc44e878f0e56213442388512992227c82a90050922367409c90091c1a0f947d09603222e225c9008801111a17fcaa94e0d9c1a4a9c71e93feabc7224c116822f1c92225caf18894a8bf367409c945f11265cdc4468e611122010492c964710a21e72b23cd9d0272517c4499737111a224402088a924b23984b23889727121e7292cc89127de3f529c4d2f71b3a04e4423938924b2397ca5b564791224bdc454945f2c7a367409c88932e6e223473093f7045a4e3cb23889d076a52443ce884d2389517e454945f1b3a04e47309001271e2272800d2f7200217fc1f284911b3a04e473093f324b6378c44f53f391220ed47d7847b063610ba800c89120024bdc1f28d9d027239f49e29016a00357cc44e889125ee0f946ce81392e6e223471c9394a8bf4bdca2f83e51152367409c900127ee17fc9f99453111a22449ca95f31c362274897889e9e03105c20c8f00a7e74004a2f92f711520f949fb85ff1b3a04e44488e7d278a405a800cd9d027239848009453111a4fcc428879d268e22429f9d0012bde225c97b945f115212446ce81391cc24f149f98de10c5a37449d191a522ee392472b96e704a5374680095ef1116400444b95ef1cc2367409c93c527e618b46f090ad25ee22a42488f8910c63a6c964908322ee22546e890432dcf5b9c42e53f39b3a04e4a298fc527e6579c2f193c724c14fce9f9888aa9f33bac44695e729f249ba800cd9d02724f14454889725ee40041f28f7922e2367409c888b27be2242b73c5ff0fae1f449895171a4ca4bdca2f84911b3a04e47308849107a211c40891710bfe39f444851719f5e45c4b739018a5ef22444538eff1b3a04e47034d9d9b3a12644544d9d9b3a) (ReplayFast.packedGroup 6 0x509c44b928d1ba60f84a9b566f9ff2224444680411152126456f8ab72cde434c9109595166249048188b41233208bc1fd9083243238147c0836906ce2b1ca8f8d6f2d3206a4b6d566f956e2244a95934b16824904598959515a259bca724f5f914a22a424c966911220f94a49889d0dee3d7ca2991f91d8236fc218963f24b6418c94593a9113e49746f3888d1c361ad4a7086b32976054c04792e724de40dc6a4939523c64a646d595f8a72b55cc44892e725d2023c1f284991f460fec9ca81391ae645bc807905323ae585c9e59173275a3aec3118e871c214e5644881531f8a4e54313910d2c7649a2a29c891114a59a44548f5f09320f94a49889d0dee4fe482a888b02724e5c9e296bd28a64734981879d21ce3acc4468eeb113e4bd41fb80412dda56828fcc891114a59a44548f5f09320f94a49889d0dee45849f58ce719ee349c8fc963f24b64ea492e889f111a386c35a94e12976054c04792e724de40dc9748d67284e4a348bc8ffb1f4617fc9e593950bd2188c82f916f2c1651d28fcd4a711222294b3488a91ebe12641f29493113a1bdc6448adf27d64d4474592b91e9e3d347c48433086a225c5b4944127922b548158b3b243e3b0c8fc888d0082054c04792e72c2e3f1c1fc847b08f2387c8868c7b2a7e0fdcb4795af23ba3a8c7e88d671e2a201c77590f0ad1f0f9418984151d3e06fca9e968f2ab6227aa9fd4a717d2227444888a515be283c55b8ebf2a5654fc55593831dee2afc8168ad12da256545ee8b3717e648ac9068ecd2826576491d92411666466490c90d322623a9cb4189f51d4602fcad74fc7914a478c94695f9037e509a8fcc897113a1bdc9c685af23f2179c7e085c70b9a1f4c7e394090e52423a7e3c897113a432c987937b22de3f1c98b8e3b1e593d7eab988a5093222441f29493113a4fd444691f929de04e482f905327f2475c44b93a91f6e10c4219847b1d7e478c9468f5f24060c249489426a75358fc92d93a8a9df224445283e527ea22349c684992926227437b94ef086258fc88894550f4158fe802905520c553be452849911220f94a49889d272e4fd4446938d29de509cb1f91b32982539c04a81b9112e4a1c9db900520aa3ae488b9290a9df229424c889107ca524c44e86f7251a53bc6cd83f70f3a362c9019005222e5c5aad0c3e5093e2244446804102a6023c97395a1207603646b38da92bbe3a8aa12d42511254fbe44893ef1c5159a6b348891114a5cfc446831927d64df4a5e914527de53cab34c8a5094604dcb34573faae6229409b8eff2e7e42f444b905311513d1644986030b524a0285ed573114e04dc85e9053115142f6a538891114a2b7c9f593511d164ae47a790bd16723d145a08fdb27922b548158b35204e48947668ab7141e510418c81371f22224c83a8ef51e3e50c455f8ad12b2a2cc492092272da2512c300928126fa128c9a795d922d63c0c7de889f2cd25b027ded4a716d2229c7de8891114a2b7c9a88e8b25723d3c85e8b391e9a3f6c9148ec327922b548158b35204e48947669223063204dc7c888930b6216a49a6944119ee41d403e809109460f2c1e697191152442c1bd82c905522fa460b91529e07529c7a28b41217a22444528adf27d64d4474592b927922b548158b35204e2adc5079441063204dc7c8889320ea3bd478f9431157e2b44aca8b312482489cb68934f2bb245ac5b488a71f7a3d3c59c8fdb244a3b34a258f4d24523b0c9118601250216c42d4934d19ee4df404884a32caa3c0c7ca8ec1262a4e4cb8c953b1c36468c60b8be91152454ea538c0f246e483c85e88a50946224456f8ce7141e332455b91531d465a0c8b091311a4e434c7ab9219233248f49198ec51816472490e93bd29f63b1aa9dc89111263e542d88601094604dcafd85ff2ad654ec7e894a910154c564488f950c02227c70d93150bfe55aca9d8fd12952202a7dec891114a0c6409b90751dea01042519005068e0ce47cc92a51f7a42e4adf965f1d7239ac44e4f03a94e3d145a090bd1122229456f93eb26a23a2c95c93c915aa40ac59a9027156e283ca208319026e3e4444990751dea3c7ca188abf15a256545989241244e5b449a795d922d63d3c59c8fdb244a3b34a258601250201f404884a32caa0104781889f1c3622a488590131f7a42e4a6495c52cbe3ae43cc94b51139404e4488e1b114e128c21990132b8a451cab58fd1081a202c3fa92989e07529ca958c0f1122229456f93511d164ae47a790bd16723d347ed92291d864f2456a902b166a409c9128ecd2446483c18c81371f22224c2d485b1288233dc83a807d01223bd46738f032a7e2f649d888a9277a4d3467b88a70632128c09b8cc9221659dc21982c917d22fbc91f8c1723923d5c6939160a47f386ca6482a1254a4a0c96c53b1a94e2da444888a5063204dc7c888930b6216a49a6907500fa02449d884a3217a2b7c6738a0f19922adca7d8fbd1d4e597c8698be924322fbc8cc8c0b247a3d94919923f24223d8cb6a92452326323c9178f571a4e45827a2c891114a04dc2519527114e4fac7a2937d111a4e1c7f253ebaae6224445288952a4e229c24f93eb026e0c64454938721c53d164528319093e22446da914507ca17fc7a250bd9652461c593539387c20ec49c9515f87c2457a9f5c8a5112a549c453849f1122))))) (q (q (q (ReplayFast.packedGroup 6 0x4fac9a88e8b25723d3cb3494bd1ebe2c9c59c8f4d1cc243645a08fdb24523b0c91188a90932224c9be8ebb13ea4f346bf91692d5a4024a1295e724de3d142d8934d1a4a27dc219916119ce332455b8f4722f62b5cb37902b166a409c91396d1289648ecaec916b181e420c44b93c91e3e190c55190d327ca48647ab91991a4e48f467b923311163b147c68c0b1eca4ef475496b6a77b4faca5e8f5f11263aec73096ad201250949ee889f182e4ef49975083aae63494829813901723f149e39397113949beab98d251122223402094bd16d23e048298eeb1c3602e444f926f2802552444e908124a13986a538ff915be4fac9a88e8b25723d3ca5e8f5f164e2ce47a68a0f1d4e3d1c8bd8ad720562cd491592291d863984766922321053986906922516d64f247305083a94e2294b3494bd1ebe2c9c9f5889326fa22a42198ff9141e3a9c9a88e8b1e8e45ecb378adf25722b5c8158b3519ce2adc84196e321a64884aca8b31245a489cb68944b1b7e386c37a967f1d53229424c8e1b0bfe3aa4aaf4dbfaae6529c45288912cd252f47af8b2727d6224c9be88a908663fe45078ea726a23a2c7a3917b2cde2b7c95c8ad720562cd455b90d324425654598922d244e5b449ee888d093245846448ce7113e305c9de8c0d246e36fc6e9889716d608b49fb923b221a57645ef96fb2bce16c42d493212af246446938cf720aa222c92a9174adf755cc44888a90932225c11694bd221a414c09c93f708663aec449937d111a0104a1293cb29ae3bd480496f92dda5bec1d58fd51c9d5bee44b888d2d8a5bec8b18ea29ba7529c9ee88a5297a3d7c59393eb26fa22a42198ff9141e3a9c9a88e8b1e8e45ecb3790d315be4ae456b902b166a2adc9109595166248b491396d1277a36fc673932f284a374c5b4923b2bb2529c4528ce72cd22244a5e8f5f27d64df4454843327ba2c9c7fc8a0f1d4e4d447458f4722f659bc8698adf25722b5c8158b35156e4884aca8b31245a489cb6893bd1b7e4cbca128dd316d23bd49e49219233222340209161191233245ef91911a4e482c67b91592a4e3b445a0923d246648d46608cbf07b25b1481d9321273635847fd92692de94c861f083b126414646a538891114a2b7c55b8ff91d4e434c90c919927ba12646648f572322330465f923307b248f48128b412d06509c8af8ea29ba755cc77a8891111a0104a5e88a9093245846649053045a4fdc094813525a644349e594d72df25bb4343888b19ee374c69396c51d463d5c81d8cc1215632fa997d4a72ae622444528adf156e4f2490c919927d659a4a5e8f5f11264df44468b27115212648b08c8919ce33242d885a9269a3d5c693920b19ee4564a93905511163b445a08861290e48f47ca95d917be48d49198b691f024fdc2f19255265d36fea53957327d622444529669297a3d7c449937d111a2c9c8b088a919122b7c6738cc9156e3b046df8dc72a3e4e6c90c93471eae4664693920b19ee4564a93905511163b445a09487247a57645ef923524662dac5b493f70d0e4cbc7ca94d6adc7529c448889326fa223459394bd11522b7c5518aa12a564d2c2e18b41204e489cb6896e3113e504c44b934f2bb2502c7608f951afe3aec449937d111a322466494251bc24024b6f94cb20aa33daa05caa3154205e4a0593b3284e5b141f09320a9973bd44488041268e393c8d3930f26f6385c2f394cb0efe1e9aa09d573112252f419d8aa3154205e4a058ebb11264df444680410932414c9fb81392d1a05fc1f08fd527665c6481a85b120aa50947279008adc752f475d88932dc6504c44b56e38dea53244488e1b15422a8c2df85c32a56224c9be888d00825b8c2fe956b284a179c77a90090b9a57ac3d08e170f4d420ea5388a5112259a4a5e8f5f164e4fac449937d115210cc7fc8a0f1d4e4d447458f4722f659bc56f92b915ae40ac59a93dd111a322484190d31ea254ac9a592431e6a2d0400b9027244e5b44826822d112e4d3caec95ff1c3636b4b71956b284a5814858889d0fb25bdaab5c5b12ad60ec4b8c56e39c365b8cac34dad8272557a826d4a72ae622449a58b4115462a840b6904d115210cc020849915be36b4aec934f20a64fdc0948135221a05fc4558fd506ce4a741ed88049b5b22445518aa102da4134a9588a908664f746448dad2bfe386ca649413112e35d46e285e52dc716c4afd4d75915204a409a954f11564a0c1b3929d1aea4b62a09d5731c36414c09c955ea107529c45288912cd252f47af8b2727d6224c9be88a908663fe45078ea726a23a2c7a3917b2cde2b7c95c8ad720562cd424c8ab724425654598922d244e5b449f28b412696420a9f2d4a72ae6512c9ee8c8915be2adca4395d92bfe2f7c70d94c927ca3e04919923d233248649e4889720a604e4aaf4f81aae62dac5b49053045a553c88686850bd1420eab994a7289622944489669297a3d7c59393eb11264df445484331ff2283c75393511d163d1c8bd966f27ba2234020849922c2322456f8ce7156e549c11783fb210633dc7c0965f06d20d9c693889d17d25234a0993f7049e5a645b4813507aa48ecb6d95d9204a5b8aa09d4a728964f747fc8adf156e22442ff81a9034e5b6c81292392bb245acaff8bdf2826386c9f285e5246616c4afd8b6aa91b2294454849915922b1ca8f93c9291a) (ReplayFast.packedGroup 6 0x4d541eb83d91a2e5b1481d4e319f1622348568de128be3394b5e8e291c625752b5ed45f19ca5af4aead5d522c155f6ab9934927d6517c32c96a3113a339477f8cc91ce6428c7e791612afa3d5c6938cf7111649d4732889722ee04e4829557d91223304b8287fd2afa3a62a66c659215a517ca665669a15a517c5a18b410cb2397ca66d4cd20114fae4488cc9114a339c9f5966911524584a5e8f5f11264df444680411afe3d1477a8d7d27de0c2474f91831cc62d04a93822f24a60fec8728cf7025204d46938f57198232fc1ed83d70fea0f643f796992d8a3e549e58d6b1e2a352410a4e63aae6529c8c18e631d9a22444528adf27d64d4474592b92cd252f47af8b271afe22a48b0889326fa22347a28d7d29f64fbc1849555141e3a7caa8916522f62b5c55b8f5124423d7459a9595166248b418d8be9113a4b7c79190ad1bc23bd402084991912339c66492411eb6521cb6895d9289645ac607955f0272432c8d3930f26f640dc8298f812bce05640a788970bca179c9cd93c90bf217347ab921922fe482c8cc8bd922b248f45f78ed124665622aafc88d112252f466496bd19ee349c7ab8cc1197e0f5c1ec96c52abe227c99093332735460ea538e631d9a22444528adf27d64d4474592b91e9e59a4a5e8f5f164e2ce47a68d7f1152224c9be888d1e8a35f4a7d93ef061255545078e9f2aa245948bd8ad7156e3d449108f5d166a48ac9148ec324465654598922d06362fa444e92df25ea3c8c8568de11dea01046449183201e5af4a468b4124823d6ca4396d12bb245acb3e9513201259343d291cb27fa386c60b548da94e3c8c4548891114a2b7c5078ab71cbe4d2c11783fb20125234a899195204a489c91c9636a30755cca539253017e2d048298f5b112e2da49a796d1279257648c153efa94e35fc9f596691152458444888a5297a3d7c4498b2726fa22347a28d7d29f63c8c8568de11dea398c766804115be4d4474592b91e9e2ce46448f4d19ce283c6648ab727de41d406c8139025204d4929944d16823f6c9148ec3244642e4b5e8cf71a4e4d547ab8d4102b2053c90b8e9f2aaa554475391651ea245eca728ad71eba565459a8b31204e49047ad94872da25764aaf952ea42f55cca5388a50932224456f8eb907f2485cb2f909917d2060ca1393f72a3e2da4ad14d41a94e22444528adf26a23a2c95c8f4f16723d349298b411fb648a4761922329f6223402088a90932283c55b903b2642350474f8eb907f2369c6d192172cbe2f447538be91e8e45eca728ad71eba565459a8b31204e490491396d117ba2fccb3e95d9269e08b49dc5355911a330465f935507ae0f6402d96c52dda40ec00a939aad7b4154b5e888aaa5f305c448952f281a5c6cb899427034e411aaafce1b2abd42e644f8e1b2abd35f677a8891008222946be8313217204e4801889f1c36557a7a2cd7f11224fac45294bd1ebe4df444680411e8a35f41898091217204e4ae29003113d3d16ab994a7112222949f59669297a3d7c7a28893284a16c49a695e71cc63b346bf937d111a010459388a9093245846448adf19ce33247308b411eea04e4829889716d251049e490371d3e4fa418483f9213a597c5f495a31eae349c9fc8cf6a06f432c09c888d1b0a01f485c900f25be350481d9037113e52ec92e4f75a94e22444528adf26a23a2c95c8f4f16723d347ed92291d86488ca7d85b1269a579c446804122c222a46738ab72b8a227c60b93212e322aac55f8ad720562cd48138f7500fa484c9b4903a9eeb53ec44888a50b624d34454849922c2322456f8ce719923a7c9f4830907f24fbc7ba90992cbe22748e68cf71a4e3d5c4009573294e283c55b85ff0bf217f49fb9032a39b41547ce85e32399484ea53813502522244446804115be283c6648ab71b0a01f4aa8955520764ccc9098f51231e35040068f7f2b2a3d6c8cc90d51b8240946de8b312da240c497a889d2472512c6c595d919ee45ac7628d271eae47249fd94292e26509c0d381929cc352f47af889327d63984a1250e5914a12648724e619c7a22a2a30d5e711223f443e994609cc722444528adf27d64d4474592b91e9e52f47af8b27167222a455b920d16824d2ca93822f07f62aaca468abf15aa2b448159595166a2cc4915922d244948367a78b391fb648349128b6b204e4f247318b349aff529c9f588a5297a3d7c449937d15be4d4474592b91e9e2c9c59c88a909323aec6bf8e6113ea4364b5693cd22d22d048048fdb284a579c937920d1d9a55cc9f58d7f1cc245a46928ebb11222294a5e8f5f11265ab480489f513ee029c45484331ff2360c9be84992cde44c49ee9053027204d496995c525865b6c44f90dd06ce0a4c19d92d8a7bb529c9f58891114a59a4a5e8f5f11264df47fc966f22625a0c56f93511d164ae47a78b2716723d3473090d916823f6c9148ec3244622a424c8ebb13ea4f346bf91692d5a4024a1295e724de3d142d8934d1a4a27dc2938523014e10cc9ee8d87111a45846448ce7141e332455b88972792180478f94310c7e190c55f8aa3269e4e0caec902d2da23ecc44f95ff06764c847ab8d2719ee222cb128f8d1f2a4b3c75f92831d460a5c9a392d922ea50fc99a87a69f67224470d95c526f63ecc2ff81a9034e17a4b1096da9f673ecc99a905b113959bea5388a515be)) (q (ReplayFast.packedGroup 6 0x488c7c893d50fae1f743e895792e32434c90c9199206248ecaec90b71d3e550c87a95e7240a17aa7c8c89503623a3c7ee4eddaae622449f58eff1152125471c8eed264a517c76e8f911b1a4f5495a8efd112a3e8c44f9443045e523ca448de3017e3fb481a933e9b1b224471c87d11b193b76ab993eb1dda3bfc454849528be17fcb78889527aa1f5c3e88edc9f2355cc9f58eff1152125499288911c723e4409c8fc51a4a43048d28eb92b8a227ca449603200a378c0238eed28be3e1444a822f231a5bc474f91172546436c7d1953328a13e169f588911c723bb4a2f93d50fa236327c8d57327d63bb477f88a928be510c7c88f8511293bb69f58eff11524c9497a849511221cdc399872b1dda227444f80471c72580cb1185ff1c4e401486590550f1e4edc44b8fa125462002713d5730e6e227444884951dda227ca4496031c72011c395873325ea389c44b9053045a10d409c8de32586415c9c2909325aa5b940dd81d303a203646d18e9f206a4c8c751942b1bca3fea6d1cda31b52369c24794072e19588eab9849527ee34849db88969f2322447c891d724f622329f3c895112e08ac0d893e72c46424a6f1c1370272224482a938ea64b4c9445495732c1e4fac77f8de3112a397c3e88de1227204e44498d8f28be125411796f1221a57c4a2c91c49bc74fac3e88ebf1bc244e409c8de3113e583c4498d8f1dea3bfca2f8891105a4f54b5292f50e562274a7880472c06522445484952a9e538c802934920aa4e9c811888d2d8a3a8c84492e6aa9f125409c878f28b2553c75d902f265a225c96e84351a3e544496a8ea31d3e37cc6d4921aa64b4facb0788931bc244e409c8d8f264a22a26c7c8911c72363c88e5325aae64fac77f84951122583c44992d31bc24c9444692e7008244e409c8de3113e3bd40a9903b1ace54f4a1b83f307e204d4094945f2e564fa47ee88951e324f5497a873701b2227468b825d1c0222ac16390731ffa375c6d38d712e663a7c19d910e9e3355cc44893f7045a12541f987d70fba4a8c44e8f191fd94fa6992972b15be225c6c69573294e5cac448960f112637849f58eff111a4b9c02091390272378c44f8ef502a640ec6b3943707e24e6c1f9953d27d23224594945f141e332455b8dd927aa428c95a88950cd24d2c3358f3b1dbe3d5c72b8f2a9bb3225c817945910015caeab993eb1dfe1254448960f1126378444692e7008244e409c8de3113e3bd40a9903b1ace50dc1f8945f0bfe44349fb96f12e563764a378897112a3a8c81793d507964b2493b90911c154c96ab98de127d644e409c8de31dfe583c449945f264a22a424a94791a7217fc9fb96f1112e22549ea87d71dbb3b74b954d39aae61254992889f11263bd4448927b1a72225c11693f71ec24744af98e7d10122274a7395432ca23c647f68e78a8f351e499281391bc6227c4488737259222749a4902f29c65474b3c527b9a723eda7c2c7d127a944e6ab99139113a3bd444893eb1f0a3bfcb07889328be49ec2ff8e391152414ca218897112a4f543e88d8ca27355cc9f588911dea3e1477f945f0fba4f5444a9443115137866f0889527d6224477a8137227222743ee945f0e6e4f526f0ceff09423ad4454560f9122583c44893eb28be378459386270c5a5a8c44e8e391f1604e48eb85e49f173784593889127d6517c31396a3113a38e47c5888d1dfe4b9c0a9862d21ae3bd46f1889f04ba580ca9e92ff215a428c9e5972aa15b224486b90ad1dea4bd439592c901b2593475d94e32e3e3a7a6f0c8a91bc25584ab993eb0fae517c2d88f8b111a224486b8ef51dfe1964a6693d52d46385c44e8de3113e5a149fb88972d6a054c69b56858b622244b4293cb25ae060ca405561a7d637843eb945f0b62558485688951cbe08bc80492c920be4434b7c92570f453786ab994a71bc24facab0966928be2b7c6448f231f1642b477f8891141e2adcabe9053045a4fdc09c8129026a4b4c8868de32d62227c44e8beb1d624d4444a8e5f21b238f496485e52be25c549af8a2922554d46ab994a727d6517c56f9669156e3bfcabe889127ee414c09c8129026a5584969822d221a378c44f90ad2d622274758949b241a3b347a78b391dca3f6c9148ec324462fac60b8de119123c8c7c58a0f0cb24d44a66960527b23a2cb5f8b6b26be2aac8959383157e3ea48168ad128525b447df4eb1a7d63e2c77a889115462a849a5817b02ee22549e38e01115653342e185bf2cfe3ac49a486fd26fd55f6a538de115be32247918a0f156e224444b9605112a4d2c79d5605a7d6517c7c5888d1dea3bfc44886591d9e5a8c9ec862d02a622749e396049bc355cc9f5956128be3e2c446889121ae42b46f08ef51dfe3324abe88951cbe08bc71e9009259252947ab91a71bc65a2cb5e889f113a1bfc12e8e571fa21f5c3e887ff1fe24c4c2f285ed112e3bac6c793c7240a414c21a92712d5e3a6c0a792d5025204d4969929d1bb6346c7518d2907a622aa72bcce5256a458472b8d2722ee33da8d3c139234e37142f254a5aac23e2c446889121ae42b477a8cc1197e0f5c1ec87f52d8a529409c91a71b8a43c2a52d3eb28be22446f1968b113e227481d9401294a17fc878557da7d63e2c446889121ae3bd466494cd2afa4bd47c28e1701b204a409a8de3113e38c47ab8cc1197e) (q (ReplayFast.packedGroup 6 0x2064495849523fe3bd4af3862b0b5e16a430b8e3d112a3cfcb8593490bc252fc4338f950fa2522a9a4d3491cd13cfe40988a71dea38f444a8f690c56206c40c8f3f2bf6404439591d49e7f529c77a88910b5e2234a2f88190b523cfc720889d008a32248ff8b691026229c71e8b411db23da456f93c928823ce47458ab71db62b548158b35204e40b4b688ee51dd22ce490f8ec3241a3b349118cc9112a4d3449586170c56579c24a881b1dd6178470d889f04ba500476992c129161f447ca8ec122c2575c7ab8ea11d720244a53889f1db23b6c9068ecd114e12547eb8e9f2d76419caec83cd27693a868d28ea1259e52fc34e869b1d26201437790650a3a1294950548ba8be522c4048801234a413c96794bf28de3e24a63944f2acd3cfe40988a71dea38f444a8f691256224440d881928be3cfc9b2948b28c620043cd9068a023404486593b6a6cb3f443ee87d126ca57ea77ad4a71dea47fc5b48813114e3da456f93c910362064495945f1db23b842f2931328d64d347758e1b2a56223444f908719123324afb93092be61f4437f87950f161cf48b0889d210a4e2c63e8a0f2bae0d3c72f8f571f3e43ea843c5e51c3651ac4468eeb114e421caf9889c9deb204c4538f69103224aca2f85e5262651ac70d8ebf2bee4c243e8888d113e20ec44883cb2d8a513ea2f944f0e6e1e3c3ca92c3113a3bd49e351ff90263f5c8ff9059113e386c2f24f6990263f5c44b91ff1152416444f8e1b0bc943ee55b90faa3ff204c7eb862b11524dde4539377027247fa8ead45f0fa220b4ab35611ac2222928d4d1a923a9537e7eb94dea10f227c1a390869fd33394a2f8ce6a147428c77f8fe91ed222a27f4d0a31fd2225c9f5889529a638348db94889c1b4fac8518e0d1fd2225c44a91d728be197c7b6882d24f62234a7594cf113e4f549949574a99f4fac44a90a31fd2225ca2f94cf236e35327f4ceff23fe22a2706c73d27d547feab990529fb742a42f350a3826e428aadcd5b91121428eab981391dfe428c4498fdb1152522444b91ff27ed52269f58dc9113e224477f945f0cbe4ca444e94890e7a4f547e894cf28123834023888d1fd234dc12e933b2c0636648c28d251f8a1e7477586ff1bbd461671c93b6a3ff517c9f58fdb0cbe4ca444e8eff2146224c6e4889f2c0608fc7ed945f27d647fc4548eff112e10d48c2873d27aa428c4498dc9113e04e4448943f2d364cec8a493490f4550fe44b823f0e7a04e4a1f905520b2034406992a2a87f225c96187a3287e0db40dd93c09fb7529cab98b431dfe2b7c8518b29156e224444a934b293648347668f4f16723b947ed92291d86488c72f889327d6372444f873d191204e4a2f8cc92b663bd4a0c8f1b2a0a551487c888d2d160fc41f98eb902a622745f591f12aaa3f74a008d871e72225c5b48e8b27922aac56a8abf20564d3c59a95d9204e40b4b6888a91e7a5bc411795850866395c2ff882b0fae4f3aad9d0a32b663e8c88693852be622729c2c8931c7222426ccd0052c621e7437f8d989f47225411788a8ab673bfc85193eb027256cc8608d251f4622544498891234a4e1444b958d036208ac2ff90931cfa47d27d1c8951cbe4facad98d25200a04e486094831dfe428c4498dc9113e1cf4a2f88911c7e5a2c44e94891f464ad4068960327ce1f443eb88911f82179c45495e720465a7a7d1d3eb1b92227c44890a311263bfc09c88951cbe517c71f968b113a52247d188a9045e408c060933ea14722a4a2f93eb0cca4ca444e8eff1122428cb258895045e38f48868e390bc9592e9f5945f0cca3bfc851964b0e7a3f3c73990af027222446f1938f26ee34949249518a1474fac39e945f0cca428c7e890fd1ce642bc77f889120ee3dc4acf8f0d1c42225c4468435213e034c7148feea7d755cc9f58eff115212547768893264a517c44892d31e662254a12937d1d9e1964af385b1111a225c78692a70082414c21a8e43221a04e409481352bba34bcae296a3113e4f6444e9521240a097476085e91dd653e496080c71aca4c8c6cb90729e6755cc9f58eff1152125444892d31dda224c9928f69045e04e4094813504a64434ae28e3d113e509479992e90bca3bac9c6888d1dba01043ee889d24a60974add817b1e1e41b420280b901525b14b6e9270ab7755cc24a938d111a1f7444e825d112208bc1298eeb24a601047b494011fd256ec7699181018e058c9d092a32d193b76ab993eb1dfe22a424a93251dda224c4488f69027208bc8868e3d1e6617949c6888d1dd64ba4a1295c5113e094c76e889d04ba200437f92531af637ac787906d080a02e4b629400a4a7223412e8047045e0d3c19d93a124a63a3c7694edd8dee2002776d3eb1dfe22a424a945f1dda3b7444e87dd27aa2254117910d2be53b76ab993eb1dda3bfc4548495264a517c44880471dba225c82992bd045a10d49fb81391bc6599444f96032912415c8ed92a327aa4ad4aa688951f4640d40d895331ede3a8a8edd573294e4fac77f88a91dba225c21a8495264a22448298de31dda4af409c9665113e415c8ed8ee52c965224b018cf7045a443464493f716d638e456f945f19ca283c6648ab7060e031c05f95551a3e27d479c939b1d4e3a2c7a38edb157e3d3c56b94e521a22ce4aca8b35243e2cc491596e11d8648948168ecd2da2) (ReplayFast.packedGroup 6 0x579c4638fdaaa0717fc6e591c127ee225411788a8ad1317fc6e591c127ee4d74932968922da4d9c4469503112642bc94385e3235e225411788a8aa0751bcaf7950325660864ac74dcb912217fc93296b92a0a46dcae2889f1b963da444990c127ee3e6cb44946f26ce593a6e5d0a3092a22a2932c89124ca372ca8296b9112e42a4962946f22de44342f452c5a152372c93292c521463da494488912a0a5ae46e485e9256617fc924935d250d3726854889124ca372ca8296b9112e3724924917c9b9346dc44896b9112e49949628dcb21463da4944900b215254146e492871c8e4cf475a88a8a15349949628dcb21463da4448938d27ea2232944c89111265ae444b92892a0642a2962d2651b924b142ff92f4a58b22446e48dcb24ca4b1c9628e2f1f3a22726e4cdc9115151862d8822f297e51848dd4dc991225ae444b8dc91b9649946ad91b72a0a571444f939b2e62195c88c85af111a445c020948320aa52cc8738eeb0f3a227480886ff26920974b6251179b92372c93297312c22445ab98c895045e52fcb9893f6a22f2244b5c8897236e37246e595052b8a227c47f91172a6a2c9c932905719ee4e6c6448ab70cae4464af385af0b624584693970523c64a34a45967126665c5474f5705879a5c146648f572d722da444b94411e723b6c9e490f715aa2b7c8158b3b07964ecc5558abf15a2565459b922b22862cc491696d317c63d3490f9223297e404423c8b412ce231ec9a792412d065764898916b21a6519c73b936caa6b4e6c44896b9112e46dc6e48dcb2a0a571444f83cb2a6a195c88c95e70b5e22340209089202257eca989670a11322446e5926527363724b5c8897236e5414ae2889f079654d432b91190b5e223402095e7251a522cb3896112a6354c484481eaa73746dc6e494ef11254e5e4499505236e4d9c87f888d113a50dc04294969b93224493291b72146381c8b088a911225ae45b4926521463b6456f8ab7112e510479c8edb27922b548158b351b92227c1e683cb27662aac55f8ad12b2a2cc491696d31dd23d3459c921f2456450c9118f6911fe46dc6448cc91b9633dc88b8d27272e22545a1822f26624d3c88695d92be64e6a9cbd16119ee349c454926521463da44498dc9113e23fc6e59117112253541e683cb27663b64b5c889715be46dc6448cc9156e4e5c44e804724022d041179331221a59c46c895b8a4032274b5c8b69112e510479c8edb27922b548158b3515562afc5689595166248b4b698ee91e9a2ce490f922b2286488c449889f269e57649cd814d220e06fcb01920127ea22329cbc65f112646dc3ee95f3272e517c88691a523dd4e6e9cd8f5717be512c907889d17d644b49a1911318f631f444687832811499624a88a8a18312544545331a662224aac7d58f220d45be8b78673218147bea3791ef24ca08648054dcb9b9611647eb88912d72225c861889f0796428cb9394d3112a22a41179443297e030499f4f11845e52fc78850c39fae11648518e1b2e4e430c449505f9e0a2272861d4c91b715b7e7ab8d26a093349c8b05573aae64122691d5731a45506eab98252a70355cc9c056f1aae65bc2a53d4a728353fa67f496deabb3529caec5033a94e40ca9b6d4a726d9510eab994429fa755cc7e95435aae650d2693cfe91a4d4bd6ab98fd2a7ef55cc12955bdaae60942a2fc72f105e517a806d1c1258e4032926d2c724995ae6b5c91c12b7a4fdc97a8f0521862274454822d20be362c8ee937729de224a8eecfd727d54fde45496b9238256f49fb91dd27d63f5c8f18fd1297e22549be91c4a3bb56f4b5c91c123ba3f5c9f553f7aae64fdc45455bdaae656f40699053115156f6ade91b72d7222a481e94ef112540f6ab996b9238222a411693f720a6030481e80d1019204a40d492d3086a46dc85795c5113e38a432b941f23ba42647eb8f3f2e4e3bd4a968fcb2bf647cc78f95dd212a3fec81d8d2f1f6a351468c93bb2539507e7e8941ea07b2254a5f900d02fe40f2714d1c10dfe1bdc44e949326923f5cb938e2920e6224c4469549215e16bc9c691f30a6e44d29bed1c10dee2274a4993491fae5c9c714937d111956f6ab9813720a622a2ae1d1c123aa17fcae195bd29895ae6ab996b9026e414c45451d5aae63f4ab5cd6b923aa1bd444f9059115210d424a9664a0b355cc09c9053115159967eb8e0720ad47568ea873d27d621044549573238a4fda8ead6b923aa1e74b32889f20aa3f5c82c88a8a3ab55cc09c905311515ae6b5c90a2a56f57ec8f1545fa8be4ada808c3f7114957ee1fc88a49cd31264452548b875622927cac3b1114952fe1fd88a4a6930ed44524f3f87c6229277ac3e111495c5618988a49e0b0c6c4525631869e58c2745d0551115417682e91ae9d873da4851560fa15e583a914d4a724523b0a90fd4a7243e3b0a7a0cf411d153ce679c8e8aa287529c8a156d3a94e5b4a87fc6f7272e43fa784cf8922354ddeab988a726ee41649fb91ff113e17fc70d85e4a667223403e9332a83f55cc8e293f6a3ff42bc31593eaac9f2234a8192b2ad8b224444683cb079a5b14b274f699026229c45484951ed217fc40d892b2bde47fca37822d045e225c44a91d7208604e48d2872b283e3c2478286832e2a179a8ffd5731026229c45484951ed217fc1294f6991523da440988a71036)))) (q (q (ReplayFast.packedGroup 6 0x4facaf78fd727ea22349c68e712236579c0aa814d0bce3f0475f8ea311523f5c9c08495086204e4a94511ba71a22a49c08495027244da7c4d1b7114e50d482a8f8922353b668db8ed9286a3e24ab44ed99db204e4a2188a89db32244b5c8b69236e4fac76c96f115be2adc9a58a0f21b23d045558abf112e4f2456895951662510475390d324324664818923b2bb2492c7eb95ef266217fca5f93f5111a49ec75f8eb50fa23bf444f967127065b4ca4d8f4f16723b9456b902b166a48ac914914324464e346448cc91c0e502489b8cf71fe638dc901834f1fd15bc692596f11151492ea5f924b11524e0424a813925ed492e75a824527f2229c24a88a89d6b3ad424d88a89d6b3ad445454bf915252fc45391c1236e4facaf78fd72496510c09c94eea97f46dc9f58fd7115239a4117924b297e56f409c90e6a36f22a44489287236e3bfc7eb9505114e126ca5994831c7222728dbd1b7250e229c8d0889d29664bd42ff92f72caa3bfc7eb94c4a5ef229c97b88909ce339c47eb8fd31dfd39c64488e711cde4b0c8c38fd3114e52f4a559614a97b3f4c45392c3230e39bc7388891101e4504b0ad2f527ea17fcb0a4fd3a586461c7378891250e5ae425093eb112e3f4c7eb85ff27ea49ec44652c391224b0cb5c88a72ad252f4b179055101e3e247eb94352a8e52cc446889d02a601148249349048a4aea961c891112e4b0c94393eb2bde3f5c9fa888d271a39fc73d8e811d7a1bdcb9a91d70bf204e4a7e87290f3e1dfc3c08e551df24f6c36e4ebd9122225c961928727d657bc7eb93f5111a4e345b493c91d7a39bc44e9419101e205c93d9273027253f4817903f1c7e227c8609287113a580cb4097390bfe2b7c67b889127d63f5ca0c8ed9141e32246648ab72836599445484312de211f49d98b4122c232fca5396dea8334704a4952c39122229cab494bd1f123f5c40788a9286a4b0c7349492a88f4e34a2351a1a50e41247eb8efea0934a1c45390491dfe46dc7038890a09341248d08890a0934a1c453904928324e34a415049a0924a1c7828f691dfd412644693f511214a1e94388972d7222427abccc91eae4122943d287092a22a2943d1b7250e2234a0c940324ca57147cd9546a50f2244943940327e94a1e943849511514a1e9438f6921454a1e8db88a9250e4704a019265249a4b1c44a92b72d124174a61900526ce22348898890a00b401482a8ff2ad134704a01928724ca579cb4496730bc258b4a418ff29f373e6c44f5287a50e2242961d4b311394a1ea019505280647048db92652b8a227c7cd91b7250e4b0c8e096890bc219f49e2928129be38ca9e2d3c528064704b9888a8a78b46dc8e0940324ca5a24a8295c5113e3e6caa39287278a22342f0905d286d500ea0194d3112a5c9c45454039fae428c24a88a8ae4f3f5cb9391c1045e2244a21813928065a249fb94d3112642bc79f92652b8a227c9748e3d25014ba6974867f1d155a26b44935d0bd94ba69748895202a52fc1178f1102f605fc0be9125212e3a7a9aed35d2d124994af385af112222346cd889f269a3e5477a931ea69b4d7466485a90b624d34a818cf72dd25a244488adf1592510479c8ab71db62b5481590f716765ae45b48f4d243e366c44f8ffb2b063e648b08d271eae4014a168e15115246dc39c8c8906760d3cacb8eab182e16bc44695e7215e4704932946129a61804b8c949d2c22010455592b32c623a7c55f869b04ba5524151955115a245fc5f48bff2262565477b8ed521a62cdc90c922b277e46648a196d31666512c5ee8c0d17e648dc60491c9232e2fbc9188bd9191a5764922923b1e2e40c476c9250a8c316a445486f70b5e223444891c1112a5cc4228804128c1560e8e092651fe6534cac156e9ad1217a2ac1c8952b0622a27fdc8910b5e2234af390af2382499444e804526923fec12e91b72dd23614b188ff31dea534c44a90ef21e55ba68e092652dd23fcc9458daf292d5ba6446825d269201148e092651e7e3bd4a6988952dd243ccb18966d1d3d366e70d85e8a1df223444e80452382499412e91b72c6243bc21888a8aa074d74a81968924ca366c7eb8f3f29a6117c229889511225c9444696b70bd23b842f6889f1dd6579c2d8900d113a097486791751d1540368e094b3115252fc806822f2142466c0bf81872a823a7a6cdd35d215e540c8e096891b36478c8db95c5113e42bca41938d111a46dc93294b3113a09748d484572b5a535c9c6888d1dd6579c8ad8ed2a3c74704b4492650bd23e6423688a9258e478c23d94ec9b37366c44893491f3a22729aed35d238234ccade88932e4e4d5a699cd332d722242699d1b72a0608fca3788932e4e4704932935d2ce6566469992b31f1211b4b1693f8a6bb540caf394d6aa07540caf396890bd9540ea8188932e4e47049fb946f26ba4994b399017220e566469982191a7a4acca928f89113e22a423695ad2c5a57ec8735503a3824fdca3796892a062254821865720ba372c344972d227a479aa81d1c127ee08bc4544dcb8c024accb5c8890a9a73f5cb9394d2ad135a2424a88a8ad1317fc9fb96891fae372ca698895045e22a26e5d6891fae428cb935689ad1217fc6e591c127ee51bc9ae926511225ae4a82950329a641ec9598f8921225274236928711525494ab9962d1f9a4e5a83dd07b1a5a) (q (ReplayFast.packedGroup 4 0x2004782937ca9933f5c7b494929cf739ec9f5560f914e41547844e1b9c36583ca644e1ba86a227c70d85ff0dea59faa64d4c91a463482a64d435113e532470d8db91e12227cb5c88972282506c4548e1b2cb25714a6486f51c91450624a88a8ac1f50d4b07914123a9583e25091d4a28337ec8a04e49a86a3924312960e9c9350d47248e530f495966a1a9659205e4022accd419164d50d6a0c88929e133c24a1a5419a8322244acc91b727d63f5c7c495c3238257bc6b994ef115150664489599236e4fac7eb8f892832227437b96b9112e57bc9fa888d1ce217fc7db87d3100156664548f89092a46dc9f58f892b3245b47eb95ef11225ae444b92891b6a17fc9fa888d24f61f4477e8ed9112a20b473a938d2e4a39f42f288092be620042e394e7226e38743f886fd2caa45bc9528139256241ac9fc8dfd1bf24bbaacccdb50bfe22447c496b9112e46dc9f595ef1fae4fd4446927b0fa23bf444f8ed9112a20b473a938d11fe5c944548e7d0bca202440085c7092a5664a738e1d0fe21bf4a6a916f2562402cb85906b1bfa37e42928fa51c96511a6dac8911f125ae444b91b727d657bc7eb93f5111a4e347388db5223622a49c0849502724a24a0d9409207e51bc75c889f2cca0f2c8ce84331d7e474cb97511b9f1246dc44896b9112e) (ReplayFast.packedGroup 3 0x50d4acc8ee1286647fc56f93c91dd22ce47fa8fd7115256f48d081371ed25cc4a208f3925722b548158b352456450c09c94c9113a1bdca358e1b114e415c21884332c223bacb3f5611ab3250d444688a92c2242ecaf3804123025bb474f8f752666545c5a054339fea532444e86f70bda50cc4004ff5a3424faaa64d4c928694686ade92872342229c44e8137296556f6a1a95bd250e229c7fa93f8ab7b50d4454946b111a56f4117822d112e3b84a1a8897112a583ca0c946f218e201489e889d29223c147b490a2a8df50d444b88950c0251bca548ea52bee3b0c37b905f26f95066a1a94192e6a16c473d96b5113a))) (q (ReplayFast.packedGroup 2 0x17fc44b94c9113a3da47eb8faf19122adc8eb81390bfa17e456f8e1b045e5cc45a090432e1656fc8408d8b114e33dc82b9287086210cc23d847f08fa283c779928d18f632fc7ca8f57276640ca8d0d1a12c1e225c5b48ff4ac1f5ae4b074ff5a86a3fd4a64889d2b7a04dc09c943323fe3b8482a90fe9dc3) (q (ReplayFast.packedGroup 1 0x12544545435a86a37ec73488a8a34346848eb8137286a4fac7eb8f692b32524cb5c889d114e4154a598f08a7d74fac9438efeab3322a4a1a95992342) (ReplayFast.packedGroup 0 0x44891a1286a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x14002100200000000100021000000000000010000000000021100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14002100200000000100021000000000000010000000000021100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x14002100200000000100021000000000000010000000000021100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 60, 65, 112, 168, 173, 188, 225, 236, 241, 254, 256] 0x14002100200000000100021000000000000010000000000021100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 32 ≠ false
    have hv : Q7.OrbitH7.ext p d 32 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 127 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11a884)) (leaf 0x1121a1)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x109e0c416)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2644b893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf55e33c4)) (leaf 0x3943a86d0ce1963084504a))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xcbd90240)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x11fe3846e)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x64048)) (.fork (leaf 0x15a27446885) (leaf 0x15069928c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xeadce252)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x11d88a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11462126a)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ba2744d895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xfedf625e)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd65a5348)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x12d653278)) (leaf 0x1f23d46c8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 1 1 (by decide))⟩,(bitC h 15 1 2 (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 19 6 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 31 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15222442809) (leaf 0x145683286))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1288a0)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xb956b2d4)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10e615266)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17627c4e89b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x12e8ac)) (leaf 0x3a0380688ce19832048050))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd259d244)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x128649276)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11221404805)) (.fork (leaf 0x1a62cc4b893) (leaf 0x14a864))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf0dda256)) (leaf 0x1b2344648c7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc458123c)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11a62d26e)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x17e2844f88f) (leaf 0x2bf))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x105603404)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdb5af24a)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0x3004004087e0f81e038040) (leaf 0x13e8cc)) (leaf 0x1fa3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 2 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 26 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 9 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 34 3 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 5 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 30 3 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(low h 64 [63, 62, 60, 56, 32, 128] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x13222443885) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12789e)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xb6d662ca)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc216424819) (leaf 0x10c611266)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x10218420821)) (.fork (leaf 0x1422644b889) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xf7de825a)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xcf597242)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x13a8c4)) (leaf 0x400788ee1d83a058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102109) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1622844888f) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1822042083d) (leaf 0xeddd4254)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11e80c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x116e2626c)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23645c899)) (.fork (leaf 0x1ba2744681d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1025fd260)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd8daa352)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12fe584ae)) (leaf 0x4007c8f61e83a06c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 1 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 26 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 0 (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 29 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 11 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 36 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x42004)) (.fork (leaf 0x15626c4788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe7dc8250)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xbbd70238)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x111e1c268)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc21742884d)) (.fork (leaf 0x1762744d81b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfc5f125c)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd45a1340)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x12a64d498)) (leaf 0x1161f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xda1341680d)) (.fork (leaf 0x13a2644a885) (leaf 0x14c868))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf35df258)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc8589310)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11de34466)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xb0559232)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10760740c)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdd5b324a)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x134e624c2)) (leaf 0x1fa3ec768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 3 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 21 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 10 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 34 7 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 19 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 31 3 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 0 1 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(prev h 37 7 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x12e23c43883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe05b9370)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb4d622c2)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x10ae0e41a)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x14226410819)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14f86e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12d8aa)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xcd593242)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12263d272)) (leaf 0x400788ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x7c078)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xec5d1254)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xbfd7823a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11562326a)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x19a31446885)) (.fork (leaf 0x1422744a81d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc214426849) (leaf 0x130830)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xd7da834e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x10817b) (leaf 0x13d84a)) (leaf 0x4007c8f61d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 1 3 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 25 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 32 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 17 2 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 4 4 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 28 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(pinD h 36 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1922a444809) (leaf 0x1448d8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe65c5250)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x11c888)) (leaf 0x15229442825)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10fe18268)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xa213424845)) (.fork (leaf 0x13a26c4981b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xfb5ef25c)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x123816)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12964b494)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1322240c809)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x14b866))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf1ddc256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc6585308)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11c63126e)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023f4788ed)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xea15429845) (leaf 0x106605408)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdc5b124a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x133e604be)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 82 [84, 66, 18] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 27 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 34 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 6 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 7 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 24 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(prev h 37 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x15224444885) (leaf 0x14267d284))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xb7d68236)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x10d613266)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15229c14827)) (.fork (leaf 0x1b22844c889) (leaf 0x151872))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf8dea25a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd0d9a244)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x126645274)) (leaf 0x1fa3e47a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1a626c4a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12b8a6)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xc2d7e23c)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x118e2a26c)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b7))) (.fork (.fork (leaf 0x107151) (leaf 0x131832)) (leaf 0x1111d9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd9dac356)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x130e5a4b2)) (leaf 0x1fe3f47d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 2 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 26 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 33 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(inc h 5 3 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 29 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 43 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 11 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 36 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x5d03a)) (.fork (leaf 0x15a23445885) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe8dca252)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xbcd722e2)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x11361f26a)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1021fc3085f)) (.fork (leaf 0x1422744d895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x12f82e)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd55a3344)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x12c651278)) (leaf 0x1f23dc7a8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19e23c2780f)) (.fork (leaf 0x13a25442815) (leaf 0x14d86a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf45e13c0)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xc9d8c240)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x11ee3646a)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb255d2b8)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x108e0a412)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xde5b524c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x13766727e)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 16 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 28 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 10 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 4 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 19 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 31 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 0 5 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 13 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 38 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x12e23c44887) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xdfdb836e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb4561234)) (leaf 0x1171a1)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10a60d418)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13225c0c817)) (.fork (leaf 0x16e25c49817) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xf5de43c6)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x121892)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xea19431845) (leaf 0x12163b272)) (leaf 0x1e23bc768d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x73)) (.fork (leaf 0x13a2344280d) (leaf 0x14785e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12a824)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xbed7623a)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x114e2226a)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x19231444885)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xffdf825e)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xd75a7248)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x102a03) (leaf 0x12de54278)) (leaf 0x1f23a46c8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 15 1 5 (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 19 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 32 3 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 4 2 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 11 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 35 7 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1922a44c889) (leaf 0x146685286))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xe5dc4250)) (leaf 0x1822fc5c8a1))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xba56d2d8)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x134838)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x820fc1e83b)) (.fork (leaf 0x13a26c4988b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba13425845) (leaf 0xfadee25c)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xd2d9e244)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0x108a0f) (leaf 0x128e4a492)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x11e21c07807)) (.fork (leaf 0x1a62cc4d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf15db256)) (leaf 0x1b2344648c5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc4d82302)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11b62f26e)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fa3b46e8cd)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x105e04406)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xdbdb024a)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x13365f4bc)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 2 7 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 9 7 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 34 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 30 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 24 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(prev h 37 4 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b103) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15226444887) (leaf 0x1428d4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11b886)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x10ce12266)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x620b414825)) (.fork (leaf 0x1b22644a889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf85e925a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x122894)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x125643274)) (leaf 0x1fa3e47a8e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x790da1ac35061092)) (.fork (leaf 0x340580a012223044010) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x18220420831) (leaf 0xeedd63aa)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xc1d7c23c)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x117e2826c)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1722dc548a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b3))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x1035ff260)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd95ab354)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1306594b0)) (leaf 0x1fe3f47d8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 5 (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 33 4 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(inc h 5 1 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 29 5 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 11 6 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 36 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x5a034)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x129822)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbc571238)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1358ba)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae34c2b853)) (.fork (leaf 0x17626c4981b) (leaf 0x15587a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfcdf225c)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd4da2342)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13c8c8)) (leaf 0x1f23dc7a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1aa2644a885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf3de03be)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x120890)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e635468)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb155b2b4)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x108609264)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x12681c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x14621441803) (leaf 0x13f8ce)) (leaf 0x1fa3d4768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 3 4 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 10 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 31 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x18e29c47887) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe0dba372)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xb5d642c6)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1338b6)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x115197) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf75e725a)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xce595242)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12363f272)) (leaf 0x400788ee1d834058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x7f07e)) (.fork (leaf 0x14224447889) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x820f418821) (leaf 0xecdd23a2)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0xc0d7a2f2)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1368bc)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x158880))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1015fb260)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xd85a9350)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x12f65727a)) (leaf 0x4007c8f61e83605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 1 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 8 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 32 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(prev h 17 3 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(inc h 36 3 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x2023e4788c1)) (.fork (leaf 0x15623c4688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe75c7250)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xbb56f238)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x110e1a268)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xc216428849)) (.fork (leaf 0x1b62744d88b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfbdf025c)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd3da0246)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x129e4c496)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x11e22c0780b)) (.fork (leaf 0x13225449885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xca12422805) (leaf 0xf25dd3b8)) (leaf 0x1b234464849))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc758730c)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x1388c0)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x119802)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xea15429815) (leaf 0x106e0640a)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdcdb224a)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x1346614c0)) (leaf 0x1fa3ec7a8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 10 2 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 34 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 18 7 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 24 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(prev h 37 6 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x19226444885) (leaf 0x143856))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xe45c124e)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xb85692d0)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x10de14266)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1b22844c819) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf95eb25a)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd1d9c244)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13b846)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10a20c02803)) (.fork (leaf 0x1a62cc4a893) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf05d9256)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xc3d8023c)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1378be)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x104e02262)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12589a)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x13165b4b4)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 14 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 2 3 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 26 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(prev h 36 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x43)) (.fork (leaf 0x13a24446885) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe9dcc252)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xbdd742e6)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x113e2026a)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ba2844e89b) (leaf 0x15687c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xfddf425e)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd5da4346)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x12ce52278)) (leaf 0x2023e47a8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1a624c29813)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xf4de23c2)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xcad8e240)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x11f63746c)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb355f2bc)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x10960b414)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xdedb636a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x13866927e)) (leaf 0x4007e8fa1e83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 22 2 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 35 5 (by decide))⟩,(up h 124 [122, 128, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 19 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 31 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 25 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 38 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xb3d60234)) (leaf 0x1141a1)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10a60d264)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf5de4258)) (leaf 0x1131cb))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x121812)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xda19431825) (leaf 0x139842)) (leaf 0x1e23bc768e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x6604c)) (.fork (leaf 0x19a27446885) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xeb5cf252)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xbe57523a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x114621440)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x15229444885)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15787e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xff5f725e)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x124898)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x12d6534a4)) (leaf 0x2023e4748b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 1 1 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 4 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 35 6 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15226448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe55c3250)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xb9d6c2d6)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10e615428)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1b627c4e89b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xfa5ed25c)) (leaf 0x1131d1))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd259d338)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x128e4a276)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x6a0940a805)) (.fork (leaf 0x1a626c49883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf0dda3b2)) (leaf 0x1b232463849))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc4581300)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11ae2e26e)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x63e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x105e04262)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xdb5af35c)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x10c181) (leaf 0x13365f27c)) (leaf 0x3f43f87d8f21d43685d07a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 15 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 2 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 26 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 21 2 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 34 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 18 4 (by decide))⟩,(up h 100 [99, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(bitC h 63 0 5 (by decide)),(inc h 37 4 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15222443885) (leaf 0x142854))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe1dbc24e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x11b806)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x10c611420)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c628c31823)) (.fork (leaf 0x1b22844c895) (leaf 0x150870))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf7de83ce)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x122814)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xd219424829) (leaf 0x124e42274)) (leaf 0x400788ee1d83a068070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1a22844888f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x18210418821) (leaf 0xee5d5254)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x11e88c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x11762726c)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1622b4548a5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1a218428849) (leaf 0x102dfe260)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd95ab248)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13065927a)) (leaf 0x1fe3f47d8eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 26 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 20 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 33 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 29 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 36 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x4e01c)) (.fork (leaf 0x19626c4788b) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xe7dc838e)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xbbd702de)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13583a)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1b62744d81b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfc5f13e0)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd4da2246)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x13c848)) (leaf 0x1181f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x12223c0880f)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xf3de0258)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x120810)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11e635270)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb0d5a2b2)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1328b4)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xdd5b3364)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x12621441803) (leaf 0x13f84e)) (leaf 0x2023f4768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 31 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x14e23c43883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe0dba24c)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xb55632c4)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x133836)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x10d197) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1921a424809) (leaf 0xf6de625a)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xcdd94242)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x122e3e272)) (leaf 0x400788ee1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x7e07c)) (.fork (leaf 0x1422444788d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xecdd2254)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xc057923a)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x115623444)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722a44c889)) (.fork (leaf 0x1ba2844e88d) (leaf 0x18c711620))) (.fork (.fork (leaf 0xa213424811) (leaf 0x1308b0)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x13d8ca)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(prev h 1 4 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(inc h 20 2 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 32 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 4 5 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 28 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x2023f4788c1)) (.fork (leaf 0x13623c4688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xe6dc6250)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbad6e238)) (leaf 0x1ca2a452825)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x110619268)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x19231c24847)) (.fork (leaf 0x1762744d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xfb5ef3dc)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x123896)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x108175) (leaf 0x129e4c276)) (leaf 0x3ec3f87b8f21cc3585b076))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xd212414809)) (.fork (leaf 0x13a2644a893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xf1ddc3b6)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc6d8630a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x138840)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023f47c8f5)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x106e06262)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdc5b1360)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x13466127c)) (leaf 0x1141fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [84, 114, 18] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 27 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 34 6 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 18 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 6 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x15226444885) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb8569236)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x10d613424)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14226444819) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf8dea3d2)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd159b244)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x126e46274)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1201c02803)) (.fork (leaf 0x1a625449883) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xefdd8256)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc357f2fc)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13783e)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1318b2)) (leaf 0x1141d9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12581a)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x13165b27a)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 26 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 18 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 5 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 24 1 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 36 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x60040)) (.fork (leaf 0x15a2744688b) (leaf 0x14685c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe95cb252)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xbd5732e4)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11361f43c)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1ca38c32863)) (.fork (leaf 0x1422744d88d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12f8ae)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd5da4246)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x12c6514a0)) (leaf 0x1f23dc748b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x3205c0a813)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xf4de2258)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xca58d240)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x11f637270)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xb2d5e2ba)) (leaf 0x3403805089e13826048020)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10960b264)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x137e6827e)) (leaf 0x4007e8fa1d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 28 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(prev h 35 4 (by decide))⟩,(up h 124 [123, 116, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 0 6 (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 38 6 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x14e23c44887) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe05b924c)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb45612c0)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10ae0e264)) (leaf 0x1fe37c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0xc216410819)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xccd92242)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x121e3c272)) (leaf 0x1e23bc768b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xf3)) (.fork (leaf 0x19a2b446885) (leaf 0x1478de))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x12a8a4)) (leaf 0x1ca31442845))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xbf57723a)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x114e22442)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x13a25446885)) (.fork (leaf 0x1ba2844e895) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1005f925e)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xd7da8248)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x10617b) (leaf 0x12de544a6)) (leaf 0x4007c8f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 1 2 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 8 2 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 28 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 60 0 2 (by decide)),(prev h 35 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x2023f47c8f1)) (.fork (leaf 0x15226444809) (leaf 0x144858))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe5dc4386)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11c808)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10f617268)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1021fc2083f)) (.fork (leaf 0x1762744d893) (leaf 0x153876))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xfadee3da)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xd2d9e33a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x12964b276)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xb21240c809)) (.fork (leaf 0x1a62cc49883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf15db3b4)) (leaf 0x1a232462849))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xc5d84306)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11be3026e)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023e4788e9)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xba15429815) (leaf 0x106605262)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdbdb035e)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x133e6027c)) (leaf 0x10f1fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 15 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 27 2 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 21 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 18 5 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 6 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 37 5 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1922a444887) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb7567236)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10ce12422)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x7a0d416825)) (.fork (leaf 0x1b22644a819) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf85e93d0)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xd0599244)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x125e44274)) (leaf 0x1fa3e47a8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1a625c4a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x18220420821) (leaf 0x12b826)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xc257d23c)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11862926c)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b5))) (.fork (.fork (leaf 0x102151) (leaf 0x103e00260)) (leaf 0x3b03806c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd9dac248)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x130e5a27a)) (leaf 0x1fe3f47d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 2 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 26 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 9 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 33 5 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 5 2 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 29 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 23 7 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 36 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x5b036)) (.fork (leaf 0x13a23445885) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xbc5712e0)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x112e1e26a)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b634c2d853)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfcdf23e2)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd55a3246)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x108177) (leaf 0x12be50278)) (leaf 0x1f23dc7a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15e23c1780f)) (.fork (leaf 0x1aa2744a885) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xca13422805) (leaf 0xf45e1258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xc958b240)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x11ee36270)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xb1d5c2b6)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x108e0a264)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x12689c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x14a22442883) (leaf 0x136e6627e)) (leaf 0x4007e8f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 2 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 35 3 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 7 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 31 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 66 [65, 68, 82] (by decide)),(inc h 38 4 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x3185309611021c41006) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12781e)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb65652c8)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xb215424819) (leaf 0x10be10266)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1422741081d)) (.fork (leaf 0x1422644b895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf75e73cc)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xced96242)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13a844)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1a224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xc157b2f4)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11662526c)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822e450899)) (.fork (leaf 0x1ba2744a81d) (leaf 0x158900))) (.fork (.fork (leaf 0xc214426811) (leaf 0x101dfc260)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xd8daa248)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0x12fe5827a)) (leaf 0x4007c8f61e83a05c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 1 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 26 2 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 20 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 29 2 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x2023e478881)) (.fork (leaf 0x19623c4688b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe75c738c)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xbb56f2dc)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11161b268)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x19a32c2684b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfbdf03de)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xd45a1246)) (leaf 0x16e2cc51833)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x12a64d276)) (leaf 0x1141f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xba1340e80d)) (.fork (leaf 0x13a25449885) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x12c828)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xc7d8830e)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x11de34270)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x119882)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x107607262)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdcdb2362)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x11621441803) (leaf 0x134e6227c)) (leaf 0x1fa3ec7a8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 15 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 3 2 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 34 7 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 31 3 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(inc h 37 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1922a444885) (leaf 0x1438d6))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x128820)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xb8d6a2d2)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x10de14426)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x820f41882d)) (.fork (leaf 0x13e2744d893) (leaf 0x152874))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf95eb3d4)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd1d9c336)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x13b8c6)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3205404805)) (.fork (leaf 0x1a626c4b893) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf05d93b0)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xc3d802fe)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x10aa13) (leaf 0x119e2c26e)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1e23a4688c9)) (.fork (leaf 0x14227c4d88f) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x105603262)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xdadae24a)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x20220430841) (leaf 0x13e84c)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 2 4 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 26 6 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 20 7 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 18 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(prev h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 2 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 12 2 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xc3)) (.fork (leaf 0x15a2744888d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xea5cd252)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11d80a)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x10815d) (leaf 0x113e2043e)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d638c35863)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xfe5f525e)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd65a5246)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x12ce524a2)) (leaf 0x1f23d4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1322540c815)) (.fork (leaf 0x10f195) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x107145) (leaf 0xf55e3258)) (leaf 0x1d632c4584b))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xcb58f240)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xd219431845) (leaf 0x11fe38270)) (leaf 0x1e23bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11a804)) (leaf 0x1101a1)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x109e0c264)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x140850)) (leaf 0x4007e8fa1e83b05e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 10 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(prev h 35 5 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 31 7 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 1 0 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22344ee4cf599ea274a749c9f713ea264c44189949d1b3a2474689a29d133a2473f898c9d133a2467d897c9d133a14744896c9d1f3a047474e859d023a144ad4e819d023a0c4a34e819d023a4473e89311266249c4948919120a23fc43089009d1f3a3c7428e891d1a39fc67d89f319ea274c4f889dd13b6256c4b6897d131a268c4de899d133e264c4ca898b12f625ac4ac895112a603e425f883299eb3a347408e831d0a3a2467d8e7f1d0e33d474589a1126226ec4a389d512b626dc4b6899d12fa2632746ce8d1cfe263a746ce8d19f625fa746ce891d1a25ba744ce851d12257a742ce851d062522742ce811d0a24da740ce911d02246a748c9131ca62452745ce8b13853a3e7478e7f19f63a347448e831d0a275c4ec89c31d0e26ec67a89a1131e25fc4b7895f129224d4745c92710d224a267ac9c3132621fc4ca4e87938626a444289aa9d1f3a3c7448e8d1cfe33ec7418e81137e27044d489ab1d0e25244af896f12fe263c4d089a3132626344be896d12b6251c67a891b1262032c4934cf5922633d448a4e879d0a3a0449a89371252246c6c789149d1f3a3c73f8cfb1d1a3a247418e851d0239f44d289a71326263c4bf896f12ba257c4a88949126a24dc493891d002e23fc4824e899d063a244a54e83927e39544a04e8f9cfe3a3c4c84e7f9306397c4c24e8f99f63a3c4c04cfb92e6395c4ba4e8f9d1a3a3c4b84e8d9d1a3a244b0896312a2252c49f8cfb12813a3e7478e8d12c93a3e7478e7f129d3a3e7478e8312793a3e7478e8712493a3e7478e8b12213a3e6708cdf11f93a3673f8e89129939fe7418e7f12753a0e7438e8312453a1e7458e87121d3a2e66f8cdd11f53a2673f8e85127139fe7418e7f12413a0e7438e8312193a1e66e8cdb11f13a1673f8e81123d39fe7418e7f12153a0e66d8cd911ed3a0673f8e7d121139fe66c8cd711e939f666b8cd511e539e673c8c9c9cf7326c73cc845193139be7378b8c9cef39bc5c54e759cde2e22739ce6f170d39c65c28e6f907a2e0a736c009117e002a735c009117a002a734c0091176002a733c005116e001a732c005116a001a731c0051166001a730c0091126002a72fc00510fa001a72ec00110f2000a72dc00110ee000a72cc00110ea000a72bc00110e6000a72ac00110da000a729c00110ca000a728c847107e2162727c845107a215a726c83f108e2152725c83d108a214a724c7530015391e3a8800a9c8b1d3c0054e438e9a002a720c74b001538fe3a4800a9c7b1d1c0054e3b8e4e002a71cc725001538de391800a9c6b1c840054e338e3e002a718c71b001538be38c800a9c5b1c5c0054e2b80161c540044e2980161c4c0044e2780161c440044e2580161c3c0044e2380161c340044e2180161c2c0044e1f8dd2001a70ec6e7000d386e37280069c331b8c0034e178dc2001a70ac6df000d384e36e80069c231b1c0034e0f8d8a001a706c6c3000d382e36080069c131afc0034e078d7a001a702c6bb000d380e35c80069c031adc0034dff8d6a001a6fec6b3000d37ee35880069bf31abc0034df7800e1ab40024df5800e1aac0024df3800e1aa40024df1800e1a9c0024def800e1a940024ded8d26000a6f5c691000537a634780029bcf1a340014de58d16000a6f1c58b000537862c480029bbf161c0014ddd8b0a000a6edc5830005376628b800a9baf14540054dd58a26002a6e9c51100153746287800a9b9f14340054dcd8a16002a6e5c50900153726283800a9b8f139c0014dc589ca000a6e1c4e30005370627080029b7f137c0014dbd88ce001a6ddc465000d36e623180069b6f11840034db588be001a6d9c45d000d36c622d80069b5f11640034dad88ae001a6d5c453000536a622880029b4f113c0014da5889a000a6d1c44b0005368621980029b3f10c40014d9d885e000a6cdc42d0005366621580029b2f10340014d958816000a6c9c4090005364620380029b1f10140014d8d873200226c5c397001136261ca80089b0f0e3c0044d85871a00226c1c38b001136061c480089aff0e140044d7d870600226bdc381001135e61bf80089aef0df40044d7580120dec0054d7380120de40054d71865200126b7c327000935b619280049ad70c8c0024d69864200126b3c31f0009359618e80049ac70c6c0024d61863200126afc3170009357618080049ab70bfc0024d5985fa00126abc2fb0009355617c80049aa70bdc0024d5185ea00126a7c2f30009353617880049a970bb40024d4985d600126a3c2e90009351617380049a870b940024d41800a0b8c0034d3f800a0b840034d3d800a0b7c0034d3b800a0b740034d39800a0b6c0034d378582000269ac2bf000134ce15e80009a630aec0004d2f85720002696c1a7000134ae0d280009a5304940044d2782460022692c10d0001348e08580009a4304240004d1f812a001268ec0930009346e04880049a33023c0024d17811a001268ac08b0009344e04380009a2302140004d0f8002020c0014d0d800202040014d0b800201fc0014d09800201f40014d07800201ec0014d0580ca0002681c06300013406030800099ff017c0004cfd80ba000267dc05b000133e602c800099ef015c0004cf580620002679c02f000133c6016800099df00ac0004ced80520002675c027000133a6012800099cf008c0004ce58042) (q (ReplayFast.packedGroup 6 0x392a75dc21d02563b12767c84b108220c43208d471d9e3aec13f83a5075533e642182ad19f20ada811c6070c6540864188403118a0fea80fc2ad108540763c888df0f19406e0a38e4ea03313744195017814a392a80ad015077a213280ac7d910954046808884aa027212c3e990118eaa1ffa807c8490e7e3d0c3e7500d84da09dc42088430e863e7a805c2af108540263e78848a00f3d0c4245005820a20ca801c69f059a2102800c8490da63f8a7ffc7c710913ff67ea8fc31e5d3fee34d88429ff3035c42f80da9fef07b441b4ff5842220e27f9c84304e60ab27f8c133026e20c47f7c41b0aa53fb642182c91fd709a41564fe990860abc45882b29fcf20cc26c88c709ad3f960cc81a31a4e362c7274fe390921cf43e34fe181fa20ca7efcea3092a3d6c06a4fdd846608a411a884d10721f5c40b4fdb909a1f5c3038821102d3f6614688409faf20cc26c88cd09b93f563b9876d1ca13f4e0f588369fa320e441984ab09ae366c2fa4fcf894212ac4284fcd8456097a7a7c5331e9d3f2e21d843f10a13f2644f825a9f8f20c4221863b07f13f16115825c9f871ddc3b88e509f8320dc11f8fbc9f7f1b4c18a88409f7b07a441b4f678dee3d9a7dacfb518413b467688c6c9f773ed46114fb99f6a30927dbced118dd3ed660e8e65183d3b466348e6b18d53d862b38f609b07213442483d707aa3d0c6c18ed09eeb3dd461a4fb39eea30da7d8cf7518713ebe6228357188d3eb642488290f8e3eae3cc8fa983a220d27d3c83309a6135c6ff8daf1c993e967328e4a9f4739a41c34fa18c0e18d27cfc6990ebe3e762cf87889f3717e441c4f9983e220da7cbc6fb10953e5614888409f1739947c54f93876a071a7c8c4b101e620e27c7c83b09de18b27c6c7c70f921e5471a8e509f170d2c1814f89861e0c247254f878c0218d27c2c31110813e0e18683071c953e0641d88251eff183c31a4ecb907220dc2d58eca9efb150c0a188369ef713bc3164f799cd20e741c34f778346080c7624f759862399c6194f738a3a1572796c5711e593dc611982629edf20ec08f82589edb1f344244f6b8f161e2471a8e3d1ca13da641880a3026600627b3c76b0fed3d9637686f31c99382e70884831c1620dc1198f63902a21327b0c5631ca13d5e68a8f571a8a0db27acce690eba3d6270cc84d1022386440b4f5f88861a1a7aec6cd0d9239327adc03f084220c27acc6430e393d5e1b7836d1aae357c7254f55886e13727a9c37311620dba6d6cdad1c993d467058e4c9e9f15047284f4d8e661cec7284f4b845208ec7604f498aca15ac7284f4784b6229412c4f45880220c27a1c7a70f4220dc1d7884c9e83027c0e84f3f80763cf605180d49e771ffc4254f398a46146c7284f37866e0dc279ac1a11e6705940b58e4e9e6301dc4214f2f87b22132796c57702ce3cae7288e6b1c9d3ca63b9872b0f213c9e0eb88349e4b0f5c4264f239076045c3164f218232046c78fc62d10753c7642487cd11ce1f2a78dc29310813c666698ce29e2f33446714e5d9cba2ff278ace5d17f53c4e72e8bf89e2339745fb4cf599ea2b1a787ccf515893c3667a8ac29e1733d45604f0999ea2afa783ccf515793a3e7478a549d2f3a5c5204f059d2e28fa781ce9714793c0674b8a3a9dff3a5c51c4e939d26286a77ece9314313bee7498a169df33a4c50a4ef79d26284a746ce8d14113bd67468a069d133a244f54ef39d1227a2742ce8513693bc674289b29d4b3a944cc4eef9d4a265a73fce7f13113bb673f898699f733ec4bc4eeb99f625da740ce8112d13a7e74f89569dd33a7c4aa4e839d062512773ce8312853a4674889189dcb3a4448b4e7d9cfa241a771ce7d12093b8666a88f09dbf211c3f14edd908e1eaa76dc83f0d013b6641f86489daf21141e14ed5908a0f02769c845077d3b4642283b29d9f20f413e4ecd907a09ea765c84503893b2641e80109d8f20f40074ec583b620d2761c8310032216c00d4ec18c6a20ea75ec01d1061376e0f788369bc337846ed87910eb61d5475e4ebf845207ba75ec5310a76394275dc84510921e641d44eb99076088c12e4d4d86da35341b84eb7907212bc3ef85f49d6b1564759c5370a923942758c84104d20b241464eaf8f32075a756c7d70ff53aae3b08763025606b40cc4ea9817200dc06f4ea7906a027c0eb4e5d97e639745fa4cf59572396c55d4e8d9d1227bc7468cf49d43030406188371c96121c7318e4c9d133a147448ea09d1b3a2474689bc9d0b3a94742899a9d133a14744899e9d4b264c4ca8ea3814220cc23c80a710613a864dc89cf13a23a1c4d94e859d0a39fc4c54e859d0a33ec4bd4e859d023a144b54e819d3e3a044ac4e9f92a2254c74cc0791066111403a88309d1f3a5c7478a429d2f28d47308a369d1f3a3c7468e891462287c74e8e9713a626ec4de89a9133a03244c94e979d263a3c7408e8519f63a2473f8a311d3a28cc50d8e9b140e27b474b895912d63a644bd898b133d3a765108a1f1112270a74dca21143e27d444789f69d333a047428cfb1cfe288450f89ed13de276c4ee89cf13723a5c4ac896b12f6262c4cd8993132a03d425c88329d2f27744ed8a21143e25444a980f7097620ca747ce931d1e2872749ca0f1cb22842747ce8f1d123a345058a0d13ea27dc749899d137a33d44f68e9593b6) (ReplayFast.packedGroup 6 0x19bc420510d9c8a44328d6c2d105921e2439b88409e5b05c479651ab837616ac41b51a99072373c6e885faa34f08840998198a25f06b489751a58e6a40228d1c77510a14686051803d01a9467e05880bf1c954676114823310721f5c426519b845208cc41c8ead109946663bc877b10a1443671b910ca32f3d3c2ad4e919d2224ba8cace91125943ae8758acca32743ac5675191a1d62b428c7cb25165146365928b2aa3172c945935189969a2d428c3cb4d16a546165a68b4ea1d343a45b05183a1d22d8a8c0d0e916bd439e8738c16a1cb439461f50e3a1c63192845d08b18e943868708c7ca1b7436c65150d9a1b232aa86ed0dd197145fe8758ad2a2fb43ac56a517b964a2cb28bccb25165d45de5928b30a2eb2d345aa5173969a2d5a8b8cb4d16b145be8748b64a2db43a45b3516ba1ce30628b4d0e71835459e8728c40a2cb43946215163a1c6319a8b0d08b18ed457e8708c7ea2bb43ac56b515ba1d22da28acd0dd19753a5e74b8a52a2af436c6525155a1b232b2747ce8f14d9454e41690a8a2a342141ab881aa29f35746a780da9ee700f40268f73106145361cf83a11c9d3cc63b1875f1e6206628a5c3ed07ce21428a4c049009619ba8a3c69f220d45162d28788a2871d842cc8788a28320d40568f26a27f21347008e03102944f641a8ea7013e077c06d513b8aaa37242a951398ec216743c4513785a60b2488487889f3b1cfc7ce5135a0c61cfc3c451338e7e44c62cf8552a25f418c39f8552a25b1e7c804505d90663a64223905ca25720d4751847121ea074288bce99223e40643779116a2533f5485451278846105442851258f3e2132889c6f72225448e7a78e51224314742ab511f9d3201dc269511d8b2e1e2288dce371ca144660548e4a9d7f3afc41b51179b76393288ac22904bd444e3af8802a22308a4116884d106e1e7c40a510f8aa61574399910d9b9e3942885c7c10f7e154a884c75f1085441e08f836ca20b12bc7cd51039fda20c2880ce451ca143fe2958f58a1fb36cc7cd50fb9b6a36dc7cd50f98226027c06a50f7894e12bc7264fed908601cc7f650f1837a43c287ac133106143ce2d2859f04bd43c6093904aa1df0ff441850ed9d3211042248fed10613bd611a861b106d3a3641b8e511e9e16b42e54ee38a4a3ea273ec2950532213a81cc833207204040758e4a9d3b21040998831083e1d143384e938836108420f8841013e045418880d49d0706d40e088370bae1e7c74fcf4f0b953a6e0e881d901324154827884c9d173a2c4e54e8f9d1e3a5e74b8e9b1d0a3a9473f8cfb1d023a7c7418e91125a249c7498a2d143e3bc406789a89d373a6c7448e93145a3a744e54e9b9d2628bc77e8a2d1d36280a745ce8b1d0e3bc44e64e8b9d163a444968e831d3e3a0467d8e7f1d4a3a1c4d74e919d2239f477088ef11da3b8c47f885d12013a4e7498e8d1de627744ed8ef513ea22344fb50eb9592418c56550e9a1d220e4875883b16ba08b45ad50e9a1d221345ae861916b543ae5ae903d16b543a65ae903b16b5439e6098e63182943968728833187a0ce461d50e5987a3e5c61d50e398c239a4631508b98e6422c63850e198f239b463d50dd909632d465b90dd21bf1f8441c50dd996e405465a50db9092327c65087991095436665390071951435e0da81d6a1ab392c827834720c9416e3a2905aa1a70ce48304e0d8f92383433950d183a220d2867c46d1c99433639e8792a19735ac7254f439e861e7c79250c9971e18f45c850c7973a2e7c32d865110a1431605a80b9109d430e099819aa18321244208e4d1eba1f247068670a09300ec82450bf8b9220da85ece671c9942ee6628cc8a17339047228ffb0f1a235c3c950b7825620d285ac84b0dee4182859c2131071425e04f90969ff70b447fd50b18f1a235c3c950af8302073c7f050598e8a4162856ce5310a142ae6f38850a1531cfc3c850a787ba2124848d091109942965228137148d428e72f8e4ca143068c43881a0a13f295c2a18a58a13b0cbc19a8e4aa1370d3c83b50998622425e02480d4a12b0fe44185093845608a4116884d106e42463cf9084a11f2004425508d8e7e2122845c741109142267418e9ea10f06fc0e95067906601bc8335085902e2132841c835036a3aea840c8350256412a83fcb8f0c8a2e4283ecb9d173e0a04143884ea0db41b483dc34f060a0dd283cc8332086392c04d8100a0ef0c141b7507586e20db4185904ea0db41b43c65073907206fc0718214a0e3026c056904ea0df20cc7f080ff015a410a836c2d3203a2102835c48109063932834c07120cf02ac7f0506590322132831c1b30b4220ea830c7fb1095417e409884ca0bb3f840558830a07320cc04d80e5020140f681e9038a0b7148482cc41f0aa5415e3fe884aa0ab181c307883920a706d441b5051815e0274827c3430696392a826c5710ac606b40d0504b83b220d281ad0351f06412680b80bf01ad411e41a80991e4d411621287450aa5410e07180e71c95410609f813b1c9d405e7fc80d510f6405a81fc835036a076281ec23b0c1220e281dc237047e20ec81cc611106d40de03b80fca06b02c404b80dca06720ec1ee823304b540c642488230f3a1f42817cf3f106940b642488270fa140ae32786531f9d40a641d811904460962813c82b0ec21fda812c0ef1f22))) (q (q (ReplayFast.packedGroup 6 0x456a7bad1951ee93ece8ca8fb29f6346547d84ed1a32a3b427dbd1951f6d422e8ca908aa2c346548b04f01a32a3c02870d19521c1436e8ca90daa11346548445157a32a455a745d1951d1549268ca92489de34654778526d8c461eca935c6230c9949a6384848ca4cf1e0435152658f021a0a931c7810c9549863c0854ca4bf1eb436c525d8fd21f9a92dc7e908fd496612083e2a4af0d7c02a5255874a0b62929c3a500a549461d28012a49f0e9413f524d8fca122a925c3c502953a261e280c69d0b3a1474452479d0a2792924ce8524913bc67789246a48b3bc49225089a11227828abd15713c13a0674089e0a49342244f35247a2ae279a922ce8113cd3a2e7408e8aa2b345646604e79992239e267dcc8f1cf1458e8b18c869ddf3bbc6435169a2d233ea752cea519f5490e8b48c4ea4833a946274e5d97ba3972783cbdd1e0d48fe5ed8f06a47b2ec45e2523b975e2f128b8cbb1178d39be7378b9aa2fb45f45cd5177a2ee45c27dacfb522e1460e8bb9182a4733ed48c1523795e22c1a91acaef160d48ce5778b0899eb2a7467a515f953e33d2872ca9f21c93a3e7478a849dfb3a3c5414ef39de63bf2744ce8922bd3b86779915ea11342244e34e819d02271a8abce8122ad3b9e6618cc89dcb23fc7724ee992023b928aac8ff22a939fe4809154a1c7438c642516ba2d639fa67dd16b18a13bb68b58c4aa1cf439c6244e7fa1ce3132740ce81135d3a167408e84a1133a0484451599966456286eccb121b939e664b8e789cf7325473d516398b6458a777cc5922c545a660591689d4b30248b44e5d97e23972783cbef1cb93c565f68f14a3272fac78a4f1397d23c4a8c8cbe71e253c465f28f10a2ff2f8c7884e6f970239ba8becb7f1cdd39de5be8e76a2bb2dec73b4e7596f239d28c2cb771ce939ce5ba8e729ce32dcc7394eeb9dd639c2874cb6f1ce13bae7758b70a2e32d2c8b85183969245c28b9cb4722e545be5a29172a2eb2d0c8ba516d968245d28c3cb3f230d462659e9186a2b7456c8c4518196724622775ceeb2301456e7758b3aa2ef2c8c8bb4fb5964245da8bccb1f22f13eee58e9178a2f72c6c8bd4fb9963245ea8c6cb172319463e58a918c9eeb3dd48c7518b9622463a775ceeb23153dd65898eeb9dd62bd27d9caf91dd73bac56e4fb19dd62b8267acab519e9439655b8cf49e1f2acc787516795623c3a786caaf1e1945965568f0c9e172aac7854f0995523c2a768ced11e1143ae5528f089dd73bac8754ed1954e3bae7758a8a9f6f2a3c775ceeb14e1422e53a8eeb9dd6296a8b0ca5f1dd73bac5244f019dd62932782ca2b1e093c0e5148f02a1c343847804eff944a3c02775ceeb1dfd43867758a269dfb281477e515f94063bf277dca011df53be64ff8efaa1b7436c77c4ef793f63be2775ceeb1ded436e4fe8eeb9dd6277a745ceeb13c53a167428e8a9de33bc47454eeb9dd627128abc9c91dd73bac4d650899dd626c2748ce91211146568ca90889e2f333478b50d9999e3c5a772c8ed1dc945564778ee49cf339e48aa4e7b9cf6436273cce7922ad39ee73d90daa2c7458c8af50e3a1c643828b1d16322c1438e871908aa2c7458c7db50e3a1c63b428b1cc5f22c5438e62e90e2a2d345a48b2516ba2d6459a873d0e721c945a68b48fb0a2d745ac7d950e7a1ce3dd28b4d169185d45ae8b58c2ca1cf439c6155169a2d23ee28b5d16b1f75439e8738fb4a2d330448b4516b981e45aa873cc0d21cd45c68b8915aa2e745cc8b65175a2ea45ba8c3d187230546268c490e8a303460459b9184a3172c3c8c54cf599ea4572787cf0f22f93c36786917e9e173c2c8c84f099e12464a875d0eb15463c1a77fca231dfd3bde4fc8ef69d033a047524eeb9dd63bba740ce811cfd3bae7758eec9d033a0467d4eeb9dd6259c774892b1dcd3b967728ee11205437e80a90dea4631e644254f1999963c646638cc519863c5c66788c11999445e03b91169d373a6c41a4f8d9f1a21228cdd19b10953dce0248f72a15f073485750ff8e7243fa82ec44920b9445610c9114a22308ac8884f318ec23cc2853c3df214d3fc60958ff09d773aec41a4f879f0e20ea917cead109548b6751847ca4573a8c23d522983ae20d2767cd7f1d9d489e31a883aa44b399c1955223842a20e2910c20f1071487e1068838a43b0f4c426521b8bfa20e290cc6331075396e72d858ca42f18dc41d52158c6220ea909c62f107548462fa8838a41f17dc41c520d8566210a905c28f10814826408884ca40f13644195205803620c2901c5c5106d48063e48848a3ff1f4442451fd8bf620e28fdc5c3106d47e62e68836a3ef172c41b51f58b8e20da8f9c4d5106547c63fb884a9cab395421a51ef8d12210a8f6ce610a3147ae72f84689d4302cc7504e6b9cd61ca28f4c6731081479e729840e9cb3396408751e587aa21328f1c3d1109947861ed884ca3bf19dc4204e699cd21c728eec3fb1061476e3fc884aa3b3075441a51d783a620d276ed0071db9395e72b8088a3ab096c41d51d384c220ea8e8c25f1075473e12c883aa39b097441d51cb89ae20ca8e4c4d31065471e26d8832a38b100c41851c387fe20c28e0c101106546fe0818832a37b0ac44214e639cc60bba8ddc2b7108546e615a8842a36f006441851b59cae11528d9c671108146c633a8840a35f) (ReplayFast.packedGroup 6 0x34d48de4da790961f5c79d90110eb6394489d85b11eb63f7c06a80d7014603049938830a663213483186f5109248c43ca92f50fde1fd4978930b106244d48548de1221a4cc43bc92c51faa3d6c20f8da70826374442085ff0622185c06a88511d463d52997d32d10764bcc424884b265e2134999883320ce027c4188fe100ee210c99b91d3233a4ce482b533d81b6219c06e533b817e0c2406d5339813e48c4757913d03be3efc06e8f5b10ce21043a2863b0d3246ba99bc8491096418c3af818121523eac39f9009100a423a999c84d107621244259333233a08a477a883920ae48c43cb92f510624cd487b879d227e1cfc90053359fce3e6c0dd8ea6a667213441d88491096474c83181b103561cfc999900f1ffe40247df879f23e2415c3af875b0ec61d543eb8809100a20e4741878b1fea42cc7fd816902ea0dd48de8d3525c94cce424873f20c6213491887950f2e4bd4978930b10621f5c9988fe71d26027c89792e11f554cc6424873f109a43dc25084ab0f3a480470090651faa4b1429a841923314cbe996883b25e608cc1ee91cca61720e40da930b207d4cb608f883aa657028c0998ec4a6534b8428e92ef1d894c9e1f891eaa64b43dc41c8e4d036a12a47fa5323896612a472653219c7a424298fc55b118615527b4c831007a09a40398f68a63b20e40de816521654c6e3aa875b1e9d4c667d581811fc14bfe24f92fea62f0b241ba53158f2a4bc43c893138a663f52988d2031b6e47da97ac83501464bd2987d1d3114e473a986ccfb22b14c2e0b990b2a6134b6c67d5307894612b4428530588262142981cb8f04d62e4270cca8902da2a1a97fc4a510a14bce97992ff106e212441d811f25f621343cf873f24014bfe979883710924bfc70c530184d201cc8db52ff906e20ec42587bf0f2a047c97d884d1dea474c83192f10a663d3c7ea8e138eaa1e4297dc83b20760f748e652f7a5ee20d2979c83710924bcc97d8e19a02e21343cf873f2011405e41d811f10923efc1ee910706e60d0c1a5873f2012405c425875b1ff645147b7501790760f747fd883b023e3dbc8318f6b227614cc7ad855b202e230c41852fb9f7e20dc41d884b0f7e1edc3ca879725f60f7442692fd1e9e480c8fb92f11c0a36dc7268e190faa1e1c7b18e1320c14bf61ee884d0fa61db485352fb90761e547b7910720c64bc47a787551ff6451297cd145239d4bde9038fe71d4620c497ac1331f554bce41b88491076212c39f92011ffe1e7c3ca884d023e0f747b791cd20c608ac41c92f11e9e16dc3ee875523fa391485452f1906a156c2aa92e111863eac977c0a310614bb629c853f1f9d4bae419904323814ba63039055107208ec6ed52e784ce3e8a972cebf1fee33c4690884ea5c715dc2b88e50a5c304dc41a52df84ca398a962c55322764b1290ec84d2076487268acd151aba392a96ec2531e3d4b2e5e58bc9259619e442852db99163f0c64452d994b2050452b52d790623a6403b90950c8a210a96acc011ff62ffa969cffb0f11406e2ef8521246d3df67be901aa5a314742938fd49fd7210c0398feaa59f212439992011c72156a966c9dd01d2276a965cbcb0cfa2f22964cb9f050a2e726c3cff71b0e3e627f5cfeb1085475e41a85210a4a20c405591d6a58f37346e591fca58b38c47ea52c38a3e14b47ea51298a46146c89452c19b9a37248fb52a3a5461e427a8cdb51ea136066c08f94a57f3fec1648789257b1cf442052bb9ba2480a95cd29b10854ade78d886b1f294ad641890ef11924712959c79f217d4ac67a78554a55f41ac3d290bea4fb3a6493e52ad90723cb490752ab9ffe48043cb87a51c994aa60db904aa19f11d486752a7988a4a5462352a59d3201dc03790950c76210a768ce511faa3b42943c8490da23f8a768c79b21094a5638292949f6335747cc5237883644ca770c3930722393a870cc8b0efa3222748d1611d223be47818a4f21c23bfc53b8f011e123b847828a5114ca29f474b8efd14d629fc8af8a9922ce48dc7d88a9522ca2bb45748ed116062bfc57d918322f245ec8c6917d22de45b48c4923b22ba46147388b99172e2e545d58ba717462f045de8bb91e0e2f645ea92869cb7374c1f68dd707ce452c8cc8e5aa547238c3c552a186e622b41b8529f95d64594581928b95ce3eec57f916f1f7245748b6928aa53b3f5482f529b90821b44420863b0e7a107493b52999f4220e294bcf6b20114a5637f8e4ca51746145cc8b9725154a4e1a98359109d4a265d68ba9247e4a22948ce5510a14a3e395928d8f364022945cbad174e4a265e08bbd17ae2f4c943d193250b46446038c0524863bb462b8eeea5071cac3c88e3524014a067ea884ca4ff3a642be819aa4fb15f40cc527b9b0a393a93cc041106149de34c91aea4eb2edc5e85273976e2f32938cb93174139ce5c98ba4a2b7456c7395181a30239ca874d15b21d13a068c090e8a31b2bdc8c6518b95ee462a875d0eb15bd3b467688ae4a117422c546524794e62a3286dd08b15253c065398a929f67292c52e4eff9496298a77bcef71dfd3bae775915ba2b63dd67ba8fb31f633ec4768ced11f6f3edc845d08b22c3458478090e1a1c23a2c86d5115a22a20ea813d02710953a467489246a32b46547405245a32a4912742d1951d0949be8ca92469dd74654775515ba32a)) (q (ReplayFast.packedGroup 6 0x3804364906510823f547f69350a38f212c41d90570fae213408f83dd23994d56805901f1a0634bc4274e9d907606ac0d890631092175c41b883511b2212c41c931d261606d47fa90b3265634040b9817702ea05ac4188ec501523a7437b884326ae047c4208ecf239a107c805901f07ba4d347fd935510993a7642488350bae20dc41c81b5216605cc76280a9013e0264751932b106205ac0ba81771fea3404985931d107606ac0d8906311b2212c08f91cd07ba213474e91c70886210c9ab88411d9e107c805901f269a3fec9aacf99226a1e2c3ad8fd50a3a4d529abc843106e0b24819901f1b0e35fc7274e9d906e212407684a901e612cc8128f83233e3fdc7cc8d8701ae401c6ac8e4f19d247fc6bf8d77109e3d7478d82c7108140ce42180b9016a4d3442782c323793f4641b88351076212c7e886f70dea210c08f903323a6467411482351e7620e43b1875b26924d1487b8199033a483c09a8f2ca693213489f90309fa320dc41d932f1fa14c663eb9056a65f4cbc4254fd19076047c8e9511790924cb441a883b1096445c7e888330226027c98c4fd19076418c42592f510621e543dc92310bae20dc46c8fd10466467411482351fba213441c8f631faa4d249a88dc69fa320ec08f81ab0362418c42592f510621e543dc92310bae20dc41a88d9239a4c2c7e887ef0fea1bdc89a87911086400c1ee884d1faa14746f68181030646f49a88e9d1ec6185c9a393531d5e3a9c75180a920324d3421b8f9925ca4d5629b8558a6a706ec0da9210a68f3f5428e93469d3b14749188837106a203c8da8eaf208e02a49a693331f32210429b934f883e15628dac1bb036a3e6a9a8c4c109424d426f6c831109a3f5428e85d7106e20d446c90d1207e412c75181bb1bda3d8c30b935124224d1e886856f268d4d46418851d098612ac97293358ab2374c8e24ded901e3e6c8d48dec9fa3212c2eb8837106a48c4985811f035606c483192f510621e5c3ca87c10f7223641ee884d0fae48bc3af88431fa204dc0c093351d46026404f920709424d447b190650c2a3f543c291b4a66b20d409b87550ec621343eb92f510621e5c3ca92311d5e06e40dd81b5266a3d8c83286170c2a3f543c291b51fce4844749910d0ab146d63bc84ab25ca156429a8fcf087a46d299ac835026e210c42693511fce4cd49088107101e1e2c801901f237a35bc9a78841083e19042ac91e91b9e38ec728534fa67a3e2496f934ca6a3213487b8e070e0a4d441ba8311269e210434e8e9ca6a30b247fd8e9ca69f12ac18692251f053f4642685d7106e20d446c90d1207e412c7518099013e02a40dd91c9240e3f4421e84a121ee3994725922520ca3f5497291990a3a14d42ac5225894212c442687010e0a48949a68e591cfa394c7e791990c2a42129a6c0b9016a39f48cf51179096212499692f510621ee42eb8837106a236441d9117239e474c453919d046a3f747b1934d1066027c99c8fe0a69b20ec8e982291072473c453884d046a212c8ce92f510621e54918883526921bdc42187731faa46a49a5934d1d5e3a8c6f68dc7a41e37547cd4ded906214743bd8ded0986371c25592e50ab247142d1914aa69b20c428e81cb0376077c8fe8f9b01ba375c26084c31eb647129a5c839106a412c0dd91fd25c642829a4c83b045220e44258235233a20d48cd93351b8e12ac7ea87870a3a46a49a3c55925cb10642099198a22f047c41d533199164534644532da65a20d29a2ce9900ee01cc9a28832a65b20ec99681ad10964cc48e791d3114e213477a911725ca46749a182291072212c8ce812b035a415c79d88e51e623aac42188331d3201cc9a2c6ef0dea4d044185343909a21243ce913f1ed94d064198e4d21ee11bc80c533f81b64cf499bd00110814b969969331222e20ec0d691d3239e229c4268849106e1e7c39f9008a22f20ec0d691d3239e229c4268ef50256212442592310f2e3eac825809f1066445c8ce8229037620e47cd90f70f3a44fc39f9200a22f04ac424883b10963eac04f88332462412c3ca81ad23a6473c453884d1dea20dc3cf91170dee1fbc42190a71faa16bc8fb91a903e6428288bc12b1092212c7d5809f1d4648c482588a7109a06b48e48e9903463aac0f9922f10714cc608f883aa65f467482b52f3909a08ac41c532d906a4cb441d92f31092212c99793311066419c04f88311fc201dc42188e51d264a048ce8f3b267301dc99c8842a5031cfc41d91d3239a418c89783dd215244ec2939280a663212439f883b25e64cb4997884b0dea1bbc4249331233a08a411a82331072213488b8fff20123cec808913f0f361d6c7288e4d21ee4b9288bc6f710861bd437787f5109220ec97a88310f2a08cc4268229107208d48ce8f552402401c3ce879f0f36393487b8e5f08de483c7cd92e3037616c488b8eaf1ca23f54736905f266e418c85453378152068c09b81350f260b449998841083e155c7be8fd3019a467c1a38374a6670c4483d8375068e392a7aac795046621341148839046a46743db913f1fba393487b8fd525cb16c47cd533190961bd437b86ef107621248e991cd20c60f744268da725ea1fd4998883121523a4c9624da7835606c4831884310923ffc804900f1f7e380c3cf879b1c9a4c946d38839036a3fd4859816902ee05d497282c506ea) (ReplayFast.packedGroup 6 0x3914976920ea02f21242eb873f202e3ffa79ed31f0aaa20c47ad8f3c9b53212c79d90110eb64c6c72892c70ab53f4641d88490e7e212c4268ef51fa220dc2eb879f201248043ca879725ea20c46d491111b6f1f543e98f4f23ee480c6db8e051c99444642688370f3e175c77a873f2222424c89f8dc30eda1dcc7ea8f4f1d1a4b048fb92030aae39346ec8dd51c364b9470b84371ca936a642688390fae424489f8fd521ee169c7cd4fd19076213477a883510921cfc090884b233a08a441c8fd124621e543cb92f5106236a467a922f097a131c26586ef236a3e6c9078f55208e3abc8258dd5240202a409b8fd50f3a1e4c82f8e4d1ff64ccc6de9021108133d61148839233a213477a873f0eaa33d43ce879b21ee371e6e38e5099eb08a48ce884d1dea3f747b187871b8633d26d4c83110961e541148839233a213477a873f0f723f747b187790ef63f546e192c719ea36a43c38551229648bc26384cb238933d67ea91a9258e20e49a38559241e12ac9724fd1909608a441c919d109a3bd4424932f1e764d2480884bd0dde1bd43ad8e4d1f3616c47e850ff94de20d48528e971dfa20ec5798a1f154232bc42490d916da32f4425883313ee419c04f883123823f8467b807700d6210c5ef875f20fe320c87f91d31d7206ac0c08175226a324c7628a8718a63fec34c8cf525aa0f744208bb5109a3b9c188933d21c2456461380d506ea34846738cfb1eb641f4427929312524a0469a8c471d0a175c5e48f05106e2c3452881bb036a078c5358adb1666295c53f923514ca2a6491c8a7b22ce45f454a8aeb24764594581923f251543fe4258833106a027c7f0807710861d7c424883b21fe44d41228ffb0d323e1488350ff906a20cc04f91c11076212439f8a6f1096473c453884d1dea43fc41b85d70f3e402490087951f563abc7df813703ea035441c8f5b0fae155c9899090a1ff20d4419809f1fc24704833883113ee212439f8a1f10964ce487f532d90764cb488b81ad24ee047c8e952779076047c93b883b035a21248e788a71d52175c41b524397522ef45ec9193180e490c7778c571dda30148c88bd317aa2f2c5e48bb905362e8c7258b9f05122e7270dce1b1ea14d166228c47068e0d3c7254ea9909a3bd441a812b035a2124425919d04523aa49a28eab1e7642d491887b90f2a210c7ee877326954d164258229233a213477a88491d324d1491887b90f2a3eac7ee8ea30ee647249a586f710854d164258229107246744268ef510924cbc8898f3b10864d143ce93490f063f72754c84b013e3cc47d58f3aa4ef20ec0d688491066044c8e991490bae20da84bc311212d4526419811322913f467288fd50f363f728a4c833106a04ac04f90671fc23b14418807703be210c99e80db01ba21047df873d0d3218ec8a45117a65a28845508caf109243645b6883b197a212c53788d90bae20d45798837161a429474b8efd222e3f4441989f70226027c8338fe1106201dc035806710862f7c83f927720c606ac0c08175031a1d7c3c48c931d8a2a1c6408c531ff61a640dd81b519ea4b547498841176a2b6c599892906224cf491a8e85184e0db47548375016a078c91c8f0507ba213c69a92931a6e41f452b917d14a23b9c5e48c47191229a4532923b22b248fc67d8a7f14f62a6454a9167253d49de41a883b1066044c833809f1fc247044fb8a2121ff32bc65e90d91076044c8e991cf114e3b9c8ac8229166620e4426822f046208d4425919d00ee210c4188835013e21245b6875f26924384641908f0dd61bc47268e93096a324c4ee8cfb21fe4cf406d88411f7e18ec93b50ff906a20c4749892900ee210c83f8bdf00ce01ac74c809f214a2bcc55080b9018207940ef89ab14ae3b1409b817b21fe2a1c748863b254a36c48e14e91909e4b54629884d1062270c4208bb5062241f41638c2706ea4a4c623905f1d223f541f891549fa3445c424932d0bae20dc46c883b10963f44119919d045208d4997884d10724d2437786f521ee393479d90111f361d6c2d88ed09fa320ec996884911b2175c88b8fd1035606c48318837106a212c74e91c70dde1bdc37a8843023e47341ee884d0fae3cec80887630eb64d64682884120624d147268e5f1a5e3a8c051809f015240644188437087a107c9ae934d1a063fdc7cc8d87200e47fc7df80d71d6633a42ac804f25c249fc0288d2724960522681c849236a4d4c0e586170c2a066c9a392e30f161e6c34b91ff10a219842a28e6aa6bb20c420f8fe9237a19047fd878b1faa14741f890ee9a5f212c79d875b0ec64044421883710923cac06d80dd1f7e0dac1b18f8323fe46f46b782950532401c72c884f19d23ef2818c8490d9240c2795c0b50172210483188351e564cac7628f27106204dc0b98ecf083e1564805901f1a5e3fec9ae884f0f16340c7ea82171ba24842795c0b50172210c41a81b726a64d748de901f269a09c41868d4701aa0dd47d48f5b1a6a04dc4278559053a373c795535d86d63fec06a878b1eb63f548868dcb0ab13416421883706220b241ba933b1d46026404f80a920323a648de935b1ace34d406b8e4b006e0d346aa884f1fee34140e5819aa677210c1648311267a4cec75480b1016a4d6c034884f068234d4725826523754d6e42191bd203e09949a65359909a212487b879d2062)))) (q (q (q (ReplayFast.packedGroup 6 0x442e3cf93569c0321249788f3d1f7e3ffa935c83b106a4cb409090ff1fa2474c83191cd10921cfc425926b24621e5497a930b106238043c8910b1082107c1ee884d245e3f5426384cb0a3a4932885c83b265a048487f8fd1239a212493592311c02212c97a879507ba442a805c5d71e9e4c7a885c83b106a04848e99135239a4c2c885884320061cfc83187911bd2212c41881ab036221343eb922f0eda1dec7ea84c709961474188900b1b8637046df8f63207e1e7c0c18e90a01736ac418883b024213e48a585032042499e93386a0a217212c37b922f26af0f744264e019096212441d883524d64bd4418879524624cb409090ff1fa2474c0d581b120c61cfc3af87630eaa4ca44218e01036a40fc7578137030202a49ab8841083e442c2ac8eb31f324d348de900b200646ba700c84b10764cb409090ff1fa2474c3af926b035606c48e683dd1c014cee5e5829b17913806421884b1092418c97a883126521d543b187f50fda20d4918930b0f2e1e5439f884d1c0206e40dd8dbf22264cec420841f1b4a1e2c83290851b56400c34b86151f9e365c7d58ea3013e02a498284ab21ee39949128e4aa60b210420f884326a647cc8199305086e407c72888510c82195c8f44d979082107c83181370302156480f864123d2381c6cb8e3b21ee2144728856f26a53f3e7df910b06ea4b841a3834f22323eaa6d2c84910961e546df884d25ea20c4831873f268e369425c9210a677212439f883520c6212c3ca879725ea20c44268e01222606e4421831105920dd499d8ea3015236949999064a2271ee43ce879b22253696424884b0f2a36fc42692f520c61cfc7ea8da51f9d36fe6df8dc1202d3696418851d087a369499a4e019086212c42492f510621e549189063106a1cfc757904b26ae02a409b81811082107c88585591d663e649a691bd20163fec8d7c641235d444e98f90f724c739449a7cdcf26a53f3e426884b10924bd4418879520c620d439f87790ef63f549a3914b0a3a3f3c0dd8dd126ae4d3a7e7d21123da14d47e753579092212c3ca923120c620d4757904b015204dc0c093571f323acc2ac8f5b0622035a935c83b265a048487f8fd1239a0f7493553298e7e175c98d931ea4db18849368edca0673a6403b91f29eb311bc23b8e4ca60b14746e7856f0ada4c142ac50a5907243dc8528e4ca3470fc41f583e5234639429abc843269a4d6c454900aa14b16c490d526b90764cb4090883521fe3f448e988490e7e212c426926b036a4cac41890a50fae4c7498590b31fea05cc0bb817502d63404762809901524d5c3ad8527226a3d6473488430c8e400c80f5357909621343e98835036a4cac41881ab0362418c424873f26ae401c3cf879b100a3fdc75f8e51254640cc7599329269f4d3c4205357835606c483188490e7e0484425900923fe4d5c2eb8fbf0ebe44d47fd83751ad6498a852c83b106a49ac0da932b10622134996812121fe3f448e981ab036221244258f3b0ebe1d8c3aa875b214a444c2f786130bce415c26386ef0dea3804803879d0f363fdc7268e5101824c9a700c83b265a048487f884b106a3f448e981b1035649ac79d875f0ec61d543ad90a52226415c37784cb098e21343098dc1036a4cac41888490e7e47fc7008fbf1faa4ca474888411eba3b661f890209d23210c0da82c906ea4cec04c80a924c635ac6b3821702ea46f2931ce4b233e369e6aa8ff6a227210c41a81b5109a418c424873f263a4c2c8598ff502e605d40b58d011d8a02a49ab90070f3e20347fb878b269a400c8de5357908620d49958831109a212439f90090bae4d5c4208ecf083e407c7f48ffb269a1e2c7cc8fd51d664ca42ac50a590921cfc9a4883b106a49ac0da932b10623864996812121fe3f448e98c93109a43846578cbd21b23b9c8ac8cfb035606c483190a515e629bc50f8aa116da212c8898f3b2022415c4218be10ec612f426384cb0dde1bd42668c8113ba369c72689f50bae498c803879b1fee3afc72880b9018202d4759932907e226ac8f58a590ab240842d88f5b10822cd48598ff5124e4c0c6808e90a4c7210c424873f269220d49958831109a47fc8428fbf1faa4ca41f891dd2042210436b826b0db6498c76c524da042374c2ac526b909a20ec41a932d024243fc7e891d320c6212439f884b10721f5c8898f3b2022415c3ad84bd098e1bbc37a8da70bae405c6e0926b0f3a1e6c4068e4d1ca21e2c2d88dab242213e46eb8dcb1b9e13f48f58559249a03046c78488a4d74cb4424883b024243fc4258839109a1f5c8088f3b0eb6415c25e90171b821bd441a91131fa2474c39f86ef1b4e175c26584c70ec6210c0d581b120c647348ff8fbf1c0249ac4188f6901463fe40398f2aa4d720e441a873f268e49ac9a9932a9c03212439f91ff1f7e4cb441d812121fe415c42586f50dde12f48898843109a20d47e891d3035606c483191cd20ca1e2c7008dab1bce400c72684f906ea397c2818359068e0d3c1a992671c961a84054866d01aa036c6978ce700d2213a935c84310721cfc41d81211faa4d1c28e92111ba216c46ec85591eba47746d2884104d63b6427c926b0a09405e4268f9b241e37547684fd19076212439f812110963f44119903b0456229c41b8839239e175c83190170f2a4bc498d8f4f226a1e443ee876f1b56) (ReplayFast.packedGroup 6 0x3b149958d43013220c48cf8e4b1fee361c7cc90071a9e35647278eb3262a035c6bb8d7f1eb633a42ac81490a3a05347288fd524ae1e2c735804f1ff6198c78d502d906a20ec81688a71d1a20ec0d68f6e9d1b4d448168e8d107608ac41c82332076229c6db8849106e175c42587970f2a20ec7cb92f51062347c83087dd0fbe38143da87a5201643dc2d291cf0242044c97b4d1f90764bd441888330226027c8e78fab1d5e14a40c0912f200a3d6c20f8d651a3e03547c488409b6f212c816883b046620dc453811f1b6d3a3641d88a71d1a06b47b74e8d90963e5c41d8233114e20dc8f8883b1096047c6dbd1cf2643169442485d70e7e4c6c700502d906a4d4481693211b6e3a3277ac32d1c9536de424884d1076212c7cb8db7233620dc91788390f2a48c477a81ad0256412c7b792fd1d0536de4258797246220ec4268ef50fda36dc6a2809925861d840d6812b209607cc3b181a0a58720e49618f9b235604ac82552c3a1ee3994725832d221136de918812b1f513a369a8884b1f2e3a32990d02d10962124419809f264204ac7d553219066212c9a88f97066e210c3af91f09f2f3e5c37c88331f4b0cdc421502d9076213477a93511092212c8168f971f4a466c41b879f0bae4c843ca87970e7e48046db9060a6433e5c8f84fa5a05a3e5c41d884d1dea21244258e8d24621e543cb87ed1f4a20dc2eb932121223d3c08f873f0f0e38027d2c83b109a3bd44258229107234bc3af87551086405c87b8333065a3e92697c1b9208d3a3641d884d10924cbc41b879f0bae1cfc8045321909a1f4c990502d9076213477a8849109620cc04f902d1d1a1e547578f2b1a5e20dc3cf85d721221db47ea8f4f0b5e47da697d02d1066027c425884910763a347579231022644f40dc92a1860e4272795c7d70fa63a0c41c4e8d8226213477a884910960ce4197908f233a1f543e988370f3e175c98a90091f7e1cec39980db1e9e3a347509202a05b20cc425875f066e210a748c75f10854ce604f883b1f5604d475787951bda20c4089884d1dea20e48d591fd1e5a067499c88370bae3a426f6c06f234d4cb67598e6d1ef94a167398bbf17b2464c9388bbb17aa4a1298ad31510914d4641d811f26a24cb441d81ad23a54cb69a8883b265a2134453883b035a3dba996c84b10924cb49a88ded205a1d8441d8f2b114e08ac1e78839245e1bdc421811f1ede4a841b8884120061cf489c4f2b90763bd4996884b10924d446f6902d0ec220d43cb87952462047c7958ea3015202640518831088234bc3f786f70dde210c961879f0f361e7441b822924d620e2961c831210a3d8c7ea92c32222210481083f107da375c1f38e4d0b021c0c2cd9198a2230b249994d2f90961d84830922f0fa620e441a883b1dea04ac741904a9bcf40942548e651c993cae425883502563eaa816c8351066027c0958faa9bdb212439f932d10961d8441d91e9106e047c4248ded239e44e47fd836d1f7e40b446e8ffe9bdb212c996883b0ec247a441b8849114e21343cf85d720114cd63958d8f8f4640226e1cfff11ba47fa71dc06900da213a6d4c84b0fae3cea9a8d32d109220ec42585970ec21cfc9a887911b5220dc2eb8e3b1b8536a6996884926a248c441a8ee31b52363c99a4ee38a424bbc7714d8f9076047c425873f0ec2165c3c8883b23a647346c783dd0fde20d43ca92310e7e1d842cb930b25ea38ec0c287b91bd9363e2cb884b0ec2363c8304d899b1246e26c7c83524624c2c97a818510623ea42208ea3013e16042f991f2a66b20ec4198113013e474c0c78fe0a6a336a4424873f265a20ec08f91d3239a4d4441b85d720121e7c1ee884ca6a3212c3b08f3b07ba21343eb8839106a06d40bc90b29b53212439f884b265a1d842cb883b1b524d4441b85d70f22370c71dc79525ea4bc4418910d0a4211042c04dc3906a20cc089809f1fc2064c7d55351907621244258da9106a1e54918873f0ec2165c8ce8229046a08cc41c884d20c21e44794876d1faa3d8480b92f523fa4d440dd8ea7106536a6424873f10961d842cb883b23d220dc2eb8fff20123efc3cf87a3109a229c81d822b107236a48f887dd1b863ce47a785531cd219a442087890d0a441c1648842a3d3212c8ce8f3aa44b030c725530590663a8c05191c9088220c2852cf61214a3942702c8371e9e21248fb92030b52169c7268e511c0a365e39992009f9f43dc9074da59f7e0c448a492009d2320dc41c884d0fae1e7c84891fd221a47da6e1c8490bae40242ad87a31e714c567b688d923fd49363ac87691ca1386e6ea91f6a4d743dc7b0920ea2931d1442050ff9dea2132996c83b265a048487f81ad239e474c453884d1dea212442588350256452493592310f2a1e5c70d904aa3f7121c85e8e4a9c37212470d8837109a4bf47414e1b909a20dc3cf88390fae16ac8488f631f3647f470d910d23f549ae41d884921fe4cb439f8121035a473c8e988a7109a452441b879f0bae40228a4c8350256213477a884b233a08a48a4883924d648c43ca8797210206ec8da91fd097a43dc8cd879d0ec63f748268fd4a4d7212c82b8f3b202212f43ad9016a6334c644254fd19ca203547ad913aa1ff212439f883b265a0484425883521fe3f448e991cd20c649ac41b85d71c024c6c926931507ba2132926c8492012)) (q (ReplayFast.packedGroup 6 0x44bc7ad80d51f7e3ffc96792631d5d41ee0d688490e7e06c483181ab271e48c483d8fff1f7e036c06a8f5b225e38bc94b88e3228e210c420807720064d6a9ccd3990bc221229cfc51d10614e7679392c323694e669cc884b10921d6c04f9339035a418c8a782230e7e17748688eb91e4e4b840ef80dd1eb64d3c2ac539b9d2620c29ccc8492462415a9cbcb8f04de2e427d1c1391f454e562e0932d1bb533de7f08cf7238149260588ff6a0f748c489d8f5b01aa3efc7ff514fa67206b48a75391966a082c59952e7825e0e4c973514fa29e1cfc424539381563ea287ac077083643d49c9514fa67216948a7939110960f7483d884ca1ab1d7c4218077263617542aa8ff1272541ee3af884300ee1d543ad822307ba0cdc42485e11fe24e4c89d85551ca23f5471c878b240240247d4900306261b443f680ad01360dd4420906520f643529c9c4251082106c9c9514fa67206b48a74ef19de23a1c924514fa29e1cfc424514fa67216949c8884b0eb61d548a78841084a4e542aa913b1ca238e442486d124014e569c885e110914e4e41880ab2725453e04f914f2672212c3af884300ee1d6c3aa85a527224e547f89393227615547288e3924014e569c885e11091453e99c884b0ebe210c2d29391066e453a9c9c42708363fb64188269236d453e425875f0eaa1d6c9c7914f1fda212276aceb30ab53fb6918900907ba3fb442688310f36106c89d8e50a29f2344424539190964ce411181ad264220dc424873f0362418c3af884300ee1d5404f824504aa4c7486f93912462453c97a8eaf1a5e041c41881b51ae20f747498f831daa036c06a83c919ce467c92992df009d4e4698e90df20ad4e3e3b1884aa71b0b2419b836ca673088c99c938110954e2e3c187bb21093b46768884ca7131dcc84253399096212411193391e6204cc418841b25c21d6c2f0873f246e155c98d8837269e474a9c3cf611b7b483c6dd91fc9b7336e46de8f9aa70b46ac762538390723d848fe538182563cc29bfcfbf01a94df680488e11ed94ce6111884b267204ac7985339a67221229bdd34f106d4de60dd8f26a6ef402c41b534fa1fe1d549a35339a672177404f82231096167c39f87610ec61d7c3ad87551e6237b442192e100ee20c4899855b26523d6c41b80d501ba3efc05880bf259e3ffc6f28e510fda3abc961934ea1ff40ec87f53759e9e169c8fb5339a6721d8442553399092088c8e991cf114e4ce29b9c26b10814ce604f884b263a437c82b8eaf03ee1d8c99c53718f4648029b7c54510a14db61cd816b03393f961ce8fe4a6d736e47a2535f90623a8c9af51a780e6469a9b4d10d0ab545368a68f2e9cd3149c3218e68a553049c9545347a33a08a49a353679eae035a77ac3331de9341637b8d0510854d965cf88ab17394d8e5c7827917214d86051935f82663ea2977cf5b083e4bbc06a524b84524732750d26f13ba276c2598ea09a4f277425889daa4ff29649968a569a072a247968a86a6bb1cfc4244d0585923a729accc45188e0d741ad8e4aa68f4d1c8d48fdd238f38e47284e9d9f2e0db26d8c9a9018226aa750c9c3248a3a844d4529f806e02ec06b5113808e444a69bcbcb115e2f22750c9c3248a49bc4d589db1f223a829a5c16900d206727a8c15b01ad3aa68aa83f31dc949de5c786411721445e39b863f1cd13b3642188310c8a3b32945cbcb17920a8414b884e9a6b20d40958fa8a503417c71a8f629a431cbc39c8e50a5ab29647598a569eab2e7c1418b9c99eb3a647cb91109d5b3ab44254e55a31230147389191172a2f545d18bb89d4312147504e17a2aa0fd4772511189a23f82935c55911aa154a961cfe1111a041a802d00510de4702702c4851c99347e28e85271ca23f5439787909b6f15742a987391e9d3a362ae88d70aad35fe57d8d7e9d6b3f543c852679c9606fc7934dbf90961d548ce82350466415c7cb8dbe9bcb0cc419d8e4a9cd71f743e992f2a157467411a91b4a68f46a488d4dbf80ee3f843ad84c5202d4c7698e8834a2270b2c72b53138d323e92985ce9923914c7641d811f263a20ec81681ad23a54c7641d811f26394d465e5829f17914c7697b884910964c743ca883b205a4d448e991cd0b4a42a439f930b0bae0f741b3884d26263cf2985d02d1076474c42592f71092473498e93511f2e20dc985922f26ad4c2e918930aa5e3467c06d52f790961d8441d811f1096212441d931d25ea20c43f687970f2a48c481693511f2e474c8e685a50ebe4c8442188370ec61d5439f930b1a5e453c41983dd06660da41b3832d109a392c8cf8e6501b6035c87b8ea31eb64bdc81991f31b4610dc9788de11d663e640da911303964d4c6df819b268e4b8c832878b0a8a42aa978c84d0e7e1d5497a88310fda1e5491892f10ab21ee428e92e11ca23f5481f8e6b210a1e2c6df8de50c2a13e442885030cae499a8a7d231106e34bc3ca809f06620cec7d5919f1c9604dc06e914f1eb63ad47de531d90964d447cb931d23e13c6e4d4848513554c7641d811f2639495e70f9324a63b40b498e883b07ba47326bfd18f231135de730914c9a9f20dc8cf8ff7075a392a98ec84d1076047c98e4de78966379a98ec84b26a240b441d91d30b4a06ac0d893210eaa1d6c4258f97263220e441b81b51fea3594859816b02e6212439f931d2616) (ReplayFast.packedGroup 6 0x3e047e8860720aa41e441c53f5909620a44199299066e4fd294cc223043e4a6267ec83310824fdc1648337025a01c4020826901563e547f091bf003e088c42e8cfd1a3a33bc76383e124b200529fbc831025a01c40208269015646da821c84b105213dc277883310824e3419b82c906ea22e44268761225141e66d39079208635a47fa4da79aae369a926c84b249a39443e98f3aa3af20d410f91d6a2a31ed48a853f5906601dc7f04f5f908618ec7af53f38f124c4c8af4e8fa7323a3a9f8cd191c954fbe53b8a7914de4b647d94dc99c6237247284e11a3ee38448fc4ed1909a208c7685017a02e208c42653ed835a473a7c4d19f1f12035a9f5c8211b514fa67ad80d6a7cf3e5c8334dbf9066044c6df502593ba276c693902510714f964ee8f9113b539fe62a90e319193ba64188ee9001a39fa9f1c9a9016626aa9f0cf0327594f7e8cf8ff6a7bb3d6c06a4fa384ee3e8a9e6ca890ad22a1a7e2c2191f8945a660391691dda4f329e9d3d3173d4f6e2398e4ca7b306fc76253c1a7a24c0c7c193c0a7af3d6c20f884106224f569b380d4a7a719645ce53c584324f129e8c32d06860dc2981ce4b1f060ccc1b65363a6c64c0c41853cf813a392a9e6cc571ddd370e6e18848a2034a04880905ea69f23a49a753cb973e19545ce53c99efa295a9e3d10d241d4f161148262a7873d3c8fc53c186960dba9dfd04f06dd4ef619b8fe0a777212c111821910664dec41c53b99d464b847d453b790921d143688ffea76b0cb442153b39d464b8476253b188e220ca9d7cf6523953c1641d85dd1e3d3fbe2f08feea43340ec1199218a2bf1a7c1b64eeb909a1e7438287d71ec54a163b088271faa1e546d44d8b8346362c0cc4f319ff60db2750c0d51eb644ca9c9c83502664e4a93bd2771d4143d687a8f3125094a2687a8f312511490e79890f5248545ae798916aa05b40b493b8eea9eeb40b493b8f749f6f49dc8168fb6a2c340b493b91609dfb3bf48af50e59dfa43928cad2772329491693b9244a11349dc8445157a4ee455a745d2771d153bc693b8ef0a1b749dc81690da9dff40b477f4e859d0a3c12937d27724dd3a967988ea4a2b740b493b915aa2d33cc48b45163a1ea458a7d9d02d1f653bbe87a8eeea1c743d487152419e624902776cf311dd9439e79890e6a11749dc816908aa1d349dc81690e8a75b40b452753aba05a294274bce9714d534a619b910927454e4e9c988349b17362c6948e4ea753133c7f053a7a1fe3d3c9a38836a74b177489953a3867247c27d2c69f0d323e941b653a18bbe46ac0da9055106e498e3cf906b217d400e3b0938f03314e669188848a59f401c9004fd1a07621343078607106e3d2c41c4eb58ec23ad286acf4f1d663afa8a7d13310914ce67ce8e2f252d4d5630c860723a9428e41990f7240d36fe111809f23814c8639d910e9c03167c31c5209909a1e7c90451af9082107c8d752ad9072483c46d921099ff09bc31e88409d872f2c33d8bc8a40b48147618cff109d4e169c28834a4e734dc939537b8dde3bce3ef90609d2b086481f4e8f9d4634d28d5c1c1235620e277ece971dfa29bc7478a5711322962742d2771d0a27dc4fa8e951de534de5ef8d3717c13cc66138313185143d6641938f19013a5e74b902d948a4b845235277925249dc4208429124d49de494804d124d3a3e5348e8e9de749bc7795303a60649dc42050a5a14a20e2888ce99222137b620d85210aa54236425908d1bd9340e70c8d03107137b66f69063205a1d7c421822300ee3aac87a907b0fea1d543ad91c79092178489d8555238e40226f6d02d0ebe210c11180771d5643d49c78ded1e6220c497088490eb6178439f92370aae474c98d937aa05b088c81681ad2702212a816c849205a212c83d87f10446027c7cb875f108601dc9618107255a418c3fa87550eb638049908eb9106e08a46df52ad8ebe210c03b875b271e088c7988263033a04d487f81fb255940b6816884aa5ef1e74900502d813e4e3c83d82230ebe3e5c3fa8cf5108601dc1ee8eab1fc2041c424884d099e1bbc37a873f205a06ac0d8825526424bdc41b8d71214602c48cf93551f06398c13980d504ea3d6c84a92e11f51428e99e80db10823e0c81890a2a6ab02e405a919f1a8e4d52816c84904461d7c42180771d56027c83d8f9725861fc43aa875b271e37b4798819d10624b8481685dd1d2644ca816c84923a640b487f81fd202d41ee83d873f109141ee83d8837267206b4831914f21aa212a8a7d07b106e4ce40d682232642212a83dd07b1c7e453c99c8223035a418c425875f0eb646743f68843239a3806424873f0bba3ffc8048e01228e4a1c4204e019092380404f8fbf1c723f42924c1b9249141ee83d92cf015620c499c81ad0836418c9cc914f10921cfc897931f227638bc801884310961d547288e3924021b4493150038ebe212a8a3c6d527194b3e967933920c641ec9cc822310921cfc7f88fa8a4c71b549c68840a59f41ec9cc914f109248c439f92871ffe210436a938d10861d7c425507ba672027c83d92cf1eb64e6411188490e7e498c89792e11f514b3e96780dca4c721249188fff1f7e036c967c0bf01623794421875f109541ee111914f2672027c9cc88490e7e41ec425875f0eb61d54421807725864b3c9708fa8a59f06b48318e011092))) (q (q (ReplayFast.packedGroup 6 0x3f6e7ed8e0920bd501e3a18840a80b06b409591d303fa0682a01d31b106d500686f9060a4b3496441c4e339ba63f547288e330f214ffe41c8e270fba4e0a9fed0790c5243fc8e653fb8d2e1e3a882c8390fbe44129fcc21d107149663eb86071f353b1e1a28341109d33be1f58850a073191441852eba5d640e48368838a79f02bc9e74d1da0c6167c8e751998eea396e34b878aa2a349340548099233e3e0c06b524d81aa03740588f829a2f107c8994ea1a46e3a827c4c837233e3e2499e8d171fed4e1e39e8788a50303746a893f09cf300f48a4803b1eb6154a99cc5dd2671438e8718e789d2f3a5c54053ab9d2e29fa742ce8527553e5e7cb884aa0f3045c41984f3024220ea706c6c91c194e568039394a68f43fc9a3512991a644a29ebc41b27ad4a16942884aa7171f0c9c552e98c1e4ba2941d28310913d067a08834a7d74fac4254fc59f8a20ea75dcebb10914a6694c8834a6f34e649bc537ba6f6212a977c42525dd4aa69548834a60b027c98250f1a1e220d2995d32b10694b4e9c792d2a46f177c91b4e0ba1fe382a74ace95106940168028832a4fb4b8493e4e179c2e20c296bc897106941be3af91f0a0db1f5c7cd52b797722eec95b8bb49cab181c79253ef9076167c4169226a75b1d7c34c8f5e9e0749bc77c8f03275a20dc5868db11f7246548b68ef7230a3bfc9f78b9715222e9c7848bbd15c62f6457d9193231e39548b4510f90961d7c40f9060a283380c8044fc7883e3f1a8f0d1e5114647828ebc443239143269b190c910854bae9758832a6434e6486f8f3aa40721243a285dd1ffd3cc686f90569aef35dc7e1508d8ec24232792c84d20763c926d6cad923562b6a6a8c0d51aa203729efc837036a4f7a708ce111b5a47e2904c3131ffd434e414873d1ff6450a9facffb2451410e8218834a37f46fc4194f6da00e3db2918d23127e94ade5d9936524e14bae10f92eaa1fb0d444275043a08613bc27b90fca0e720dc83591f4a1fb212c41990fd108601dc04f8833109643f44218337044e3f8287ec8290e7a1a648a152bb906e1e7c95d92b29b5f36bc87e504390820c4482153e79ec2483c90d87dd0b4e394280dcf1522d2301482ed1911e2634dc5e750679066089c833529983724762821c4ef1066410c42184f710824a6441a905d2732406c1138831015604cc7d4501ba036410c421844727ce212c27784f710824a6482e87950ed620d49cc883320e614bc1138f40a0e716642778833119e13dc41490830b02089c8398e510e564adc91490d321be34d4914907101f60dbc1ee8ec11fa217a491052b785a6450a839ce472172434c91453e78b32212c27784f71082410c421929920ba1dac41a93991066089c9f3856320e620c405581331f5141ce223851f0b013bce42586eb1de54f9e2778833044e4e6442193e7088e4e4c41853e78b32210c3b593e70a3616029f3c4ef1066089c71487952732210c2bc889d1e9237546eb8dcf0ac24f9c05581331f514f9e41c84ef1066089c2cc93990ed6210446784f709da13d44148831246e04ac81f93e723f247d47e887b520e61e448a18ffb1bd248a4428909d0822479c8e182830c8a4ada9f3c48f0922471282ec84b0ed620cc41493a324520b4c7ce51bfa37e222c7f0522986ea22e41b65299906a212c82188430ed62104414929905a63e7294cd299109620a4426904310861dac27b84ef10660dd47cb90d327463ab43ea93990f2e20e410f93a1013e48a294cd0431086210427788cf09ee4a642cc905c9d771e743658f6ca0bb212c414876b10664e8c42693eb1072087c82e8f3b23e2385437893a121be3aec05580ad106241a49f38fd11e963b0441b824b0f3e41ac9048f312566480c8a18dd10e6a3f529f3c8331072087c8598521210722742c04ebb90964fac41c8ebb1066212c9f58839043e20a479d87d323e2420c2c093e7106237b420d9320a107212c4148f3b0fa63ca479c5299909a212c3b584ef1066233c27b882927321e5c3ca85952532420c7e886290c0e415441c91d72282434c830905d0dd616048339081106237b420d87b5221e3914832906d0e0a41a483790cf015a4b5c731514189de20cc41488cf253213dc86f8ff5105220cc94c93991d5e450407d9078a107212c4148833109a4a643cb876b21061f4c3ea87d710724e8475792810156111c41852818f2a4e64757904b015620c429785810256106c8875083909620a4419884d25321e543cb93990ed6434c83086eb21063d8c94087b50f3a1e7c72688371fe240fc9c38838a10720cc94a9069015a470479391ab27423e6c25a8838a7eb412c44091d8a08716648215069869e41a2959d2b3106d41a61a392951cbe392a837c833043e41ba9fbc8390fae47f2821c835208613dc277883310824e3419b82c906ea22e442688cf109620a494c93f720d220c420d914ea0d341a441953f789de20cc420884b09ee4e3419b82c906ea22e44268829119e4fdc9fa86290c1e181c83c8837107202b484153f59172213442587611e524fd439a8fd51ca249343e99150a7eb212c75a87910f2a3cec67ec80520114fde277883310824fdc42584f7271a0cdc16483751172213482188cf09da13d44148e6119fa4fd475180ad083641e4314876122a61cfc3bc855f1cb614d48e28439233141e641992991d82) (ReplayFast.packedGroup 6 0x1e2c89d85551c7a1d6c88d5005909a40141ee883aa493492441b4d51906a089c7d45005a97a21242ee873f1ffe4e6441a85dd044e4e4c9dc88311d2644caa5ec115109620e442694bd07ba212439f83131d4620ec2cf85dd1e0a3b042648601106e035406d8049017e02c445c8841213a3e7c1ba8843257e20d403b9381044e05748028fe11aa2346406e54bd909a0f74424873f1d4620ec2ee8fff273220d41138d34a3671f5c401539790862f8494592889aeb2f84783933119f6210c9ac8d749df33be49cb537190921cc49b851dfa3be23148d95281a6764a22a56c8490ba652b26b7d1bd020e407c6b78ecf04e600ec94054bba35641549fb54b99f06036aa5bc73d288d52d682a884c9f67068c1018106a4872f24944538390721f5c3ca93829aeb35d49218e4ea8ff51fc7d954b3905e21226f2ca9129062bea8fdc9a91356030c8fd4d779aee478a9c0c2272701346668c8de4a9633cb40cf525d8c3a3b7c92e861ea95f40f43038ff7038620e2a56c79f26f952ae01a80b901b947ee4d489ab1e364f8c8fd54a99dee3a047d9944123153bee9cb8ef91df627dca53cd27232952968c89468a9473bdc7d954a19d024f82808c7dd2021527e7a79072a9271f5482b4d7597c2210c6ba93512662524aa4ed175290d3e867d0883aa937210c1ce8277203d3e864108fa0a93309dc8db4f19997e3c62a4bce71292b51dc5d49490a9274a2467d54919ce62efc864901b97b2406a957c837255e3932a47c23d109d406e72e901aa91b45fca3a548b9d0249c2a44d16d290f4614a36548595124b8c543545b90822ecc863945a9aff51dc7848e7128f235faa2dcbbd28b543f61aa90fca8b320ec425882920863c7a87ad0f51ce650245df9458a9073c24a3c5481a2da4624a3dd1851ce251b4a3d547fa32a3bdaa3ece7128ed51eea3b9288a59b4b344ed52359e023c24a3c8afb231e45d48c2946d251251dc7388f03a312461c599918b1c32510692390eaa71321349c187a927114f867398bbf21922f4c82e8bcf28d245fc776947518ae439c62a90e2a56f3d3c2af50e39926438a864d0c9256d4e5e9cb93e09b5b36b49cb90c928823c0a8b4d44122d143d6864944121e9490ea209242a05b36b49cb902c9eeb36b49cb8f749f6f4e5c7db5161a72e458286dd39721b53bde9cb8ef69cdf43247375271a19249c2752d4411d49456e6d6939722b539ce8648e72a4835104920508ba72e422a874cdad272e43a28bed0c922f943ae6d690eaa1cb43946d69234a46736b48729232a8f336b45715477a1922e52a3ad44118053a5e74b8a989d0b3a1453354739d2e2a6aa38cdad15cd51be6d68aeaa8db43245cb546ba1922e62a34d4411809519ea208c06a8cb3a14532546399264c32a30cb9f0cbe2e72a26cbbd174651665ec9458a59b2774966944ca8bf2124899873f092a3ffa88cc099223150d6296851f1ca13d9e7b3884aa51351045d68ba917862f5c8c98e5d22d24a2460294092869517641a809f1d89484e81e92129d4f06d47534fb19f62376a9e4d3c914b1516e5d194599772406ea20901aa0ff3fec7cb836ca75720ec0d691d2a0372f5480d4efd906611248f95363a0ee427483a5077869641da83dc7f520f53a7e74f8836a1cb3a5c872936310723bf49e68aa0a6c73a5c70c90e49d2f3a1474b8a6526c620dc9d592d914dd4d8e7428e97213e29926d6cdad10694326864884126c641fc42150e595324392a2bce2b1c4a3d3c74651a59092209c3ca91a4a047408c41d5455858a0b3c4274e859d0a4e5e5109079143d41fe83f93971061514e73290f6a6034c044185451952a2a5c5448a770aee4b54530506d9072184c836544f90961f7483051bf866e46faa26c4b71071512e70c8a90a6cb2eb45e08bc317664d945d34e7f9dda439c62b8e7ea5e71f7c3ea92f2a28720ac8a154499d463ea2a23c6990ebe1e228a6d14d109950fe41a81b5287d511641a82212101510e11091ab210151066008ffb17fd50fe10e908099f343fc8ce8f629a97352c8cf80d69a8f43146a38cf89c7738ec8de543da5c23ea2a1dc833066e40da6c3c83717962f249a882970542393c8628d86a06f20cc11090369b13362480f4e3fa3e238fc82b54399096415c4728f3aa12f045484b4ea18a423a82a1bc5dd1d4150d65d19191177e2f4a7f6cf971ff648a2925d24b1075345606a8d1501ad49e674c844124f23fb2a19c22923a544b6411912ca24b08a41159125106d4dfe83c84991eb64dfaa18c78f285f391472191fc9c8f391c90d542d862246827bec8371bb641047be855aa85741e408f8f1ea8371274a0d537da6fa2122a14c44323e5363e42487331b1d4fc639f9008a34f469c4214d6b9ad6355c9f84f6da01216e42ad52dda0f2418c96e4fbf81b63fdc7df8f6ca54b4a944205427847640ec41b861b109950962dc8836a847044c7914fd1848e418c7e88ec0a8434fcc42053b19d3201dc9d891c8a83f174c3d292009c0b0c4c08a836c9c1f03047078e05106d3e1e2e98f86a83b0c347314fd386e20db4186904e9aab35547e9541b9f7e036aa0cc5950bba3b02a0bc8a123b150562778638a827012406c541190961d8479d530d909a3b9c870930ca7db4fb441d50fba1f63932a07c6ef214550366f18850a8173ccc8598d71244550265da93651765)) (q (ReplayFast.packedGroup 6 0x515c7ad8e5d2401515e2eb884d107652cc8978e8d28ae3a0c7a78fd521fe1f4c84854bda73220ec41a915d044e027c7d492e1022652f4753831321f244f47ad912f1d053a9e41d915d022652cc41a9399044e027c7d48f27272620c4753884b20f61e5c3ca94bd107221349708d350e7e36ac7498e33263a48046df8e830f3a43dc85554bd906a089c9cc939310623a4c46c915d273220d47538839044e213441d809f1f524b849c988311a6a044ca5994bd10961e5483d87d71c663a0c87f913d06ce0c44952939c9c674b84a5994bd20c61564854876d1c66471467a922ea2bb20ec1ee883b22ba212ca598835022641ec426879f0bc24e6411393931062106ca1391d32756418c96254278f2a43fc97e8f4f230a509c9185185a356078474f4d978f36365a8aec83b07ba1cfc9cc8835044e20ec41b93931062106c58685e116da2bcc872884b0f2a3a9c04f8b331f5634d491c92e1026a29bc779917d225e340c93f8aa11d063a5ca32916714f651bc54a8b0322ca3eeca38916f15fe45747dc946b22da4614a368bad22e243fc41a873f0bc2089c04f8fab1fe216442d193991a6a4e4c418841b25c2155c09a884d1d4e20e43eb94b3022641ec95494bd219e43fc3cb8795109a20c420d94b321b2210c5ef929b256a374c6ca8ed11faa39b476190b120be393c91f86990d2a4b246578c53176a2e9c5e08bbd197a2f5c8028bd328c64644a349169188a4a9c3838ceea19f21349cc88351d4e20e43eb8227013e01dc19b939c9de7165c6f652c58e7e4b1485453e18b5239328c9d19328cd39c68ae946aa5771f543e992ba9e1345b48c2946d1e023c24a3c8afb231e462473894771752439491c917d175a45c491a93e119f63a046458c8923161ddc8759485248d362e03b8199073a362a80dcbb920353aa67548830a5cf0e749734d37a6a24a22885c5d92966442c80452bba0d64aec72851578c1e18e27f7c73f1fdd3a1ea519246a11342247439156a51b4a34a354e5d862643e2783cf071cba34dc5eb528190862f849404ed99db220c278dcf1b1c9a26a424389aa9eff3dfc41d4e7f9522520a8bfcfd52039417673990c9177e2f545e7905d22fe51a4a3a8e7e9eff173c7bf543b8e7e402a833cd5b1f294cc69988e6125b5465e7fd87889bfb43fc8e95427a5c204ac74654bda97a20dc42494270f3e37f42f094b30e7e125c90052f7a47a48d2a5ec84b297a37f441a88490bc2509ca598ea30e7e4bdc08c908d232e419c8f85197909652f48cb859f20c637f441a8223284e52cc08c91d30452423442485e10e7e4bdc751939922564e4ca1d883110863bcc86752f790921b2c97b4ef3907252cc7795197909637f442485e1284e52cc41a94bd04463a8c8cb86cb215e044c84690a90e7e4024402908f20cf3e5c2679067206e47028cbcdfd1d4620d4a5e8223109621242f094b30e7e21247ff8ff11f55509ea5e83dd10993a0e111811323a53f7e0da9394a51b45bc8ae50af906a4e643df8ff11f51470642188310dd6433a8e3c75b0eaa471a734c7951cd13d060958f40a97b2124a598dfd1076176c41a8ea3044e1cfc2cf8ff11e0a124c7ff93991f5137f66fe8848a9534654a544f77906a04ac0ae8f76a7531d5c3b38e50a773437c79d4dfda966212c41a8dfd022642349dc93a9099e47c29d4d3b91bfa044c4258835296642349d4821f1d4652f498e90df211e3e5c8e0820703fe3c9c76290af23a552f69dc94bd251a17749dc94bd29663f7c3cf873f20113f7e41a8dfd29664ea410f81b528ba4ee408981b50bba1cfc8078fff1d7e053c7ef53b99bfa044c4258835297a52cc84693a9043e3a8c9cc87951d5e3eac75393b9106e175c74194270c1e474c831815721521cfc3b691969d0720dc97e8e829bfb52cc41d85dd1bfa13242cf8f1e9bfb04546fe528d906e17743cf94b30e7e40227a6ce511e9a4a326fec83b0b3e37f441d85dd297a52cc9d48835043e3a8c7c08ec1106e509c82a945d1f7e4ecc05880bf213a4704073924d1eb6056439f85529bfb20ec2cf94bd29664ea441a93991d4e20dc41d85dd1f0136ae41a93931062044c7498d2f225e3e0c89e91d29b7f358c6b88dbea92b43ac8c4918b1ce23a04a4a53a9909220e4a5e884b0fae3a8c9d48daf24b6044c1128dab1f2e37f426791111fc201dc03783dd108620c4a1c86eb27321e547d58e4d106a3c9c9708e650f3a46ac8428f6327ee4bac7cd8fd50e06367c6eb941d25ca19148e1525b907617742cf8fa0a753212441c94bd10961f5c75186190c0e20ec089822523a636ac7cb93a900ee06044218fab287152f6a5e8848a37f1e4498f926b2276390c71b85271ca152f642694bd07ba20ea6d5c84b20ae418483d8834a97b2134a5994bd07ba212c2cf873f022a17747518ec11e3e13246d58f9d0ebe210c03b91be9b5713246e081151ff636ac27d84ff0a02496c92f8dff1bf20c4c91692291bea4c4c36b4dff906a087c7ff9201273237fc7478ea7284a48aa734c73b0ece39a2921cbdf1ac2490a7efc3130bba06d49d98fdf22653a9e10f8ea6a84b509498f526da4da1872802d1931e2a34dc5e954bd909a52f41ee883aa97b20e4a5e900510960c4c4268ea30b3e0f7408a88491e0a1cfc2ee8ec10c0220dc06a8f5b1c7a3fec914832f066a467ca0d4e3d8f12) (ReplayFast.packedGroup 6 0x3fec7d48fd50136213483893631e6e4ae2a1bcf411a5250da9d4c51d275150de41a9237013e3ea27a0c84b104e34a49c988311e8220d404f8fa925c2045442593bd286e20ec8148eb9263a423489a9063030243fc86f8ffb0e7e4f5c93588371a5e44f4950939ca86f34a49c988311e8220d404f8fa925c204542ee94371a2e3e1291bd2e1025604cc91b8830a67f3fec71e4d299a524e644258827267e4c8441a93bd2052418c41d81190bc21cfc8a35321a71e212c990931ca67f212c4138d29277a4cfc2cc93f30bbe51648218f210c7243fc0c88262a7e74cfc41a809f022a4fcc420942d212e0c4441885dd1d414fce9cc933f022a212c694938f104e16649de873d27e61774800533f9096209c9cc85dd267e167c39f914702323c8a8a3c84b104e4a1c42091471ffd4cfe69485dd1096209c9c79399277a045499f859f0e7e3e748a98fff267a0c4ca10533f9096209c08a93991a52177441a809f267e4e3c9de909702562104762937d1fc61cf48008d1b200e1b3406a93f31f4a3cfc7ad8045006a418c86688311af6210c837863b23624e8c7029007022a20d404f939910964ef49d191f126423cec1b98cf71c2a20146988d231aae213c707884d276e0e8c8f082d71d1203126bdc835235635ec9c793bd066e362c03b8e0506e635cc08381a325863ecc1628d231a024964990884f1a5a4532989d2e10aa54e369018840a28f0c4c4258827277a451c421875f0f1241fc8f854599076177ca2c4d299a52212c4139399277a045439f85e11ffe4a1c1898841271a210c68e884b0ebe04549de878920fe47c2694d3bd022a347439f884b104e045441a8d29211a4e643c4879126264cf4a3c8840a67b3fec08a8835013e212c9de933d285a0c449c6883120fe0db44218e69211e0cbc19a8e43233e4ddaa3cc115109620d484693bd27e60c4c9018dc31d7251e441b5313906a425c420873d1096209c08a8d29211a027c3c494b71ff64c4c42180771add34a608a8835013e212c4139399277a20ec39f859f0bba3ffc18980d51a5220dca3688391e22210c9c683371eee21048af91429e233d6c2cf811510964ef441a8f9f0ebe21043c4803d212e41fc78888309eef3d6c08a8835013e4ef49c6833700ee21048af81071eee38f2694c115106a027c39f884b104e4e6441d85dd1ffe0c4c06a8f5b267e167c9de8d29017e02c471e909d1ff60db2694d3991096209c41a809f1a52425c4208115296e210ca5590d300ee35baa55c843106a027c08a94ab212e04ac03b819b1d8a06640838d6f1a0234ac0dc81af058a515486280e129713c5e78b94b321b143ee54a94729e4b2984742522590961f7c8ed50d7a1ae20d29bac83726ea39429f1c9a913564f8c9124d5d9aae3574792527398aa49cc8734e0b9c1643ea739ce73219147868f08f2f1a4a523aa37c59f1e0951b62e98e82a8d729bc5488f011d4e4f24a5154699faa1f4c84254678e7e2122958cd212561484e11492129e2346fc8475273a91a49cc788516790921cec3ca8dc29e1f08ac1315475a89e39428b1d31f10614d66725935925013a9675291629ddf3a947775241a4823bba788cf1128e951cea398f0e9d2f3a5c8b35477a8e6459a742ce8514f93bfe7428a7aa8cb519453d4ef79dee3bfa8add15b28ed46068c094769e2b3c54a334f139e2651a273bce7728d539d673a946c9e1f3c3ca375167a2ce51ba786cf0d28e145968b29470a577176495d5339a67221227efc2291fbd3d367a688489c1b383442454afa95e20da9a7c75b269d412683c90489d073a0c41d4f879f0e20ea67cc23319f1507ea0f8848a833506441d51998e5a46629fad07927e94ffe71193fea7373e5c19e53b79ff60b529dcd4b3277147868f0884ca59f52cc9674d2f9a5e20d2885cf8325e141be42586f720dd4ef69de910b1096167c41a93b7013e4e6ca5e94b310921cfc2ee8f052012489ca118fff099a0c4c9bf91f120ae34a406a8809109a48a47fd8e3d02ba4e029dec835044e027c08a93bd10864e6c88594bd2966212c3af943923e2167ca5988490e7e17748048ec11ffe2024189884d1fda3e72753ca8902e22a1a741c6011d8151364208bb51eaa513273fcafb14ee39fa9dbd3b7106e442ca5985d1297a212439f8fff093a4e6c88594b31092167c7825133a0c63fc276bd0df1dad437639c85270aa551763a19446a8af31148348c46a76f52cc88588490bbe52f49db8841109620d4113873f0b3e3fc47ff831328ae20e40da945ca8af442c2cf939b297a52cc7918fa1109a34a4a2b922910863fec73dc75f1f394e6e41a910b04ae52cc425908d10920f7442694bd0bba167c854873f2012201479d510ba97a20d411394b31076442c089884b263a42349dc510b907652f441a82272966044c1ee884d1092212c2f0873f211a442c804883728f2474c83190a9100a3ceaa3cc84b233a3cea9b2cbc126ca2ed2785cf0b28f152f6a5e8848a44705cc911515d87d647aaa5ed399297a45729dec077277952f641a94bd2735417682e8e7b21b9354665e9158a2bb45749cc8f41106a027c6a885dd25c244ca7a0c835044e3d0272ed2e10256155aa2bc337059248a2a5ec835044e04cc0558fa8a2bb20ec1ee883522ba089c9cc809f1f524b8469a94bd106e212c3ca884d0f3e175c41d94b30e7e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a84a544efb9066229c426884b049652cc121931d21be20dc1148839221e2f844218d27166636c45868cbd13864d0c5b68245049243fc4fa8849195e1e543cb883515e6314ca3192c720c24dec77d90ab1f36483c80b904b1e4e37543b685670152028c8809085154239a47049081026a51ac7264efb9f2e314c5998b0d21ca48e48be88371b62491441c8efb13ea20cc69391951dee3a1442690f70986129c260879d1dd64a9c7b190851c0e1db43b98fd5173e4b54a4294a3152a43ec53c8b0315223eec786916f15fe39c47dc8bab22da45c4a4393651e0e4c5c4208bb31bb236b49c48aa0a62f0c4498b52c7a1fe212c98e90df045220d441c884d0eaa469c9a790171da220c487b84a109564b1c3ce913f1ec6421439f92e51c0e1e143c391df0ab20c44024944503be035a9a1d3432732229c42690ff0486092ca5988490f3e212c84890df233a4c742ec928f1e3a469436792baa7e321242eb93f0a123229c4268849296643fc8488f3b0f06175c8965343a73243fc45394b3106620dc114883910964cbc424919d20221bd479d875b202e43dc9c5d38b268534de4218be11a6d51ae754946a9f6f270c6d88fb6a8d749bc77c90891dee3a14a3b8b031f7645bc73890e5247245f48b08a79152e459457f8fb922da521c5d6917126ca29bca35923529064d4457d93c9231e3edca4a532393ba4c8c4ed54bd9076047c1ee8fc4a7b320d404c93d8a8e3418c0d69328a91f1e5c37a91f09a4b1e5c37a90569b8f1fb43aa8dc69e5f406c67d50c99b4e4462815cf5d205543662ee88489c770d046b383451c75445e3ca9116a97317744244d2b8dee1d9c8f850d3843a4caaa49c6ef292552ae418851f1db1427608880b501ad3dde69d8e692501529e9228ef914c229dc5488f011c32528ca5388389bcb45b48ba8b33231e38646f2501b97562e8c5e0901aa8f751949228ef914c229dc54b947316063eec7868aff1f7245cc738948315f6463c8ba937328f5395e022811d035e01b41678e569e23210c19982c904ca407a6b7c89b033d4dde5df8bbd28122e8aa57c837016252ba847d07906e539a67d79457109951e62ee8848a29b3f4c7758370a693047c88383711ad23e0a9c5c84927164d22696c31105924d9a680c83b044206b48e84fb3a356412aa3fd26f1df23bfc54a916514c229dc548948316023ee48bd8b0b15fa43ac6d8947e9f8f3a8c0518fc7106152a659a94a8a58741e404c92c29c230ddc4438370a3f337c46f788490e8a525a6d9cdb31bee37c48fc8e111b6a47ca6d9cdb31b7647caa4bc8491eba4aaa6d2cda510913cc69cc8f30a30f3a048c39496a5873e0c9df4d739bc638d493653db88d64f6a6c5c59f211a37a48545157904a455a9d7d3af106552a69228ef91dfe2a548b28aff1f7245b4a438a6114ee2a44a418afb231e4624a3e8ba91d2e2c0c7dd916f1ce243948c1917d175a45c49b28f07289a524481294a8a81f37bca0753afa1ee4ebaa0bd4171f51354e30388210c71379e6f389daa3733e5c1bb91b91aa6359c9e74f238b3e3c8a744c8631e4d47863b29386a3bb0aa41558374a6e746247818b35294e528a8ebc8330dee475a8ddc84306ea359c8de91bb1d3240849b991dca35b1d6c8d652439a7635049a2832d248535fe3af876125022a846bf4e0f843a40fa887d10f1095348e05191d89a63346c8ec4e158132413a9d6c8430dee4eb2887c6f7221d386e6e78e1aa19740f4827884d0c1e41543038da721963fd29b5c83110663d64726936b23e54d9e84c804926cd33de7fd82c9280e1e2a6ecd1ab1b9a37649959020a18701cc8614e059ff61e2a9d1c425227535ee2208471203140ae420902b23bd433641c90f71c9a1f7c9074fa590963d04419882b20dd5086458945506aa0dca7bdcf411066176c7bd4ea186de0d547505365975a4d9299ec8390c0e20e44258f411066208498c87d7242a12f4907546d905251b2791c82b1e3d469e9c787610ebe469a884d1091e25437686e851d25613a86a2a884f06a20dba9d8c073106213bc9d850979076086498e521f9fea226c90f4f2189de512490352f7a2fa4bda79ac3911e694e3618983112719410e7ad849b01a951fea3f9246a7e72f4c92394a521d63bbc8c58c571d024fcc8b55459835a3dc29c3c699270d3df654894a314f1484e41b92131ef95266418813129314c463d19310a7e752347398bcea28f437c8304e879dca0fa48aa518da31e463458690eb213e3a1a89ec58f22794c8633f8e50a73b099c7bc52a18b2644f63018ec09d734a9ca485293988a4a4c62352b99eb64542947d28f10913cde81e824b1d814cd699a8848a6c7418c3c451dfa3be21027a0cf41109145fe40f917ea82320aca08507190423dfa97cc74322613a0e2e78e82a7274e4c42654ad904a52b2846c82d1f3940a64168fe2a5ef39c497b5273a2b242ea73dce7b10853c5e83194b69e8320d41138f40a8c7518c78b530da61a3c5a85dd0bb1e2d3b9e7738f169e273fec8a253e7a7ce20e2891c76d0ee6448a93ad2751e263bb462b927321c54ef616493bd108550de7fd9142a7271f5c3038f62a77b3fec73d4d298eae513a73dc8291cf53d7e42186f71ebd3d067a08d2910964ef441a9393106250dc41d90290232418c0d685e10836209c39f90dd211a4be47f887912276) (ReplayFast.packedGroup 6 0x45c45d48f7726ee4544a2b8e81231643ac9238fb715122a1ca30816302de3fe401c8033252602d49cb545797c24ddc5ec91931e0e20e442688431ce652445ea8c45188e515c95394a506b202a42538eef01b6405c62b8ce721fe45ac8e9948d035606c49458bcea18722449dc876115424e3c4e18b6d10862bcc87288351c323a5c58190c3280a29bc8c68b0d106e51947dd8db11bb22a548bb9245294e06ac0d8916522fa3be4a418aff14c22bec7dc8a77231e45cc6f293731ce2521ca3e9365175a2ea48b8937728c2456c4ee89db26464e4425480ed20624a9ca3554619c2e3aa4a1194611c99456e5b68af31c323a5c581918d161a3eec5379465152a459457f8fb922e639c4872917722fa270c41b8db1248a3be45308a771bca521c5d6917117524d9441a81b522b643a472f8eb8a2b72db45798e191d2e2c0c9378ef91e4a2a548b28aff22f2298484494a314f22a44a418afb22f645cc73890e522ee45f444889c3106a29bc8c68e7f106e2c348ba8f031b623764a43915b21d206ac0d89365175a2ea48b89491188a311c9a2836506a602a406d8d471e4d430e41a90c3040a4caa701c313104e0f744268f41106641bc42188351c064a1c75d86cf254a21047b488271e8220cc837884307ba2134809889119fa4d0c94794230ec24e3c9438841059220d48e381ad216e3aac0d0904d0fe21f5c9d88ef1107141360d68833216e068441a8e5f2926415c7cb8375209a4e847788d6903fa08142778ec522ae4322826c839094e16c48269210a687209c426928f28461d6c7a0883320c64d0c41c87d7094e16c480b92591bf933f6413889107ba213479d87d7107233f483191ba99fb1cfc67e90a8a74320d441990a11de24e84a0a8ec50152432a9a1c82720c646ee8c6859f286620da778d3ab292a07cc8254e0387ba21344138e0310824df4778938f29593bc61ee884d1c06210439e912d106e209c9be90311e8220cc77886f5251e52b47a08833104e0f7442694931eba224418994230eb61cf441a8f411066209c1ee884d29264bbc8dd82550b3e469c89d8831216e3d6428e92fd1db146ee41991bb2686091496351bba3a64eac831913a9c073d044198ef10dea3e5c41a8891104e0f74426928f0626524c8378843059250b47b4918d106e1cfc8048e031eb23934a56938f28460fc428e91bb22a24ae4024912f1d1a453c9a791d2a95b209c9dc8f3b263a20142cf90a8a38b00dc05c80d69de320d44e18caf07ba32f4a31889118a6209c426928f1e8220cca49901320de210c57990e513ea47c482b93190ec21d6ca1190df10722cd455092d5263a386412a824b1d2e469c58188311c2e460c7788ef914c23c9454a916515fe45e48b78e6f238a277484494a314f22a44a418afb22f645b473b94ad10822ed48c6923d106e2c346d881b5231e422c859918921d6058473a918b230233c439f900899e320dc42190071c06201c6ed8ff71eb2311c67880b52066444c9cb54ad906a09548d388311e823f9c315824b0eb64e3c4198827295a1cf4818937d106e3d6480381b523e640cc6ed927d1d563b528e2d1c5108252b439e86cd20624c9441b51c59072463441b81b51fea03cc8a892b90e7e01242cf913aa8c337d48189461254e2ed480d53f39d4e4d449f952a58d9e524c7264dbfa0fe47c2719d0791e8220cc2778e93a71a0352879c83521e63a4c98f855b10624b84110883501463eaa749c83521e61e54413931b0a663f548545417906a4c7c2ad883125c2505a691c83528d24c7c2ad91f710624b848d58d22a0f71e7c3ca9399104e41ec6d594698a6651a47a74dab906a4e6498f855b10624b8405182211f5141ee2dd86130ab620e49708e94a1e708848794f43a09e392c1dd8f42a59b4b349918832a1f31d543ed9060a70301bc039883320de210aa11c7550eb639427becfb922f62c3457d909f1efa520aa05ca7915214b267839377107221045da944d20364464964940aa92b20ec8e7934323a54636424879f27e150cea19883a9cff3bdc73f918ca82f028ca0b53c98f2a1d6c79d4f1d906e06d46a7546ba6ee2ed470c8e9724662c0c8c1917d247a2104a35901b294641f48ca89dd01e2276a884c36f1ea644228efd0771c9549ae2ac88cb0ab5471e424873f0836471a68fc11f0f121e447fd876d27ae347c9355087906a02748434dd9907608a488a889123a53c8e791883a9c0f474444893aa9ec70eec41c4eeba9523e3a9d1c743274551ae9bb949120363a048c590eb248e2a24543816f02c641f2723ce471f354206414884aa1a720d40da90d29f0b40047c253bf81a24efa704ce8121d2349c59a54a98bbe21229bac829109538364208e0d26d54efe054809901a64efa9cac79d0d9248026f3cde713b93f3e2ca879f106e1e543cb879d0f363f3c9cc943f106e20d441487b90f6a1e549cc93951c1d3f3e7a088331072181c7b087d71f9d4e56970855b106e06d47a5813527294fa66b48d6306e546167519378a5fb3a642208198a14f399488c4efba686229c426824b16da092487f82432966212c65e931d21be3bec62990a725fa324c4248caf0ee64c343ca87970f3e2bcc41a88490bae46146d2904b1e4e02a40518e6923f620c47a7873f0bae4b544e189f5106639740958135083e4fa4537943b1a06079c2cb8b0b26ea)) (q (ReplayFast.packedGroup 6 0x98a898cdb706d945068a08ffe9fc721247ae8fe29d2348a44264f138e7e21229ebd1cd21ab43544168848a1ab435439f8848a1ab212c0d690d504aa094c127947927ae20c47898e9110820c4489854ada73252b2898d3d7106206b4a3c90d52262418c127825304aa212c7898e911082010c7a08833048e3414a0a8629106a46844248f2127323cc47ff8f6d28be415c36586cf106e495c9034f2190924f5c418825320c651e4127825521aa06b44258f131d22210441a91a1026644c402194150c523d0441990c31a0a156c6f0824728923c848e48dc51b323a648938d8b271e1d6c98d875f1fd63b54421826926023e549068d61279e356c6ac8fbc9d2344c42128f5b27aa400442488350266028c7d54f13a7ae20c40d6947921aa212c129824f1e2621047488313106a04cca384e91a5f220d29ebc1ad28f24354898884b083e210442493bd035a51e486a913104aa094c9eb4f139e260b247484dbfa5de154a6a9c80910994be697792f8a3bf40041b6540d9bd250329e8d3d123bd524e9cc8e94a7bb20a47a088330dee3a7495f8842a1ab09541238253049e51e483181ad21aa20e4424873f105a212c9ee8e3d22761554a49883506263fec424882d0e7e4b84a3c8d530c520dbc1b68d5f1b7e4b0c0519119109a20c41a787d70a4e4a726dfc84906263eac8048e39284636fa6a9c84906263a74416873f25c251e46a9884d1c2a3eac8048e39284647c270ac313015238541b7549390921cfca3c85552276524c416883925c23ffc9008fad273238c43cb8835200e38e482594231ca246ac3c892c50fba50bc3b88e451ffa48749088d69214e43da9eec1ad20c6093c129825521aa212442594930e7e51e446188310a9e3d04424883925c220d4a38831327ba3cf497786cb0d9e12644208d05214551c60518faca82b3d04419882b282a4f52861c7550f121e447fd8e43218546fe7219060a1ab212c41581ad25c209541238253049e51e483188490e7e43548df94711ffe48048b38fad273243cc41a884d282e4c6c29985b9215244d431c8ffd1ff60eec9615471862651c44189063049e094c12a81ad036206ac42590d510921cfc41592e128f220d48438fa5225a4e04421884d1ea641441a883551d8a3ea40df904f1a8609cc1b69205286e4b4c0cd5087906a06b439f882b04aa091c129824f28f24e647d590f3210e02bc426904f221146fe831824f04a6091c12a81ad10964354424873f10564b84a3c9007201e48047d590f3106a0c4c4269471106241448845471a0c6093c1298255035a212c86a88490e7e20aca3c88c328e238f48df8ffb21873a7483050d590564b84a3c883721aa403c9cc8e94a1ab20dc424873f10564b84a3c88351d2a06d49cc94ad1d8a028c41888c30a4e4c7c71e90d51ff63a7471f54ad86263ffa997ccaf28c5370e7128e2b25a9389e7108e2725a94c565d493769c7738ec42152c381524b0a692cd2510953bae2cc8eeaa02340444255401a9665002966cdef2599404e42590df20ad46de41d8601244d36de7cb91f0a7bb12541898ea327b93a8641b80c109113b7e7ad804ea02b20e480a8ede9da7212c86f8ed29daf3b5c425547ba94e51ea6bad3651ae95086a108ea09c770cb471d52bba57620da962c8232589471e47491c69b8f38b46e352aba5562122a2fd4a928bd437686e8db69ae720346b94f0f84323c3a9e4d3c910954e569ca88489a5734ac425548fa91e212a707ce0f10694cf699e883aa25b44b44245071a0e220ea814d02910913a0e741883aa5434a8441d4d979b2e2122a28ceff28a15056a549414a29f51e48a750f9a1f2212a7bdcf7b1075487e90f8838a8db51b441d5043a0f2410aa08d41110953cdea598f36a7eb3e5c9fa52cd9be64b32758c5d3109136062ee88489b1338dc6e44d7da13e3c927ced1bd1e22359c725507f823e41fc41a88270442473ca3c873f1ffd41fe4138313023e41fc41a82211f3a473a876ce9910860b2487684411afa20c413481291b12393c01e8d811d6146e67ca88310dee46e48db54939e8220ca701c11f05920c4474e5091a1ae20e2986c835044232f465783dd19264c344488c53212251e45b68e031e8220cc413884d2926404c8378af321ca20d44fa931510822ecc39e91ff1b86401c9978837161a09140d68a6f0bc2270c98e94ad1b62492486f87610eb6491482b8d2515424b5477c8f9728ca529c5309477290629dc5818afb152e3eec8c7916522ee4dcc57f917d28fa3ee48b98de51ce2521c91e8f771f06430a98ace03104e4c548488caf0f7651e47a08833104e0f744269493202641bc65e89f51122518c99781ad0bc24c74a56831121be1d6c82b8d2525aa3e5c62990c3a186515a997d09111ba20dc1ee884d0f3a51e441390131e8220cc8e9943321fe4cbc8ce88390dea4f24963d0f7202d424670188270e7e3ffa701c3131e8220cc41383dd109a524c809906f197a27d46578e0328f21f14468931d21be4ee482b8d2527923e5c96a8c531122518c8619457035a4eaca4a9091258e20daa2bcb6d16662bcc872876115424b547a089f5106620e4693926f1df23c94a3b8b03230645f453088911386213441a882714de463453b8837161a2a5c6d88fbb22ca529c8ca916f15fe520ca518e711f722bec6f2918f290e4dcc9b28bad28fa) (ReplayFast.packedGroup 6 0x2a4420904f23f23d4c1b990f710863e5ca144e6b90620f7441a8829271a39ac7a0883320f2026405493bf209e3fec9de8f531082210c7af93a91f8d39ae1ee90d520f23dc441b8f5b107218aca3c8e6b0b6e4e1497090b70ab939ae7ad88311e8220cc1ee90d520f23dc441b947927ae18ac31488291cd64f743ad8e511e9e14747b991490abd4f76414938d20f24f748f84e6b9cd6391c8fe84bd1c82200a73ccf4110662124414907909de51e4314862b234a411c1ee90d51ee24e3441b8839106a04cc051942d1e7e4e1406a88411cf24df43a291f90f4a3cf487b8e471e9e38bc9ee91f0a34b411c1ee90d520f23c3c41a5047a08e088441a50479e8220cc82391a5109a20e43eb90d527a250528d2c84d208e212483c821b234a20dc3cf94791052380a8d2c229224d411e82391a515422134315862928f23d044198c5309de270c83c8849105232bc4fa93990f2e1e5441a8af3044243949ae8db11a5e491477c93c5049632f4a31873f288a06d4a49943f21ae3864970813525f229bc6d5907b01523a5c2a9927f10822ed47ef8b0d1cd2379c58192b914c251fc9de8fbb232a29dc8b98de522ee39fca518e6f1cee3c0c923923d1cea43ac9b2918b221e2cd48c08ba92591443e4268f41106641e43eb9393221e4ed499954458e7e1e543cb9399109a51e44148f41106620e43eb910f108651146d591a91faa384c7685445909a20e43eb8835044243547a08833288a04ac8da94bb214243dc97187731fb54f169ae8849106a08843cb9399208e213431490d528f23d0441984ef20f220a49eb93c5233a20e467c94452156077c87b80d70f3a44fc02492010e8a210267cd0d520f2212441a935d278a20e411093d7233a1e543cb9047109a18ac31494791e8220cc277882919f21e743da90f71e7a42ac907934723523abc85c9069220133e686a9079109220d49ae93c5107208849eb919d0f2a1e5c823884d0c5618a4a3c8f41106613bc4148cf91fba4f1c42093bd2136441c1b78d5f252a446425390ab1d5d4f1e41c88490e8a4e5479e90f7278d4d7642488370f2a21343cf883504424e64a3c935d0c5620a43148d230256412c8d5946923ed41a61b780a920d14696426862921aa21244148761234a1db43e990851f9e41fa8d2c849105251e486a862b109a1d848d28f290c523d044198e51286a20dc70d879f25823d242c0821b088220c441a813301463eac70154358c56213442488290ec23ca4a3c90d5234a3944314907f286a4b846e69493270550d642488291e8220cc86a884d0ec241fc41a939928f218ac8d28f290c523d2410c90d7014650d44184f498ec2213441c87d71ec2405c25d8580a0ff4c3483f91f0a34b21243ca8735234a4c3483f8791100a200aa1ac62b109220a43b08f290c524354a3c8f4110661104a1a85811c363d2441c8f610f2a4c3483f91b29e9318ac3b08f41106611042c0883510523ca486a84eb20f24f140da930d27321e54a228f49229e4b948a94e1b909220dc3cf91a51c36394297cd2e102564be2823c84d0c5618a4a3c8f4110662124414831306223e1442093990f2e1e5439e9395106a4804803879f106e411c80e87550fda3afa823c84d0f3e20dc80388350eda201475fd2c7287e383c0da8ebf25c23b52963d2c71071465e315862921aa212441a87950f2e4e647a0883320f220a475883dd1e1e20e48cb83130622210439e9371296e507c42190f71b8e517c1108e5f208e4aac8d59104a32f0f7431590d5106a41e48cb875f234e210c41882211ea64ca41a58343289f446469a51978e7e20a47a0883309de20d48cb907907ba18ac9ee90d51e1e20e475887891ff64f547ab944f1a360884793544f9eb6517c4218699289e210402492b0a32f41e406d80d70e7e0f743159197277d37d641c8df507ba20ec4248eb10c024fba6fac839106a37d481d86011a0137d641c85a91bea3d044198df121ee486c6fb8e2b1c4a38a485292e3222e51644258eb11056167c9134db381b2221c06e54599e8220cc88b8eb1106a04ac6e790d5044242840d188431d32047ca2c8db30dee212a88bc835107606b41108f6e9bd7210439e83f107d60f94a1188510f2637ac3b791a3222e18fc1fb91b09c07212439f9008a7a31bdc42186ef105651e408f93d1098e2124986907f224e380c3f890ff108218e47f18787212636ba9e8d47910564f4431584cb023e1bdc42186ef1f2e2124986907f1c061d6c420937d1fc6477c39e8ffb1ed620d48d388310a3a3b629e8c11f28f220ac424912721fe167c31c4fe59fca06626b7cd6f033141d6164907506664f42893d30d27ad35ae0548ffb10563b0481e8f1f20f23e5c7f68375109a35ac6ab8fa120aa44646b4921ea66f48a498b90d9266d499e88c92669b333aa484454999e8220cc41a8e99088220c4051803b2931371653c909f29454ac689d92b0a40f467c7e05257904e4afa8c3ce9724de3be48ca8ef71d0a2a548b28b0522c229e45489483160245e48b78e712466460c8be924721d62bf48bd916d290e2eb48b893651cfe461c8b0924721d6462c7ba909f161949d67d78c5324e9517e9e08827257d3db669e8d4101324bc2790c84b0ec23c82798c84910464a3a790c84b104e41fc8f84e099d16528c92390eb23163822a0ac84b23b623a482b53d7a7ae))) (q (q (ReplayFast.packedGroup 6 0x51068c594a328813d5ea54942b1d254fa69f492b89abf0dbc1b68d5f106a47647ab8d5522313c3e75891971e1e3c7aa26c83b1d623b026c7cd8f0bae212287ec343069643f488c80d519ce036a9fcd38d10964ef471f92289aa7465c7878f049dab38ac71294a91b02418c96e938d109220d476a88371e9e4e7c4208d5310954e7e3a292ef1e7a157c79f939e9dab52a48318d811d2e4b749c68849106a3b5475180a3106214749fc80d722a20304733944d1082480c3a292ef1eba157c1f88ed91ba238cc8f5544d9aa6212a9fcc849106a028c418851d1eb605749d24ed5a952418c6c08e9725ba4e3442480d52086057439f913a9aa7212441a93bd1b0243548318ec125ba4e346a988370c1e213471f92289aa7354ca54938d1b024b74a1688310a3a4ef47cb9229109a360486a90631d8238ac712873f201e4ba40a98ed49aa74ef46c090d520c63b0496e938d20ae1cfc71f90092452354a696cf6d219538fe6c0884910521cfc804906f10863e5c8f8875b0b3e38fca5491a110620cb4696943b1e7a20dc71c92b92276508a696cd81109220a439f900920de210c2cf94a90092454441b879f109a34b41ee8ec128da4fe44248829109a0c449de92291f2e38fc8f8944d1b0252a4a168831207a449c813859f1e4641bc39f900f0eb6210c7ff832d06664dfc88c9207025601247c480d70c02363c6ad88392846147495b841f2416057c1c98f34a40f1cfca1d8f3d106e3acc903537fa85a20c49bf909925e2437441b4ee79b024fbc4244d519aa242ea766ca6f10622ed4420918722ea46248aa8ea91dca4464a3e83e907de399c98a901b10a239345cf865d17393f7e42594151fbd493e9278ecca2d72f3ca46916b18ae3a9467d91591dce3c647d7905ca6d34da43c84fdf8fbe415a698c0991a62036a763cec722320d241a6884e9b7f1d146df4e97a0c6435478f507ba9524b747b693c0a5af4b5c8ec50dfa1be212a93ccf731062028c09692789af720ec2cc8f1e9efb061482553e39ee620c2744cea723563a22957d3f31b324aba7e6c2191f9945d68ba93e2a46745d49194e09a2ea38247be502ba0563df29e8d3d11ef93bae7758f7ca30f45d48c352c7a58e3df26e2d1751b893d067a08d7a9ee33d047b84e7fa2ea39fa97ed2fd1ef946e68dc8f7c9bcf379c7be50eda1da3df277dcf411df536ae7a08efaa92b3d04a4a4e0d9e8238327dbd1751f6d4dae7a0936aa75b4eb47be53dba7b63df28ebcf4123ad34966928f7ca91f523c7be53af9e824ebaa3dcf7d22ea51ea9b9cf7d22ea4dcaa3fd17528fd529e7be9175294d43368668f7ca6474c8c7be506fa0de3df2a51d17529453bde8ba8ef69df345d477c537ba6f63df27b3cf671ef93bf67a08efca4f349e47be4dada2ea36b2882d1051ef94f969f28f7ca04b40947be50a39e82428a93bd2771ef9349e6938f7c9a0b34147be5307a60e3df29a0cf4126814c969928f7c9eb33d647be52eda5da3df297fd2ff1ef940b68ba902c9eeb45d47ba5161a2ea458286dd17521b5422e8ba908aa16b42d47be512ba2563df287bd0f71ef9447e88f8f7c9fcf3d047f34fd79e823f5a7e5cfcb1ef93e467c88f7c9f4f3d047d35445886e3df275bceb71ef93d967b28f7ca3e73d048f953c588923df29aec6f51ef950563778f7ca3fb1bdc7be514988863df27b9c4411ef94f762748f7ca70b132c7be4fc7898e3df29d4c4f11ef93d7e2758f7ca77f13bc7be539b9e824e6aa14c4ab1ef938ce25d8f7ca567130c7be4db5897a3df26ccc4af1ef94fce2538f7ca0333d0480c51cb9e82472a8e4cf41239134de7a0931d1df6404a753cfb31069503e7be8f41109637cca0753cda9063c2c55093cd248d3e3e41d8f6f246f4c344244f0f823e4354300860f107221341ee8f0e9a573df442587951a5534a6694884aa27b360489e54a99efa52a491b859f1f1d48de7be94a909de167c31c9237207a3a9c08f93d69d4f088441a5237a07a20d4128825707ba2124425884d224e41549cc9237209548fe114821b25ed4c86990945aa6a345d45f0884326a24d945eb9193247e3a9c9378ef914c229dc548948315f6463c8c4947d262a34dc9f992a71b32528a6ddcdbb1b6a4aca985cf411f520664751930aa83f1b24a0f52f7823e4f5aa29cf411efa3a8c88c945323e538064168e00a89b3e5c9c791f0a2eb3d044fa4f7d9e8220ca9f1cbb521ca29bc9378ef91dfe43ec581918322fa2a548b28aff22f245bc738923d1a7234fc7aa93e3175646545e08ef71cfe3df478391752312521ca3e8ba7289935763078d5ca4673bfca3b92331606460c8be8ef714ee2a5c8d28aff22f245bc738923d1f7245b497b948729464a24713947d290a39fc8c453d584524f5a735c8232151512ea258f0c9c1743fc7054d7b9af620ca9f8c2191bb139e680392009dd73bac41d50598ec2517a8cbd4790c713dc641d811f1ede3bec8e94e07907608840d68e06a55f20dc2ec92aea34b45947868aa1279a2a42a3ad42328e93cbe6498e2927a64b6c797502b894e12bc81590f6a08f41e486a904707ba469441a82211ee2465c41b4faba73234d47d592e120b146968d28221106946967a08833208e0f7486a9079109220a48d28f71106e20e4a3c84ef271a363c41a8e7910624fc43d28e6b27aa38cc9de8ea30132) (ReplayFast.packedGroup 6 0x6d482a92010f2e20e442686c9210243dc9a987dd0fda36243c84d53906a41f46c08849105a167c8cb903d29523dfc420873d1aa641e406e80d7014636944189007263e16e441b81451f79354e83e8d81109220b42cf8f7f10821cf49c68f1f1aa6028c41b883128f24c7a83ecd8120f94f36a549079279a035a83ed07d1d4600d49c6c849105a52a46d9507d909220b4a5480351efe210439e907d20f24e3441a80dd01ae028c04c8313295a3e144188f8324024dc4995c8490f3e21344258797105a3dfc420873d283e399c7268795265636d43fa8e53107237d430085a91c8e3942729c849105a3dfc420812b27523d7c39e8e53043a3a9c2cf91970f121e442de915d28194cae424882d0f3e21341a190071efe21049d4873d1ca64cac6fa85ad07e20eec2cf9197207a182c2de91e323d64bfc3bf8e5aa657212c39e882d284639448308e430b3e1e429c6d07d20f2212441694a9006a3dfc420873d106e04f406b83132402401c7de903d0b3e465a83ed07d106a20dc09e8849105a167c9c68f1ea0fb212441688350b3e3c3a685cc47068e3112953cfaf254e2132695c9a9017a26aa7bfc83526ea52a401b89c310923dfc4218d2b109632bc57990e517be34246838d0b1a1a41f47298d812656343c8e490791ebe4ea482390c518a62dac051809901524ef41889345238a035c94f8837161633b467980bd204a427c93b8ee51356422477c8ef71b8a35f454b90db28e63c345818aff1f763ee48bb917322fa39c45d591711a5220e459a8e1922da422ca438f0b15f6463c8c4947d27de182c313860f259621346a89289192652dc67d8f95241635e49984d29906e360442591fd10924dd46958d290c024f0a8e4d3752952212c8fe91d7239220c474c813301463af46768db29a1f4dd4a5480371d46343c862d07906220352687c8351d464dd401b8d0f106e167c7874d0fa6ea52a46878d091a0e34348628db2a65720d47bf8843109621248d5932b1f223a8c7d2883527324b5c7574e93a95241e4749532b906a46ac9ba813301464cac8ec8221043a4e6441c94390bca3b9a7c8c835235636049ba94a9006e3dfc421884b23fa2124418914923ae47cc83c90470622471494f80d5106e44649f78f91207a183c2f1921f1ec621327bfcf7f26eb4dd44244f7f9efe20d2a3cc14527193dfe424873f0b3e3da47bf94791a1e34246838d0d1d2220dc862938d027a051498f538d9096411ca3c88491c0240f41108f9920aa4e344264e919096411c424859f1aa53dfe41a8d812952212c7bf88370622471483c8f229eff212c6c08f7f20f23c8a7bfd4a906220b2401b80d5253e4464196859f1efe3a42a37c82d28dd392e9e48ed0a40720e43038849105236042cf9196a4cf087493353d39052212a840d08127a636048cb86010bd220dc90190790622212c9de92291f2e41847208e4b06661d7c4214e4b909652a418893bd24523e5c82b8795285a20c47b68d81232e4ce4421832d22a2392c02483ad240d480e6c09197207a3c14110938ca7a736048409197207a50ac6e593d31e3d372e11083dd27ad4f4e8408d81232e17a49e98607195e32f49e490bb22b2180c30288410e8a4ea46e58c9319f54ce6425875f2169372e6458c8925b644343bf8dcb0ade214420b855ea32f489c31c904710954f4e9e982211096411c8cb903d271b0f7497b53d3a7a62104a548d811e3e46dc41b8ec10c0e21349c6933916d617ac5998b0d15e6439491c917d1a4e49bc77c89c31b62465477b8e851f5e4ea4629913d242e2ecca428f6121f62a545508b0322ca3eec57f916f1f7239c48b6923d290e4d947839203218e36b45d38bbd203651f49c391891c82463c96a8afb2946502ca415387a70e2f82901c56f24054f4e42094a91b023c7c8db88371d82181c426938d26722dac2f58b33161a2bcc872923922fa349c9378ef9138636c48ca8ef71d0a3ebc2f493a920f2314c89e9217176638a471393d31eba528c91d8a6f14f22a5c8d29473160a2bfc7dd8fb922de45b4738948726ca2e9c7838bbd17b2406ca3e9189231e2bec9209061216a3e5c42192bf25074a0c1899228a483349c9378ef92952270c6c091b7106e36c48ca8ef71c4e528c53c884b1d82181c4268f1f275241e489e92170ec22a84a418a9121b62a1c2ba94b71f5e314c4218be123264664920885118ae3bb4a528bd3267640d47438830a6731e54425538d906a360476086070bd246dc78f913d10821d149c6900922824ce47108edd0f5e49847128e2f1e7538967108e2520f24bbc41b94a90e8a36046df855f028240bc2a588311b2a18fc82b8fc721dd4ce66c08f1f20f220d4420938d25de1d148048ec10bd24ce42af8dcf1c7239447208f3aa673360478f938d1d82181c42685e910821d146e5905727ea4ce27aecd2724de3be477f8bb31082439441b8b0d1b6248e48ca917d1dee29dc54b91a528e62c1457f8fbb1f7245bc8b68e71290e48f49b28f071aaa4624a3e8ba9262a2f6480d945b27a6480e2b98e509aab349c9378ef91dee29dc8c78afb1e02528c71394851ec22a8473f52179ebe181490b51e18b3247829e6d0d91f0949fe93f88369e033c049e65035807640d2a27d44f106945ae739916aa26335a46964d39a21634e49815029909240a4416873d06261e247fd942b2261)) (q (ReplayFast.packedGroup 6 0x3dfc4258761106e47a48318f671086495c79d90df23e23e5c39f930d21aa4ee42f09097023e441c41c83131b5247fc426900724923f4a9dccf7f10961d8439f90631ece210c92b91f1261a4ee41268e9d06263ffa9dcd3b920c61cfc42587611e761e447218f7f261a437c8f4901f1e72154c0c78f671086495c8f894151f2e523c86a931d224e3bcc6a5904520f220c418986cb092a21049928269007a406487691b8a03f1e4471a90089a971cfc7ff4f7f9076418c7828d811efe3e1483c941910961d84a0890a9223a202c74f884ca773418c7b3884b035a20eca57818f030a062c0c881af03521d84a08902727723e5c6a5901f20c6210c42592571076489c96e9229109a202c39f8790a03f20ec8138f971ece210c425876124ae46f480f9415291e3bac7588835106e4e347f9935b1a924d3484e80d1009248a4767884d287e480a84ecea31076354c84e93cd1cfa485480c9119207a3994992535b906a3ac441b8ff3203e4344767935b28253fce8de884300763fcc051934d01b14e367588837106a3e5c8de88431ee620c401d8ff301464d349c64d4ba9723e1281cd375295133fe67f90389e6f418c41d8f371a9552bea5788371a4a20ec424882d211e3574a5a907a9a97212441d8d25105a418c78f93a92952423c6ae94b5295e20dc96e8d4b009221047e8815127321cfc80490071f7a467c6a1915f232e1e2c6f18fff0d9a41244188f5f228235cc8158e350182376c8148f5b10963f7c41a942321823d648d59326a0f752a46c0815d25ba352e6a580d49a4b35749cc88491076418c6c0884b1052465c76a8d25109a3cc642588490e7e3cc4804942310123cea692c83b1aba4e64424884b1052360496e90631a4a52bc41b94b5211e1cfc8378843106a41ec95c933ea95f20ec83188491d623e044268d5d273252bc83c883526ea4fe44258ed51b1e2104a119028a95f20eca378848a96b35749cc883b26ea36047c24d5d9092423c831884b106a357494c883728da499c41c529990920c4c41d88291b021cfc9f78fd12402401c2df92491f05357e6af812b2531357e0699150a5334a647c14d5d9076360441d88351092212c6928829211e418c8cb92dd1fa2357439f90c3296e210c7a98d5f2012401ca5a884d1f024154a57880d1b4e381498154b5a0c620ec424908f109634944148835232e4b746ae873f218652dc4218f5b296a4e9471e92e11ff634c49e054b5a11e20d4424883b1096349441492dd20c6465c0ae8d5c9abf20ec424884b10524b74831908f1a4a20d48cb8d5d0e7e430ca5b88431eb61e540ae8eb39a4a20a49d28e3d0aaa4b847fd8f4f1d6634c46af93c1296952de425873f1eb620a483794b72546210402493a51b1215526aed15101aa035c41b91191aba355c86f8f532672210a933c307061a499c41a4d719092209430391969d3f3fb43c291f0a11f20ec84794b91d3e35c44259063109220a48cb8fd11f0a4e6441a93e5109a41547c08fa1106e20e410e92231c1d4f969f2926f1df2212c41d88491a4a270c8318829211e52e474f83bb107246dc41b8db1232a3bdc7428caf197a3e8485d9159161a2ccc1dc831110822bcc41a8d631ad238447fd8f850f2a4e648cb83131ada2f246298d0b16d6324ca5b873d257a210c5f091430f121e2c90092d3243a2a843aa8f8d1c6a0e84a3b92d51cc2521458194a31c9e2a547dd8a79026a45948b78aff1ce23ee48b6948726ca2f5c8c98f0914de057c7d18f79235e20c2847ce9f1ad2358c425883b20c6423c42488291e093a7e41a884b1a8234fc69d883b20c64dd44248e9f106e5134a36860f1d6240f441c884d209e3d0c6c183b724aa213482791e525ba36941b78f531a264ef469993b69d3f20ec9ba8e9f25ba418c78f8ec11092212c6a08d3b0e7e432c7d0884d209e395495e836f1ea63fec73d50cba6ea3f446a08d3b107208740da90cb1fea42cc6b28173211e52b470752bd86260c4495e8e789a1317b48f94e9f9b0220ea93dc8411fb2482c133927aa24b43fc89282291d3d3dfe39f8848a4ff427c93f4d25905252a28edd1db11d64182912d22511d64dea92cd4151b3247ca912d41524493f367e6883aa72b20e4425939524b21f5c69290f69f973f2c2c04d53909220b46a980b9106e3ac405e80bb1efe21042cf91970c1e18044268839106a08744258d0927324bd441893ad1f560334064911925f23a9c99591f52636495c1969228a65721244168d53017220dc758859f232e20d47bf8841109634243008839043a4bd44188fab0176446475193990e7a1e8c2dc941726563c3a684c8351096212441694a91aa602e441b8eb10b3e465c307884d0176339c7bf88410e7a34246838d0d20024cd4804906f0b72210ca158f57273e43f488c9423065a495c1ba4d539aa641f46c08849105a167c8cb94a9138634ac9228ef914de3bfc7bf88410e7a32bc5d98ceb19ca33a40198f5b173a3b9452b8831274a155453094a720b629dc41a8af315422a5c872947722ca520c4258cbd16062bfc57d917922f645dc8b98e6f24763e64a0f860f0c0216ec8fc884d217620e459a8b0b2646456470c916d231e3dd48168e7718a64dcc8c08e7324e22eac7d78e75262a2f545e08bd920363c5493a4f9990963604424882d0b3e465c81e873d106e3ef47cc9007201e) (ReplayFast.packedGroup 6 0x20ac8138849273234bc82c50b5a6ea212c8fe876b278a16647609027216a4e642f685e91dfa1604751943ca013166441591b6a397212c9e291fd239548de36790f6a80729dc54b534fa69e500a837cfb922f62c2c57d8db1294e520a8c6d23f107636048c6906f108546368c692372012401c8a08f85241220d4424923f10764c647bf946f0b3e4fbc7af8f3d207a16e46ef8e39106e49b497485371e613dfe91b9009109248fc7bf8d6b0b724fba6b5cf7f246e40248038835263220e441b81b5028235ac6ed4f7fa47e20ec4248f7f207a4fba6b5c849247e20ec81e93ee9eff3dfc98c88391ad620d410e8f3b216e06840b581611cae4d2c837918d246e40248039209247e20ec6a98de3225a20dc92481b529723fdc6ed9455017e410477a83751c763b1c9ef83a703b9378e6f1931910723dfc6b58835043a3cec85b81a102c246347c28e57246e48249a5884d21fa40248038849247e20ec2cf93ef19ee35bc305933724920ccc1968f1c9adf4c6441c8f7f1ad620d410e8f3b216e06840b0918d1f0a395c91b92092696213487e816502da05ac6b78e991e7e20c480490071ffe212491f883b1096489c78f8f5f27521e2c3c88ffb1fda4cdc82b901306660cb48f193df24f61e8c2de86cd0cda1a5c332866b0cc2508c706914b1c3e38748f392909bc74c6491b9009228248fc41d8de31c6a167c41d92271e3e16d47af8d729bc720ec2c98de3244d38d6424923f107651bc91b900926324504424923f10763d7c71a93ef0b7a35ca71ac84d231a4c6441c8f7f1ad620d410e8f3b216e06840b0923f10763e1472b923724124d2c9d48f5f201238d474f90fd02ca05ac79f8831200e4504424884b26ba404c8f891e30f0e508c9cf927a9ad748fc91b900920c635ac904918d107621243d1928f10963f1c3c88ed528453f1e91f884d1076212c74f93631daa508a93dc84105920124770927aa6bb3e5ca0a935d1f8e36d498b8e4d1bd647aa6b5d23f295e4a3c42688b910763a5c7af9063244e3cdc8c692372012401c8a08835263220e441b92491ae606d43c58ff71ff602fc77a9336a51f48fc831922710763a5c79b884b231a48dc80490071f0a482441a928f225a203482a88090f161e447fb8ddb20ae35aca1180d52086054489d54b9906e02d411c8ff6a31b48fca15859f107548de39f8848a47f212c98c8839247e20dc08f821b246e4f5c115918d109948fe91b923e9e774c6441c8f3b043a20d279dcf85271e3cec86f931d2972212c8f8883510924f447018eb1106d4afe95f942b24513ac6758859f211a41c4a158fed1099380e98c88391f0a4e3c8f888351e76437c98e93d1109236042cf873f21524fbca378e0322823d2c7af85bf1ae54f4686a93d09f0b4c6441c94a91076086c4259237023e492c41b91cd0456463442654b9a9723e1291ecf97262d45c68b8923d28122eaa98cc8352632403c4268f8f2032167c6b84f8fa63220d46c09018a01f4c6441a900f1b024062807d00f109652a441d9319106a08847c7500fa63220d480790199076088480c500f90921cfc7ff9141201e3e1441a931920de210c7bf859f1ae2465ca15903d0c0a180492488371c7e210436692f921ee3f7c91493c11f2e0ccc19683611dea404c8cf92f11a9e3e2c8f18fbd1d4607246c290331fc93f7e424873f22823ffc36690f71fbe3f8c41a8f8528564bbc701906f1086212c7fd8cf7235a38f471a92971e7e3b749cf85b110621ec46e985351eb249a475091ea9c7f212c1648e3f24514c668378843106a212c98c884d224e48dc45c883b1b023e1496e9217108238fc98b52179096449c91b883b26322134424946f27521cfc6c090091ffe450480792dd20c6485c7c28f371d0620dc7bd8ed5106a44f445c906f108640447ef92ef0d9a3f8c87b928702ba054c79f8e9322a24f346ed88311d460cb406091ab06ea47ac67b91ad23454a1e41a884b1e7a38f471c8fed284647c2893d319109a418c8378843106a3f7ca5790d5044206b4424873f271645047ff8313224e4a1c36788411c9a397c08f9074a24f1cfc41a82212022212c98e811f21be449c79e93c9274d4e2e2eb88371e9b08cc97b5319a0c6458441d81ad106a458441d8221109648dc3eb8f3b0eb64c649ae90111092463441b8f4d0bc24c7408f92f727aa43fc1e6938b258d3d368c6883710921cfc41a91611076088442592370fae3cec3ad938f26323e5c808906f1e9a3ffc89d831327d24e8c8e3910310814fa641d931d023e4fa28b0cd811ae138867108f2ea7a308849e8884a9dd33ebc78d8c531cbe3ba472691612796491c5d1901b21d62ee48c58bd5291649d27bfd0271efe2124425930d1e4140667c7884aa04f20ec6c09026a7c73a8c05193e32031409e41d9027107650446bd93eb106a4e14424883b0b323d9c421884b0fe24afc6db53eb9f2e20d47c2883b0afe3cec86f859910923d9c42192bf0af2489c81e8d7b20f23bac9148375109a3e049f5933d1012415441b821d26fa42cc696884102fa05fc7884db7a1be36dc41d8599244e40f46bd9079210616042f48839043a42cc82a884d1f0a48a27bfcf7f1091451641d821924953c6e78d8db1106d501e7fd82c9280e45127bfd0631ece210c4258f7f0ec24c3439f91f11f2e495c41a91e90bae3ffc1899106a3d3)))) (q (q (q (ReplayFast.packedGroup 6 0x16649f1921120f218949418f609a131fbc68454b38f2e1e543eb94b31076381c1ee90ff03f24e269c493ff258d52ce2cc8d811ae14c1698294af296620ec0c590632832181c426884b231a1d8441a939925ea3b8c6818d66a60b062c8049399260a06b49d785e10e7e4a149ee900920c649ac8978d9110961cfc83188270ec21e5489c8de121524da46f48fcaa75f40249cc873f275e06140c8818f03164c1498187bd21a220d4051809910623dcc86a906310964c743b087952272437c2c0933923b6158c7cb8eb526ae3532982c52110624d8441a5303a01206b439f818b20c6212c41387610f2a4bd49b48d6790623dcc2c04d4d90863fec6a68371237a359c9815285a0124a149cc88350e7e43549d7818503164d848e68fa9106243fc7518099260a3dcc92c8f971bf64d04425882722723fec8a65285a73220d40c2818b20c652cc7d4884b0ec20f74854884d250a3ab489485630b024acc9f153afa0f2047c41d8d81275d3ad640f8eb4a4b349644254df39096505440e87d520c137be41a8e671bde37cc6fb92cd0442087444b93d3109620ec41c93991b321f7c81c90cd255a4d4c81e860723b2213404c80a91a9d40e641a92cd043a20e4425822110762124681925b1099340e424859f21014b369668d03107640e48a294b31eca210c6f78df310964634a0a93991c1e3a9ca248839220a3adc6cc90a326f61f7c92c90ff1b82377481990791b464e3c7168e410af6366c0cc819b2756418c2b892e325f6348442688491faa17843cd8d9720ca126437e936f0aa94b3642491452966463457992cd24de3be46d889c3232a3bdc7428d7b152e51cc5818d0316da20ec81c91452966439441a8f65108637dc6f792a71cce4e647078fa91d4e4d8441c8b331d4644644188d99234a460c57f917d22f245bc738917110964c749bd940f24fe50543ca91051d6e4964819938f1c8241e46d18a6f25aa37042bd8ddd288a4bf40cd94a31542418c0d88d8d25c63cb4780906f26523b4c57d916d161a0f248c7948724a64624a3e931522a252cc7aa88411dbe46648564f5590863d549ce828b176a314c80d932ea4ff20ec6d5940f20f24eaa681d039228a52cc41a884b231a2124a0a93991c1e3a9c41c91051d6e4d7c30386272102213281cd2cd24de3be441a812b14de3bfc0998831026a4b848a294b315e64394733903910762db4997889107ba212c8c68849109a50543ca939921f21cfc3ea8d0324fe418487d8a9514c21d845818a7715422a448b2948315fe2bec8bc917b22ee45cc8be8e7122e2376483182451fde50ec4e192b9161a36c48ca85591bca463c9b994a3265a521ca3e924726ca2ea4875918b216606d486b8fb1223142ce6fb8def254e2ccc7408c532921376641d8def1be6474c6ec90b2a07320d40998831025604d4970914529663d944218e671b02212c8c68849282a4e6481c935f1fce3a5c41c8e1f036a4184793938f1d464464982911f033a4db479983b10b3e1cfc9949212a07320d409588492072399c970907925724e928a2c8351cce21248a2883b20723c7c83c92b921a64b8409593a4a1a73c7c83c8f651086451441d8e67106a434c8eb8d2f1f063d4c4258e0f1f523a9c0548e9b2209475e41a9145107640e47338f1f20f245448eb884910961e54a0a9375295e3d944218def1be637dc10e8897107236649bd938f1d66442c75194532232034c8198f731ea6067c1a5834f109a4e4c9aa879b25c64332885c835228a20ec9ba821d10724dec9c7884b0fbe366444b8f1f20f2475c4248795207252bc8698f651086399c8ec81b926a63e0c8858d390af60ccc7318271055252c2759c835228a20ec9ba821d10724dec42587df1b32225c7338f1f20f240e495c91d710921e548698f65108620c47b480a3206a21048ec8745037246d49a98d811f06189c7208eb29e3f451441d93751b02167c78f5145a3ae20d411091451cd64f5a9afc8351bde37cc6cc90a31fce4d7a9ebc2211096047ca0a8def1be64f5c9ea90ff107244148c290a29cd741e48e790471095451642490d520c620d411091d710961e546f78df3023e3d3497b9145109a43fc8ce92c70eaa1db473551d79092475c8c650b3a1fe4b1a8ebc8271095434e41a939921a64f4e110918d26ea20ea869d3991092434c9e9884ca013212c413918ca7a73d3441d93d32319434e9cc8849247f212c40e918c9ecb37cc6fb8f65247e20ec425882b231a4e648698831229240243ef8e1f107247cc41a8ea3036a087479350d3a47e20ec42590d310721f7c804523fa47e475a997c3dd197a4cba7e4c83b1f924f5a9d7d4af29663a5a8ebd1d7107220d41108dd923ae20e41148835044237cc6fb8f65275e20d441c81b521be387c85981731c1e3b149cc8ea3231a3f5ca59907922894ebe425875f216a21228ebc84b1be637dc7b287df0ebe42d4424523f909637bc6f98df7106a4dd4110923f1092411c97a9399106245248eb93af1d464242804c84b10564ce285ad1db109539fe5378e7e9af729dc53c8a6f25b2528aa4ac83b035a5252a50d24722ca2bfc7dc91731bca39c4a43936517ae464c73f8f0321d651f48c58ba929414efe83c93bf239d3e868e88d81109647444158fa11af6047c9eb4fa1a3a23604425907927ae47442cc8fa1109a42d44219009106e) (ReplayFast.packedGroup 6 0x2a5c8d28aff1f7245b4a43883510961e546578cbd0c0e42ec8ac884d1f5e180c6498c5325ba29bc6818a891cfe4624a3e929924860c444208f9f10862f84940933b294233eca518dc325b5490e86a8b6b24de3be4a5489c3232a46345798e7f231251f453790e5247245f477b8e8528ee2c0c7dd916f1ce245c454b87950f2e418c7d78c9318a63a5c9d48f5f25ba490c97790431082028c9de8ecd245233ec6b0832d25b62f245ef8dc329465282921cc9318a644ec71e92db1ff633ec9219228a5332dac693926f1df2270c6d891951dee3a146bd8a97234a2bfc7dc916d290e39fc8c4947d175229bca3b8b031f7645bc738936521ca48e48be9171106a3ebc4258c9320c64ae494c913b1c7a4b6c7f68cfb28ea524471394411d014d8e42490d520c64b748c69399295220d410e884b26c21e5441893631bc2499c81f883720164ca43c88eb1237d40fe41a903f25724c4a6f0c8351096418c8c69399282e378410e936110621e5486a8e971ebe3b0496e8f371cce34fc6a092a310863bd47ce904b1c1e415441b884d265216e46d292be9f3b210c77a92e10306060468b8841262e0b247ce52a3a5464ce486f85f11016390ca1d925ca6c720d48c69399043a4d8441890f1109643548318c53295e3b0496e8f37112a50fc69a8e8f209620dc05490550c024d8c7cb836706d2379c7338d651ac2358c196922110864eb40b592a322924ce43af88411dc247cc721878900923f6480a869519fe1fac8f792651b423b6a6f3d4af06d20d9c6578835197a46349cc821d112a412c82a90bb22b252a4424884b0f2e47ec4e18de7232a50fc41b8601166a21349ec934516164d84418944f1d36012406b8d5b25ce4eb49cd920b1f2a0cfc1c9924ea5cf52a402480d71ab602dc86a8b6b231a2bcc70c92771df235f454a8ef71b8a512c57f8fb922da521c87d8b031f7645bc7388a9110961e54649939925ce4cc467d939702be482a9cbd0d516d6463457990e5247245f48b8821d1d1e06a40d7884b2732354c78b939728fa46248c78afb29062a8493c91431dc64bbc33390949d3746349cc8835043a52a4a2794af06ce3e5c86a8b6b15e650fc58588370c022cd470c92771df235f487d8b031f7645bc7388a951092212c3cb91fb1386379c8ca8ef71b8a512c57f8fb922da521c5488caf197a225482590552176456442693d9268a3a6c74781a9035e4d84418879521e2418c6a9884117663c5c9d68be11c421e448a390611c864b547858fc323c6057468a4f0b97c23994a5783671f2e43545b58af321ca48e48be917126ca3c1ca5491fb106232f464989c31c2e422c7858afb231e4624a3e8d751ea252647398e4d1d02387c8c591f321d63dcc5504f51835222540d7918d273252a46a98bc925160a9405b8f511ef1388641893ad21ca48e48be917126ca3c1c9c787550ec24b54550948315f6463c8c4947d262a38847288e17211643ac8c58e811ce62f2494582a729194d8e6578835197a43548318ec1231a4e6410e88952096415485d9159287e20dc3008b35109a4f6469a80a9268a212442587971bce47ec74d936110624b7479b93631082525c9d6926726ee4e3c95f536386224c5c1ba88431ff61d7c9b15497906a43548318ec1231a4e6410e88952096415442683bb1cce2dac57990e5287e2c2c41b8601166a48e48be8e19295249dc77c8d7d21f62c0c7dd916f1ce245c454a884910961e5c69a80a923f6270c6f391951dee3714a258aff1f7245b4a438a91195e32f485d915927b24d1474d8e8f26c220c43ca90f1295e324c6298f3710822ecc78b93ad292e4ceca4c92db19f635fc3c892bf1f860c4c96791e2a9333aa45f090e5247245f48b893651e0e324c6e1908b1e162bec8c7918928fa35d47398e81231643ac550949929554dde86a8b6b231a2bcc8729399287e2c2c91c917d1c3220dca5492771df235f487d8b031f7645bc7389171152a270c8ca8ef71b8a512c57f8fb922da521c9b28f07152220d410e8895209606a40d7884910961e549b08cbd195e314c6a9944f24ce0dd47fd936322861d543af8aa125aa210c5f0948305922bec4208bb3231e4624a3e93151c42394470b908b21d6462c7408e7317924a2c151948d816e066c1018e589ce72ea498a8bd923263ebc7398bcf291a4ddc5ea94a521ce31546498eed22d6315c8708ea521c649caa01c84b0f2e48fa9f6c83b04424fb28b9d1731ce1427e77f947716063eec8bc8b0d15fe427c8b28a61280545862a3853d10a142f62438485217944762eb8836a95f4354a574f2f90822ecc79751fb9b6247ec41b53058eda1e42775ceeb26093e1e11088349dd7209c4255305906a212c8c68761260a4e643ca88970442065c0ca883b1dd616647c388370e7e42a488e91611b0250647fd884d285640f4840942d10623dcc2908580a85b21342cc8761014650b48ec884103724784421945f11724bc491491bd29364af47c18d6d1aed4bc61b3832d06664bc28edd18d109642647518d092672476c91e8842a60b402498292f510624da4a598f6f1f42166481e90d9232d4da67b9879527321d842cb873f1dc616047f793691b023dc2a59d2f510623dcc3ca93990ec204ac7478d351d4e412ca59884d07ba20ec2cc8f87106e383ca0c8d092672476c4218f9724ae4f8c6da8f04a7c7)) (q (ReplayFast.packedGroup 6 0x4cec95c4e3d97524d94872923922fa45c4a238be114de324c20f931f227638f496d869719f64a24a488bcb17923a048c590eb248e528c52b92d50cfe458286ad18d1096465c41b873f0b3e48a4a238843243229bc64994a9138636c49228ef91bde2c3441a8cbd1c02411c5b587950f2e32bc62990d515e643949cc93611a5e20c420f8d1720b63eac89d92e11542428405492db1c1e427c734883916664e547da916f1a4e514442690bb22fa39c48ca9165210245648b88aff151233ec7dc8e7f230e45b48c48ea9290e51f47268e6526b1465e8c6884b106a380482387972732167c8cb946d107208749b0883124521cf47d580a91d4647ec7c04ea3906a3a9c2d992e10256156a7c0d18d109620d49cc8e01208e167ca368839043a4d8441892291f024b840958d169f03380442590470b3e3e04426918d106a4e64a368839043a4d8441892291f560264054904f1d464eb439e941f195e32f485d9159166a465c305903d16d61e543cb93a91ebe41e462990d51c1e49dc3b091431ee6517c80e869722963f0c7c691bf1fda0c4c7c192cf0776478a7c6ce511f1a1e8c71b83130cd619948fa93f51e8a4dac6c9930723e5452e4188f732296147c8105277a31a2bcc87294a924ee3be46be8e1921f62c0c8c1917d152a270c3cb873d283e4c8c8ca8ef71b8a512c57f917922de39c48b89399106a383c5858fb922da521c9b28f07043a412c54880a9209e511c5f0936110624eb43ca8aa12142520c0b0820315f6463c8c4947d1eee354c70b91551dca39441f483ef233221427bbcc931c561d548df92db0f1233ec7f68f771f05354e57994a924ee3be44e191951dee3714548948315f6463c8c4947d197a32bc6a992d52016422c72b90eb23163a04739933b2516446405b8e589c0321248c69399106a212c7008839043a4d844188f0f1c1e50fc9708d1724513c3e41a88370b3e3c3a700ce01106a212c81e8607109a167c791942b1b954866424918d273250fc41c9219208e496c8c68af321ca4e64a1f8b33106a212441c8eeb15424b64a5489c31b62491477c8f2528ee2c0c8c18a611a4e46546bd8a97234a2bfc8bc916f1cde48648238b6b1ce245c495093a91ebe1e543cb8cbd195e4d9c9148c9318a6213485d8faf22b246dc5868fb922da521c2cf93ef28ba42045448a9129062bec8c7918928fa4c849988cfb1eee357c8a88049273e3744a2d5331a31a4e64a1f8b33161a2bcc41a884910723bac55092d92952270c6d892451df2298469391951af6167c8408a891522520c57d918f231251f4a2e88431cae2f848728f2528ee2c0c8c18a97234a2bfc8bc916f1cde39c48b88fb922da521c9b28f070f2a32f46578c531916322499883a3073a50847398e81231643ac8458e1701463cfc01d900d00e636cc186934d1fd150866458c89074652a472b8835231a4e646a98bcb17924cec94582a11abe454405a942102aa0f2c7e0545b97664d9498a8bd917522f8478388391bde314c7bb928928b6406c81a8bcb285236749e5883124223d646845321a6ca4c545ec8ba917c23c1c6498c5325b633ec7bb928922a22f2c5e480491e5e4c828dbd18d273250fc41c859f236d4866914883510921cf490c918d273250fc41c88351092408ca219394a4334d9c42692191b963c8a9b3d079023e3c8a914d22920f2047c7915229a4521cfc42452298b3e210491493671092465c81e918d106a35947758aa129520c447b68caf226e35c46a8884d234220c43ca8f97192646fc8a48f5b0092487ca5b913b1666210c96d8ef519f641dc693884118a62bcca5489c306c231141ee8b6b1a062a248ba514981aa4544751832d10864ce48a48d089acb52a441c921f036a45446b28d62a6cf20dc9b38601232d4d9e41b92291f2e210489b94a9062243548c688391092465c3ca903d0c1e1834305883523420874787883127524d9c1b091310092426409580d71a8a0264747875f2006210c8ee90671de93a3e8c68835237e4e6441c821d106e1e54a5491a1106244c40958ea71d1e01243cb87910f1250046f488371e9e42f428e914b256e47b42098851288a367c8f950bd81ae20dc7288fc30f46478c8fa90bd1a2946fe3aa91bea2634ca4a1d91bfa37e1e429b3d13706224d9c861943aa453210489b8311245221346b89131106e183c8cb513190820c4489b83751072487c41a94a901aa454410e80a92262465a90fd18d27323d6c024855325c2383a6b1cd63243d4356424873f21aa418c76092dd29524d8c41c8601106e20d494c8e8502ba4542742d3631072349ca5489c321aa418c7608601106e36c48ca929916d62ccc586918d15e621247758aa124de3be477b8e8528ee2c0c7dd916f1ce235ec54b91a515fe3ee48b6948721ca48e48be9171295e20d442587950f2e32bc65e8607217645644268faf117237bc3018c9318a63a5c9d492dd273234ec79f883123b60cb495f9229262e1fb47fd88412056340c9778a892422430454885b11afe4c228edc84b10864eb48a4875f23b6210269dcd3b035206bc41b836706d60c4495e88411e2e210c0a98fc1019a4d3469a8187031246f294cd0d516d6463457990e526c62ccc8318ec110721804586923922fa21247758aa11a4e49bc77c94a9138620dc6d891951dee3a14a3b8b031f7645bc73891711af6) (ReplayFast.packedGroup 6 0x2bcc872923910962124426923f0f2a48a43aa92d51a4e49bc792947716063eec946917114c21d7c4218823263a4bd49cc8cbd28c6500c81e8a77152e469457f8fb9291238047838d0b1cd24a9c76b8d3d01520c3419993f307920f1c7d48eaf292a035406d92df24a63e4c093820919ce3b7c7658d112156474a783caf321ca48e44258849109a48fc3ca92290eaa4b54693926f1e4a51dc5818fbb251a45c45308a77152e469457f8fb929124d947838cbd28c61d7c97a94031c022f844218823263a437c4e19399207a48d45e58bc926760a8476b83c924a23b4441b8db11a5e4aa48a894a729062bec8c7918928fa2ea487a8e81231643ac7db8ee519ca3b22768cd270eaa213442486130bae3b443cf931b1c52169c70b91f7290a36c48c35235a5aa349c9378f2514c229dc54b91a515fe3ee491a947b294636c484488371c2e3b4280bd01726393df69cc8f7ca2ff212c3fa87f32319388e3aa8e231c5645fc426905b21fe4b843a193991c623a9c34e94309c6315049a7874325c24e646e48e311d4e45fc426905b1072391ca1793fb25d93b4642686131da141b641c93f30b5241b27c3cf87273240244244f879092212c7c388d1288e37bca0a883726be486483190472012209c39f90f90f2a3d3ca0b52199f0e511c9af92191edd4d7e425941511a220e441a922926be12649df93fd225e44149708fb2a88f511c41a92291edd511e7c388d120c6511c39f8835226646ac9ed81b5207a498a9edd009106a511c831884b0e7e3e1c468913323564f6c41387910f6e1e543678839246e4bdc839949f221a390c90852f7909620d485592f6a7b73e1c36593db0d9e23444258ded20c6511c39f90090eaa1d6c3db87f50fda20d489991ab293e3a5441c923721464ff48da549fa93e20da6f6c84b104e37b441a9229271e3e1c468884b231a1e543df87f50eaa469c8e893bf26164e9c418841b1cb937b642587611bda212c41388351b0250549dd90b525e647426c0d009106a3e1c3db83111bda360483c86cf0d9623447268eeb10724ea49f88fcd23a220dc42690ff20d636ec85f8f411d1220c26c0c6cf0d96212c68290b51096209c6c091d5233620e4979922527c220da6f6d0471f0e23446f6907909320c4442590090f7e23ac83185551df2430c3b08d89215137b68048f8711a2411c83187bf1bda212c47588350d964ce47b48842a673212c8fe9339278a472c70f8fa69f0f3e1c89d88372496212c804882728ce40f48e68d1d232e4c14426513b862220d489d9361106144ee425913b1a0a209c8e79375231a418c3ca8f132261492e425924b106e44ec41a8fc5104e2134789917ca497486489d924aa8cf1784a339200a44b43fc42590090f2a20e43b09225104e523c8ce8837255e176483593e70f4642fa8cec82721fe46748cb9388a4c720dc9d48fc5239a213487f940324c544ce41a8ff120953a5674a9133222948de36592369f3743dc7cd53ed8d961e749005375a6ea4fb26c0cd8126ea3d1a7a6cf4d1b013e1e7c38d809f934dd47e4538ba7163602705ce0b1b014d3e9a78d809f9b4dd47e65125a24a36026e5cdcb1b014bde97b8d809c0338049a84d37a6ea34dc6c04e099c023822987cd8126ea4c3aa49d4931b014fc66c0937527e1381e9ba8e06a30f38048c35433a6ea50ca77dcefb1b0136ae6d58d80a277047c6c054bda6ea52f268fcd1f1b0151ee700947aa6934d246c051a7a34e3602a3ece0128f9518e6579462a46b380491a52f3a5e63602925d37524954ff69fe8d809f8b4dd47e24f6fa6ea3dba9ddd3bb1b014e9e9d38d809d2b3a546c050ffa1fe3602855d0ab1b014c769ba931ca5f74dd497d519da33a3602740ce011d01466e8cd8d80a25f44bc6c05115a6ea4452849d0931b01416e1158d809a2f06c46c04f5f835636029d4c2191b01511e44f8d80a433086c6c0522984423602a54c3dd1b0140f608f8d80a7df08a46c05197846636028ead37523a9474e9ba91d2a3a34dd48e851cfa6ea473a823c1ad1b0147369ba91cc9df31cfc2a9517d8f3e176490050c3a186212a8dfd1bf10954d869b08834a44b489442551779c0245dc8be52399c0248e48be5245a48a3be2937d26f1df145ce7009172a51b3804946549d9c025272a44ce0129113ea69cc8fa8a02f437c83053059b0220e43eb881f21fe519c42487950f2e1e7c3ce879b106e43dc1198dc7260a405aa40ce01290134d63cb90a2a503342c9405495a6ea525469a4e01a6ea2db26c0c83b26eb4dd46c088491c02212c823918d232e20dc9f7903d2952270c6d892451df21cfc2cf8b0d106a32f45b587950f2e32bc83c8c5315e64e6464992292432511c537884317c24ea48d58f5f1062107c68b905b22764b8455092db1c1e476441c8b33013202a4693925b1cd2465442690bb1a9e413c8ac832d267633ec98b8bb324653d7e41a80a3026647629d4d4a91386465c41b8db1248a3be48c6884b243229bc77f873f0b3e48a4a238be11086324c6f78b0d106a32f4700904716d61e543cb8caf27523d7c83c8c5315e6439486a821d10722ccc9ca8d271dd648e442690bb232a2a848be8faf2102456477b8d7b213e2a2454b91a522de39fc57f8e7123123ee48b8947d22da521c9b2931517b2464c71e8f6917663cbc7748f7725aa3944a51913b1e12))) (q (q (ReplayFast.packedGroup 5 0x341477194630e7e209c8048fc921fe465c41b85d724021e8c3d290f71b8e48a480b4ee3909621243cb9008a97b48fca5e8838a8c752f491f53998e7e212291fc84924521cfc426884b247e4e643ca92f51062518c7718f731dd6165c3b0858110723ad46ea8e2b1c0e4fbc88e91249c0f212477588392452165c81e8e0723a650ec8298f7ca8c748a465e946310962134424923f2806314c411903d154246947cb917f282a47f43f78f1b22564c7492293751df6381a922c9c3248a210c424922925ea20c43ca939918a6208c39f903d15e643945378eff213e51dc58191771ede3bec8e9906321521db47ea92d125aa50ec70b8a61294e20dc5868e8b14ee520ca518a9715f645948c78aff1e0641bca3e9173293a2ea48b8936525024ae42ac8dcf15123824a488c471cd24a9c40780a921ae36f27b7c84910461cfc81e8f6f1a3a501c68f93491a5e20da895c84b154246948fe8843109a212491f87ef282a45fc91492f510621e549cc8cbd28c6500c411873f207a2bcc87285e12256106c9f693231c9a49bc75490891dee411c53792c51dfe427c53b906328ee2a5c8e98b0322ca45dc57f906d2866424c8918836a0db43fca0a8849109a208c39f85e127da39348fe8be10fde1e545798839166641b49638e0b1b7a36e487b928d106e2c347248d5523d645c47dc8bcb26f252040548e68a08f48a4823812b1c0e4284753904b21fe07cc7cd8838a34b212c424884d247e1e549cc94032452208c39f903d234a17849f6934f0256381c753904b21fe3cac8308755224a4b1a9a7c849109a208c39f85e127da48a4425923f25ea20c420d939922561e549a791d320c644bc8df943b1fe2155441b94931b9238e441c9201093a34d29a7c849109a208c39f85e127da212c91f8795280643fc9a790b51be6466c3e992bb1c9a20dc9d39310a69f43fc20d88490bc2213491f884b10461cfc3aa87ed269e448472551a5909248a4425884d247e4bd44188795104640f480b8755234a5194586943b20c6347469b91d2a8cb2bcc4258849109a48fc3ca92290eaa4b54537946528ee2c0c3af8be11086208c98e90df13864bd44189399197a518ca01903d21ca3eec91c9177166a2ccc693820104123864878947f23a63abc825917320c63d7c68b80a9026a45c49948e691b0e48d291ccaf310962124426923f0f2a48a43aa92d514de5194a3b8b031f761d7c5f0884313864bd44189399197a518ca01903d21ca48e4792883921e24a348b88dab23a6418c7af8d17265220dc6d890d7036a524c05481351cd2361ca3d4dab909621246d593ef1a3a4ca441b51a5a4524dd469b8e069e4b) (ReplayFast.packedGroup 2 0x388c9c554bd9092209c4255463a8c62124a5e88410e8a212c804938b90921e54413903d247e52a49148dcb25ea4dd49c58d1d274e458aa31c849297a21043a2903d109648fca549463104e40243aa922925ea4dd49c592fb1e9a347480e8831263e480441b85b7285d52f64258849247e52a4a5e903d0622)) (q (ReplayFast.packedGroup 1 0x430c9c554bda47e40f4a5e906324524c3aa5ed4bd231a518c91f94a91f0e210421288490e8a178481e884b2452372c97a93751e9a20c47f78555106e) (ReplayFast.packedGroup 0 0x835207a48fca5494bd0626212c42492292732209c987918d20c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000100000000101002000000000011010002000000000100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000100000000101002000000000011010002000000000100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000100000000101002000000000011010002000000000100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 97, 112, 120, 124, 169, 180, 188, 224, 241] 0x2000100000000101002000000000011010002000000000100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 60 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 62 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x11221404805)) (.fork (leaf 0x1922a44c889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf05d9256)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xc3d8023c)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x11de34270)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x2023fc608bf)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x105e04262)) (leaf 0x3b03806c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12589a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x13866927e)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1aa2744c895) (leaf 0x1568fc))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xd1d9c244)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x13c8c8)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0xb8569236)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x10fe18268)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe45c124e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1fe1fc3d85f) (leaf 0x1468dc)) (leaf 0x2023f47c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 5 5 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 24 4 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 9 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(inc h 2 3 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 27 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x720dc0c817)) (.fork (leaf 0x19a2b446885) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1821041c821) (leaf 0xf4de23c2)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xcad8e240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xea19431825) (leaf 0x125643274)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb2d5e2ba)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10ae0e41a)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdedb636a)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfa1d43683d) (leaf 0x143856)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1ce38c33863)) (.fork (leaf 0x1422644b895) (leaf 0x2b9))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xff5f725e)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd5da4346)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x13165b27a)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xbdd742e6)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x115623444)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe9dcc252)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x15aeae55a)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(prev h 19 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 13 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 62 [58, 54, 30] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 36 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15623c45883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x12c828)) (leaf 0x1b2344648c5))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xc758730c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x12163b272)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x2023fc7c8f7)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x108e0a412)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xdcdb224a)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x13e6754e8)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xc21742884d)) (.fork (leaf 0x16e2644b887) (leaf 0x18c711620))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xfc5f13e0)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xd3da0246)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12de544a6)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xbad6e238)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11361f43c)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x153ea053e)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(prev h 40 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 10 2 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 28 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a62cc4d893) (leaf 0x154878))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xf7de825a)) (leaf 0x1b632c4584b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xce595242)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x128e4a492)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xb55632c4)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10d613266)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xe0dba372)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14968b288)) (leaf 0x4007f8fa1ec3b86f0be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ba3344e88d)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x102dfe260)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd85a9350)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x1346614c0)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc0d7a2f2)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1378be)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xecdd23a2)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x161ebc296)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 1 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 43 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 11 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 17 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 50 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x11e21c07807)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf15db256)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xc4d82302)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11f63746c)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1e23b4688cd)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x132834)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdbdb024a)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x13ae6e280)) (leaf 0x1fa3ec7687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1021e420839)) (.fork (leaf 0x16a2744a885) (leaf 0x15787e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xfb5ef25c)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xd2d9e244)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x12ce524a2)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0xb9d6c2d6)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x111e1c268)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14785e)) (leaf 0x2023e460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 9 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(prev h 2 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 27 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0xc216410819)) (.fork (leaf 0x1a22844888f) (leaf 0x153876))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x12d8aa)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x121892)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13b846)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xb3d60234)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10c611266)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xdfdb836e)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x146685286)) (leaf 0x1fe3bc5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b22644a889) (leaf 0x63e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1308b0)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xd75a7248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1f21e43b839) (leaf 0x13365f27c)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xbed7623a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x117e2826c)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x12a824)) (leaf 0x20230450841)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x15e6b5294)) (leaf 0x7e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 1 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 26 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 42 7 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(finish h)⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 11 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 60 [59, 28, 124] (by decide)),(inc h 37 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1a624c29813)) (.fork (leaf 0x19a2744888d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1822042083d) (leaf 0xf3de03be)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x120890)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12363f272)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xb0d5a2b2)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x109e0c416)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12681c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x1428d4)) (leaf 0x4007e8fa1e83b06e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1b634c2d853)) (.fork (leaf 0x16e25c43817) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12f8ae)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd4da2342)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x13065927a)) (leaf 0x3ec3f87b8f21cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbc571238)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x114621440)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x129822)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x156ea6290)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(prev h 19 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 10 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 36 5 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1c628c31823)) (.fork (leaf 0x16a2744a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xca13422805) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x122894)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x129e4c496)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x11b806)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x10e615266)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14c69128a)) (leaf 0x2023fc7c8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23a4588a9)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x1318b2)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xd95ab354)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13f8ce)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xc1d7c23c)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11be3026e)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xeedd63aa)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x19226444885) (leaf 0x1656c3298)) (leaf 0x1201c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 26 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 11 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 5 1 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x5a09406805)) (.fork (leaf 0x19226444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf0dda256)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc458123c)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11ee36270)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23a4688c9)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x106e06262)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x104a07) (leaf 0x1408d0)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xf21d41c835)) (.fork (leaf 0x1aa2644a885) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xfadee25c)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xd259d244)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x12c6514a0)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xb8d6a2d2)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x110e1a268)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1288a0)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x15069928c)) (leaf 0x2023e4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 5 6 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 39 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 9 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(prev h 35 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 2 4 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 27 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x16e25c1b817)) (.fork (leaf 0x19a2b44e88d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x18210418821) (leaf 0xf5de4258)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xcbd90240)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x126645274)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x11a804)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1338b6)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xdf5b736c)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfa1d42e83d) (leaf 0x145683286)) (leaf 0x1fe3dc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1021f43c875)) (.fork (leaf 0x1b22844c895) (leaf 0x2bd))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1005f925e)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xd65a5348)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x13e84c)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11d88a)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x116e2626c)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xeadce252)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x14a864)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 7 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 62 [58, 46, 30] (by decide)),(inc h 42 5 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x19e23c2780f)) (.fork (leaf 0x19a2744688b) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xf35df258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xc8589310)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12263d272)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x119882)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xea15429845) (leaf 0x10960b414)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xdd5b324a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x13f6774ec)) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16e25c49817) (leaf 0x158900))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xfcdf23e2)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xd45a1340)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13d8ca)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbbd70238)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x113e2043e)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xe7dc8250)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1546a1540)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 19 2 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 6 7 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(prev h 40 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 10 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 3 3 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 15 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xc21741081d)) (.fork (leaf 0x13a2644a893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xf85e925a)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xcf597242)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12964b494)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xb65652c8)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xc216424819) (leaf 0x10de14266)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12789e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x14585a)) (leaf 0x2023fc7e8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1422744c895)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x103e00260)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xd8daa352)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x134e624c2)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11e80c)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x11ae2e26e)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xeddd4254)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x14c868)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 34 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 1 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(prev h 11 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 30 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x11e22c0780b)) (.fork (leaf 0x113189) (leaf 0x14f86e))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0xf1ddc3b6)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xc6585308)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11fe3846e)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023e4788e9)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xb215429815) (leaf 0x108609264)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xdc5b124a)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x13be70280)) (leaf 0x2023f47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0xc216428849)) (.fork (leaf 0x1aa2d44e895) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xfbdf03de)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x123816)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x12d6534a4)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x11c808)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1358ba)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x15369f28e)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(prev h 18 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 6 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 25 2 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xf21641c819)) (.fork (leaf 0x1a62cc4a893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf75e725a)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xcd593242)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x128649276)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xb45612c0)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x10ce12266)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xe05b9370)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1448d8)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x16a2944a885)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x101dfc260)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xd7da834e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21d42c839) (leaf 0x133e604be)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xbfd7823a)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x118e2a26c)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xec5d1254)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x14b866)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 1 2 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 23 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 11 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 60 [58, 44, 28] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 4 4 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 17 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1322540c815)) (.fork (leaf 0x19a27446885) (leaf 0x151872))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xf45e13c0)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13a8c4)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xb1d5c2b6)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10a60d418)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xde5b524c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x14267d284)) (leaf 0x1fe3ec7b8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1021fc3085f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x2b5))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xfe5f525e)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd55a3344)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x130e5a27a)) (leaf 0x2023e47b8d9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xbcd722e2)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x114e22442)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xe8dca252)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x157ea8290)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 19 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 13 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 16 2 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 47 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x15a2ac1682b)) (.fork (leaf 0x13a2644a885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xca15422805) (leaf 0xf95eb3d4)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xd0d9a244)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12a64d498)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0xb7567236)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf216424819) (leaf 0x1348b8)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xe35bf24e)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x14d69328a)) (leaf 0x2023fc788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023c4608b1)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc214424811) (leaf 0x105603262)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd9dac356)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13766727e)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xc2d7e23c)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x138840)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12b8a6)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x15222442809) (leaf 0x14d86a)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(prev h 20 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 34 7 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(inc h 2 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 11 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3a05406805)) (.fork (leaf 0x15226444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf05d93b0)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xc3d802fe)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x11e635270)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1a2334648c5)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x106605262)) (leaf 0x1141d9))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xdadae24a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x140850)) (leaf 0x3f43f87d8f21d43685d07a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2644a885) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xae12423807) (leaf 0xfa5ed25c)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xd1d9c336)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x12c651278)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xb85692d0)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x110619268)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x128820)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x14fe9828c)) (leaf 0x2023f4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 18 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 24 5 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 12 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 21 2 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 35 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 2 3 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 27 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x13225c0c817)) (.fork (leaf 0x15a2344280d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x18220420839) (leaf 0xf55e3258)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xcb58f240)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x125e44274)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xb355f2bc)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x133836)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x1438d6)) (leaf 0x1fe3dc778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1d638c35863)) (.fork (leaf 0x1422644a889) (leaf 0x2bb))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xffdf825e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd65a5246)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13165b4b4)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11d80a)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1368bc)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea5cd252)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x15b6af55c)) (leaf 0x70060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 10 7 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 36 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x15e23c1780f)) (.fork (leaf 0x15a2744688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x12c8a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xc7d8830e)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x121e3c272)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x119802)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xba15429815) (leaf 0x10960b264)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xdcdb2362)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x13ee764ea)) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x158880))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xfcdf225c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd45a1246)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13d84a)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xbb56f238)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x113e2026a)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1546a128e)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 6 6 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(prev h 40 6 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 10 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x820f41081d)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xca12422805) (leaf 0xf7de83ce)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xced96242)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x12964b276)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xb5d642c6)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x10d613424)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x149e8c288)) (leaf 0x2023fc7e8f9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1da3345688d)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xc214427849) (leaf 0x1035ff260)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd8daa248)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1f22043c839) (leaf 0x134e6227c)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc157b2f4)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x11a62d26e)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xed5d3254)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x1626bd296)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 20 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 1 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 26 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 60 [64, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 30 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 17 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 50 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1322240c809)) (.fork (leaf 0x110189) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0xf15db3b4)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xc5d84306)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11fe38270)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3b46e8cd)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1328b4)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xdbdb035e)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x13b66f280)) (leaf 0x1fa3ec6e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19231c24847)) (.fork (leaf 0x13a25442815) (leaf 0x1578fe))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xfbdf025c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x12d653278)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xba56d2d8)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13583a)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe5dc4386)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1478de)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(prev h 18 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 6 2 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 2 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x14226410819)) (.fork (leaf 0x1a625c4a893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf6de625a)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xccd92242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13b8c6)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xb4561234)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10c611420)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xe05b924c)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1fa1f42e83d) (leaf 0x144858)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x15229444885)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1015fb260)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xd7da8248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x133e6027c)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xbf57723a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11862926c)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x12a8a4)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x15eeb6294)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 20 2 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 1 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 62 [46, 30, 126] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 23 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x720d40c815)) (.fork (leaf 0x15a27446885) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x820e418821) (leaf 0xf45e1258)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xc958b240)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13a844)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb155b2b4)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x10a60d264)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x12689c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x141e7c284)) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1021f43085d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x2b3))) (.fork (.fork (leaf 0xda14426845) (leaf 0xfddf425e)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd55a3246)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x10c175) (leaf 0x1306594b0)) (leaf 0x1181f7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbc5712e0)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x114e2226a)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1298a2)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x1576a7290)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [10, 12, 26, 28] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 7 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 41 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 22 2 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(prev h 36 5 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 47 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a25449885) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf8dea3d2)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd0599244)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12a64d276)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x11b886)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x10e615428)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x14ce9228a)) (leaf 0x2023fc7c8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1e23b4588ad)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x104e02262)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x136e6627e)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xc257d23c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11c63126e)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12b826)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x165ec4298)) (leaf 0x2a04c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 20 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 9 2 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 7 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 26 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 5 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 30 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x9a11406805)) (.fork (leaf 0x1922a444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf0dda3b2)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xc4581300)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x11f637270)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1f23a46c8c9)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x107607262)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdb5af35c)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x13a66d280)) (leaf 0x1181fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x820fc1c837)) (.fork (leaf 0x1aa2d44c895) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xce12423807) (leaf 0xfadee3da)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xd259d338)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x10316d) (leaf 0x12ce52278)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0xb956b2d4)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11161b268)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe55c3250)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0x150e9a28c)) (leaf 0x2023e478881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 18 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 12 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 4 (by decide))⟩,(bitC h 60 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 35 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(prev h 2 5 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 27 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x820e410819)) (.fork (leaf 0x15a2744680d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x18220420831) (leaf 0x12d82a)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x121812)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x126e46274)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x11a884)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x10be10266)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdfdb824c)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x145e84286)) (leaf 0x1fe3dc5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1422644a819) (leaf 0x2bf))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x130830)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x124898)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x13e8cc)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xbe57523a)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11762726c)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xeb5cf252)) (leaf 0x20230458841)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x14a8e4)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 42 6 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x3a06c0a813)) (.fork (leaf 0x15a2744888d) (leaf 0x150870))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xf3de0258)) (leaf 0x1b232444849))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x120810)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x122e3e272)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xb0559232)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x109e0c264)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x142854)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1ae34c2b853)) (.fork (leaf 0x16e27c4b817) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12f82e)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xd4da2246)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12fe5827a)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xbbd702de)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11462126a)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xe7dc838e)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x1488e0)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 0 1 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 47 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1422741081d)) (.fork (leaf 0x16a2644a893) (leaf 0x15587a))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xf85e93d0)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x122814)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x129e4c276)) (leaf 0x2023c4778ed)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb6d662ca)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x10de14426)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0xe1dbc24e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1458da)) (leaf 0x2023fc7e8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1622b4548a5)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x131832)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xd95ab248)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x13f84e)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11e88c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11b62f26e)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xee5d5254)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x15226444885) (leaf 0x14c8e8)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 20 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 1 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(inc h 14 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 30 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x12223c0880f)) (.fork (leaf 0x19623c4688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1821041f839) (leaf 0xf25dd3b8)) (leaf 0x1b2344648c7))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xc6d8630a)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x139842)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x2023fc788ef)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xba15429845) (leaf 0x108e0a264)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0xdc5b1360)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x13be704de)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x19a32c2684b)) (.fork (leaf 0x16e2644b893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xfc5f125c)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x123896)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x12de54278)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x11c888)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11361f26a)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x153ea028e)) (leaf 0x54028))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(prev h 18 7 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 6 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(prev h 39 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1a626c4b893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xf75e73cc)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xcdd94242)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x128e4a276)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb4d622c2)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10ce12422)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe0dba24c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148e8a288)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1d232454889)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1025fd260)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd85a9248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x13466127c)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc057923a)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13783e)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xecdd2254)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x14b8e6)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 20 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 1 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 26 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 4 5 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 17 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x13a2540e815)) (.fork (leaf 0x13a2344280d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1821041c831) (leaf 0xf4de2258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xca58d240)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xea19431845) (leaf 0x124e42274)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xb255d2b8)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10ae0e264)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdedb624c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x142e7e284)) (leaf 0x1fe3ec7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1ca38c32863)) (.fork (leaf 0x114197) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xfedf625e)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd5da4246)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x130e5a4b2)) (leaf 0x1f23a46c879)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xbd5732e4)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x11562326a)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xe95cb252)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x157ea854e)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 19 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x820f41882d)) (.fork (leaf 0x16a2744c895) (leaf 0x15687c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12e82c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xd159b244)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13c848)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c815) (leaf 0xb7d68236)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x10f617268)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe3dc024e)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x14685c)) (leaf 0x2023f47c8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b8b3)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x105603404)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12581a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x137e6827e)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xc357f2fc)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x1388c0)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xefdd8256)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x14d8ea)) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 44] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 27 2 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 18 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x372c4ea89c31bba37544bb895f12c225344a080b5126d37566cd8dd11b86371c63b8dcb1b8227546ee89d7137e376c4d589911baa23f44878dd9123e24bc4a14ddd938a270c41589669bb727144e18999106e266a6eccdc31b8e31dc6e089c5138626444c9897f130225cc4ae8dd511fa243c48f892f127e24dc49c80e5090a1f326eac98112fe27144e188f511ee039c24387cc9ba3366c6e889c09b3726cc6cd89b49ba337446e58dcf135e26c44cc899b1baa25044b08c711322375e4bf8831130131c663889769bab266c4cc8937103e24e26e7cdcb1b9e251a6e5cdcb1b8224c26e5cdcb18ee24826e5cdc71b9624426e8cdc31ba1371e6e18dc711fd370e6e18dc511d5370e6e18dd31b7e235446b88cd119e22fc45588a51002229a6e8cdd11b8e372c6e78dc118ee265c6388977132a26044bf88ff12222484498894712c225044a18937127224bc48f890f11fa23d447b80e909161f32638cdcf1b8637146e38dcb18ee37046e48c711b9a251446a895f11d625e447f895b1222250449089309b9f373c6e089329b9f373c63b89229b9f372c6e789129b97371c6e589029b8f371c6e288ec9b8f370c6e388da9b87374c6e188c09ba722e46ca88ba9b9b37344b34dd19ba2370463b8dcf1b9637146e3897b12fa259c6e4895f18e2251449989231226240c47688d91b9b233440588ce98e3259c49b881d127137264b3894d1046253a6e8cdd11b96373c6e08c771b8a370c4b18965129a253c6e488ed1206244c4918933128a251c49b89311242244447f88eb18e2230446a80b7119931c645c8c71117537266e38dc311b2236c46788c11a0a22ea6e8cdd11b8231dc6e78dcb1b8a371c6e18dbf1292252c49b89331246244c480890311ea23b446c88db119a230c00c88a51155372e6e28dcb11dd37164718d9711c937466e08dd1126937064938da11251374663b8dd1124931de48b8d99123137466e78dd11229373e6e78dcb120a241c47a88ef11c631dc4724dd19ba2373c4844dd19ba237044794dd19ba237144704dd19ba237244654dd19ba2373445b4dd198ce31944514dcf9b82372c4784dc19b8a370446f4dc59b9237144644dc99b9a372445a4dcd98ca318c4504dcb9b82371c46e4dc19b8a37044634dc59b9237144594dc998c6318444f4dc79b82370c4624dc19b8a37044584dc598c2317c44e4dc39b8236fc4574dc198be317444d4dbf98ba316c44c4dbb9b7630826decc1f1b771f9460e4db19b622c626dccdb1162d36de6d88b149b6b36c45894db3962236c63ed8b0e9b5f0024431800a9b5b0024430800a9b57002442f800a9b53001442c80069b4f001442b80069b4b001442a80069b47002441c800a9b43001440c80069b3f000440a80029b3b000440980029b37000440880029b33000440780029b2f000440680029b2b000440480029b271f9c3ee87f69b231f943ed87f49b1f1f743f387f29b1b1f6c3f287f09b171bfc0054d898dfa002a6c3c6fb0015361637c800a9b071bdc0054d818dea002a6bfc6f3001535f6378800a9af71bbc0054d798d96002a6bbc6c9001535d6363800a9ae71b140054d718d86002a6b7c6c1001535b635f800a9ad71af40054d698d76002a6b3c6b70015359635a800a9ac71acc0054d6180161ac40044d5f80161abc0044d5d80161ab40044d5b80161aac0044d5980161aa40044d578d1e001a6aac68d000d354e34580069aa31a240034d4f8d0e001a6a6c685000d352e33580069a9319a40034d478cce001a6a2c665000d350e33080069a83197c0034d3f8cba001a69ec0070cb6001269dc0070cb2001269cc0070cae001269bc0070caa001269ac0070ca60012699c645000534c632180029a5f154c0014d2d8aa2000a695c54f000534a62a680029a4f13240054d25898e002a691c4c500153486261800a9a3f13040054d1d897e002a68dc4bd0015346625680029a2f10c40034d15885e001a689c42d000d344621580069a1f10a40014d0d8822000a685c40f000534261f980029a0f0fc40014d0587de000a681c33500113406199800899ff0cbc0044cfd865a002267dc32b001133e6194800899ef0c9c0044cf5864a0022679c323001133c6190800899df0c7c0044ced863a0022675c31b001133a618c800899cf0c5c0044ce580120c540054ce380120c4c0054ce180120c440054cdf8592001266ec2c70009336e162800499b30b0c0024cd78582001266ac2a10009334e14f800499a30a740024ccf85360012666c2990009332e14a800499930a4c0024cc785220012662c28f0009330e146800499830a2c0024cbf800a0a240034cbd800a0a1c0034cbb800a0a140034cb9800a0a0c0034cb7800a0a040034cb584de0002659c26d000132c61358000995f09a40004cad82da0002655c16b000132a60b48000994f059c0004ca582ca0002651c1190011328608b8008993f04540044c9d81fa000264dc0fb0001326603e8004992f01ec0024c9580f20012649c0770009324603a8004991f01cc0024c8d80e20012645c06f000932260358000990f01a40004c858002019c0014c83800201940014c818002018c0014c7f800201840014c7d8002017c0014c7b808e000263cc045000131de021800098eb01040004c73805e0002638c02d000131be015800098db00a40004c6b804e) (q (ReplayFast.packedGroup 6 0x3e2e0708ee31b193e262de85ec9f0f1d1443d873c9f0b09843f04f838e86221439f4f819bde1f4a7bfc12f1b213df625987cd0fc63dee02882dd01d93de604080931b193dde7bb83830fd53dde3ba87810fd20e043eb4f739ee61fa27bac7e90ede3dce38087969ee31b9c73f87689edf0c2c3f14f6d846608e43ef87e10dd63bca7b5cf670ffe37d27b4c2b90fc53d9e3e58c8b192a00727a6c0f70f993d9644487e11eca1f2c7a682d30fc53d9632882770fbd3d8e3e58c8b192a00ec6fa4cc9999233646458d8c9ec319f47a04f5f9e663cac72f4f5b8fc60bbc6388f5b1ebb193c3f04f5b8fc609ec6384f598e921da27abc4d70f9d3d5626b85409ea7159c2b68f5183921f5a7a7c55f0f9d3d363f0823704c13d2e6ec80531e933c8c3f04f4787ee144a7a2c7e104ea3d0e11682609e831b943b04f3f81da1f3279ec08d00fe363279dc7d50ace173c2ce4f39849e1f7a79bc7cd095221c42554f35867e0ec2799c72d0e4a364a798c47508f61fba744c4f31d113cbe2ad85ea9e5b1fa41ed81d306f20ed442983b29e571cc43958d929e5321041d94f2789c61f3a792c4490af53c8e3e887190ab61502745c7d51d161672790c19f0af53c7e22484df0b053c7633e82bf0fbd3c6e3e886e10daa14446c985411afe152278cc7cb100e3c5278bc3b70fd13c5600f87ca9e1b3c345d24f0b9e162fc2789cf0d174d3c467868ba89e1f3c2c5f94f0d9742369c5d14f0b97da36b45f74ea58a523a92784c2e9059a0c2a783c1fb0faa07ec0fb81ff0fae159c2cd4ebd9d7a2ee2782cebd17753c0e75e8bbc9e032f2417b8bca9dff0b5414b4efd83ee08a273cce790966032a77dccdf1b193be63ec87c907b21fac2af8ef78b7a17ba77ac3d90fd53bce32587131de3157c39d4eef8b661f5a776c439089a363a775c6a30d421fa417187e09dd336941a782969dcf1f442a085491afe3a92772c2530fbd3b8e23f80e30fad3b863ec84b30bd53b7e6d3836305de0a8a76ec3ad0fd13b6e1bc83b09db316ec2f74ed7856a1f7a76ace450ec235ac36c8d929da70abc1548d8c9da30de41c187e90e461f043cb4ecf8fb21eec766c5c10bdd3b2e3e087609d930ecc3f44ec78cfa19ec0654ec5875e1fa26fec7d70faa15dc6fe4ec389fa04a43ea4ec1896617aa75fc1390672056a75ecbb51b522eda75dc4cf0a353ae62af86d10e7539762988e5c9d6f143427084cd1d6b1cf439d8d711af6364a759c7cb0122047400d4eb18e461e3a757c6930d32363a756c5610f9d3aae2bf87d29d531a5c3314ea78f5a1faa752c5211b253a8e2b387d703ee37ca750c7d31d3f159c2c04e9d9bc6110c21f8e9b81da3a6602887ca9d2f1d9444887609d2b159c2c04e8f9b561c3c7474e8583ee07d474286d90fd61f543a687b3036e1da2749c6750cde363a748c03b07fa1f2a747c6030d713a160fc81f503ee1fac3ea874d0f9e39543d98e851b261dbc39287ae9d0b1f543f5874d1aba1ecc7424e8d861621446384d119a22363a745ce551d1313ec6c94e8781161f32742c1b70f9e1da472a8e838daa1b846c94e8183ea080c6fc4e7f8eae1d3c3ea83650fd539f61bc83b29cf710042894e7982221f8a73bc7e3060a39d616e82d90f9a10943f04e7389d213446c94e718f2e1fa2737c7970fd139b626d84cb1b2539ae3e784010a2a144c68d84db1b2539a63e8812302b1399e1bd87810fd539963e881611cc704cc09c8d909cc3016c3f04e5f87a21faa72ec535026a364c6d68d909cb70ab41538d8c9cb31cb436787429caf0f3c3f54e558faa13cc2b4859c9ca70d0c38d87d09ca31f4c26f8e4f888615ea726c7d9020a17aa725c109021639262f587d89c8f1f143ec81090fc539163b3888d0ec9390e12a87de9c8331646344e3f98ae31a26cfcd9f170138f66cf8b7e9c77367c5be4e399b3e2dea6cecd9d14c938de6ce8a629c6b36745304e339b3a297a718cd9d14b938be6ce8a5a9ba337444fc4dd59baa2792716cdd513c538ae6ea89e09c5337544ef4e279baa27726cdcd9b137d38966cd89bc9c47366c4dd4e219b3626e270fcd9b136d373e6e789ac9c3b373c4d54dcb9b96263a70dcdcb1319371e6e389589c33371c4ab4de59bca24f270bcde5127537066e0892c9c2b37044954c7798ee2472709cc771235370e6e1890c9bbf377c47d4e119bbe23e26e2cdc511d1383e6e288e69ba7374c45f4e0d9ba622f26dfcdbf1159382e6df88aa9c13316c44b4e078fce1e0a702c7e70eb1380e3ee86069c031f941ac4dff8fca063a6fec7e5031937ee3e5801b0ff200726fcc5ef0fb137de1fb84031beb00943e54df38fae0de4099818b039537c63e98def89ae15ea6f6c7d303f607dc3ea87d70ace15fa666c305199a0c226f5c4f509fe364a6f4c7df045a09d41274de7834e1f4a6cfcb771b3e2de26ceca571b3a2962638c3070fc5373e6e589931b9e31c26f0c0b101661f546c6845b1b4a363a6e5cdc71b9637826e7cdcb1b9e25826e3cde51b8e24fa6e5cdc71b96250a6f2c9371272378e04787cd089602543e54de192ba25cc4ba8dc912ad371e6e38dc1125d371e6e38c77123d371e6e18dc7121d370e6ef8dc311f9377e47a88f71bb337643e6841f084e1f2c02c87d09bb3015402e87cb08461f426e8cdd51ba2279a6eac9d91b46276a6e8cdd11b9e) (ReplayFast.packedGroup 6 0x2af456350dd957a2b2286dcae315d143665718aeaa1af2b8c57650d5a0aa2bda869d05515f143468298b9ca19f414c5cf50cda0a22f12865d051178d43268278beaa18f41345fd50c5a096300a861d05714e9430682a8afaa17f411c61e4dd59baa27da85ecc23184d42ee8228c2e9ba3374450750b98f8a400273dce7b0f9d42de29685251b253f967f282f70f6142d62b0909ca16739843e84ebb807200fc75d87caa1630d241a58d90a15f1f4438b87131cc2056a856c7d10e2e1c4c7308158a1570fa41f387eea1531f4402d833f02b1429e7d681c8a14b0d443b050a38f9a0b4406d80f2a1431cec2b187cea13f1c542ad873aa1271ecc849509d89be135c3e587d100a239a284dc5830fa5426626f87caa12f13c426a8d92a12b0aec3f15093836e06ac3ea874d0ed142463e785151a36144a778c6e71de1421e0d890869fdf3ab47f7873aa11f1f3c373908d8abe144a845c7cf1d5a1b9c28950158e9a1da2843c7d3210e40543e68399072e040480687cf036e06ac3ea85670fae0de43f587b30e9a1b9c3b450898fa61604689857aa10f1f4438a90150f9a04043e8838b072e0e640d887d3210e42242c081ab0f9e1f5481485671d0a1f5a844c7d31bb23cfc6f1857aa10f135c3e7506d8fa237742a28d1d20d93e663e68dd908423e62842c7691f2f1d343f550158fc60adc3df838b10ce0e5c80a87150f361a743f0827520e5405680a81b10fa541ee34e907aa1073a246c984cf0a2d40563f182b707160e5443383970732405434e87e104ea41ca80ac7d10fc61efc3cd87130fc2417413a87cb060a112480a821b210605640cd8f271f2d420e6ec805b0945420679287d2a0ff155c39d507d9aea364a83dc7130f3541e6289851b0daa41de6918d92a0eb1c4c3f050738fc6043418250719d121662837c4df09ae138c3e587d100a2056a836cd851b2541ae2b4857ca0d31fac1bc87d69bdf37bc3e9506780a63d12832cdd91bb9418e6488d8ca0c308b43f0505f88ee11f46c7505d8fc2015c7a2505b89c213347995059823a1f2a70ecdd9083610947a287ca9b9f07f42e987d49c170c243f14dbf8f96006c3fd80209bbb15043e84d9b8fa214842a34dc581be36326efc17d030a1f543a68ddb9d1216726e6cdcd12dd37466e88dd59baa376c6e38de51b8231dc6e18ddf1b8a374c46988cd1b3627444e18e19017225326edcddb1b96366c4e88ddd12dd376e6cd89d31c4a27446ed89a69b9b37346e48e1912e137366e68dd311a637146ef8dc318ee37046f28dc912a5374e6e98dbf1c1222544498e0b114a1ff44534d9b9b36373c70d898112fe38744cc88311335415e3e790570fa229a42ac8a66a0af299c7568a68a0ab41543eb90570fb22bc40fc8aeea0ab41543f58af10ba22bba82bcaf11f422bba82acaf11f362bba829cb971b4a2e62828c7e320a21f345e082df177d41465e08eeb177d413e5f28dab17cd41365fb86e917e9412e5fe8daf17fd411e82387d720961fa461c8e67186d412e61b8c39208e41263be87d6a08f30e47bb8c36a08b30a473f8c2a9f831f3c3768fc09a130b7416f8fc69a1b343468487eea08706841b68760a0831f3407880ed102e330e1828309199a330c66e8d8ca07f39fc3a68e56a07b1f3c2aa8fb0a0772c6c2fd8b1ca0730fd43f75037814a02a43f6503589ae144a7edc7cd197e32f465d81d71fb540ce08e815aa06302040498fb499a31f546698cd1034540be3ec8113045140b62cd87d4a0570fec3e55025a04a1f42814c4d70a8215542ac902784521f62812c5551ea9405e3eb85bb202d408e6d48d8ea04315b40c487d4a03f135c2c1501d8b061f4a80dcc4b189d40660e881e70fae14a43e850178ace3bba80ac113096e1f62809c7e90d3a3f1a808c1cb0fad403e12387eca01b15fc2c08de310da3a6a7aec27b1eb9402e39f88790e89402619d8d90a00f400c15b8760a00b02140798c970341400e1f08fe2a0031b9c3a14fff9b42363a7fec9fb09fa27f27fdc4f90fdd3eee3e88fbb02c13fe637487429fef200c0784ff58fc218f4441863a9fe70b3c16b8d8c9fe30fac3e54fef8dce1f3a7f6c6e70f9d3fae3cc87e89fd31b9c3e74e4384a21ffc7214fe79b8a377a7e5c7cd00a23f2a7f2c7af0fd53f8e15983049d5318047544fe19636181458e4fdf96522cac120824b0fd93f6e3e68fad1fb53f763e682ab1f923f6e6c6808501e53f667ea82cd05aa3ed46c68fd7854a31c27eac309060a0aac7da4fd19fa21cfa7e9c7cd1e7e03c404d8fac9fa309fc7c187de9f9f113c2298d8e9f9b014c7e5c0971e7d3f2615282ab1f593ab60b98ead0fb13f1e3c987e89f8b18f43f04f999e7e025c3e54fa19f423e627e1c7e9059a0eb27e0c7cf09b20fec2894fbf8f2a1fa27dec7e104c6201c1334fbb8fa220140ae4fb98b7a17043eb817d0fa93ede04e80871f6b0ba41778d8c9f6716743ea4f2589be3c92784c3d91e113ec63e784010dda144a7d7c1051f3a03ca7d6c0d501b636327d5c7d7038e325c0e54fa98a8a15046c28e729f4f1c5438d8fa587621fa27d1c17d0312160a7d0c2030b7e1f5a7cfc4b31e7e3e7616e87e29f3707fc10387d91f33170c3ea4f9785b215ec6f184490f9a04347cac05b01d93e4e3f487730f6639c27c8c7bf0ed53e3e33886771b1d3e363e187150f1d))) (q (ReplayFast.packedGroup 6 0x467a7f3cfe7130942f685e89849b87370c4c251a39fce262a8d0d0bd1315467e6e1898a9b9b370c6e650bfa17e311a704d0bf188936ee60a8dba9c2f304c6dd50c9a192302a87bd0f71815433e8678e16a1eb43d470b4e0fa19e2f4a6cfcb631b3d43965b190e49c232d848724c77967a2d3a70acb3b169d435e59e8b509b6336c45935055a0aa2c9a86ed0dd21ad3c4e78990d6a1ab437486a4dc19e264352862ca87153d38965438aa09b3b28f46ce50cd947a43326e8cdd11449386e70d8e249b97372c8624fe79fce25aa6e1cdc312d542f66e190bc9c5f31246274e0d914e383285dc8a72175413e8278c08a1a343447174e17a1a22f526f2d0d1179d414e8298bcc9c5f414c5e84dc39b86254a6e3cdc31b8d3f9e6e18fe6a17f30d485f50479866411a6ddcc1b1b7536f660c8dbca1932f7c86450f797ba4322867cb8f219d43d65c690ce9b3f2dd46cf50e596e6367a71ecb711c79438e5b78e3c9c772db471d50c396d638ea71ccb691c7136c65868db0a0ab2c2c6d84db9961236e2874cb071b7136de5828db69b6b2c0c6da4db3960236ca86bcae121ad435656f90d6a1b32b7486c50d395b6436286dcad921b5430656b90daa1d72b5487550ed95a643aa709ce1321d93c3656790ec9c27384c56850dd95764372789cab921b9437e55b90de9e232ad486f50e19566438275ecab121c143c655790f0a1e72ab48784f059e0a43ca877caa921e5384e70990ee9e0b2aac709ce1315193c0e5488e139c2629ea828ce1314fd36765298d9ca19b29546ce4e3794a238da865ca4f1c6d38d65268e349c63292c71a4e33949238ca785cf0b1c61415e5228e309c27384c82b4f0b948e384e7098a2a9e1f28bc709ce131429413650c8e139c2627fa863ca031c27384c4f64e299c2627c2716c9cf1c5938ae4e68e2aa097412c7144e27939238a2709ce131c4d412e70989ca9c4b26a471250c5934e3892711c9a51c4538864d18e22a1cf439c7104e1f933e3882709ce131c3d439e4d08e139c26260a6e6ce13130d371e6e38dcc9c3338646e64e139c2625a285ec96d1c27384c4a84fe79c2625526e9cdd31fcd38fe6298e3ea08b315471f4e0d9126383285dc8951c1936ee6dd90ba9b7b36f48224dbb9b7642f26decdbd21cd432686490c4a09f413c82550c9a192431a827d04f209943268648f0ea09f413c78550c997c64322827cbe1209d433e86790caa1a343448665053a0a64142867d0cf1e0543468688f04a0a7414c75e50cfa19e2eca868d0d11761414e8298baea19f433c78850d1a1a23c4a829d0531e19433e5ca90cea1a32e4c86850539722414a86bd0d72181436686c90d2a1b7436c86a50eba1d643a2876d0ed20a943be55390ee9b3b36748614e379c6e438a71ace3521c938ce71990f49c6338c487b5057a0ae290c7174e27938e389a70fc99d1c3d370e6e18de49c27384c70b4dc39b863702709ce131c29370e6e18c769c27384c4858e1111a2383a706ce0d1c1222a2824cf77209139066288e41189a312c6248e3f18aa21a46295043a0861f4a806d00d0fa540a681487d09fbb0a947ee5079a0f21f3a820d0410fc5330e6458cc29efb12ec7be4f9f89763e7a7d7cfaf0f993ea67d487d09fab3f543f14f1b8a1e3c6a77cc3e31df13a8e0f48ea29d6f143c75b4f99884a3e62856c71521593d2e0288f4a9d5336947544f259e4a1f4a801d0030fc53c7e78f87d2a33b3b643ec4eff9b4a3bfa75fcebf0fa13a5674a87d29a1b34ac686519b8bde1f6278ccf191be93c2678487e2a333071c3eb5197838a1f5a8cac1a30fa9464e1e587eaa32316dc3eb518f8bda1f628c6c5470fa1462e2a187d0a31315143e851878be21f628c2c5af0fad460e2d887d6a303056c3e8517f84a21f7a8bec7ab0fd545ee25487cca2f300843e55177803a1f2a8bac5970fa945ce2da87d6a2e315f43e9516f8b3e1f528b6c59d0fa945ae2cc87d4a2d316043e951678afe1f4a8b2c4a50f99458e3c787e8a2c318ec3f0515f9b4210ca6f0c0a31bc145766d686cca2b7369c33651598c361f7a8abc3cd0fd545561e487eaa2a70f4c3f551518c7e1f828a7c6410fc1453630f87dea29736ac35c51498f221fa28a3c1a10fa5381673f8e049b333664036514582c21f428a1c15f0fa145060b187d0a27f05643e8513d8a321f3a89dc30f0fc544e61da87e8a26f14543e751358a361f3a899c5130f9d44c628b87cea25f15243e8512d894e1f32895c4a30f9944a61f687ca999b33343f1512781e21f32892c57b0fa5448e07987cca24303d43e6511f860a1f8a88ecda5052d446e18687e2a23309943f0511781de1f3288ac0230f95444e00d87caa22318743ef510f8c321f7a87fcd8521fd443613d82750e761b6c3ef4e5d827e3972885c17f0aee1f52884c6d90ed1441e31c87e09ccf3ddc73387d6a20b1b8c36b8d92a20702840578d8ca203369433150ff9aea41da87ec7cf1d12146287dc7d3087e37c287cc5290e16152a6e9cdd311a5415e82b8a6aa1ef415c53650f5a0ae29ba879cabd158143c655e8ac2a1df2af455f50ed95c62b92875cae315cd415682a8af2a1d3415457a5053a0a62e6a828d0511785413e8278be8a09b41345fc504ba0963002873cc23184941168228c2ca08f411c61d50e5a0ae29c2871d05714e5438655e8ac4a1bf) (q (ReplayFast.packedGroup 6 0x147c2939005200e442c3e58d330faa3bbc0298da51d1235548b75217810a026c69951b58f9e46d490b8efb0ab647a43e98fdd06a212cc3e6906709b21f2c7fb80970382401c3eb81b3240546d63e78efb09ba485e8e38efb23d21f4c7ee8351242d3bee3e891c78f8a1f8c25d84b30f9a0b747ee83e123d21f4c1a891c7200a48047ae8fcb0f961f3c1fb855f23761b9c26784e5226e3bec3f58f330e793bee25d87e309661f3416e8fdd07c247a43e98351200a48042af83771a66396c65b809b1dd23bec803825d1bb21f543f08e89236a18143819150a38f12ec3f184b30f9a0b748f487d31f961f2c08f91ba9fbb3f742ad91c7241e1f148f487d30fc612cc3e682dd09761f3c66686e709b2136c26584dd0f963fdc04b8f3f1bb2014c3f0871923be1f5c9028e6d238642943b4846d1af244da8e1c7cf200e1f548e18e8908da44da7eec7d1199b12ec3f184b30f9a0b748f487d31f961f2c907811f238e1f143e7855f0dce133c2728ccd1eba4762803c7d31086451a8e3d20f0f8a47a43e987e309661f341c383d907c61fac8e3855b1bf23ee43e790678fa6136426e87cb012e451a8e3c7e3241e47a43e984b30f9a0b7425d87d1023e3f2c3e587cf0fa20f643f583890f8a1f3416e855f1df21b9c26784e50fae3ccc8e38cdf0fc133363f187cd05ba1f4c7e587cb223e333484a90a5200948566b2873a9a37347c68d916c99bf337c3a1520f8f8a47a43e987e309661f3416e84bb241e156c90a90670fc2485c1c391ef0fbe479c13a8cdb223e410484a90071fba37648f986d91dcd485e8f487d3242e1f2c25d87e309661f3416e90670fc2156c7d892191bba37648f09040a4331c541a08edca42f12cc3e68f4b012e3e7a7d8c7e309661f3416e83891f61419e7cc8f229f631f848dd8fb10f96419c3ef521589761f8c25987cd05ba47a43e98fcb23761f2a909c6e5213d48467ae82750e761b943ef520fa3d21f4c3f184b30f9a0b7425d87d11f9646ec3e5520d8fc61f3402d82752081482e0259180999b1f8c3e6911f1c1633348208cdb1b1a016c15591b50fc148263a6902ca40f3a2489b50058fa640143e652058fa21c2c2949188a40746743ea51b99bb246e277dd1e90fa61f8c25987cd05ba12ec7cf9127010a026c77d52018fc6447c7058cdb1cb547fe36986df1b253b9e77387d6a3fb157c3e751fba0d237e28f0c7c51eba1f442ad91e10e761f8437282750fbd47e636f85f7229547de3e786eb1cf547d63818d92a3db2f248e68bca9fe3376402d80511fe147a625987cd23d247b48f491baa3e71d846b587669fe33fc42fc87e0a3e31a44391879aa3db1f2c7a591eca3df19ec7a051ed9f3e47ae6f18097224947862108f22a39b1a9c8e651bb8f9e0fdc84750b5981e1ccc6064e8f8db23a3a66fc8890e793df680187dea3d312cc25d87e30f9e1f3416e84d70fa247a41f084df0f9601448208f7d01063fdc66f80991a661fac26b87d10f9a0b743dd90b506863d7477850b589ae1f443e6909d216a41bc8dd87d7043e47828f4c7cf09be1f2c25987cd09ae1f4425d87e305ba014427084cd23d24104373855f0f8a3d748ec51e989ae1f443e682dd07123be484e906f23761f5a8efc7e305ba0de43f58f3323be1f8c7e48faea3cf1f8c7b7884d1c1547961ec83e323c21faa8f1c64b0fc13ebe7e8911e9fef1f8c25987cd05ba12ec7fb8faea3c316f48f04d0b8f7a3ccc39f4c9d8fc632740668d0aa3c31eec6fc51df8fbe1b943258746a36b1f7c33d91b4a3bb1d4c6c951b58fbe17e437283f92369476e77b87d6a3b33ad43b44c97992e323c8ca51d78e921b4c3b151d58da6474e3a98764a3a314a46c951b78fae399c83491b6a39f08c46c651cd8d4a363a6a8c7c31bf147165aa862716a5384659c8b351c2247126aac7e108a23f3c3f78d551aa2191c7e251cb8d9e1d243b451c98e921db28e3c7cd00b642a48dd9180a38b2d2c5a38b5d16b2438c8618b8b1712383c6f28bdb21ed39863f18e610f9941a62dd85c120d1470e36787431ae21d8a8e0cf330fd546fe3f187cd0dca1cec730cf5d0c96398482051519eba3f4413a8d8322a146f63f585bd0fad46ee0a281c3224d46e629f913ea36f159c8b94d4da20e454469f8d4d1b1d46d6325910ea3671f548b791750ace1d34834504b86f21faa873c08301323632699c7e31f6a342e72d8f6ea29f1f843a0914f220e342c6998e2988321fba878cb1f165936ce58f8b309c27384c6d94f0d9e1a36ca781cf0321e1413654790f0a1df2a3c8775057a0ae29f2787ca1714593c2e50b8a32a0a327bc5004e2793de281a70fce1f1c4d384e7098f059e0a3c0e78190511e163c3c863904ca01b40343e650c7a18e38a4873904a9987330c3f14faf89663eba873cdcd21cd370e0d287d89f1b3e343f44dd39ba6370a8cfcdd3233d371e6e98dc6a343374c8d04e139ba6384a782cdd31e093c0e6e98f02a0a3374c8284f0b9ba63c2a787cdd31e1d41366e9904ca18f374c8634e299ba638a2825cdd32095439e6e990e69fcf374c7f350bd9ba642f26e6cdd31b99468e6e991a29c33374c70c51b18bb21e1a8d7c5d90eb546b639a8608a3571cd420651a98f0a14e28d3c20906b546961c281909b970e141a34dc79b8e372a8d0cdc71311468e6e391a29c3338648d0519f9c32) (ReplayFast.packedGroup 6 0x383a868d2c521a149b6936927d1e09431e936927d218d37466e88d9ca19b37448664dd3a4fa374a8cfd27d233d3f9e93e8fe6a17b49f485e4dcda4fa373270cd27d1c31389e9368e269b8f371c71651a1a4fa468287ad2c521e93c0e936927d1e05433e96290cea1934b0c8645051a4da414287bd2c321ed413e961904e9bcb4b146f25053a58a414a709d27d24da384a978d26d13e54bbe93689f49bab3754506507585b641d497552eda2d216a48c652eb85be0b748b1524f8ca2192c927911ea5d304743e785550fa140b6885817d1f721f543a68fcf20594b9e38a8e53227d3a4674887cea5cb3e6c3f585c10b7a1f5474087d6a44f1c5491352e38fa215748c64e558faa1d3472a52a78fbe17e49534caba27e451463a8cab0fd94b867788d6723b14b7e7489136a5bb0d0c3a14f3b9b9e3cec8b78eef1a96417a96dc43f22cd4b663e6905f22f53e4636787511f214b5e73f874d1cbd4b5631286210fdd41e63709078a5a7157c2f9517d8fd61d348be52d189ae39a28c2c44909be16128c1c7d7230621fc8c252cf9bb2109489f52cd9f9e363c3aa8f06a59708d42fd87dea5932d543148b5298f345dc6fd8c790fd94b1e2fa9100a2a307940f591510fa5386e34a8dd78ef63f1a885c18522161f5a6e8cdd5142237426e3d27d1b8e266c4cc8dd71c354a065b2928116cd4b165d5909517594b0e6038e53180937566ea926d8f9e27a493689eaa4fb233c93e87df0f9e101c466527d919e00fc4664e1ba342386a7d8cfb124fa1f7a960cd4f1b1d49ae6ec926aa57f1f3c1fb84d922654af63e790ad23c23c9c898528b9dce4a2c3eb52bb8e0641f466f52b98cfe4aba95bcb1b046a2c72853d0a70fad468e3f482e11db94ad61b78760a0b3016c1fb905908021f7c1fb92b49c3338646e491a2a56b1f2c04b840307ee4ace3e592b1845a444a729ce530e2e1fa2957c7e304ea0b6c88f52ad8e061f82955c769110e1d9a6e7cf9b1b9d4aa6744857522d94a9e1fd910e9f2b0b847ca518b8fa2462c43b9188a54b15c48b352618fb206dc93052a38836139c6ee52718f9e49c489e52a1a162397a94fc4e50c06452a94cc6e125314a7604f8d8ca5374a241f287e2a5131a7494487e0a5331d343b652978272404294acb2b10962ca2949cb1b04762c72948c8511edd4a3e266901ca4ff46844c0897f090249fa946c98108fe25fa925c9fd249627ea945ca291cba289a75fd1811d7e04cc6c85289a50a09d43f1528797922f2c17d82f91b194a16929911ea5072534058894ea4ff259c8cf927f12994a065aa884f16a549fe4b3919f2342253c4bf8ee324dd49f658d85fd163937fe3e990211bfd49ee36886dd1b2537ae4fe8deb13f549e65958245165149de2b48d92a4eb3764929926aa4e71f3c87e8e8924e321bc89a526f88aa3782936cf2709ba1f42935c4a11e7d495679f883101f1489e7998742999b1de43b78ccca4c349843e787e9244e494c3ec8fbf22c635f4373870d0ed206ac92a87d4a4d31384933c4cd1b2549963e787010e1a364c26690fca44700f491152518c964942931c7cf1d2200e484c9132a4c306c43ec525f96aa09645a9525d8b9a1d348b6525b929a11544a752599b4642c2923c481248d495e3ea87d31d1649568ef91dca4a73bac34f87cd24a31f8c927c2db0fc1377e3b9876f1bbe1f5a926c74d0ed1492e6f58daf1d85492627387caa48f3e2c23c8da71b1d491636792438ea61da288cc7e90ee639ba681cd03223149060598d8c9e3b3c7415a92390ec548fe7c58f50a47b1c2438f8d92a4773a243a9916ca4731bb43ef4dcf9b9e1faa811c45b20463632918c503246148be91787e8a46f1f3c74492209c0b1f3c37391e1244146be2eb91af1c0948d63a88d929c1f2cd45a38b5f21c62e2c70790f717b637945c490c316b22d6c5aa8b531686095c5978d8d16560934594523397922f2c17682f11b1948c62808d92a45f1dcc7df522d9c2e48ae60790b1181933363f581f70fad489e9138ccca453022484c9124a44f06ac3ec5225890211e46c75223806a1fb274dc43b1d3548863e7913d10d644da90fcdab216148763e58039045a015c759521b8fae06040999010a3c31c043868e88a01f403c8bf52199c2e38227d8cb1b045e2c72773ca290276289a8e1c827204d48161168057222533363ea87cf199a1f8c90287eb0e9a1b9c3b452058fb23c743e783df20e61b9c3b487530eaa48143ec87e90e1a458c7378d3f1a9e363c0d8908909c21f4a902c7cf0fb21fa47ae81b123be364c3808f731b021d128efc7d30ad213348b44ccd8f9e1b9c3b04ffb89ee3fea907cd850a661d1432387ee9d5b3ab43e84e9d9d3a454621f87cca40714d42988d929e4f3c9c08f87d29c87390c3ef4ff7844a392274cc43f08863a643e64d5594ee408453c4fdd96aa2d4c7ee86230fdd401e6078f2b1819401617982732275403e11f900ea4171f4409b920aa0cf3d7439d4f7f8f9e13648dd4ec39d863dfa90bc1270fd93d0e3f080571e8547468c68d9b23a146d63708760a38f260406e897e9fbb2d543158b52a3d32cac1248b289e873d0c3f04efb9df6156c8f487d31fba0d443f183e109661f3416e84b9097612c473387cf238e46d42ef87bd0f861fac76e837706f2394c3eb92171e7e37646ee918909ba419c26c84db0a52)))) (q (q (ReplayFast.packedGroup 6 0x29e2688cd4b1a2245ba6a7ce711a9e458a9a0c7c10dca4d0299ec7e90e461a448b153419eba427a924c7d31bc602249249124a26344c43e753358fd21f0425984bb0f9a1f8c99a867b26821fac99e8d2d0fa6393c3e587151ce2458c9759317268647ac04c80831ce63ed48f983dd06ea3dba9a1c4b309764c5c38a87eb26861f043e98e5b0fc612cc3e692eb1c9e1f2c33d84bb0ade15c48ff876d0ec240f43f183dd0cf61f342758e730ea235dc6c78d430d2e1f84029921322420acc8a691591eba3c6464a9300a6871f043f187cd1c9e1f2c38a92eb0fae45f402993430fc14c5e38a8d81262d45f68be87cca62f156c3e08f829cb71f4c33d916922ce13447398437088e47fc9878d8e9a5b1fa438a8d2c9cc31d446c74f1987f2101478c4d2d9a5a4d043f593350fc612cc3e684bb0fd21f042ad86e51bf2427c1ef81e31cc21f3a878cb3f252a43c29a3c2f30fd934b699e9341266a12cc25d84b10bb634b49a35301a6021f8c7f993271c160ba472d4d2d8f9a1fa43e08e6f1a5a075c3eb87790f8219ec3e786ed080239b498b876c9a5b1f043f187cd25d634b42d291751f821f2a696c7c10fc61f349758d2d22ea3f043e55175a2ea48243f04d2da0921f043f58f9b0cf634746968d8923fe381c3b691b10bae17543a98e6aa68f1fac7cd87e30f9a1fa43e08e6f25d641249a391bf0b4a34b46c487d71c0e3f6c8d893450bae17528dfc7e30f9a4bac8c691bf07ba47ba9a3c1d703da1f5c2d2918ca68b1b943f487c11cde41243f187cd0cf61d843b683dd207e0ba472d9330a6871f04372864b213d47266ec805b1bb94cf63f487c1267a1c543f487c11cdd4cf63f48d4f0e2a458a8bac7cd05b63f329a0c55b0fd21f049a08e6f0ede1f8c25987cd25d645d43eb93350cf612ec99e87e1207a47249a187cb0da647fc7398d1d0fa6075c904533d8fc61f5c81e87e90f8239bc3b787cd25d619ec8e487cb26861b4c739933d0fa54d0e3b7867b0f821db43a48e6aa393134c27691c926654d0638a87e8a67b075c7e651758fd21f043b987151cdd47268ff91c8a66b1f8c3ef82b52669371606b8dc49c7b38f48678b891c77430c71d928116ad3f2e3e681ed1f954cd63ef84b309764cd43f0917526794cfe13f909e9baf1fa43488dd6a2eb1fa439187e30f9a1f04975932704fe3bc43e752099f323f2c8c4517da24220bc79f53278fc6446c42e911ea67b1fa499a87e10e461f043f5933d0fa639c43b787cf09ae3e042aa916908c64c9c8994fcf999e390a99ec7e9266a1f8439187df0fc61f0499e827f1de21f3a99ed33d0fd21f0499a87e10e4612ec3f184b30f9a4bac88d533da66a1f8425984bb0ab64cf283cc74b0ce61d9a99ec7e90f821f8c39187cd25d61fac88c87d703ae3e6473791631a9e1a5c8169049267a025c04d87cb239a41e49728e811bf21f5410b874d1f9e45f4996920922ea427c69286d91e6541e63e687d703ae404499484d90f9d4ca66ee883d0a954cf63e687e922321f5c0eb87c11cde1dbc8b187cf267a152c99487cb257e0fdc83c533d8fd21f04737876f1cb239b299ac55b2669473617891cca67734946c95209a4121f528e6c2ed239a4ce66d08d8c9fa71f340eb8fd2a3b7412480853378ee2363a727c7d309ce393a99ac4bb09661f343ef92af0fc60b6c13a911b10ba1fac3f487c1266a4cdc3e991251bc6110c3e580531e7e448410c882f23b54cde99a84bb09661f343ef92af0fc60b6c13a911b10ba1fac3f487c1244e1f3c7e687cb07ee423a7e6cfcd0f99489e0f181d723b54cd699a922709961f3a99ac4db0f9d489e3f184bb09661f343ef92af05b609d488d885d0fd6489c3f487c126661b543e753338fd248f46c9876f1cdd489e3f487c1244d484e3f182db0f82447c7ae92129e5f1f1479753318e7649469288f04a65f323c6c64cfd856a447a6a5d16d1a9645ba67fccff19fa397a996d27f0fc544663db9118a6571f2c0698c95019a1fb40198df4a6531f3492992751f963772993d1351a4a3a0a7c5c98112fe4a347c587d69dc72604771897ea64b2f64991d04f18214c863e58e0d002642ea978c94d0146253a715ce2b25e14c7e29e853b227943de514852b144d433e5c590cf1bca43da98ad31516554c0e98187d4a63b11046c7531b836206ac8ef87d4a6234c443f18fb11da64bfa988d3110fc54c666488f18a62f35e4898d13710ee44c298ac60b16514c4e08687e2a6230b2c1748e0a9f631f8c6c68ed305a6447a949d2931f621f2a87bcbdb21ed48c64fe923113f54c2e3e9930b1b254c3e3a8876c9aab29dc53c8d550ae61f5a986c52b02821f5a985ce73261315bc8b45307867e3b7284ec4d7213a079c3e853058dc6452a695cec313f534a66948d2b23194c0e75087d6a0830f8c3f151e3867e478a730c7cd1eba192c92887e11cc241043e88dd900a61c543e584d91bb93fc602887cb09be3fc297cd2f91e994c063f182a725ff0bbc63852fd9f6a31c297dc2db1e7d4be616b8faca5ef1bb433d8760a5eb17043ea5009866e4022979ceaf22593d767ae87e29c5b06dc0da87d90f9e40943e94d9d856a00e40654f479e8e1f3a782c651223d3ca63f48f291e2d38463f485bb20d21f5c0ee8ec8a58b1f8c1748f6ea4ff3d7488f527da4fa49fa961d2c3258a3842707d2c52586) (q (ReplayFast.packedGroup 6 0x4b9a9f0c4df0f961fa482487df0fd21efc73893b51f7e394c775905d0fc53dde3e981b71eee1f5c41381ab0f9e1f54376856727c21fa48248ea122ce4c6c79384d709be13843e593c71afe3ab489b8e890f7e3dca6bfc7d10fa61f5c3ea856727b63a2c8b98eef24ae480c6bf91412292014424687cca78f1f4c3ea87d70fd23a8427086ed0a1a1efc3b0861523b14f863e987d70faa159c3e786ed1cce4f8479384cd09ae137c27087d10f961f8c7bd9167278e11348ea87651b261d549eb905f0b9617249ed858f23063ab489b85331afe36141fa83ff26a61fba9e3c7d10f9e1bb43f18f7b0872378c3eb8e670faa159c33790950cea4f5c82f85cb0b924f6c8c18eed1d5a05bc0b88da927664f7c8ec92df226e1d7476383f50c2645ac05980a3015a029c6c682d51ede447c65787ed027a01248c08e53067e0e349e3914ea7bf3a2487f8d7f0e813dee3e680891ef54f863e987d70faa159c8b44f779eee06dc3e9882703561f3c3ea86ed27c23ab49ef87e921261fac3df8f612486499485093a71fd54f7e37683790fd61d343dc8768a7c306ac3ea87cf104e06dc3768f7727c24f7c1bc87eb0e9a1ee43b453d185ba03e29efc7d327be10e491ec56b22cd4f860db87cf03561f544138f770fa61f349f087e91d0a409c3e092431ce24ed498d87e31ca648f43f0909d0fa2016c9e88de322494f8637683790fd61d343dc8768a7bf1fa474290271d961f0474986951f7d4f769648d92a7b7373c2dd9026a7b31fa43bc8fc6a7af1f5c2b3905f1ddd4f560f5810905ba3a729e9ce0d002a42ea9e8c109279f0b6c8be53cd89061f5a94acb3916962d3459f929516654e568a081bd224d3e3e7c793951b1d4c966f2905317b64c92720c0db1f6a363495ec35f1cad4f2e3e791e127964af2991d3231c8236f48238c42a7973ab489b53c99b023f1a983d3070fd14f1e34a8eaf275a1f8273dc7cf0dd6155c26b8e7aa13f1f0c84f53c58c964f0e389873aa5434a843f54d1d9bba34748c453c1970a3d745c153bf8f9e1f4426b938721f9407689e8d2520394ef6693927aa77706ac3ea53ada75a1fa29dccfb522ad4ede2af85f29fb7107497787d09d371f346f18e9a9a07340c7c24f279e4e3f6c3e853898f9a44ac9c48f369afb458c6be8fbea76b1fa47df888b1cdd4ece3258f050fc20b643f153b18dce1f3a743cdd908363a1c79f53af965e430c5a48b58a75b07a49aa53ab86f2074c89c53a98f9a02240f58f3ea74f3bac7ae9326a74b156c2f951219dd6128489052cd83f64b343ea4e8b8faa3574745539ba12a19ec3f187df07c60b649be4f1b9e3614449cd53a3a27a16343b4503f8fae1d343f583791ea24cbc81f53a1899a1384799939f8f721b9c66f539d8fae46c41bc81471f4940563dc9014a737349c897539983ea07dc7cbcf970fa94e5e6c28d8122e54e5675792c6a7271f8c1549378a723323c7a8538f80721f7a9c6c377059a3e929c5c7d70b76159c80b91919b1246429c4c69920bd45de6fa87ff22ed4e1e6ee8d7f225d41863e5906122254e1664e810d1c914e0e72987131f49490e36a9242a7031b9c3b4532f99ba334c997537f8ed2163c89e4ff7993a3ab47fb537d84ea447a9bdd0951edd4de63f183d905de3dba7cdc2031f361f542e987ea9eaf3d5c91c4f7d9eba192c7be4eb19dd60b6c16e87e11d621fa29bbc1011c994b961098ead25ca37e29bacc9d042a463a9b9c7d309be44929b8c7e3212a040c88f52ff82064dbc7f982a925fd4dbe3f18e0b223e0abc7da536d8aaa37e29b5c4b30be54da63968f3323ea1b6439d53678dca4d229b2d067223d494e3f487151cdd48663f58e2f216a4862714c4151c514d2672993489dd73bac92987cc9e471f442128f22a6c7015c3f053619a5e1fba9afcb41252a2cfa9aec6eb0fbd472602d935123914d6e2af87cea6b306cc8fe87d8a6af0b6c3f151a39ca61c548d153558fd20cfc16c8edca6a719243a053518ab61f427e9cff31fa54d3e30287ca9d171d4c74551bd86ee0dfc8de534d8f9e0fec8474ef59dea1f8a756c55d1d594d2e372873aa693478c39d52ef867e1f8291cc0391b7648e43e74dbb9d2244ca7b2ce531ec9483e6bf920ea657322c995504fa09e36ea6eacdd51445371e6e392eea68b25344a7928324de1f527edc4ef0f96049427587d2a4a7494c17287e8993b04143e684b7021e1f62735ce6b0fc54aee38792ba9d7f3afc3e84c9b993632728e8d1d10fa140f681e87cca493022c9245119a2321fa26fec1b10fb13cbe79787d89c37386c3f452dba5b61f4a92ed25d0fa94a8e95187d09f2b07cc7ca50679ca6419a802d0050fc542be38a90aea60b13849824dff9bfe37f28dccf27237146fe81090109cd70b347d28cdb1edd46c63eb81f706f24042703c64f0e8148263a0888f0e7547d638791f49f833c9c7e087d3089a44927e0c1b10fb145d63899162a1e32d0c5a290f116813c6615c90951d2d456616682d5220545363ec855f0f7a466a909c7d90abe1f148cd510f8fd21c4c3da8fc69a8b351c3b45111a22235148874d439a861f62982c71d0bee4c126a1c55f1c9140ee949903b0fc140f6259843f225547fe1c890491cdd396e3ec85bb231d39ce3768760a687132c91e5259a4b23caa98bc7eb1f36395a727c7d100ae450a696ca772216) (ReplayFast.packedGroup 6 0x1f641ef8dd90fa21c6481487cea1e31f8c6b582dd087e111c21b8de321e21f4438c93d71e7e376499e87d923aa40a43e7533d9bc610fc3f18d6b05ba43c43e893d71e7e1c6499e87cea1e335ac3f182dd02063a726b5cd6b0fd2412438987bf1ce13d562ab8f54a07740ec87853e1a7c238aa9e0d3c11c1d35566aa93e124d9431e9f090c69c3f4f8470f4db1a07636c287ad3c121e936ce81d8db29e0735549f08f029c2735549f08e12a0ab40ec82a50579aaa415a866d0cd1aaa4312712cd55219a38926b6cd5515014a4e81d8b20a42f4f045c34dd59baa28e26e3cdc7141532b66ea8a3a99ff35545414c979aaa2a1265ad03b1645372e81d8b249a034f045c44ca1a7822e2a7cfcdc714113a6632586eb0e814f361a89168a433305c90c53d782121f642ad8e4a9e772d1c5978b5f1e753ba61588ee8a5771cec84892bb226d35ae22187cb087e378c6b587d927ae1f8c08493cd009a3a6402987d10e323e7c3dc87bf111a1fac3f483df05ba409c7d28ca11d5a40d423487651cfe397c6808ca9068a05dc6e581789f3f35ac0db87d8a79b1f640848f3f05ba1efc3f451c79302471c9e65383802245da9ebcd6b0fb210fc22384371bc61f8c08491d50f9e4f5c79f8e9d2706376481453d785ba1fa438992eaa3ab0f8c8ea87e89ed71f2c64a8f6a9dd308c47744d6b88861f2c21f8de31ad61f8c9eb82dd1f3e04249ea8f3f0fa23d2c26b87ce9f3f35ac9eb84430f96378c7cf8e991e961f4426b87ce9f3f1f147cf8f4f1c914cce3d18768a7af1f1422384370fd21c4c6a78d8f0ce61d8437387cea66b4cd47974d6b887e378c6b593d70f7a1f0c43e87e30fd20b7499993831f4a3b24650834f06ce397c6808cb5267a1f3a65ac7eb1cae0bd47da8e5f196a0b747cf8f3f222e041c72080d30fae461c2dd87d5192e33fc65692171b214f5e6b58de327ae1f8c16e938326664a4c6ec8e99204a1f3a949cf9f1a861f3a999c2dd08861f2c21f8de302124f5479f87d10f9e135c7a553d7887e378c3f487130fc64f5c08487cf267a41d479f533d9bb23a6481253d78fd21c4c9eb8dd91d3240943e753d78fd21f8c21f8de327ae327483a8f3ea7af3d3c7244d6b9ad61f0c3f183e10fd135ae6b583e10fc535ae42484430f96111c21b87e90e261f8c1ee87eb1ad63274232846127ae376474c8f4b0fa213a4268933d0ab6494c9998d8f252635b46fc53d7887e378c9eb8f3e9ad7350c3e753d78fd21c4c77591629ad31cfc6b4873aa3ab47541f283df0d224f5c3f54e418fd603547204d6d9ada35ac3d0915aa5f34be479f4d699ad23ea29ebd0791b1d47561f183e507be1fa43f587130f7e3fac83c93369aff2ce486b90cea06b40d43e74ca19d9233b47d24c9f993e328480851fba3f61f629d7d23d0fa54b0e27684d31b25433e9e08b39166a2d345ae90e31b3e433c9618b8926be4eba846d08d0f9d4d8e16d87e2a41b2534412894e9a5734ac4fe4f3b968638f69e08e3c9aef3a7c3e94fe19eba3bac88f4e3d96b638f26e8c7d703063f563eb80d51ea13fce7eb8ff31fa93f5e1778fd69bb7376c3ea52938e86347479950cd9baa433494987d71ba243dc52052939baa43346e88ee7147d37566e38a111ba934b67fe8a129aab355469687d2a07740ec3ef92931fc21f82866ca39219941c627491249bc31f8c1ec8fb523cd39763df91089f133e243ec53bb84ea4d74833532b8fd20f6476d4d8b9f0a37ec8b9c27104f21fb2727c7d11e4e393c02b883b1cd1371e6e393e1938a32744e151cfa39e444a95bc7d309ae3a52843d0870fc53f867f092b70f954b6e3e9856725b5421e8438c4127c2399c7bb87df0fa61f3c8b9821b02de05c43dc87eb06f20ddc3eb8d8b05ba479c99587d322d2159c9dd532b85de0bcc17a8f2709be41bc3e5814521ce31e49e8823126563ed26c5d3c115961f5c3f58f011c7e406c508821b1386371c6ea8c17043e2bfc3e78bd716821f7c3e98d5515121f344cc928d23423c9471087cb1c564adc5058a1f1476433486281ab036e00e415a931b0faa2a8c6188ffd0ace37047048a0522d24b6c8b3905514363c9c26b84e11bc610e42268a371482401c0658e371c62385c5428a8315362a5c7888ebd21a643048748db7164a2c8c63b8d8b240a1f845b28e5d028a289c5188e3315022a4c87990ed1b6a2c8496191c5259237848384e5d8f961f5c8c091131bea08cc1188c911cba36348c18da720bd481690287ca9b1729043eb8acb0ea61d546c9905f2306480c6c5918116aa015c5b293c116722d2c87287d31aaa2a249618b5d1642438c6da90cf21da2e2487990c315262d645408b471c662ccc5188b2b1452289c6bb9202a46b471496492351b1d45ce3e29173104e409a8b9d3e10f9e45cc3dc87eaa2e7211c3ea8dcf041a399c7bb87df0fa60de41df87d723ce159c16e87cd1bda4614226916922e61f2c79d84d709c23eec27d9202a10f1efc9f08f770fbe421c0db87610dce1f3a9f0c7cf0fd241247bb87df27c21f2c3f187e921021f343df8109276a3efc3f08eeb24194f863f493e10f7e41247bb87df26c620143f193b51cde3efc7298eeb1e894d8e9b187e90f7e3ab4373913d1afe06ac3ea4d7f8fd2478473853038fa6211c7429302a7c33ddc9f087d2a78f159c8b353638fd21efc73893b526c6))) (q (ReplayFast.packedGroup 6 0x15546fc85c50b8e3b3c3ea8e4920a2378c3f186e70fa2135c2aa81df21460b748918f3f01aa37647a58ed3225e37749c387cb281a1c4474892630a3a1f7c87f8d231f0e364c68786492252475a828c7d7281641443e786e7212638ce3ec855f27dd41463f490510fb20f8c3f1505184461f3c2af87d7281616f46fc50b38f9604847b69112a8171fac3e3940b0fb20f6c930540b8fd61f1ca0587cf0fc60f641ee83df10ba42cc3f453cf80b64f3a859c6e70fc6040c6f18ecb1a8641d484a8493223645f47ae8ef1213e1c4c859529f8dc21c7494f4d6b8fa204746b54e219baa432c64b8f9f234238849f08a05144228d47188cff153a259c7f38e1f20a228745188e331ada2a6486f90d321d2372c7879057152a43848608db7196a433c9498db521da43cc781928315455046748940ca5671c4c8f092b30fc1454670f9150a56744f491091371e4e1f2c74880532565503ea0687d49d77477c26687d522d250346928ebaa35f46bc2ea52e98fa207b475692e91ad54ac601c92b0a8171faca0587d907be1f8aa05c7d72816503c3f490950fd61f3c6f1855f0fc60f7c08186e71bf216ec3ea940d1d2241f47ae9075264d41f639d873d212244dc6bd870d20f9503e3f583d90fc5503641080caa8171faca0583dd0fc5502e3e786e70ec133965b390e52456385c3f0928719c9502671093e0a80f3e847a8515d8dca4f129e0d141037e03e268ec7e90f823e3492987151dd649ac68e91891b123b52672cce527823642686d0f3215728c48ea8a92a25318443079129215634346c9874922b950162e087eaa04725344a780b320454a5e1be9296a807378c793886d24094ff63a692aaa6c73ee48109168a04725344a7925b25e2408a976ce1f25d94b8e3eb820125c54c2e64891769f231f8c16792c49d433a8478652ed9e1a45468288ea19d4243ba99ad28d1ba5430e8618d00a7ff387c828533d88861f2c99e87e100a610fc6f193ff266a454497687e2a66b4ffc99a84430f964cf43f08053087e111c21b8de31f224bb43f14f918fd21efc0e881e303ce1f5c3e887151a9e39bc6c787790ce63e4476a8d5b26154ffe6f1843f267a1f8422187cb00a64ffc9b193fd1a861f3a9ffd3fd0fb24cd422187cb267a1f8402993ff05c207cc0ef87d10fae3cbc2ad87e308c6500c7a28e532031500e8f787dea80347bca0087dea7ff4cd422187cb267a111c21b91ef0fbe4ffc3f194018fc2014c16d8f44a7ff394c6a78d8f0f9e19cc3738760a7fb1f143ec533588861f2c99e87e100a610fc6f193350fd24ff48a892ed0fc54ff699e87e1266a1fa422187cb00a610fc6f193fd26c61f643e28d430f9d4ff60f987d11e5e32743f183e106ea4abc73d87dea66b110c3e5933d0fc2014c21f8de3266a4ff497687e2a37f46fc3eb53fd8f7e1f2c02993631a861f3a9b1cc9d26c54bb608492faa6c74d8c79f53358f7e110c3e5933d0fc2014c21f8de3266a454441981e70fa21c5473791631dd61f3c26b855725d94cd63ec933503e6077c3e887d71e5e156c38a846320314cd63ec87bf266a1f440f681db0fae1f3c6a1855f26121b9c23284630eda423489b84e11af2364c3bc8f72a66b4cd43ec53fb8eee3faa9fccead0abe409a95ec7eb06f24af2976d17d1e7e1f5c0f181e725d94fde3b88fbea4bf3b144328fa499cb2d9c3f08ce524be48ac9f153f5a1b6383a9f7d3ef0fb14fce5148135144d4fc63f0833d04723e129f7c7b71ded4b8e3eb92e3214d49967878db520ae4a4c8778b351e1a49929f6cccb22254fae9498b3524c94fa68bb87de99df33bc88952d5a5aa3fd2971c1871b193ea63e88ead1f524b8a9f3cdb525262cd49a953e585ba077c99553e3a19e385a932cb4d26a5453e3e590bb1c1a003400787eca6a736cc5a4903b1c7b2d7c71e53d3a7a61f2a71ecd9f1c79461e44091869f5321cc8974f17a79a3c5a8adcdab1b21431671c9216a3e31dec8f8526da182383e6db8cb49c5728a49018a269b8b26046e2897ea68f0bd49a34d7fa1da36dc6da8cb5252635fa8eace331ad94d4686090ed1baf36dc6da8cb51bad4c2626693089d3b1fa43db8773276941e63f487b320f1326e0688c9aa66f36d49494d538fd21a448a48d531fe9445e7a68835222d41e683c933727694b3697691489baf4a4c86751c7a38e25fa9bacf0b1c6635b454990f321b636dc65a90cf252636d49ead0ed21d62b2c8778ee71d433c3c82b5177a2ee1f2a6b5c051227d4cf699e8d6b22a21f643e2933d1ad607cc3e8871922a21f642ad81df0fae392423190198fa21f3c81a84d70dba1b448e84d6ba67a35ac0f387d103a21f5c0f187e90e261f3c26b8557231a366c80c927b1d4240d43ea84690f7e06b43b04d6b8fd21f643e18d6b08ce39226b5c7d90abe1f3a827c5a322d137966d98b4920762d6471d8b571a0238e46f2921717b6414c5ec8c17209d4cf621f8de30fc64cf40848d6b05ba4f5479f87d11bb21c647aa87ce9ad71fa43df933d1ad64dd43f581f70fae1fa43898447086e375c96653758fd21c4c9ba8f930fad4dd699e87e91d0a35aa99ec7e31ad61f6499e82dd0f8a1f647d093751bf23a749a8533d9ad61f647d087e90f863d3c6fc53d79aa63f12878cc0f1c2d3d567aa87d09ad710fc6f187e31ad60b7487887b91c8e1f143f58f3f1d3a) (q (ReplayFast.packedGroup 6 0x3a749da87eb0ef63ffc7f95203a12a1d828add15b2405411673987dea57342543f487bf1a024ae43f0871319be1cec7ae8fe11fe63fac3ce87eaa64b3a74992902da05a1f5a9f1d2c9200e4f8a71fce3f0f8e411267fca351959325e5028dc6a19700c43f6513185a20ddc7645177993245da91dc7d51aba48ea882c70b0e423a2271bc4011c6e136c2658e89220a44c271bd1331b3644128d1d1a30e321f8266ac1a50fb14aa63ea92a91b254a1e65e928724f149064a6894f25e24902669ccd319aa4c5a864c49d1bb933e672b8cf922ad4f0e90d92a0a32736341b19192a16f15547244f838abe3922858d0b11f05481e90387cea8034a848005207a4f6481a911d22301954ac695887ca9a031f1c6809401216e1f549e1935b0fc60f643f585c1233543d687a90c8995b32b471b4dd59baa432a6e5ccad2195371e6e38a209c4f371c50f4f9f9f3e287a70fce1f1c4d36e66dc8dca9c6f38dc64b50cba196325a71ace3519fd38c67188cfe9c47388c9f04d8b9b161f829cec3db2739483e297920ea107420c3e750878f8e421a7e9cfd30f99354e6a987e09fe73fcc3f14f1b8a1e3c6a735ce6b0fd13cee79d87d8a5f74bec3e65309a6121f4a7ebcfd70fc54e369c687e8a5ff4bfc3f14e9b88723a6a745cd591d154db69b687d8a7570f6c9d552998f664a62790cf271e413dae75681749d5311147544f958f8e3e526f3c7c71bcd4f969f287e8a22f445c3e6525fa4be1fa2645cc8b1ed54f0e3f4933327861f8402d94010faa1f4c0458d01216e07b43e387cf0abe3cec3eb87e302064bec16d919b01f23b347248fa101b603543f584991da60f7442e91631f7e4c9c7b891e11c0a41247ae86e7226e486c8aa873d1d2242cc85853c3a16e4f0c2af87cea78750043ea87c70f9e1b9c3f193c307c20f6484253c38f9e1b9c3e387e927861f3c37394010faa1f4c3e392530e9a06d43b452538fc6192c3ef82b51eba1f1c3f492530fd641d4993525382061f8aa00c1a70fa53dfe36c870f0e7545d63f4869d22e93f36824907aa44f394c9744f3b8b7637e293cc7df168249e479d4d41981a0ef46a051298b7637e271dca93143638ea992c7e90ee24c929e2c6eb278941c65e491cd17954c963488feaa42f1c4c7784ea98cf23aa27c2c7e105b61f8402d82751f09340611190b78fb206c43e9529596964a545a052fb80b64bea68dc4f31a3644f2650c7e305b609d499350e3a1c63282874d0e91b9538f65a18e3ca17b3d7479c4f478f9e1b9c7a34dc9a7fe3c3a7f3cfe71b9242f28e8c7d1231a474485b50ffa1fe372a999c7cf26661f449e781b125031f4c26b91249b3f0f8c3f153338fa21f1c3ec855b266543968728d9f25022d7292dd25b1b1e253422d894ea16f42dc8084ecd9d9a1f6271cd27b0e8538ee51891d4a0773ccc7c14db39b6640ec5a48b5b16ae38ec71c8d01242e4c92935cdd91dd612848be5333a66649ac76781a70fa94cce93587d126664f3c3e990710f9e135c3739001203a3cca999c7d126661c543f483e10fc54cce3e887150fa249ac99991290fb2489c3f48e4d1dc21f8c16e87190fc23f347bf87caa2534ccc72987d1279e1f8c38c912928021f2a999c7d10e2a4cca9f5cecd0fb14cce999926b034e3b3c3ea4db5967236d486b93eaa3af47149a252378f9e1b9c91b4d6d8fae077c7d08d8d237a429a999c7d924d61f4c3e88df90b7a1f5c76787d50fd2077c72693cf0e321f8417087e3266644a43e553338112014c7ab80f9281a035406d8ed2a4d71fac93583dd0fc549ae93593330fd635b48eb4eb1a81a4dfc3ea4d6da79e1f443ec8d6d1c9a1c543f183d91d623e34929808b1d0e34747c39189212a36249d392c30d9e427a6b6c7d309ce44928ebc7eb0fd20f643f151298fa21f4c2739124a4d71f443ec87eb0fc60f643f487150f9649ac04b93331c9a3e3468e9275212a4e9c84f873f0d9e1b64836526ba6661fac3ec87d10fa639343f183d90fd21c548b192491d6249ac68e8d69212a4e9a687d22b1b46401a999d33303ae1f5c8ce81a70fa94cce3e893cf1f021f3a9e7d3cf10924cca851cc7726e94cce3e793330f8e428c3ea874d0dce1da2851d0a3267a1f4c0d293cea6674f3c3f583df0fc549963eb8acb1c5643b493253cf8f9e1f642af93cf0f8e1f6499987d50b8237e2999d0a3267a1f4c0d493329f0f1fa43ec87d10e2a3e347268ddd1a473bac93550ffa1a643a2999d0a3279e1f3c373846b1d2d3e5672987429a1b343487653cf8fd64f3c1ee87e29a83303491583bb24354f3e851846b0f8e1f3c3738760a5db374c97650518e0e1c746c94de7a0920e2c73751219bb24482a05c7d90aaa37e2851d0a30fa606c43e787d90abe502c8518ecf1bce1f52851d0a30fd2502c3e387cf20a2127c24984391f7e1f8c3b893cf07ca49843738d40a79f1f1c6a15051a0a2502c3e387cf279e1f543a687e307ca1b9c3b453cf835641463e787c720a232746a14d419d961da46a08d471b1d414685187d90f9e502c3e390511bc61b9c2af8df906e61da43cf87e3276a494c3f093cf0fa1428e85183e30fc5428e1b990a328161f3c3ec87d50abe3b3a851cde72146040c3f150a38f8e1f3c85184931a85428e6f190a31f2a1f843e787d928161f1c2af86e71bf24ccc66f50a38fb2502c3e387cf0fa2) (ReplayFast.packedGroup 6 0x425476a4d4d8f821f7c6a687e325d61f3c73993711eba3bc26a6c7c10fbe4aac7b087e320ea353488f53c78fb2409c74288470fae4f1c3ea4d018fb234047f4510b8dce447c84a8760a14f3fa42b38e5b22ce124c80652b38f9e3fa4373855f2566498ca074e9b9d364a92680d027213a4c0a8eec7cf0e1a1c040d5931b23ba1f526e8c56722cd35367ae87cf1fd24f2c7488eb7281a1c34380855f24e61f5263dc713215a42bc3f08ca5255231ec8b953b1a762498a81dc7b5207544463db8ecca11b1f3c375908ca54f1f7c3f085f907f64a9c8888d4c9c97192c9534dc58fc6447c7b78f5d1f6a342c3f54fe99fd23712991cbd9264537163e98dfd1b8a157c3e74dc58fc6040c6e281b10fa54ff63dd93fc9b8b37143ec8e4b0faa37443e291fa9ba337143f18dd1212a0b743ec8e4b0faa3b3c3f593791a02447c3e981f10f8a419c6fc83b91f4216ec1ab8193214d392e0d387d2a3471f147784d1b9ca646ec7d24dd19ba21f640d887d29ba31f143e78d010fa637140f88dd11a36468c7788f5d0aaa1b9c3f182dd1c96447c15c87609a371f3c6e28d1b0fa53e3e6c784411f1d3d063e28f409ba31f8c0818dd10fb206c43e94dd18fa237143f182dd1a021f4c0f88dd122163b743e786e72782447c3e2855f26920ad43ef510b8fa637f43e786e70fa637143e290a49a371f1437390a49ec70fec3e580511ec603e282ccc8b01f14f063e98dfd0f8a4f02851d0e921454f063e98dfd1eba37443f18dc505ba1f4c0f88d0127823b747298ef10f9d4606704901aa7831f4c6e290a50dce1f3a6e8cdd11bfa1f4a6e8c7e3020637443f18dc505ba340488f82b51b8a1f046e887cf0fc60b74680911f06ea39cc3ef51ffa7de1faa6e8c7c10fa21f8c6e282dd0fa607c46e887d70f9e1b9c94f90a50fbe47fc3e58097023a01448a381030fa203e49e081bf1d5a4d248c051ff8f9e4a7c3ef83fb279537463e087d326b606c479d81a70fa937163e98dc503c607b43e881d70fae1fa43ec87c11c7f1f640d387cf0faa15548ce5219a43238fa80dd01b1c7d38be7178e3e9b8b1f4c6e281b10fb14bfe6c4918aa3a71b548e94dc58fc6040c6e253e38c9a159439d50438fbe4a7e13a929f0fc137163e9881b0fd237143e087d3036a06c40d387d50f9e4db482186e71e4e1f3c2aa87c126fd410e3e786e70fd21f043e987cf036237140d387d50aaa3b343f5919d0fae4db47d08d0120861f8439193e325fe060c6e891ff228d4f8e3f48dc51eba427a821c7c10fc634043e982db23764bfc88f8183212a410a8ddcf5d213d37163e987d11b8a46ec9f187e91b8a41643f087cf0f8234043e98d1b108a06a41ba91470faa442c7dc874d1f6613ec2799051242e447c77593252532377c7f553258fd21f0433c9324a42f1fa47ae92169a374f8c3f48dc520b21f8468d87d11d521f2c02893e30fd2371482c87e10f9e1f043e981a51c461f7c74e87d7253e4ae437492271e9a322c7e952278fd21a749134fd38fbe1f8c68087d31e9a3f4c7e48fcf18e14ae63f487cf1b8a41643f087c11c464f8c74b87690cf24ae46d09078a5731f7c2af92b8a53f3d7490b4ea9a7c61fa46e290590fc21f3c3e087e31a021f4c754929f1fae3fcc2e0874d1ffe21140d48375228e447c638910b205a3bac16b91cd2476376c7538707078e0f047da93d91ba13ffe3e786e727c63fcc3a687e90f821da27f9c7d3034e1f527ebcf5d242d4f8e3f48dc520b21f843e787c10fd64f8c7eb8ff30fbe1bb47ff4ff38fa21f2c02887d3023a1f8c6808ff31916445c07c92eb1ca606c49748ec09fff1f047794fd79b8a1f443e991bb0fd23f5c9f187eb0f8234043e98fff03662114980914703061f5c9ac91289fff3ffc37387ce9fff1fa46e290590fc23f5c9f187eb0f8234047ff87df1fe636843f487cf253e0fdc75492430ec2420c33987071b1e1a449fd4fff8fd237143e787c125ed3f5e9f187eb1b8a1f3c3e887e90f8234043e987d5034a3f5c3e5811d00a2388c3ef8ff3191603e47a68eeb244f3b0491391629faf1fa46e290590fc23aa43e987d503524f8c3f587cf0f82388c3ef86e71a023fcc65f8cbb1fae1fa43b487611a8e3ffc971904927694f8e3f48dc520b21f843e78f5d242d388e3e981a925ed41663e787d10fc634043e982db20b24f2c064911ea7971f3c3e08f5d0dce157c83e4dc59b8a4f2a68dc7d50e9a17043e787c10dce157c72e8cdf1a363cca6e2c7d3034e1f542e081b1229a1f3a90bc7c1242d4f2e71f87d3034e1f5455181b5186206c452087d1187e1fa43f18d010fd6406c7808e0927964bfc57e8a8b14221f3c7fe8f9f1b962a6c788896725e2467c65e8cbb1b8a374c7118a05143628dc7188a971d7a436487490cd21ba41543e08bd70fc61f4c60b86e70abe3cec3eb8acd1dce03548608a311c1e475459c8a9321ae43cc876933725521f845b28ef30fbe4f8c3e58d9d023a014498553e38f9e1b9c91084f3253e4f8c91b52a985b6016c07c53cb8fa6069c3ea81b127961fa29ecc7d50b764f6495453cb8fc61f3c3738f5d0fd61f443e08d010fa63bc42af8e530e264f2c8f08e051e761cf43f08e91227a1f2c3eb82db00b642cc7598f2701f2460475f823701aa06f40e1834b277140b63b88773205946ee793811d23761f2a7ffc7e91a02))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c0ed91251ca23c9c26684e10f96014471c936b24a23cfc07c82b320b24a247e48cc39dd2458a9b5cfe90f86476c3eb87d103b61f8c83a8dc50f9e040c2af933d224a3c9c72887cb00a24dac71c91672042133404180991986342c90092150fd5330e8ed87d10fae076c3f187c31ea2330c72092159eba48529b5cfa125ca4dac9ca4e39899a0f741f087eb1cde416c3b78e38a077076c02580d901f1342e82483791cdd485690a87e31a1640ec7ae8fe30fbd37168ed87d10fae076c3f187c302064d5c1ee83e50fd61f3c2af8ecd035e1f528edcfe923b6135c3e74fc98fc63f246e251dba3b63fa46f787150ab61f0c3f1810920ea379c92493771e7e44649d291c90a96127469185850b461e6a8e4cfe90b4216942c2849f0f3544667f48497092612642a585850b521e6a9bbc55b0e2a4ddc8ed87e31bce44643e19075021237648e48f4b0a961f843e585290a423a3c76a8d93212a1b3c93f87691ae21d1a8becdd902ae377288cd1e507be44643f54de79fd21f0c3f1907523b604246f7855b0fae49246f3917d1f9a03e406d80d50fae3a143f187151da641cc90887e1084a41ec9949049237e06c48b44fcda3b63fa43eb8e851bde1c542ad87c31bb2472407593290fc23f348cc517d8fc649246f391db0fae1f0c83a81091bde1c548be91231bb247247a580db01aa1f2c3f18ed3036241cc93f87cf21121b9c94f92a69bcf476c7f487d71d0a04246f787150ab60f8c6f38f8d24ea4ca26f3cfe9279e379c8df8584a3b7156c38a87c31c9237e48ed91f11c9a37bc3f1907524923cfc97d9064a3e33fa424b84930a9616842c252fb9fd21f0c9bb855b1c9a476c3f190750e2a37e49248def1e7e4bec6ec8f4b0fc2152c3e591f121f23a3c29085a10b4a3a9476a85850f361b3c69f843b1cc21da28edc7c30ab61c546f78e491bf23e848ed87d71c9a1f8c83a924926661fac8be8dd91da237728edc7d71fd2124c8ed90210b093b4692487e30fae156c7f48df91f4239348be92fb029e1f8476891bf202206548b453339fd21f5c3e187e320ea156c6f78df91f424ccc9248e4d0e2a39249b191db22fa3d2c3e5912301b60354769911f0f9e423482151db892e126499491db0f354cce7f487e320ea1f5c7268e490e2a4ccc9e78de70b0a46fc994814f092e49248be53778f86156c9bb87e307ca0f743f593eb035e1f529bbc55b0f864ddc7f487cf09ae4be46f787150ab61f0c3f190751cf6492499f940d036e06d43ea8e491bf23e048b491df0926161c79f913d1bb249ec6c4854aa67f3fa43e784d71d22423a73dcfe90f861f8c83a911f0f9e135c6f787150ab64cf473d91250b0a1f7c957933f1fa21f847cc854b1b0a4ef297cc2b90fc5449e8938f3d25f1449e16780db224d36263f18d891b0a34247d74def9bde4bdc38a855b0f863fa4a05912109ae1f3a890d1210fae366c0f681f303ce413c7384d9ba31a366c2949370a243075c0ed882f03be44946ee91631bc64482827d04f1bf1502e4168def9fd21f3c26b87150f8637bc0f681f303ce076ca0587d722d2168c7374def9bde3fa43e784d725ee1c542ad87c324d6406474893c72492503a935cfe90f9e135c2ad87151bba4bdc3e187d703be492493591629bdf3fa43e7933d1bde07b47c04def9fd24cf43e784d70e2a156c3e1918d1bde1f5c892858503c61684a054def9fd21f3c99e81d71bdd4f1e74a81e31e754bde2ad87c310663932928c7e31a9a0ae43ef925126ae1f0c3e7855f08021bac83e4fb389be44929b9c7e320ea4c9a846c7cf09be0fec8464e4b8fbe1bac02d80510fc2392c3e55357a6ae378c04580890f964dcc3e75357a6ae4ace37387cea6af1f0c6a69357057a4acc3e78fb320ea1f8a9abd3570abe1f3a9abcd4d26ae1f7c97b93c70f861f8c15c9330a78f1f4485687130fc24f1c2af87cea78f016c79391250f864f1c83a87e2a5ef4bdc2af87cea5ef4d5c3e18d4d0fa245743f0805b25ee394c9738d6b1e4e4d343e553578f8635343e89357212a493c3ef92b30f9e3ee47d9524f836a1d7c84a8ead0fc641d4927911f1ede3224657915d0e761cf43f087010e1a016c97d92a919363374981912522ce3c9c68f8c7b215e3ccc6c98c830fd635d43e7907d24423d8c3e58c79046e34ca981cead092606dc72453579d5a3fa43e18d4d26ae4c0c89291671a3e34043ef82bd0f9e1b9c3b69263281a1f540db85891bf134063e18ead0dca1db43728d010e1a3da49984d019a023ad47b48f04a60706d46a653579a9a1f443e193570fbe0af495987cf1f6641d43f153578f863ab48ae87e100b64d5c9e3c7c31e7e124c0db8e489a0341d43f152f79ed24cc28eed0210fad35367f48d4d1bc6022c04491250f96137c3e753c19b021cfa6a6cd4d0fa24f048ee87cf1fd21f640f387bf0dce1d8484a92f7204e34049e381ab1b9e4c0c43692611e4e15e427087cb21520ea492b80510fc24ea4666907aa5ef1efc3e786e721424cb483a87e2a3bb1f3c3ec87bf0dce47743b453c183621f626a6c7c11a9a4f043e792f70fbe1f043f1929f2215473e82c91cea7831f0483a87e29a9b35349e090950f9e4bac7d9d1a31eba447a975cd4d0f824bac3f14fb98f824bac3f153c19d961b9c3e75203a6fe37e26a6cd4d0f9e1f0495986e724053a0e8ef8e82a6e3) (q (ReplayFast.packedGroup 6 0x1cf49b48efb1d7545fe3ea8f959fd21f3c91487e30206476c3f482dd208a447c3738f5d213a3e9489887eb0abe350c846873d1df61f2c82d902ba4725032822d09505720ad48224e738faa1f44739902b23b61fa489887eb1fd21f8c16e81030f9e47ac373855f1f263d748f18f950712446c3ef905b2762423c8bf8ccf1fab3fa48ed87e90fc6157c8f287d7279e42740818d431ca237e47d1846f1faa35b4046940ca057476c3f487e305ba427476e8ec51ce61f543e887e323b61fa49e7909d0f9e3be46a187d71df648a4837c7cf0abe1b9c7f4810323b61fa4a068e9124c6423c3ef906f2056070c9e84e738fa21f8c8ed87e9056a1f7c7398e5323c63bc43e74e738fc642748ed87e905ba3b743f187d1213a392e8ed87e9056a1f7c15482af212a3fa408187cf211a3be472587cb0fae02247d693d09d6f3d743748eb69f2747ac2af93491dae49fa898c7cf0fc6476c3f483d902060b74898911f1fd23e4c7399249213a42dc26b855526da4314373933d09263cfc9b990691f4a346c8be53738faa50347489034a2631f8c84a82b9056a1d8437287de9ce73e4c8ed87e90fc60b7484e83d91d92040c73983790fae4e4c8988f3d1fd24dcc3ea855b23394dce3e79373216d39ce3f182b50fbe0ae484a8e730f9d3e4e8ed87e90fc60b7408183d9213a3fa43e88f93223e41f40ce93e5214e1f5c9958f5d23d61f3a853d09d23b61fa43f182dd0206429a9f2c7d50fc6040c8ed87e905ba0f647c9911f1eba1f3c8f581af27c947ae7298ef0a7cb1f8c08191db0fd20b741ec8f93223e1f3c3738fe920fa06749c98f911e7a3d7484e8fa527ca1f5c9848eb79a86157c77d92e11b76503283ed1db0fd21f8c16e810307b23e4c88f8f5d213a3b747298ef10f9d3e4e3f1909505720ad43ef8e730f9d42763e287e323b61fa40f9909d0fa249240ef87d71f261f542ad919c9f27476c3f481f30fa23fa408187cf1f264dce2aa9372a13b42743f19095056a1d843ef86ed0f9d4dce41087cf09ae1b9c8998e9108de032a84ec7c523b61fa40f981df0fae1f442ad919d035e1f527c9d1db0fd207cc0f590b70fa141ae266906a9ee716ec9db4da39b463d7a67dccfb1c8545862b38584a64706748925187a30e3922829c137228143d60ce91669d031f5c8b38e81237d400e3f1827520054d2e325934aa1a328c49ff8a1ca18b06747c050c38b121da28f4cc1717ae1f8c3ef8b4123d22d1c5978b591686430c5ab90c521a22f6c87a92191c2e3c04704905326453f563eb81871fa94d2637593489b933fd46e49160a2a33c9c26f92b0a4533fa46f1808b24513fc682490691f8d40ae7f4805120563fc26e4c2350fbd35960d787d4a36f0de48db51f39d9647cc6b28d92a09b43cc8268aa520ae3ff46e45231a12a0ae47654db19baa2a6c78890d31c4e28d47188a971d7a43046dc90cd1b8236c47078b3921ae387c50d8a3123aa2a4c87990ed266e2cd48678b4d26a64b24786923122a14a3e2b7928ea7831c049e08f729c671ddc3cd4f858dce157c9e79167224a347c970530f8d9e4c3a8ffc4cd2039476e3f1810323b647fc6a693cf1fd23e143f187cf1df238cc11383df0fd63e4c72981b1213a4492719c7e31fd247fc3e786e71d9642543e187690abe3e1479d8e330faa1fac9b98f5d253e41f43ef840107f63a4475b87cb23d650328ffd1ff0abe1f3a8ffcf850fc6476c3e887c31fd247fc3e79075035e1f5479d85bb0ace079c2f9935709664cf480685851f964262928c6e91eba1cea8ffc3e507ba47fa7c2c7e302061f8c7c2909505723b2c37387ce9f0b476c3e887d703b63e149288f850fbe1f8c7e487130fc20b6c8ed87d100b61c343808e530fae076c3e18f451e4e42b4857920b1d5a04c49ad86e523de4aac84b87cb01124aa40678d8b279637d411b80cb18da4cbc8b9911aa7973fa43e18fc90e021c347a291db0fa21f5c0ed8f27215a3ab47c287df0fc61c4c3f082db00b6394c74893cb1d7e49da84bcfe909aa425c8ec87491eba49de9b987eaa6b71f0c7f48fc923b61f443eb81db1e8a3c9c8568ead0e261f8402d8e531f0a1f7c3f182db0e1a1c041ee87eb1d7f3c9c3f087d10f9e4234266905b0dd61f2c6c9873d1b5a3d749f88ebe9e8b4f3c7e4870d0e021f8c3e18fe91e8a4d6c2c2924524ed4d6e3e183e507ba1fac9ad93ea9e8b4f3c3ea81a722493e163f18fc90e261f8416d91db0fa2016c3808e530fae076c7f492af1f0a3d14650822b0f9647dc79390971b5a3afa8fbc7eb279e1f0c8fb85c126b637e40d89124a3ef4f3c3ea81a7224937161bc83b89f931f8c0818fc91b8a1f0c7f487cf0abe1b9c26691f69f931f8c0818fc91b8a3fa43e191db1a9a4f3c2c287cf0abe1b9c3b4913d0b1a069c3ea4fc99b8a1f8c8ed8fc9020635327e4c7e302063fa49e7912522ce347c6e287c30f9e157c37391f79d9642548fb87eb26e63b067ae92e0a3ef416c8004e39a5561f7a728cfa1042e37e26e2cfe90fc61f0c83a91db0fa21f5c0ed8dc50f9e040c2af8e511c7247dc26f84cd09c21f2c02880971f9603e49288ec101aa3f24159929b198547de3f18dc51ca238e43e7855f02061f0c83a82b923ee447c94f87de9c731f3c2af83dd07ca1fac88881a70fa939463e7855f0fc63fa40818dc5267a1f0c83a91db0fa2) (ReplayFast.packedGroup 6 0x3eaa7c9c7e91f263e927eacfd50f9a069c3ea81b11d9e1fac3f18c9d0f9e1f046fc8f3b1dd6124424486950d3641149938f5d0dce4c449f3937f0b12164c9708d2122bd4f9e37387c10ed14c4637387c11b1e1d543b44f3b8362069c3ea8ecf1e761faa750c7d7159a3b9c7504f3b834e1f543e081b10f9e157c79d87d71faa1f349098fa126da4c4437393e70fc612d42578c9d19a2206c93e91a31f4640047f88f5d1c0a4884279858f09f63fec3b18e5d1b26365c84a8d8118e24c9c7e382f305ea0b549d98fb50fbe060c7d594070262323c9114e058f821f3c2af93e724fa40048d181b124261b9c64e81a70faa1f2c70280c51d2200e496f90910fbe163c27d93b31cba4f246c94e05a6da1f2c08e87cf27ce49f48d18f5d0f8206c490981a70faa3fc42af90010fc63274668881b1c0a3db48598f1500ae1f848ae87df1b3a32447ec91629c0b4db43e787c1034e1f542af931103623cec9098fa11d9e3dc49e1527d982e06c457e81a7154628443e787d51ffa3e7c7ea899919a21f3493e9409140a286c51b8cad1c962a2c54d8f110f82157c79d8acd21a643a471290dd20aa4db43eb8ee7146238d454b8ebd2182383c59c90d71d9e406c9098fa126221b9c3f18f0117ae259c40d8c311ca647843868e050e2a1c4c3809137227a1f2c52087e11d22475490e805720662a4c59f8eb3216604cc87982371a1e398c8768dad266e364c69090bb19ca382461f91fb05b241143b483b91cf2064c81f4ce5966a4a5470b8ce526a632f49788f8aa7cf1f049b68fd50f9a1f8c78081b115fa28443e781a70faa3ff47cf899919a249f4a048a05143628dc6568e4b15162a6c7128aa31e22437482a8bd712ce206c61883d9187e305c2af86e71d9e3cec988901b0fae2b347048ee721a628c48748e35152e3af48608e0f16724a5486b8f8d1482475454990f321da4cdc59a93e71ca647847028713226e1f2c3f08e91243a015c8198b3f1d6642cc09982371a82339470b8cbd25e24c849a98f8b9f16384a9f3c7e307b21f048b150eb9e1a43ac9f34ed38fc63b4c97e536d8f8a4db273ec7e906ae0b5473e536d8f9e1f443f18c9d208a4db41ec92ff274d4db63e881b10f9e4db471f87d70fc6069c3ea92430aaa427c73b92ff03b241b49a18e6d26561c2c88d506d8f9e1b9c9bf52ff8e2a1fa273bc7cf034e1f5492187d10aaa3f543e68e7722c64bfc24a8e6d1bb939de3e881b10f9e4db47d081a70faa155476790690f9e490c80086e71ee24dfc72f872b1cd9427e3e881b10f9e4db43f19045034e1f549218555193a394c80086e720ce4dfc84f8e7709b641b297fd1631cde125497f4e4b8f8a392a9d3d163274e468a725c1b11036069c3ea87cf1faa1f340cb81951c961b9c2af87690fc61f3c8229243193a37e49018fa10b76163c93484e1099a44dc7488e7923b23d749d393271afa216c16a903e9c971f543f585c124253f560d88e7299a31f140d881a70faa1f3c909855f0dce1d843b484730b1e44da9e7c7e104ea4f3a8d7cd2f1ae246ba98ec43526393e8e2af91a31a62400273ec7e903b239f279ac2d91e694bce97987cca52f4a5c3eb53cf8fc20b647a1522b982e385c19d922aa5db467ca048e27146a38c454b8ebd2182383c5028a1b1462475454990f321da4cdc59a8dd515363c4486990e9219a435482a8b3921ae4a54872927926a63e2c97651478296451a83bc7e907c23e842e08d631c213e263e383dd1f121faa979d05f25e5491e923897e9ac70b5416687eb1f6a4af46c64ff98dd23fe4698873aa11f157c847512f9ade377489793871ac641da761cc9d20054f5687693d5159a4cd49ff510d8e1a4432887d10f0fd1446e16c87e0a21f1a74887523fa47e1f5aa03cf3b280e466a9aecf5d04ea4d7439e50338fa2015c8194deb9bd61f3a673c7e3193a0ae4942509f8fd2327484f8fe11f1948369068dd2a13b1fa48ed87cd0f8645d2924c2f51edd46ee13a91bb0dd61f7a94acb3925294a4694887e2a11f1f0c724531183c2075479d87d6a5230ae47da83dd25224c428cbcf511076465a898c1b103564adc3ea51fd9ce61f62851d05521454bd60d792f523fa37e2739c7c51fd239cc89887eb0ab63b3c3ea8f2f0fc61f3c26b908f1d2211bc0819249208a5032739c7cf22621fac739855f1d9d39ce73986e90faa1f4489887eb1fd2476c3f487e305ba040c3e7909d19ce0cfc19b91eb0fc23d748f1855f1f26337c3ef838920b60ad49d8908f227a446c7618fe923b61fa43f1855f23ca1f5c9e787d51ca23e8c6688fd4a13b1f3c3ea87d1213a476c3f487e305ba392c7d28f851d89392e73987d50fa2392c3f1810323b61fa416e86e922621fac7f4909d1e32447c3e792291dba0dac0ce855f1a863e5475b8efb1d761f7a725c7cf0faa42748ed87e90fc64f3c7258ef90fae350c77d922920dd39ce3e891db0fd21f8c16e81031ce645fc1cd8f930f9d45fe73987d50fa21f3c8bf8f859fd2476c3f487e30abe47943eb83e10dce1d841c393cf208a067489887eb213a0b7408192291f0a459c8928d431ca23a0481d8f5d2042137c82d84710262446c7a887cb19be5034067803700623ef465987eca2ff1f3c3f1810323b61fa416e8e73208a447c3738f5d213a3e947f4819d22621fac914917f0fbe4abc3f0855f1a86))) (q (ReplayFast.packedGroup 6 0x1f8c15a937c9d371f4c99e9124a2df4e446c65361a7661f7a698cd3126c13dee6bc8db4a32702043f590310126464a782c7270e5e49a2942c7010e761d0c7ae8d8125093f1e15c87e2a50b4a147e3525581023f628bbcc8d22ed4ad684a92b49daf07ec0fb9378a2bf1f8c1f1915ea6f31f549bc87d71d2a3b5c92a855f0f9d49560d887d89daf3b5c0d887d89daf1f543eb85bb0f8a06c46fc4f9d8c963e7476b87e2a6f33fa43e784d726f23bc677891db0fb14de69bc87e923fa0f8c3f14d599ab235746f54d17966a345a9bcc7e90fa247f49bc92551cce04047f484df0f961bac0f98f050fae1f542b381b703621f8c16e8f7b1e6a3e943f0916f22ce3a6c7298eaf1dda12749eb52559fd2137c3e581010fd207cc92a8f7b0fc549567f484df09c21fa478287d524aa0b743f152558f96022408080510dd61fa40f987d71fd2159c92a8eef230617246e785cb27f24f7c89b83f507fe1f8c0d892d4a4bb4d1c7b752d5836e1fa40f98fe922de459c7bb8eed093a127c79a8fa51ca64b529bcc7df26f21f3c7f484df00721f2a9bcc7df23fa1f443f481f31e0a3fa43eb8f270f9e137c3e5805126f249743f583db25a2391c3f18f9105ba0aac42682a51bc2382c82c52d19fd23c1427084cd0dce4b4475a876ca5a31f448fe81011fd23c143f481f30dce137c3e5805125a23ab43eb925d0fd60f6c3ea856727b64e5c74552d189be1f2c39e87451d5a394c968525d8dce1f542b3925d20b61ee4282873ca6f33fa426f87cb00a207cc3ea85671e4e425408093791d161f8c16e83e323ce3e443f5905b0e9a1ee43bf8fe4a6f3040484a8fe909be1f2c02881f30faa3c9c2e687eb07b63e463e587e31f220b749bc90e7239d3c168fe8f051de21fa2782c1011e0a41047ae8f43212a447a782c2dd0fc53d0e8208f9d1e861f8432587e3056a1f7a82cd0e720b13d0e82081eb1fd23d0c3f18f050fa20cfc3e78cd11a9a4c1c8438f349e0b3fa426b87ce9e8741047f687610f9e33466688f5d1fd2135c26f87d10f963d0c78287de9c6f38dc3e8539da73a1fa27eccfd90fc54bd63de92f4a7ef4fdc3f44dd19ba21f4a77bcef70fb1471e69b91c69fe31f642dd919a9f473bac16c9162a50f3a442044e038f961f7c11a8e029baf4cd46eb4e379c6e1f3a74dce9b0fa532de65b9286a73b20fc9ce4d6387c2358a7ecc3d91fb146be3d191aea5eb06dc97a5127a24e1f327d9c8451f653c7615c8f1c9e6b3cd43f450aba1561f2a7c4c3e51f114a3e94787d2a0d741ac3e95111a2221f6277bc55b1ded49f684a86809d1b3a343f15297a52e1f5a8cbd1970fad44ee89d87e2a30f461c3ec517d9ca645f2728c7c71ca13a7e74f87d2a7574eac3f451c79a76471a7cecf9d26594106820915e9db33b643ec4cd19f3a3df264bc1ab0fb13c1678287e29a5b389c6968c96a2bf1fa48ed8ef10fb142863f481d32655456e09f915a9e0b0ae47824ef1a1263a126a7c7e3021a09d415a9284a127424c1ef87e29a3f449468f9166a1271f3c3f586e72125342e10e8e84a38f471c73e87cc9dd33ba46f050a3a1b2428a719c7cf0aae135c87e4e85836e3a1299ec43f26794b0602880570f9a45d43f04d3f9cde458c69f92c0a67b4cf43e64e858f7e06c40d588270f9e1f4c3ea86e726364e0492287611b6a351c742916722d2135c9348d4d0f9a38cc7764e858f7e1f3c373876126221fac9c08d47248a36d47b887d30ace15ac2c687d71d0a342c6a7916303a64fe489e84e11ebe1d0a6a7ce85212a1b9c3df8eeb1a7e447c6c78f5d1a9e3bc485081d3204d36d63808db49c671a547194d218fc24f9e7af8cde9b6b1c346c950d19d7a43845528a931ffa43448ea4d2b959a1f5c7738dd515364684a048e27146a38c454b90df21a643a44b38e2521aa41543ea8aa5250634ac75e8dd3218238ec9ff8e0f21da3a846da53118e9a4e0271dce1f1c7641329c5c1b10fb14b5696a87e09e871f8419f8f42a7e34fc43f050538fa20124829508fa11e1f628adc13522b546468c88eeea4931f8c07f92489aef1f4c6bb938b1ba14e4664993909d173a2c9344e139ec23b5a739d1db0fd207ac7394f0d9e1a384c9468acca47b19bc3e98e931dda48f2705c7e305d20b347055247a48e26028b0ce6706f2405c3eb848522c14e2e242938b24d13cee0d48fd4a60f067498353c399b6335c7b74fdb88363f6a8b6c4f922d9451e7fe8a1125d93e4e545819d151139f64c0922512fd392e71e8e16a7ef1a549fb53f180ae4fc2855c2370126444a99ad19f2812281450d8a311e163b9c9ff93350fad436e86090db159643cc77390aa9c7b2cdc5978b4b1c79375e7cf919f2812281450d8a37195a2a6c7888e35152e3af486c90e923aa2a4c87990db27aa375a88ec237012644728a1c83b2285345e5a48b4726be2cba977d2ef1f49345664e8f6ea52f077494b50719e0241c43f553078fd207bc983516f8eaa19bc3b2513ba27620a47054fd58f8a3f543e781b10abe39227eac7cf0abe3f52689cd131a7a34e48b78d111a2a4592689cd131a2e45929b6cf091b193f563e281a70faa06c476787eb0fc63f543f483d926da07bc7258c9d0f9e206c6fc91fb1f4216ec79a87d70dce1f8473e8f93228e44e41aa8f712786337a8a3c7e3059a1f5c1ec81ef20ce0e7c7698183228e) (q (ReplayFast.packedGroup 6 0x4b7c8dc8d051a264e8c6d380b308ba117c8d58f77250d4e8e6c68f790146032a674d15f03623c92779cef326fe1f4a779ce430dd2067477985e903561f5467484d722d206dc9d14ce9a2be06ac3ea8ef30bd2067479287cb1c8633a473292510dd207a410f8fbb041e06dc3b48d771cfe1d34731813b0fd633cc8db8e5e9de73ccc9694e6587c61f8a799c5e30bba3ccc3e9937f83663f52799ce430dd23ccc0db81ab26fe1f5267ac133254233d47314f339b9e494472186e903d2087c79384df09ae133427087cb227e015c3f08cdf1e663cac3f583db1cca06ac3ea4e658dd241a42dd8e5f0fae39fc67a8e6519d244e43b48ef306621f7a928c1b71faa1f4c7218221041e157c3e293490fbe1ba419f87e119be394c9288ff90fc60f8c19d81e9056a06ac99693e31ee61f5c26684e120b63d7c3f58cf5272e3f627b9c55f0f8a06ac3ea8e430dd206dc89e8f730b1a1da27b9c1b71faa45a29f1d15f0faa1f4c2af8cdf27c616ec7b98567095e45b47988e8b1d3d3cc68af920f0e52360479885b8a2db1f548b684f91cfe1d3489e84e11b45390e72187e2a79b1f5c1a6835d06f2398c7dd91bf09ae4f32721c1b71faa390c0d587d49c871f143738e4319261f7c7f493b69b47368ca004fe9a2be41a46e7855f0fa60f8c7f48f2523be3dc42c487cb22d2416427093e699271f1437383e31926390c7f491df2626157c9db93b325c24f5a649cc931c86178c9694c93a12a1b9c0db87609c8717a43f1904522be17a43f181b70dce06c42f28f250f963fa47218c9326361f7a649cf5d20b206ac7bf87d523be3ad298dc5e90fc63fa472383e30bca07a47bb931b199f3cd43f04e438bd21f8c0db8fe907c6179464e911f05b21f84721931b83564c6c3ea875323ea4d2a721d15f0fc60f8c64e911f05b21f8416a8c710bd206dc7f48e7f03623c943e581e91c8e39ac37387d30bca12cc3ef8e4324c6333c79c81ab1b1a3de41078d77263608cc3ea8d9d0e9a1d4c9978c930fd647d41bc9401026607327f4c6e70ed139ae3f182cd1cd63fa488f532da3d60e4c9964fe99eba47aa969c7c525a545f67758e530752458a739c2b91c25327e027827d1b31412e3f4837907b244e2858c7d70fd207743f5837907b24cac72f8cc7216204cc9ed51098fb21f146fc87a322113c3e3eb87eb06f23c3a9edd3db0fd544ee3de87c30fd61fa41bc81dd1e6945ce3f18137026245cc9a3913aa7fb0f841ec93fd0fd53bc68fe8998a2bf1f348fed1fd22be1f3c77887e920960b743f14dc99fea3722669c5c119a533be8ee919499e333c46774f578ab63d5a671c7d719c6327c7324d6f9d2235ba825cef10fd2412c0f58e730fb1412e8258e5322fa3fa47f287d11d063d74373907e9d073fa47f2917d23fa1f8c0848e832096394c88f8dd91e3a3b5c3f5874d03561f527f4d17d23fa1f8c0848e831bb2412c7298ef10fd23fa481291eb23c63d7467e87dea2fb45f487387d09daf04247f48ed7205145f63e28fe4a1cf439c741904b1fd2135c8be50e7a3fa1f8c0848ead0bce439a7f2c7d91d06412c0a9810121cf1f6487390269d0747f408090e727f21b9c7788e831d92412c72987e91fca3d7490487eb06f206ac9bc4fe59de23a0c764911f1fca06ac9bc51b589c244927f2d0951de21fa40db86e72096394c7f483790fd63f943dc91b50ec63ccc3d181ab1ca9439e76b88470fd6439c9bc4e839d061f640808fe9033a3e743e8904b1ca6135c2ab8df11bc6432479f4f9d9de21fa4825833f0fc23a0c3ec81011f3a394c3738f970f721fac76b93f90e82409c0b8816f02a2325c9bc87d5036e0e346768fe9033a1f8c9c9912725ae391484a8f6f258a3cf407c903b1f5a4d1c66590811bf54b5e3f58ed71fd23bc43f48e7f25ae1d4c950872b1d4649a48b44f97820206dc37387690e764fe40d58ed71f2d3a0e8258e530f8a468c3738f5d23fa4ad483951e39ca6478c8d1504b9de23e943f4904b0fae0de43f58e830f76473c98881b723f9473e3ea81ab23f93a0e7788fa50fd2412c3eb83790fd61f643dc81b7262206ac3ea5387a70e3a0a825cef11dba3e947f4819d06e247f477887e9226206ac3e887d526f2421c988904aa1cf06dc3dc81f526221f526b4c7d11efa10946b450038fc60b648014fe58f72400285ec1f706f23d4a6e4cfc51b9242f28f3cb2b1c794e5e7318faaa7b74cec72b501fa03e1f4a82cc7e1067e4f3a725d33d0ace459a87bce311c6a290487b8a30a62b305c6af9315200e392a723c7e31c8e0f7c7424f91a54a363a6bbc7d71faa06ac3e787d5248635da723c7eb0f8206ac3ea874d1fda1da2968c7c325a23b848498e84a5a3157c3e752a5a54a1f4a6aad143227d486e90d9008a1df0c0472b4f9b9f3607dc9095147a28e1f3a875c57122cd415e6468f509e1f3eac6b14e259baa4684a048dd31c3e371c51a8e31153a431c50e8a3123aa2a6486f90d321d2389486a90551e1e415c54a90e12182383c59c90d7252a38ec87590c71e1e415c8778d551ffa2a9296ac7b923954f7e74287e89e1b37349ff8f0f20ae43bc7864fa39f46447a8c1cd450dce1f3a6a2cd450ec13bbe3b493d78b1245a28edd1db21021f3299dcfab1f6947762b991dca25f44cc89791349adf44cc89a8d6f26753d867b0911e9e930b6473a8f48a6fb) (ReplayFast.packedGroup 6 0x46ee8dd871523761e343c48f0f1cca3bcc91f81dd202e06bc3ea50178fae405c72d523f9de648fc3e593130f9d48fe3e7923f2376394c78791351cd2015c38987e0a26b1f8c8dd8e530f1a3c3c73283e1226a34943f08f4f05b20ee48fd81af0fa9349638991baa26b3c3c8dd91350fbe34946b451359ca61c4c9e74d25a3761e347878e65193a350a6b4d1bb0f1a0ae477983a707220f848b48f0f1cca447c6b487e11e9e44346fc927126ba0d9c7d08d251ebd35a638991ba9dd31f5c3f583790fc636749c88d631dd146ee78791bb1cca3bcc3e99169224a46dc3e58d69193a35dc8d587e30f9e0ae40d787d50ad21f0c2af879b1bf2161c938913d226a1f7c374927b1d22400c6c38dc89ad33c3c73287c31e9e39228ddc7cf0f863c3c73291bb0abe466a8ddd1bb0b7606bc3ea51bba37648fc77987d30fae35a41d191431c9e1f2c26f87cea28748fc8dd8f0f0fae35a41d19143074e1f848b68eb90f9d35a63eb8d6923723f1c3f151b99e1e07743e18f272376399491f8ef30fa637648dc914107520cfc19d8e630fc236b43e7908f0abe49a464e8d811efa1cfa7e3c7d71ad21e2c7878fc707520cfc3e78eb98fc21f0c7878e651de61f4c8478c9d1efa3ae47e24fc787c21f0c7708fc71ad21e2c7338f0f03ba3c9c8dd8e65247e3bcc3e98d55228a0ee463a8131059a0b5483d87cf211e137c64e87cb18e2013c67e92f50fd541ee16c87c31de61f4c7ae8fc51d721f3a6b4cd6925ea1faa6b4cf0f0f8635a419f907b0fc13ae675c900b1b0649a26b4c37907ae3c3c0ee87c307723bac3cd51bb9de61f4c8dd84d70f9d46ee2ad8f0f1cca3bcc3e18df91f4246ec3f08c930a964ca46b451bb8f863c3c732855b1c921f8c15c83e1193a46ec3ef82d92682447a8ddc7c30ab63bcc7878e651c92327480187e119264ca42a58df91f4235a63e9916920f6168473387d703ba46fa787cf0f1de61f4c3e884d70f9d3c3e77987d10ab61f0c38a91251bba35dc0db8f0ca47f48fc3e88f0f1de61f4c3f183e10f863fdc15c911f1d5a1c546b487e123761f3a91fd23f25ea1faa91fd23f0f961f0c9cb916103ba3c3c3f183e11fee0ae488f8379043e3ab472483e1057234549728ca91f6a0d3c1dc92b320cd32a677987d3236e3eac0a383b91f661f3a91fc7c325ca4e5c8b081dd1e1e1f8c1f08ff71dc20ae488f8c89043e3ab47248d15195e4bd43f58379249240c43e7923f07720d3c1b38fb51cbe4f6c9c88ca9026e432c065523f9d5a4d240a387df1f563ba295ec7eb07c20bbc95e51618fae4e5e10f8ead0f863b640d787d4a78b06bc3ea4f0f9de61f8c10f8ead0f863b849728ff725ea3c3c3eb8ed9035e1f52787cead1bf2392416c87e11ac63c3c2d3907a9e1f0b643f082d507560e5c7758ead0fa63c3c9c893c50f9646dc9cb916122c94f160408d9d0fbe4f143e75161997a1c4c75687d322c248fc8ee8c99191a426c7938e2d0f9e05149e28f1f27d133f667e87e2a02f1f4c3eb90171f86374267eced320624d1c04f803101953b5e10f8ead25ca3b647874e839fce4ffa7f2c77b1f7d4a463f58c9d25214c6e756821f1c9141267bc80312819399e73390490fd14f5e396939ea5e73d748394f0d8fb2156c724515f87c61f8a6b4cd6922bd3bc67788f0d22bd3c96792915e9c4b3bc47125147a2be3bc48a34e3b9de238ea7edcfdb22bd491e923915ea1a33bc48684d2b9de234aa91ed23d22bd4896912915ea63b4c748af510fa21e457a8fed1fd25e5375e8af8ef11bad48fe91f915ea7ab457c77893d4a66b457c7789334a5db457c77892ec9cfb39f48af53f7a7ee457a826cef1209936c67788db0a2eb45d48af53ff9de24ffa70fcef11c3d502677894089c433bc47104e1b9c36457a96dd2db22bd3e3e7c7915e9c5338a48af5389a3fa4e2281ed1fd20793f067e0915e9e473c8c8af4ee39dc6457a967d2cf22bd4b668fe92d8a25747f48955185a30a457a946d28d22bd4a8e951915ea18f3bc486350fba1f6457a809d01322bd41ee83d915e9c3b38748af5081a102457a82fd05f22bd4c4e792915e9e3f3c7c8af4f37a3fa3cda776ceed22bd39e673c915ea7cf105c8af54018826457a9dbc69922bd45ee8fe917a9d5f3abc8af5165a3fa45927f4c69322bd324e212915e9b471a6c8af4f318d2a457a8b6c69d22bd4e5e20e915e9ee7126c8af53e38882457a7fcc44d22bd35de247915ea35712448af4da7896a457a689c4af22bd3416259915ea36721d48af4ce98872457a907c43d22bd46de224915ea2c3121c8af4fc3890a457a76ec47d22bd44b68fe912c9c8747f48955251a3fa44aa977d15f1a6a34e4775869b1d5e4bba779c1b503624dfe7ea87d8a5a33c043f150ef871e43ba770cee10fa63f5477081b50fa53b868af8ee125a21fa28a1cdd91e4e450c8dc4ee19dc2157c3e74ee18f9e457c7708e650fa24cf49bf8df09ccb1f3c799c55f1e654b4e8fe912b23724492799cf3325a61f8c2f4904522be39943f18ef3036e391c9d687e103d2494489c81ab0faa06c43e985e9096a12bc72186e91dba13e427d8fc306f245848db87d7241e49a27e1c7eb0e9a1da276ed1fd22be3ccc73287e31de606dc72381e924a23b7416a8eeb1f8644e40d581b10fa6390c67487cb096a12bc2598c9d0dd2087c89e91b3226e)))) (q (q (ReplayFast.packedGroup 6 0xad45eb8c9d1cca2bf4866803527be2d9463f8fdf159a435482a90d3218243a47078b37252a2ccc86b8b5d21c63bc473c940d18da1f5478a85c11ade08c43f5938d19a53bc67798a89233e50246e68e1f27fe287451891d51526310478d93c51862399457e8de30102024c9fb9233154a43cc50890ed1bae3bc499b92191bca1ea48c04fd9a7be3c6c73292130dce157ca018eeb0f963bcc7ec8de324aa133480e4fd98fc60ad46828c9d006a3f6283fc6e725221f842af8cdf27be3c6c732921328063bac3e587e3056a34146d38d13193a00d46ca84d719261c6483f854b1eba34c429192551fb339e4a06809f0faa3f64a0252559de6378c92a91b52381500e78d8e651f061f3a92ac0bd24a934fe1218edea3db3c6c2af86e7213a39946b18ef52186466a968d2d123da1faa8ebc94d015a253a710c96716ca1f8471091d71c494fde78d8e6521ea3b3c8618ed30fd54f7e77987d2a5231f1478d92911cca1fa484993de9eb31f4c6a28f5927ee49a47769124a5234a4469f8c9d0fc60ad477987cf24263e84a014d3f9f061f3a948d2911a7e1f3a922cc9d248934fe7c18c9d248b4df43f15291a5223b8401a8f1b0f9e49143e98d3f193a1f8c15a855f0dce484c72894031dd60f646b787cb0fd61f5482c93d7281a4e7c6f1905b0e4a442480e8d92a8074a4437387d31dc200d478d8c8518fe31f464187e923b61f2c7b8822d00ae500c3ea9037281a378c89291671e4e47748bc8c6f2329500e3e98f1b275e500c7774d3f9f061f3a922d2911fa94ebe3f493af1d96347c6a292451b6a34fa948c7cf0fc6157c7798ee1057a31fc63e8c8304ea4e1494881b7233606bc3ea85c10fd64c9c1ee82d31d1a33f498987caa52306dc0d787cf0faa3b3665f8cb91e364f143f4855f211e3b349484f838f8a3e0a8fdc2ff262d404e3f48713202543d678d919b1cca391c3f450c3a18643d2925d24b0fa93bae7798f250f9d415e78a880522294b1e7fc92c69da73bd43e750679ca61f8c39d90671eb63b4c66490569deb3bd47758d631e3639942af86e71d9a484c6a18ef323f63fc47d08c9d0fae1f8c0ee82d9059a35bc16a87e126ca44e419d91e325ba419c3ef8ed327620ad47d58c71028e053409b813119ea398c17a8d99201d4d9637387691dde1c4c9228d450f36162493491670eee3bb277acf1b1cca3bd43e7855f0dce3b348478ff10fd632743eb87e307b2371491893649b8b07746e253fda7fa1f8a77acef50abe1f3a77acf1b1cca37e47678ef51c213ca61bc83d91e513c6e78d87ce9adf0f641f18ecd0fd53c6e78d87d51ade1f4438887050dce3bcc71987d29e371f446b787190fc21c543f487e305b2394c78d8e1d0e22156c15a93bf0f8a4e1479d87d3276244ba9dfc7c51dc13c6e3e78ef30f8a1f446b787d30fbe1bac2ad90351d221f8c38a87e91ac64e1441087d11e823e046f18ec69c171f8c88f8e0b01960b541d28cd2a25f1f443e787d309ae44bc6f891691bc63c6ca0693bf0fa93ce63ef822d007209d415a8f389adf3bcc3e8855b1ade4a8c3e587cf21f6409426b8df11bb250049f38c93231a45a46f187e11a4e3dcc3ef822d256200e488a8ca30fc609d415a8de91dca1ba46758cf7227a44cc6c88d291a0e36bc9868d03250e39d420592cd235214da7b9cd6f0f9e409477987d11be23dcc6bb8f8d1b3e1f148b74d9f8ab63e8c6cf8f2e9f473d043e286e5212a4d2c39d87e30fc23d749c28fa2a59b37748928f73259940ae9a38e569adf3bcc3e951c3a3861f629bec2d926f941167708ead1fee1f8c8228d6e9abf35846af87d31a3e477c98992691bc61f5481587ca9adf35846af8d5b1de61f4c68f91df24d2378c3ea91691ade5032791c7d324d21f3a7f2c7e91e623f926b1d3c50fa2156c6b181b72335358e8b793c51ac63c8c3f087d10fc63d2476187df05720f8464e911f0ab646ec0d787d50f9e49c483493bb0b0e3c5a6b1d3c50fa23bcc3e984d70f9d45be9e287d1036e3c32669cfa122061f548348cd322dd4f1673293c51a861f3a9e2ce651dc246ec77987d3193a1f8c1f093c50f9e358c420855f269237e476c91fb27d61f7c7d087d7257a1f2c8db8fdb1e3e3ecc7a98e1120ee3bac0709164a57b1f8c15c87eb1e121f5c95e8f791dd1358e3e793c51cca46ec6b1855f24bd358e9e287cf1cca358c2af8ff09ac71f8c3e793c507c239948dd87d703ba358c89c855f23f5358e3e793c51cca358c3f585c12299358e3e793c51cca157c9f587cf1de61f4c98987cb069a1f5c0ee8d630fc60b346b28c9d1cca3b848dd8df91f424f3495e90b11ef23ba43ef4d638f9e4f146b287e305720f8473291bb1de63ab49728ed923f64fac3eb87eb1ac607748258fab069a398c989835d19f21f2c8588e5f05fe33cc67d525f9db247ec3eb81dd24bd4f160d787d49acb35940d787d49acb1f3c6b287d703ba394c3f183e11cca46ec77993c51d5a47ec9f5925f22723cd476b834d0fc2477c7318dad23e94f168dd8e530fc60f846b287d703ba39949e291390abe47ea9e2cd650fae07749e28e530fc60f8473291bb1de60d3498991df0f963eec7318dad0abe47d48fd8cce9acb39940d787d51fe2157c3e753c59ca64f1438c87e0a78b156c3f18e6523760b649e287d703ba497c8fd8d64a78b39942ad8ed92789) (q (ReplayFast.packedGroup 6 0x3bbca0753198dce3c9c93492e122a235e47ae87df25be4c647634eb1a4723ac27bcc0391ef25032769ced30faa468c7d8515d8faa468e3ec8ef30fa63ab465f87e30f8239cc9728ff72346447c1cb82d922b21f84389915d0fbe4ec485191251a3e1f3c2708f711ebe40028d1c7d91d5a32fc3e08f5d0f9e411437391a30e1a47627d8c7cf0fb23c6c7568ef30fa632fc3f18fb10fd6479c3eb81dd26aa1f843dd90f5230e341464e8f250f96419c3ef86ed19be1e8c82d8f1d24724f5a833cead0fb232fc78d8ef31f621fac8f387d70fc63c943e581dd26aa1f8415a803922071f643e991871a0a32743dd93d720b64e7a7d8ced30faa3ab43ec8f1b1de61f4c65f87e3237a3ec40ee87c506f208048258f291dc2392487a8ff71ca64d9c16a87df22060ad49d88e790f9e3c9437390010f96419c3d4928e9f631f3c76987d50fb232fc3e28ee11de63ab43eb92e51fee479c8de8f250dce1f2c7d8928f1d2248e401c90910fbe4ecc970528f8dce1f8c3e98821281a428c7bc9193251e3d6c39e91b51e553ec63ec8cbf0f8a384c3f1536f8fc632ec16a936ea3cf1eec2de90f49da73ab43ec8ecf0fd61f143ec8ef31da61f4a65fc7d9197e1fa43e28d62997f1f643e18ead197e1fac9f581af0fa935ce6b991e6a6331f2c7bc93191f6132fe3ec8ee11de63fdc7568e490f9e32fc3f191bb237a3c6c989904522ea1f2c3f092c11d1a0bbc81881af0faa478467391ab1fc2443489293c1240e3c9c7488df4a3c345d43f091631afa1c348f0927b21fa4b7c7938df5819637d48559062997f0ae43f151bda37a1f6465f87e30fd21f047394cbf997e336c66b91bd0fd21f647568d150f82392265fc7e3237a1fa46d487d91e363ab477987d3197e0ba466e87eb230e1edc9f593ef193a341497287d5232e477473981af0fa6459c6f18eed236e50343a587cb007238e265fc7d90fc646f43f48cbf0f8239ca65fd1bd0fd21f643e187d9237a3fdc74691750fc146f675687d91e363bcc8de87e3059a32fc8c38c9d197237e42de87d703ba32947398d14994b1f5c3e992e50fc636a497a8f1b19ba0b9c1758f512332477465281370fda459c6448eed0f9e447c3a58f1c99731f643dd8cbf8fb232fc3e2931a997f1f8c65f8cb90fd63ed41668ead0fb246f464e8d151bc2425415c87df0f8a3ab46fc93171cfe1b943b151bd8fb20ddc8de87eb0f76466a9c1c7cb02364e0a925cffd249532163e08ee0a147378c99e80caa3ff47fc3e74e359de61f4c78d93c51ba23f947764f0ba19a3c2c71a8a9721be43748ea8a9321c2428a97ac7cf25ea32147ea87d2990b4bd43e28c8501521f542af90f518d631b494887df0dca3c6c83487691d9616248c287cb27fa427496087e1222a4a746d48fd5247944563e58093046e44529fec7c50abe1b9476587e3270a425487a8ef327fa3bbc8ef93b325c141a63e2855f21ea16ec3eb85c10fd63b843728f1b0fd2399483491e327ee3bd40ee8f831bc64ad464e87e31ee24ff470591fb2655321697a87c525221f7c3e7855f190a4b146f18f411d8f3b1c9c287e2990b4bd494887df00621f2c8468fd50fa54b163e792f50f8a157c94887df0dca3c6c9628c851c9239949d781ab0fa9321694887df258a1f3c97a87c50abe43d437285e10fc6430c6428e731cf1430e3e987c50abe43d49d78ecf21863bd43f54c85a58a1f4c97a87cf236a32143e287cf0abe43d47d08cef8fa6459c7b88cee990b1f3c97a87c50abe43d42f08afd258a2a24770896723ae467ca048a111c4e32146408c8318fa4a443ef87d3211a453c6e68e1f143628dc6568a9b219a2a9478890dd20aa1f543f187cb012602049198bd70dca30c459f8f1b18e604b459489fd24e244dc70a9335099a135c71a8a41152e475475e8a9321b2436c87990e91c1e4f545999337168e38f405f8edf0ed23b2c30a8eb49dbf1f5464e87e9188248643f18edf26d94b167ea92f5a5ea06dc7c187cea5eb0da497a87eb1de61f4c94887df1e36327441687e3211a0f743e58031258a39e48188e8d0fc233142ef9317278a399c8094cc58f9e06dc90952c5905a3bcc3e992910fbe42349628cc50f9e157c97a87eb0fc60f7464e8369036e027c94e8fb51e124f0c3f493171aa14b1677987d325221f7c84687cb00621f3c97a87eb0fc60f744168c9d036e345496290311cf24a749098ef31e3620b43e9908d0f96177c9e2909d06e244743f04cc58f9600c478d8cc50126415a948d2910fc24a7c84e50579cf231b482b53d78f9e157c3738cdf1d9e4f5c39291090faa364ca068de320394a7e94887c5253e3c9ca0187e3056a341464e8ef3006a1f843e7855f0dce337c89e8fd91aea3d748d18f7f0e0647d4744901d0faa378ca06529fa53e1f3a94ec0ab25394a7e94887e1253e47ac7ae855f0dce3f6466f529fa8063bac3e587e3056a341464e8f1b1cca157c909929f0fae16f47f887eb0faa3c24824529fa5221f84373855f19be3f647ae91a30e063dfc6f594030fc64a7c83f8a411e3639949098eeb0f960ad46828c9d03ba36548f285bd1fe239ac3f587d5209341244108d3e9b2b3c6c77391d71a0a259c8cf9409190a32046418c7d229e373470f8ef31512371c51a8e31152e434467f8a9b21be077494887e11b2a369c689855f19be34bc7ee87cb0fc6) (ReplayFast.packedGroup 6 0x1d948b4858d22793cce95a87d109ae3bcc74a4e97a22206ac3ea4cc1a2624442930d1df057242543b04e758fa20b6473a87e11fcb1c647aa4e3d9a2e433c71e91c525922cac5948d8f0c1a364a95ad2b516ca3f945089261198231048ef82b91862425474b901b1c123bcc15c909523be2f5c94691a12812389c60b8f0122223ccc57f8a8926123e3496391750faa2a8c7fe856723a6392c95b8a0522d249a44b38a411436138496482b5055e408c6e58a37200e2cfc6e98a9b1c2e4ffc7855175835644427c6c2b50fbd4ad63f4911103d20f8c8ef833f275a3cd40ce908725693f963f4911103d20f8c8ef87e1067e4eb479a819d210e4ad26eccdd91b7d498684a82b923be3a5c3f5535fa67a3cda660d111212a0ae48ef8f330fae1fa40f483e3212a3a5c3b287eb1cfe4e641bc8e5705fa0c0c8508f29204e051c66093da9e673c6c7998ecb0fd1412e3f481dd2095444615c87d90f8a384a8efc6ed056a1f7a98dc7bf0ec1394672887d50f9e424c3ec931b1de6477c3f191110fd60f7465f8f250f964d7c15c92611fca1f5c7c687d10fd245d4960908f0abe1f8464e8e4f1d1a3b34892903105de46ac8f05111a1264c6c3e787e9222206bc3ea51118fb2157c8884e51835e4c6a921cebd21c22a8c5499283266a47527fbc7d9233639242c48d13235d4c6e84987d924c23f943eb87e31f1a3bcc3e991751c261f8498d8ff70f9e350c2af92131e4a490c64e87cb0faa393c41091252472428a7fbc6e70f9d4c6e98d86e70f9d4c6e3e78d450ec21da48498c170fb24c6c68987e917ae3ab48cd8ff71ca245d43f087e326be384c7798a890fa630c457e89671f1a1f447f287d71dce2b345208c3f208a490c50892850faa2a948d787eb20364a0c607873d26ba42e478093271c121c343808db505a6385c6f58d7925da185489b50938fd2424c74252618fd249848498e84a4c3498472991632356350c3e752619fca1f5c7c687d124c207548928e5318ee1fa48b1916d0fc245f43f18e6f24221fac7ba8e591e4539be7c687d11fca1f5c93081cf0fb2157c3e75261a4c239bc2af87ce9cdf3e343e887e31fca1fa48be8e531cde399c8b1916d0fc2498463b8ef322ce4fac68f90f524221fac94287cea7d73bcc3e981b7035e1f3c3ea855f270a4bd43eb93eb1bf21fac7d0932707ba46fc13c924922e548469089385264d4d7e77087d90fd2424c7424f478f9e137c7a34c779ce61f8a86bd0d718ee4d7c59b4fe59de63f943ec87e921263a127f2cfe50fd245ec74f8dd11b4646ac9528f391b1d37467708dd10faa4a0c55287e91d3e391c57e8c3117ae259c5448fe50fc63e345208c3f1f7e458c6be922f0fd6406c7808e091c6a44948b38d1f254a359c2d185a90b5a47cc6f590f514522b2c74991831b1e36942af90071426305c9768e169c6b3a7c3e98fe523063bb26e8ce9f0fa63f946e891831dd93a7e8bd87d3035e1f542b38e9f1ba216ec71a91ab1a96458c6be87cf1ace3a228bdcfe50fd245ec6d18f89254a37446c787d5035e3ce66a286e70f9d3e263f4917b22da1f843e98fe50fc646dc77687cb1f1235143748f390dda1f3a7c4c7d30fd245ec8b687e11fca1f8c7c4918f0fbe353c84787cea31f3bb46748e930dca1db43aa81af0fa945ee3e98fbf1afa45ec6f191b7231e45a479390610fbe3f946748e931dda4c3c93487cea0c31f2c7c687d1007245d49609060a31f1f4c7df85a3231e159c0d587d4a2f745ec2d591669f1b3e343f490931d093e363ec8f8d1e1a46ac77992810f9d38de71b87d4a4b7496c94187d4a3fb324c8fe52cba5964d3a728cead0fb2394465fccbf0fb23ab43e792e50fd21f0487a904526321fac942c7e90dce4b543b48db50f3e39ba98cc7d90f9e32fc97287e90f8241147fb8ead0fc64c643ea9285237a45d43f08e8d190a3bac3e54c8585de1f043738769190a40c47bc940d0fbe4b7c7bd8fa2a5cb1f643e287d9197e1f3c7798f250f961f4c75687e326321f5494291bd1c923fdc97290451a261b9c7698ca7190e3d749d9911f0fbe456493190a319dd3b4e3e787d91da632fc8de928526323ab47798f250f963fdc7248d13208a4b948ae838f223e3d74643c7d51dc21b9c6a2876921ea1cf497087a3235e48e494787eaa2bb1f643e78cbf250a4c647568f1b1de63c943e58ee11fee1b9c82290f51c921f8c8ae8c871a2a447c7ae91eb1f4a07743eb91e70fd640c49708eb0990f1f3c7798c870fc63b4c16c8cc70fc21f643e78ed3197e3ab437387691cfe41149728f6b19be05ec7af91a71b563802643c7d91da632fc94293190faa3ab47798ee11fee1b9c3b48e7f208a4b943e987e3190e3224a06911f1bc60b641c791b51a414c663e787d926323ab465f8ecf1dde3f543e94eef8fd21f0487a86e71faa490e3f487c124861da4777858924d2459c8d58d7c9d9f484c75687d9197e3b3c3f58ed31de6477c98c8d05193a4a142ef85bb0dce430c9c08de30b1e162496f91691d82382a98ccf830fb14a163ec87c525094b1e9db92c69eb328443e787d91e362bf48999137206a35e4520926925923c2a942ce730fc53b4e3ec8cbf1faa1f3c3ec8cbf1da61fa43e087d31fee3ab43f18c851ce642743f08e8d1bf246f478d86e723b641143b48ecb250a1f2c7ac92c10fd60bbc81893192472))) (q (q (ReplayFast.packedGroup 6 0x437482a90d717ae30c469e8d3725a2433c90c8e17188242fc79887710f36411c38687011b7a37ac6d993ff14223a8281ec7eb03561f648f3855f0f9d39260d587d9222239242af87cea2231f140d587d8a7e74fcc9e98e249e5f1fa43df8e509e0f06ac7838c9d1e5d3c1e9bf81ab0fb24f143f188210f9e3c1c8888e9121463e029e2c7d326ff06940d4937e9e771fa43df8e509a771f8c69d81ab0fb134ee69d8f3b0fd134ee69d8d3d1d5e4f14649903d1d2e3bcc3e98df1225a459464e8de3222250447834f3ba78a34ec69e8eaf192640f42ad87c31e761f4c6f8938522ca378c3e78f0723be50429e2c1ab0fb24f143f487c31ca13bfe1a98efea78b06ac3ec93c50f8a4ada9e2c7d103561f643e293c51862341464e8fc31de64b646d487cf0abe420488892130f963e843e786e710421f4c66f934b0e2622243878c412576486474887a9214650348c991ff1e554d2e3e786e719be1f4c9a5873b0fbe3d749318d9d24aa428c8ff52d99a7634f475787c707c20f6461887eb2432310438992d8a73f0f54399939ea5b31dc43cd503da07a3bcc3e94fc39f864b643ec8fa124261f3a96cc8471f873f0c0d587d90f8a39427e1c7e303563f0c96c909322063bac3e551038fb206bc3e28d3b22063d3c8cd8e491a321f3c37387690b2a46bc66f51038fb23bcc3e98da90f8a440c64e92450fbe1f3c376864b23be484c2af85bd25761fac748928ea2071f643e292b6a5b34b640d587d91de61f4c3e38d630fc60f643f587cf0abe1b9c8ef93a11b76440a96cc7c71ca1424e8498ef30fa546ce76e91b2a1273f0c69d8d3d1d5e4cf48498edd23664b649af91650fa232743ec86370c6a1f8c77991490f8e0f8c70d51498fb23fbc81381e90fd21dec8a44fef907e3fbc68587e91e6a0cfc84350939f86424c3f5913b0fb2457c6e187d119261c647aa87cea2bf457c3f48771221d370e84987eb1b861f8c89d87d90f9e3ab499e8d0b275a4e849914dc38fae34ec69e8eaf21261fac89d87d9039e4cf46e19027193a3cdc7218d570c6e452419f92d2a2771ef477050938fae424c78d8ee10f8e44ec3f150938fb2424c3ec87d7267a34ec69e8eaf1a6e0de40e98e9b0fa2324c8b2922519aa3d440c4901f0f9d3a6e3ec87d7067e3bcc3e78e9b262643ec3e58e4f0fc6342c16c90a09f873f0c0d587d89f873f0c84e8c9d1d2e3e0c3e74fc3a13a325c74b8afd1f863bcc54490cd0fa2351c5b291c51a7a471c8d094091a6e4b443e28ee112ce4a0c6e98e1f23fa371c51b8dcb1c622a6c54b90df21ba41545eb87cf1422484c73281dd0fae2b2c2dd90d3154a43a475e90db21ae383c6eb90cf13fa27ec6ac9337025e43b471d8a2922b6289a732cd3b1a7a3abc7328c97213a3a5c3e28ee10fc61f3c77587cb23be28445eb914d0fd60f646bf8afd1f863bcc5448d47238e4684a0489672506374c70f8dc71b962a6c86691fd146e38c454b90df21ba41543e88b65238a34dc968923923da46d485d8aa506f24cb475e90db0fae43646dc8edd21ae45946eb92cf0242492a91ccd3d1cca325c84e8e970f8a3b843f187cf1dd61f2c8ef92130abe1b9c5eb914d0fd635fc7e18ef31512351c8e391a12812259c9418dd31c3e371c6e58a9b23fa28dc3e893c516ca34dc9688de3281a00e4748923925be1f7c59f8f270b224d9c955913f154a3d6400b8e0d218d42ee3e58e65213a3a5c9098fa1229a1fac1ec87c51afe2bf47e18ef31512351c8e391a128123b844b392831ba6387c6e38dcb153643348fe8a371c622a5c86f90dd20aa1f449e292f516ca471469e8d3725a247b48da8aa51d7a436c86c8db921ae375c9ba89fd13f6492c863812b0676048485d8e0d227e003c7b8804f20554ade6a187ce9aff32fc1ec87e29f8b38a47e252d99a6e34ec96c514da29a06ac3ec514d9f8642747798a890fa2351c5b291c5238e4684a048e970f7a3b844b392831ba6387c8fe8afd238e4684a048e1f1b8e372c54d90cd146e38c454b90df21ba415469e8d3725a21f3c8a685bd0b822f5c3eb8acd154a3b9c8698ebd21b638ec8748d7e9ccb3bcc3e9509da12642743ec535f9a0a4d7a7e1cfc3035637c43ec4fc39f861f8a71dc7cf142238ea8feca1114353f0e7e187d31e763f0c3e981a50fb146ce6498d3b1a7a3abc69b91b323f93f0e6498d3b1a7a3abc8969165193a378c99e87cf23be50347488f0703561f62783c7cf0ab649826a3cd3b1a7a3abc5208c931a8e3c1c2ad903d1be244b48b28c9d1bc61f8c3e784d723be50343738dba9be31f3c79d81ab0ab637c47e187c51c913c1e0d587d8a36746cc8b24d479de61f4a6a4cd491a8e3c1a8edd1db1de6399442387d5256e1f3a732c7d90ab6476c7d087c52335476e8e187c51dc23bcc3e9855b0f9e3c6c8ed87e91cca39247f88ef70dce327477587d50fd61f8c81a87cb256a3a44784928ea3b73bcc3e9855b0f9e135c8ed91250f963a5472891311bc63d5c3ea8d631c921b9c4108ecb212a39e2660cd371a6a1f4c77691669d2f399478d4e758e2a4522930c6e720694c6e50d8a36a3bf425415c91df2636498295ac2b9212a477c98d9261a4c21ee43f59111256a1f443f48e751d2e428466087d69d2f4ad43e884d70aae394c6ee8c930fc20ae493087b90fd6444484a91df1d2e3ccc3eb8f2d033a) (ReplayFast.packedGroup 6 0x253c92d928308ae11647f482d525e63f12808c6e70f72493299ccb3516824a54872927926724b426a1cd4328121f549c48ef326531f3c3e984d71d2a45a48ee8d45265246c480887eb270e055470190870e9a3cba9c3c7cf1d5a1f4c93084d719264e1c6ee53298f9e3ab43e9926109ae324c0a49329270f4e1c7d49105263d350e3f18d431f06400477087b90fd544460d591109d2f3a5c9f94d2b8356444264bcc9722213fbe7f79110a5e74bcc8884d499a92444277ec1ab22213b867708efc9e173a5c7855399a7324442710ce971c41470e77091c2a48f06ac88850bda17a4442712ce971c49451e74b91469d0b3a14888538b9dc24e2a850d0a1222147a674291109baf3a5c6eb52ed9d2e4bb26fccdf923d136c674b8db099ab3b8466a53379d2e4cda932ce9724c94dd674b9374a75b4eb48885087a10e44427bbcf7722214e6e9cd9110a73b4e7488853aba75644428d8d1b122213f067708fc09bfb3b846fe4dcf9b9e4442704cdf91c1141ce8399110a05f3b848174f2d9e5a444290cc1f722213a8e75191109ecb05c4888529782de44429f8c827222136d641f9110a0bb073c8884f81821a44426f6cded222140060869110a5bb08448884d4584164442792c1ab222132fe0fd9110a04f3b84813512587b64442739c1e922214b561f19110a20b324c882850b0a0e37727c1cd431f063b84888938923864e647974f838dce1f3a9c3c7d309ae4e1a6a1d11107c61f8a852ce3d112242927d0c7511c7950260d59110a0ab19cc3aa8e3c9c071b9c3e751ada35a380a76dd1110fd20f6c9c48eda9e5f3cbc3b450e99e5e1d8271ecf2f0ec94b469688e3ca0b7416c8744d5f9abe1f3a877c39d21dd3ca679487e89d2b3a543e95261a4c21f3a86ece9721ba415286ace9721aa4152789ce971e2641526e0ce971b8241528cfd19f2811386670c9408a3434684a0450d99d2e436287fce9721fd4fd674b93f4a4db3a5c9364fe58fa2324c7f24fc5899a49a48fa87411e0a360c7e24e959d2a135c3e753519d2e4d42926cf2f249937e67978c309ac73bcc5444e979dc22bfa888c7d91dc31f147704f1b9ff233a49684eff847a3bfa686c7d7159a3b9c6864ee19dc23c6c72891111d2e3bcc6b187d3151230c46fc8fa11a861fac2e085bd0faa1f5c7838f83193a176c3f18bd725aa39cc8928cbf10b61f3c79286e71abe1f2c3b487611a8a1e8c3d28eed25ba1cf466f900117963e048b38f5d0fc241746da8a4123ba4fc402b87df18824a5c7b286752432491c5088d2aa24b1f3c78d8e511de61f4c7c18d631a861fac6fc85db0b7a1f5c2e087d51e0e3c9437387cb0ed235143d18eed25ba3e048928e4f27421f827c1ce511d2e3e0c3e74d438f9e37e46a185db193a344c2dd87d51e0e16f472887e307b23e8477987d31ac63b848ef8f251e121f2c37387611a8a3bb49528e93271e4a3a6a1c7cf1ca23a5c6a14d139a261f3c7288e97193a350a689ce511bf2358c3e78d130f4e1b9c3b44d138fae3c6c7288ef30fa6344c8b48f2722ce46dc3e593891d2e35fc3e784d720a61f8c8ef8f091bc60de41ec8df91f423b8497a92ab0fbe00e464f8d9d281a334c80882d502624972955cf1b1ca23bcc3e987e323be358c95591e31cfe3552a06ce511de61f4c3f187cf23be3c24689916909ae459c6f187d706f24e241ec8e971afe37e47d08d631dc2503485181b919a64e440dd936f234a3d746ff91eb19c2338a689c7cf1e3637e47d08e511de61f4c3f183d91ac63a5c77091df1e4a3c243e58f830abe1b9c6898d5f0ed235142c48ff7190e337c96e93b3279e1f7a6fcce511d2e37e42af87ce9aab1f8c3f583d925ea3c6c9c490531aaa45140278131268e395c6389153040a32c465550e98fd21ecc72852c78cea4b1a86cd0d921d1437e7138dcb15363c4486f8aa5152e3ff47188a0526353cbe79781b70fb1416e26f905b0f954c8e99187d2a0b71ee437393a120b641649b0873c9e5f3cbc79d4d3b9e0e1f52797c7c51ac5444657e8e9715fd4e260e981dd1e361f6298ac7df167e4c52811c7cf23be3bcc3e94efd8fb2074c77e4f919f221f4a941d28320461f527c8c6731f2146ce8d9931d19264e227c8d33d0cf23e4264bce97192d3c1e78391111e5e358c0d687d8a40b3c9c26f92049e0f3c1c3e88d3b1e5e3bcc6e387e320b21f2c84087ce9b8f06ac3ec8dc70fae39243f591e70abe1f3a724c7e31e5e0f646e387d70fbe1b947248c9d1a761f8416c911103561f647708ef31c2634549d993c50f9640c43e7940d0abe4c249708dbaa78b06ac3ec93c5211a1f7a6e3c7df0dca392464e8f2f1a761f843f182d9222206ac3ec93c525ea3c1c3e8833f03ba371c6bf83d9265637147b0923104f249248b98fbb228a1f2c8db8f209b8f06ac57e8f070fa21f647798a891482471c8d0940922223b8494189671ba6387c6e38dcb153647f451b8e31152e437c7738a3123aa2a4c87090d921d21f7c3728e491b4e344c9e287eb2396405455290db21e6383c81e8acd21da4cdc85a8b5516a618bc318862d0f9e157c90992690b8a40e489950b59a762d9c94a8d1716be438c59a911103561f647708c170fbe1b943f59015154a42d47178afd1e0e1f447798a891482471c8d094092506259c6e98e1f1b8e372c54d90cd23fa28dc7188a9721be)) (q (ReplayFast.packedGroup 6 0x1f443e993890cf6100437290e91c7a224473f93990fc61fac7c091df06f23b84756908b226e424427087bf276635e47af8f351b264ab43a04d2b9de64b6c69587d49d07453c7414df98f9e3bcc6fc8c9725b61f526fccdf90fd6404492387d49bf31f5c6fc912523861f446a187e123d23cb28e1d1c30fae48641bc9389028e46643e9933d237e3aaa8ccc7d723863ab43f18379271248640a391991f560cfc3f091251bf2486c66c91e91d9133668928cd905aa36347da8361273e33e28e1c7d7224a48649c491c2a4371f5c90c83792712486a950cded0fa6397c95092591be613848b84df98f9e1b9c6fc87eb0f72493492387d49bf31f3c3738df90f72493469587d49bf337e43e887cf0dce0e7c9f68e7f1c7a42541cd867b0fbe40141d18c41203638246d287d71f360cfc3f18f0117ae3b9c5668c1714820e841c68e5320aa30348ab8e1705ea0ba423990012716470c979908b27f21f4c7b292971ac61d0282ac7cf0dce0e7c9f68e7f1c7a42541cd87e3078640047b753ed8f9e37e43e88da50fae3e6c3f183a1071a0e6c800938b23864fe43e980c1018e05440a381531e8e4fb49ed4da58f9e1b9c6d290551a561f526d2c39b071a36943e787e30dce34ec71e8e7f21d2224465f87d51de64b6a65fc7eb1e0e32fc6c7931d1cae36847da8357254934ee3e786e71a763e4c3f587b9249a4dfc3ea4f939a761f3c3738f930f7249349bf87d49a774b6c69d8f909f270e8c620901b1c1237e43e8833f0fc21f8c5eb867b16821f7c9468a410f9e36947c983a1073e0e6c1ab920f26f633546f087d51b423ff47578d8f238a3edc2388fda9f6f46845088e27140a286c51b8dcb153633545518f01182e0cfc5b287cb26423edc7f393ff1e16385c9158c0d27060f140a99026a41f40043f14fdb9fb6483c9284df98f9e4e2c87d4da58f9e1b9c6d283a1071a0e7c1cd86791bf23ab46a287d70f9e38f48748e7f2732224472b87eb0fc64f6c7da81470fa2350c95f90fb20461f840c190731ea2096c12f81991ecd35166fc8d450cf20e6c69b87d10f9e38f473f93e3250242943f58df91d5a394c1c68ced073e397c3f190231a6a1f848398f5d04ea1d0466a87df0e5638da69ac7e3204634d49db91b324b23274703911e9a6f4a348d08df91d5a19e49f18da51a6e34d469c83a318823e4c86683a1071a33b41cf839b1ca60cfc9778fc102aa1f3c7b29297028e054c3f08b65182e44045208a11144e3e3c9db87e30c0238f48748bd71c4e437c6ea87df249639fc4488a35153628143f5901b1c62437450d8d0f1e02382454b8a311c2e475454990e121b2435c9658e571cbe0bd41798fb524b2453c64591770e823f9c0e686331c762b2c5aa9350a59719e49f191010c021f2c69c8d371a6a3e3c3ef92cb1b4a4b746f080391b7d37e633c93e307420e341cd8df923b60cfc9778fc10fc244043f192cb0c0238f48748e7f11221fac8178ef31bd940be3f593e31b4a409c8178e57018644ac6ec8fb4a3b7476c3e84df98cf20e841cd87d71c7a4e648e153dd9b5a4f746fc53b7a7c64edc2ff8679220136d694b8f650fae48641bc91251cbe39fc8ab901b181a28443e78ee7159a39cc71e8f2f0f7e1f8c5eb8c411b6a3c0479a82f305ea0ba470487e11c2e350c5208d63264646dc7fc914f258d358e6b190cd1baa2a6c86a8b650fc228443e784df09c2453c70c8e2721be28d487f8e3121ae2a5c9638b411dfa19cc33c8e7d1fce387c71d90d127ea4d4487692c9266e49a468b8d729dfb358c8668dd51536435470c90df21fe435c5b287e112ce3bf43ea8aa31ffa36c47108dcd238e4d12963cd63219a375454d90d51c32437c87f90d70fc24b1c33d866f1cfa3bf47108ffd0fa94c8e77993229d233cec96a87cf23be3a4492387d52022455c1778301265e3ed466480cb192a37da90fd21f1e5536d696a8db50fae0de48258f2922ae051c16a933a9ff31f8c79d92d51de61f3c8ef8b410fbe358c8668bd7182e28446da8ead1bc64cf467491b71ff2259c3e590011a5641646ce8d5f0faa2a8c6a291e91ffa40449948c411f3e406c5208dcb1c122a6c78890dd24c64eb45b291b122d23c9c27090071e56385c98587d715964a3487f91a121ae281450d8a3721ee2a5c921926d25a24cdc87690f315264754518933525163bfc941530ba5aa0de48258f2922ae054c16a930b1f6946c66da91dd0ace46c43eb81472095498e3f18f3b25aa4cf46f187df0f9e1b9c756926323d231046da8d2b0faa404480d8e09236e1f2c82c8ef32652290455189671e02358c5eb8c171e0a44f48b491dd0ace3a8c2c591b10fae2b349ce894f028a3b9c663914719e248b2782c7e31e764b5499e8de30fbe1f3c3738ead24c647a46208db51a561f54808901b1c1246dc3e590591de64ca45208aa323be40046af8f091b3a3fe460b84e10af23c1490290071c2e361474592691d1234bc3a98e3d1e5e45ac39c873708ae1164937845b1c523fa493e9107235a1a0a6c2cd5d0f9e1fa47c98a111ffa3e7c6e58a9b219a3c4486e819d1b6a46dc3e58de31b0a1ca46bd8d8314522d5451a8e31152e3af486c90d71e361f8402b91510fbe3ddc79a87e29e371f3c3738a11033a3ab43f18bd723be3c6c7f782d924fd3c6e3e791df1ffa3e4c99e89671ff23c6c5b28dd7129a) (ReplayFast.packedGroup 6 0x1f8c96a8dcf28123b6c7f28f3b0fc2350c64987e90e4645b46a98ff51cea361c3e790eb260a462c940916921123bb46938e931f42364a79dcf3b1b9e3b6ca048fe50f9e43ac8b491dd0dca3c943ea93891eee155c90687e324e2498490c82d909f616347d38e3d23a2184c8a54fe5a8121f7c3f192d50f9e3cec7f2937d0fc13b6e3e894099b9e502476d8d5b0fbe404480d87eb243241749f88f3b224a3a146208e090f9e4fe477989671dc20de47f68c171e4a1f547fe8aa314223b9c3f18bd726123c043f08d4314823e7c8459169227a477475193ab217a46fc8d8858b273a050c0a28cc7129e3a44976921f21e13e7e76d8dcf20221fac82e93f11e7644946ad87df26122d947928aa31dce28443e787d51ffa3e7c67f8e511e2243fc3f08d4314823bcc4b38a351c624cf4921926d252a343499b8d1716be438c6e090d721ca2cd43f191df1e123c045eb901b1d0a31047048c1721d24e649c6900727ba385c77e8cb726424f4c6c6900905aa4caa6adcdcf1db63c945518dc11dce417450887cf0faa3ff47cf8cff1ca23c4487f90d72022406c3f5921927e23cec8928e85188238249fc8ef312ce0de451a8fed1ab637f487490eb148238c4686933d266e490c9368d170fc62f5c7808f350fc247d46ae8753262a481c30b8e3c9bfb373c6ad90110fd6486482e93f10f9e3cec89293f91d0a3fb479287d5227a13ec8fa87e11bfa1f8a6adcdcf20221fac90c905d27e21f3c79d912527f23c943ea8d5b1ac24e3493951f59b9e502480887eb243241749f887cf1e7644949fc8ee11fda305c8fa8e991b6a1cac795926923f140463e790111e4a1f52686cdcf28123b6c3e78ffd12ce28447738d0d21da286c7c08a051dc6471c9a2919e9db750245664dcf8fae5026a04920ca6134df43f1520d8f9e1fac792920c9f431b547d054098f9e502498492191b9e1f5476d8cc122d2459c74591911dba417c68887551a92142471e5309a8121f5476d916921d24c248038f2725b63a5452087d10fc640048b38de319824a348d08ffd140a259c6968aa319d2477c78092d517ae42043e58a11143628dc87b933d1d7a39cc8138ead252e3d9460b905b1e761b9c8f4901b1e1231047048e171b962b2c6e991d7197632f49908e251c5613ec3a992df274645aa6e5cc1721d2401c62087e32002477c96a905b2036382470b8f3b1e1246846968dcb1ca23c4486690d921ae3ff45028a1114363c045eb83791dce3cd47c087e116ca4fd49ea894d129e4d1492080a7238a0b549b793751ede32bc74153d58dce28448748ffd27aa375c99b92c9246a345c9689269240e38f498a86171681374e3f19001182e401c70b92d523d21b9c79d90271eca4a5c75691a11a5a372c7288f11219a436486b8a1112ce3ff47808bd7159649b459c929521ca475c6e98e97266a4ffc8ea8df921e643b493293371aba36b43a98b351a2e481c8048f2f1c7a4c5430b90871f49475e3f191df20023c2496a8a111e022f5c3e5894d129e49048eb80bb014e0b549b78f6f195e4d1c8a78049222642ac11e928b1df939cea0487d51d2a1f4473990faa10342043e74f819f0241326fecdfd1a5536d66da8e029d233a4470151b1a362380a82dd05b1c053f967f28e02a4c3498470150cda19a3c4a686cf811a1937068668dc0a4873e049214cc19bfa330274bcf811d2d35266a48e02a3bf477c70150bda17a380a712cf811c49459e6fe91669d173a2c7014dd79f02375a9eacf8127a94bb67c092eca4d349a470152819bfa4a02932cf8124c94dd67c09374a61337f498451bfa37e380a96dcdfd25b5421e6fe90869eef37f47bb5305a60a380a840cdfd210142266fe90889ddb3bb470151dda3ba380a76dc5671c053a8e7518e02a75715a4701538d899a380a9ccc4df1c0543a62708e02a2d337f48b44df99f022a4a99ecf81152d39467c08a9aa1d7135c70150fba1f61fa2674ce031bfa33a487552d58f8e4b547284e959bfa3a52866d0cd1f0337f45444e039bfa1f4a906d0110fa941368d08ffd140a286c51891d5152643cc826920d154543ee3df8e509a573ddc79a537da0024df2779cef31a564b543f14d2b8fc61f4c69587d70f9e43ec3e88e0317ae3e04520933d14224e246fc8c1721d219cc33c93991e5e1ee43df87eb203631049c693ab1db60de47048cc705b21f845b28e7d1c2e303c60687310e5649a49914e7d8fd63c0454487d71dce39f48d08e27146a38c454b8acd219a375454d90d521be43fc86b8ded1b1e3c1c8e287d515463ff475e8a0524da286c8678d0d266d37b63f58f011bda2a243eb8ee71c4e28d47188a97159a43346ea8a9b21aa437c87f90d70fa636847da8d8d1cae0d8c3ea8aa31ffa41ac2b58ebd140a16149368a1b09c2343499b9338a7331f3c9cc901122221f527d2cfa52272331c1668d8d20e249e29cccd2b0fae4e648748e7f1c0637e43f583791cae397c18091e92141397e73f8d2b0fae4e643f583791cbe1d743e987cf21f61f4499e93891bf24fe49cd91e90fc24eac66f92a1264635c43958dab24cd43a669587d70f9e43ec3e88e031f021f7c3e993891bf243a471e88910f7e39fc9cc87eb27563b6c1bc8cc721de395c9ed8fb5204e4fe40a181451e8e45dc6458f509f0334ac3eb87cf21f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x212000100000000110000000000000000010000000000000200010002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x212000100000000110000000000000000010000000000000200010002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x212000100000000110000000000000000010000000000000200010002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 40, 57, 112, 184, 188, 224, 241, 244, 249] 0x212000100000000110000000000000000010000000000000200010002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

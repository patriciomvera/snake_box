import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0xf21c434829) (leaf 0x12de54278))) (.fork (.fork (leaf 0x10a133) (leaf 0xd95ab354)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x102dfe260)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x70060)) (.fork (leaf 0xfe1e43b867) (leaf 0x14785e))) (.fork (.fork (leaf 0x10613f) (leaf 0xee5d5254)) (leaf 0x1822f4588a1))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xc1d7c23c)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11762726c)) (leaf 0x1c23746c861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1de1c43786b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe25bd24e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x11b886)) (leaf 0x19a23445885)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10c611420)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f61f43d83b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf7de825a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x122894)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13a844)) (leaf 0x1e23a454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(prev h 11 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 5 1 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 70 [69, 66, 102] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1f23d4748d9)) (.fork (leaf 0xfa1b43584d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12681c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb155b2b4)) (.fork (leaf 0x14e25c47887) (leaf 0x63e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1328b4)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x11e21c07807)) (.fork (leaf 0x10c177) (leaf 0x14a864))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xf35df258)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x120890)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x11de34466)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2023e4788e1)) (.fork (leaf 0x1e21c436831) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xe7dc838e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xbc571238)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x13583a)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1aa34c2a853)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x152874))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xfc5f13e0)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd4da2342)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x128e4a492)) (leaf 0x1fe3c4778af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(finish h)⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(prev h 31 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 3 4 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 10 4 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1f23dc738b7)) (.fork (leaf 0xf61bc35863) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdbdb024a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c237c6e8db)) (.fork (leaf 0x3105208c11021441004) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x102151) (leaf 0x105e04262)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0xfe1dc33837) (leaf 0x1488e0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf0dda3b2)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xc4d82302)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x10c15d) (leaf 0x11ae2e26e)) (leaf 0x400708de1b836068060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe5dc4250)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xba56d2d8)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10e615428)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xfe1ec1f83b)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12e8ac)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd2d9e244)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x126645488)) (leaf 0x1de3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 30 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 2 7 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 9 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 33 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da1c43682d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdfdb836e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xb4561234)) (leaf 0x15222442809)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10a60d264)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x19e23c2780f)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x14c868))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xf55e33c4)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x121892)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x11fe3846e)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x5a034)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xbed7623a)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x114621440)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x13a25446885)) (.fork (leaf 0xfe1dc3783f) (leaf 0x154878))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xff5f725e)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd75a7248)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x13c8c8)) (leaf 0x1e23bc688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 1 2 (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 19 6 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 4 2 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 11 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0xf21a424829) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x12589a)) (leaf 0x1762ac4582b))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x18a23444885) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1318b2)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x7e07c)) (.fork (leaf 0xf21dc33837) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xefdd8256)) (leaf 0x1822f450841))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xc3d8023c)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13783e)) (leaf 0x400708de1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1de1c437867) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe45c124e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb85692d0)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10d613424)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xe21a418829)) (.fork (leaf 0x10317b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf8dea25a)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xd1d9c244)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x124e42482)) (leaf 0x1de3b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 18 2 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(inc h 5 5 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 2 3 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 33 3 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1f23a46c879)) (.fork (leaf 0xfa1c43684d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdedb636a)) (leaf 0x16e2cc49833))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb355f2bc)) (leaf 0x15226444885)) (.fork (.fork (leaf 0xea15429815) (leaf 0x10960b264)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x11e22c0780b)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14b866))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf45e13c0)) (leaf 0x38c3986b0ce18e30843046))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0xcad8e240)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x11ee3646a)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x42004)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x14968b288))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe95cb252)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xbdd742e6)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11361f43c)) (leaf 0x1c237c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ce38c33863)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x153876))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12f8ae)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd5da4346)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x129e4c496)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 13 3 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 68 [66, 76, 84] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 19 4 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(inc h 7 5 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 31 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(filled h 1 (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 28 3 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 34 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0xd618c2582b) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xdcdb224a)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x119802)) (.fork (leaf 0x14e23c44887) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x106e06262)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1201c02803)) (.fork (leaf 0xee19c2b837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xf1ddc3b6)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc758730c)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x138840)) (leaf 0x1d638c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023fc7c8e1)) (.fork (leaf 0xe21bc36869) (leaf 0x143856))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xe6dc638a)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xbb56f238)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x110619268)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xe21a428849)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd3da0246)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13b8c6)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 6 5 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 3 2 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 10 2 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1da1f43682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xb5d642c6)) (leaf 0x15623c4688b)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x133836)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x13a2540e815)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12d8aa)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xce595242)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x121e3c272)) (leaf 0x1f23c4748c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x43)) (.fork (leaf 0xf21d42a835) (leaf 0x1468dc))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xecdd2254)) (leaf 0x1822fc5e841))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xc0d7a2f2)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x115623444)) (leaf 0x1c237c6c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1822f45089d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x15587a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1308b0)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd85a9350)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12ce52278)) (leaf 0x1e23b458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 1 5 (by decide))⟩,(up h 69 [70, 71, 85] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 28 7 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 11 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 35 5 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0xe21a424829) (leaf 0x13d84a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd9dac356)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x14621441803) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc214424811) (leaf 0x103e00260)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xf3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x12b826)) (leaf 0x1822f458841))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0xc2d7e23c)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11862926c)) (leaf 0x1c236450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1fe3dc778df)) (.fork (leaf 0xe21bc3384f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe35bf24e)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xb7d68236)) (leaf 0x13a24446885)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x10ce12422)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c628c31823)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xf85e925a)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd0d9a244)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x124641274)) (leaf 0x1f23a464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 11 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 2 2 (by decide))⟩,(up h 70 [72, 66, 78] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 33 2 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1f23d46c879)) (.fork (leaf 0xfa1c436865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xde5b524c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xb255d2b8)) (leaf 0x1922a444887)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x108e0a264)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1322240c809)) (.fork (leaf 0x1f21e43a859) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf3de03be)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc9d8c240)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x11e635468)) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023e4708c1)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1298a2)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xbcd722e2)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x112e1e26a)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1b634c2d853)) (.fork (leaf 0xfe1ec3785f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfcdf23e2)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xd55a3344)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12964b494)) (leaf 0x1fe3bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 68 [67, 84, 100] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 19 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 7 3 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 31 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 28 2 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 10 5 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23dc5b877)) (.fork (leaf 0xf61ac3184b) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdc5b124a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023fc788ef)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x106605262)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf15db3b4)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc6585308)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11be3026e)) (leaf 0x1ca38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x10716f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe65c5250)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x11c888)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0xc216424819) (leaf 0x10f617268)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x19231c24847)) (.fork (leaf 0xfa1d43685d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x123816)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x126e4648a)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 6 3 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 33 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0xda1942682d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe05b9370)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xb4d622c2)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10ae0e264)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1a624c29813)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0xf5de43c6)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xcd593242)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x120e3a272)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x5d03a)) (.fork (leaf 0xfa1e43a835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12a8a4)) (leaf 0x1822fc5e8a1))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xbfd7823a)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x114e22442)) (leaf 0x2023846f8dd)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1822e450899)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1005f925e)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd7da834e)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12c651278)) (leaf 0x1e23bc58871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 1 3 (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(prev h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 4 4 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 11 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0xf61b435863) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdb5af24a)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23b4688cd)) (.fork (leaf 0x3105209411821441004) (leaf 0x18c711620))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x105603262)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ee1e43b837) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf05d93b0)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xc458123c)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x10215d) (leaf 0x119e2c26e)) (leaf 0x400708de1b836050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0xfe1c43782f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1288a0)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xb956b2d4)) (leaf 0x340580a012223044010)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10de14426)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x7e0ec1b833)) (.fork (leaf 0x10617b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf95eb25a)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xd259d244)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xd219431825) (leaf 0x125e44274)) (leaf 0x1da3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 18 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 5 6 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 30 2 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 2 5 (by decide))⟩,(low h 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 9 6 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 33 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1da1f43886d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x11a884)) (leaf 0x13222442809)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x109e0c264)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf4de23c2)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xcbd90240)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc217428821) (leaf 0x11f63746c)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x54028)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x14585a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11d88a)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x113e2043e)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x15229444885)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xfe5f525e)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd65a5348)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12a64d498)) (leaf 0x1e23bc768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 68 [66, 76, 4] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 19 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 7 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 31 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0xfa1c43686b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xdd5b324a)) (leaf 0x1e22c454891))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xb0559232)) (.fork (leaf 0x14e23c43883) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x107607262)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x11221404805)) (.fork (leaf 0x101177) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x12c828)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc8589310)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11d633270)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x2023fc788e1)) (.fork (leaf 0xe21b434851) (leaf 0x145683286))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe75c738c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbbd70238)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11161b268)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19a32c2684b)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xfbdf03de)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd45a1340)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x128649490)) (leaf 0x1fe3c4778e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 31 2 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 3 3 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 10 3 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0xe21bc3584f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x12789e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xb6d662ca)) (leaf 0x1962ac4788b)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10be10266)) (leaf 0x1f23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x16e25c1b817)) (.fork (leaf 0xfa1ec3583b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf75e725a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xcf597242)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x122e3e272)) (leaf 0x1f23c474869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x64048)) (.fork (leaf 0xfa1d42a835) (leaf 0x15069928c))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xed5d3254)) (leaf 0x1822f45c8b1))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x11e80c)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11662526c)) (leaf 0x1c237c688a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc214426849) (leaf 0x101dfc260)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xd8daa352)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219424829) (leaf 0x12d653278)) (leaf 0x1e23a458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 1 7 (by decide))⟩,(up h 69 [71, 85, 101] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [94, 92, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 29 2 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 11 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 35 6 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d21e438869) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x10b133) (leaf 0xd9dac248)) (leaf 0x1762ac5188b))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023e4608b9)) (.fork (leaf 0x12621441803) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1035ff260)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x73)) (.fork (leaf 0xfe1e43b857) (leaf 0x1478de))) (.fork (.fork (leaf 0x10ca17) (leaf 0xeedd63aa)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xc257d23c)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x117e2826c)) (leaf 0x1c2364688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x110a1f)) (.fork (leaf 0xfe1c437867) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe2dbe24e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb7567236)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10ce12266)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1422741081d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf7de83ce)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd0599244)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x13a8c4)) (leaf 0x1f23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 5 2 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 2 1 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 20 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 9 2 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1f23d46c8b9)) (.fork (leaf 0xfa1b43582d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x12689c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xb1d5c2b6)) (leaf 0x15222443885)) (.fork (.fork (leaf 0xba15429845) (leaf 0x108609264)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xb21240c809)) (.fork (leaf 0x1f21e43a869) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x10c145) (leaf 0xf3de0258)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xc958b240)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11e635270)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023e4788c1)) (.fork (leaf 0xe21a428831) (leaf 0x144858))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x129822)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbc5712e0)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x1358ba)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae34c2b853)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xfcdf225c)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd55a3246)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12964b276)) (leaf 0x1fe3c47786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 0 4 (by decide))⟩,(up h 68 [67, 66, 84] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 7 2 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xde1ac3182b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdbdb035e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023fc708df)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x2b3))) (.fork (.fork (leaf 0x107151) (leaf 0x105e04406)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1ee1fc3b867) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf15db256)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xc5d84306)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11b62f26e)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe5dc4386)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11c808)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x134838)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xa213424845)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xfa5ed25c)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd2d9e33a)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x126e46274)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 6 2 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 3 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 21 2 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 33 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0xfa1b43282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe05b924c)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xb45612c0)) (leaf 0x1922a448889)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10a60d418)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3a06c0a813)) (.fork (leaf 0xfe1f43d86b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xf5de4258)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xccd92242)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x139842)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x5b036)) (.fork (leaf 0xfa1e43a855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12a824)) (leaf 0x1822fc5e8b1))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xbf57723a)) (leaf 0x16e25c49887)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x114e2226a)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x19a31446885)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xffdf825e)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd7da8248)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x12be50278)) (leaf 0x1e23bc68871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 1 2 (by decide))⟩,(up h 68 [72, 84, 100] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 8 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 4 3 (by decide))⟩,(up h 75 [73, 67, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 35 3 (by decide))⟩,(up h 120 [119, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1d21e434829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0xdadae24a)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c2374688cd)) (.fork (leaf 0x3105209411822042804) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe218428811) (leaf 0x104e02262)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x7f07e)) (.fork (leaf 0xf21dc2b837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf05d9256)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xc3d802fe)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x1378be)) (leaf 0x400708de1b834050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xfe1c43784f) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x128820)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xb8d6a2d2)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x10de14266)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xe21b41882d)) (.fork (leaf 0x104a07) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf8dea3d2)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xd1d9c336)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x125643274)) (leaf 0x1f63b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 12 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 24 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 2 4 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 20 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1f23645c879)) (.fork (leaf 0xfa1c43682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdf5b724c)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x11a804)) (leaf 0x19226444885)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10960b414)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x12223c0880f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xae12423807) (leaf 0xf4de2258)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xcb58f240)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x11f637270)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x4e01c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11d80a)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x113e2026a)) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d638c35863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfddf425e)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd65a5246)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12a64d276)) (leaf 0x1e23bc768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 31 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 10 7 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 7 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xdcdb2362)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x119882)) (.fork (leaf 0x12e23c43883) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x106e0640a)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x10a20c02803)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xca12422805) (leaf 0xf25dd3b8)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xc7d8830e)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1388c0)) (leaf 0x1da3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023fc7c8c1)) (.fork (leaf 0xe21bc28831) (leaf 0x1438d6))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe75c7250)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xbb56f2dc)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x110e1a268)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xf21a42c849)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x151872))) (.fork (.fork (leaf 0x10114b) (leaf 0xfbdf025c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd45a1246)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x128649276)) (leaf 0x1fe3c4778eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 3 2 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3ec758db)) (.fork (leaf 0xfe1c43786b) (leaf 0x140850))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x12781e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xb65652c8)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1338b6)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x13225c0c817)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xb214424845) (leaf 0xf6de625a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xced96242)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x12263d272)) (leaf 0x1f23c4748a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xc3)) (.fork (leaf 0xfa1d432835) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0xecdd23a2)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xc157b2f4)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13683c)) (leaf 0x1c237c6c861)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1722dc548a7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1015fb260)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xd8daa248)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12ce524a2)) (leaf 0x1e23a468871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 1 6 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(inc h 20 2 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(prev h 17 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 4 7 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 23 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 11 5 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 35 5 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1141f5)) (.fork (leaf 0x1d21c434849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x12581a)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c2364688c9)) (.fork (leaf 0x12a22442883) (leaf 0x15787e))) (.fork (.fork (leaf 0xe214424811) (leaf 0x131832)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x7c078)) (.fork (leaf 0xf21dc33857) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12b8a6)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xc357f2fc)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x118e2a26c)) (leaf 0x400708dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0xe21bc3382f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xe3dc024e)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb8569236)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10d613266)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x15229c14827)) (.fork (leaf 0x102a03) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf85e93d0)) (leaf 0x3943a86d0ce1963084504a))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd159b244)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x124e42274)) (leaf 0x1f23a454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 29 7 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 2 3 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 20 5 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x2023e46c8b9)) (.fork (leaf 0xe21b43282d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdedb624c)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb2d5e2ba)) (leaf 0x15224444885)) (.fork (.fork (leaf 0xba15429815) (leaf 0x108e0a412)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd212414809)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf45e1258)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xca58d240)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x11ee36270)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x2023c4708c1)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xe8dca252)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xbd5732e4)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11361f26a)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ca38c32863)) (.fork (leaf 0xfe1ec3783f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12f82e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xd5da4246)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x129e4c276)) (leaf 0x1fe3bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 0 6 (by decide))⟩,(up h 68 [66, 72, 84] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(inc h 7 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 3 6 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 34 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fe3dc5b877)) (.fork (leaf 0xf61ac3182b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdc5b1360)) (leaf 0x1822c454891))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x12e23c44887) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x106605408)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xf1ddc256)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc6d8630a)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x11c63126e)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x108a0f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe6dc6250)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xbad6e238)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x10fe18268)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xc216428849)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xfadee3da)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x123896)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13b846)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 24 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 6 4 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 3 1 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 21 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0xfa1b42682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe0dba24c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xb55632c4)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x10ae0e41a)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1322540c815)) (.fork (leaf 0xfe1f43d83b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd212423845) (leaf 0x12d82a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xcdd94242)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x12163b272)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x60040)) (.fork (leaf 0xf21d432835) (leaf 0x14685c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xec5d1254)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc057923a)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11562326a)) (leaf 0x1c237c6c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x130830)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xd85a9248)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12c6514a0)) (leaf 0x1e23b468871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 1 4 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 17 2 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 4 5 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 7 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 11 4 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 35 4 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fe3e47b877)) (.fork (leaf 0xda1ac3182b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdb5af35c)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023e4708d9)) (.fork (leaf 0x3105209411021441004) (leaf 0x158880))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x105603404)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x670ae13c24045086)) (.fork (leaf 0xfe1dc33857) (leaf 0x148860))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf0dda256)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc4581300)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x10815d) (leaf 0x11a62d26e)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1de1fc3886f) (leaf 0x142854))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe55c3250)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb9d6c2d6)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0xb215424819) (leaf 0x10e615266)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xfe1dc1f837)) (.fork (leaf 0x10817b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf95eb3d4)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xd259d338)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xea19431825) (leaf 0x126645274)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 12 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 30 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 15 2 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 2 6 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 20 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 33 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0xe21b42682d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdfdb824c)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb3d60234)) (leaf 0x1922a444885)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x109e0c416)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x15e23c1780f)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xce12423807) (leaf 0xf55e3258)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x121812)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x11fe38270)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x5602c)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xeadce252)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xbe57523a)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11462126a)) (leaf 0x1c237c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x19231444885)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfedf625e)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x124898)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13c848)) (leaf 0x1e23bc748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 1 1 (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 19 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 4 1 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x1f23dc6c879)) (.fork (leaf 0xe21b43582d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdd5b3364)) (leaf 0x1e22c454831))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb0d5a2b2)) (.fork (leaf 0x18e23c43883) (leaf 0x2bf))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x10760740c)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x5a09406805)) (.fork (leaf 0x106a0b) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12c8a8)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x120810)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11de34270)) (leaf 0x1ea3b4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x2023fc708c1)) (.fork (leaf 0xe21b434831) (leaf 0x145e84286))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe7dc8250)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xbbd702de)) (leaf 0x13225449885)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x111e1c268)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xfa1b42e84d)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xfc5f125c)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xd4da2246)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x128e4a276)) (leaf 0x1fe3c4778cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 3 3 (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0xe21bc3582f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xe1dbc24e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x11b806)) (leaf 0x13a23445885)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x10c611266)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x14226410819)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf75e73cc)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x122814)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12363f272)) (leaf 0x1e23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x6604c)) (.fork (leaf 0x1ea1f43a835) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x10413f) (leaf 0xeddd4254)) (leaf 0x1822f45c841))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x11e88c)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x116e2626c)) (leaf 0x1c23746c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1025fd260)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xd95ab248)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12d6534a4)) (leaf 0x1e234458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 14 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 70 [69, 66, 78] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 20 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [94, 92, 32] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 11 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 35 6 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x292c50c8a1b140e28244fd89e51d5e26144cb89a7136e271c4df89c101f6166c4354eaf9412281c5268a4b12fa25fc07e859d10d53ab67528ead14913a9651d8e7514793ab67568ea71d5628dc51c8a2114463a944e489e91a562864754ca0711822822695cd2b13fd3a965118a21137e22e44e04eab9d4e3aac4e74ea79d4e3a744dc4ea79d4e34d44d44ea79d463a9c4cc4ead9d3e3ab2751ce9f1d46261a74fce9f1ce225ca74fce9f1cde3a6c4ae895f12a625544a28931125622744964ead9d5a3a8c7538eab1d3a34d450f8d2b13fe28745048a07130e26644d489b9139e27a44e489cb137e27044db89a7132e26144be897f0202167c4354d2b9d563a7c7388ea31d4e34d474e8de11a563a844e6895d13ce25cc500898713c626644e489a913713aae7558e9d13753aae7558d3513553aae7538eab13353a9e7518ea713153a8e7518e7112e93a8e74f8ea312c53a7e7378e9f128d39be49f8e6f12813a8675089ee9d5b3ab474e8d351d563a9c7388ea3140628144f78de113ce34ac4e689bb1356266c4c5897512c23a864a988a512a934ae4f789bf116e27026f0c9ef13aa22ec4eb4ead9d5a3a9c7558e9d1a6a39c474f89eb13da27544eb8de112ea262c4cd89ab137627344e789bf137226a44cc898712e634ac4a3895d016e254a695c93f1a5625026f0cea31d3e25844b18955128e37844a04ead9d5a3a7469a8eab1d4e39c47518e9f1d3627444e989bf137626ac4cd8989131625f44ba896112c6254c4a48017125624c2753ce711d4e25da738c96b1ce225b2756ce9d1d5a26f274ec9af1cf626c2756cd351d5a26b269ac99f1ce62682756ceab1d5a2672755ceab1d4e26344c7897d12ee25ac69a896c9d5b3ab475589909d5b3ab474e897a9d5b3ab475089689d5b3ab475289509d5b3ab4754893c9d5b347c68e89289d573a7475389789d3b3a8474e89669d433a94750894e9d4b3aa4752893a9d53347468d89269d4f3a7475189649d3b3a8474e894c9d433a9475089389d4b346c68c89249d473a7474f894a9d3b3a8474e89369d43346468b89229d3f3a7474d89349d3b345c68a89209d373454689891e9d2f3a5c66f4e9999ba3a5e4418cda9d173a2c5df4e959d162ef2749ce8b17753a467458bb89d1f3a2c5db4e8d976a3a2e43c8bb29d130024475800a9d0f0024474800a9d0b0024473800a9d07001447280069d03001447180069cff001447080069cfb0024462800a9cf7001445a80069cf3000445880029cef000445780029ceb000445680029ce7000445580029ce3000445480029cdf000445080029cdb221443d88969cd7220c43c88949cd321ec44288929ccf21e444188909ccb1f540054e638fa6002a730c7d10015397e3e7800a9cbb1f340054e5b8f96002a72cc7c90015395e3d7800a9cab1eb40054e538f56002a728c7a70015393e3d2800a9c9b1e8c0054e4b8f42002a724c79f0015391e3ce800a9c8b1e6c0054e4380161e640044e4180161e5c0044e3f80161e540044e3d80161e4c0044e3b8e8e001a71cc745000d38de3a180069c6b1d040034e338e7e001a718c717000d38be38a80069c5b1c4c0034e2b8e22001a714c70f000d389e38680069c4b1c240034e238e0e001a710c705000d387e38180069c3b001c38080049c37001c37f80049c33001c37e80049c2f001c37d80049c2b001c37c80049c271b940014e118dc6000a707c6e10005383630780029c1718340014e098b8a002a703c5c3001538162e0800a9c0716a40014e018aba001a6ffc55b000d37f62ac80069bf7155c0034df98aaa001a6fbc553000d37d62a880069be7153c0034df18a7a000a6f7c53b000537b629c80029bd714840014de98a3e000a6f3c51d0005379628d80029bc714640014de18a2e000a6efc4190011377620b80089bb710540044dd9882600226ebc4110011375620780089ba710340044dd187c600226e7c3e1001137361ef80089b970f740044dc987b600226e3c3d9001137161eb80089b870f540044dc187a600226dfc3cf001136f61e680089b770f2c0044db980120f240054db780120f1c0054db580120f140054db380120f0c0054db180120f040054daf80120efc0054dad86e200126d5c36f000936a61b680049b4f0dac0024da586d200126d1c367000936861b280049b3f0ce40024d9d866e00126cdc3350009366619980049b2f0cc40024d95865e00126c9c32d0009364619480049b1f0c9c0024d8d864a00126c5c3230009362619080049b0f0c7c0024d85800a0c740034d83800a0c6c0034d81800a0c640034d7f800a0c5c0034d7d800a0c540034d7b85e600026bcc2f1000135de17780009aeb0bb40004d7383a200026b8c1cf000135be0e680009adb072c0004d6b839200026b4c1490011359e0a380089acb05140044d63828600226b0c1410011357e09f80089abb04f40044d5b827600226acc1390011355e08e80009aab046c0004d53823200026a8c1170001353e08a80009a9b01f40024d4b80f600126a4c0790009351e03b80049a8b01d40024d4380e600126a0c071000134fe03780009a7b01b40004d3b80d6000269cc04f000134de02680009a6b012c0004d3380920002698c047000134be02280009a5b00ac0004d2b80520002694c0270001349e01280009a4b008c0004d238042) (q (ReplayFast.packedGroup 6 0x41560a98ede9a6721fc1728d3305d54116822881710e5414e172887ea0a305f4735504fa09e130c445504f908222242608874a09b221c3dd8f4d1069412e1dd8880a093222c331883d10a5411e41a8886a08b3d342468886a08721a46a28d4b00354106088886a9db321a46a28d4b006e3b626c7cd8f1b4a40fe6a28e66a07b20b4443503b845e21ca81cc7c10f7640de2548886a06b093c43a4f719ee22222819c155037940c61c4837f070a22043c386ef10fd40be436815b02be21a4816c5290be940ae445885b101a199c429502986fe135a813c29505c9409639187191cd1408e44387b910594086085886aa03f21bc21781bca03b0afc43e501b84b20a3a80cc43709b5405e3ee87db1cd9405644087870f121d4c3b18e68a02708b443950118fca1f9c736500f84b20a327adc5cb1eb5403637986f508c93f167e28888a01722043c389130f1d4026444847509bd401e4348549200b1a4c285500389be237c26e500184b20a2a7ffc88906e612d426e4ffd85fe11927fdc1df085611927fccfbf08d93fde1f58e6a9feb22241ba8fca9fe7077c21581bc9fe31cec7f7c36110f93fb611588729d97221c42c8eca9fd721f4349852f0f861bac3564fe39fc631727f0cfe119593fa67f18c5e9fcf3f8c6304fe59fc232ba7f1cc591d02316a7f0cca91d0e32aa7efc25904c23b8a7eec86d1d9e23240c64fdb90ee216444582611f8d3e567ca8c709fb33e546394fd79f2a31d27eacc810736320a7e9ccc9089e332a7e8cf7f0c323b3a6ddc46508d236ec7df4fcf841a21c27e6cfcd06e622227e6c88910b6222c2158fcb896a136a7e4c87710b2222c12c8fc783be0a327e2c85f111610ac25b84de9f873a141e84fc18856135a7dfc443087639aa7dec42b1f513eee11988729f731d64444838710fd3ede438847504193e2e44584f91f16110c7354fb5893e07f27d9c8890852136a7d8c18d10d93ebe2c980f110e93eb623788c908d13eae26b88889f53216c444888b1f4f12dc26d4fa590fa0b0c46c82c49f470b0c43e4fa1869e0d147334f9f86aa21f27cec34d0682399a7cdc4dd11113e6626c88889dc721d443986251dc53e5e2eb817510e53e566368e8318dd3e4e43685291f23171c2ff4f358c0a3cd27c7c261051d3e3643b8135050d374e4378dd31bba070a7c5c4f91bae13f27c4c40b0f8221b27c3c833110d3e16434808b02b600627c1c7651cd13e063a787571cd13dfe0ee861b10d93df6428888a9ef71ccc7bb4f799062245c4164f778e721cf443e8f7586060ed27b9c8891b1e3dc623984d69ecb350c7b28d8f07693d9e74287d91ecd3dbe6e68e6a9edb152436a4f6b8e521c7c7344f69806e14c44344f678d3e1ea27b2cd2b076a366c6d08e669ec700fc0c54f61861211926eacdd51bb211b27afcdf31cd13d763ae8e689eb717547364f598aea18f27abc7b30f6e39b27aac42b03b611927a9c51310d13d46440875d0e9a1e327a7c6f5061a22027a6c815101e21cc24b888a9e970e241c287870dd621fa7a4c08704193d1e1c384d69e8b022c0654f438f1222027a0c4b91082222a79fc86f03863cf60cc819f1cd53cee39a87330e5a032c79cc03f10f93cde27f888a9e6b182c0cd8e6d1d0e39aa799c34b067e399a798c21310e13cbe27e888a9e5b11fc4384f2b9a22348273cce7918713ca673c8c369e4f39e461a4f259cf230ca75fcebf15e93c8e75f8af29e433afc5784f1f9d7e2bba78ecebf15d93c6e75f8aea9d5b3ab45414eaf9d5e29ba78cceaf14d93c5e7578a6a9e2b3abc5344f139d5e299a752cea5148d3c467528a449e1f3a945214f0d9d4a2902785cea5147d3aae7558a349e133aac5194ea79d4e285a783cea714293a8e75189e09e0b3a8c4ef4ebd9d7a2712781cebd13853a7674e89b49e033a744d94d359a6a269277fcd3513453a7e74f89949d6f3adc4c14efd9d6e2602738ce7112e13bee738896e9cdf39bc4a24ef99cde250a74dce9b12653bde74d89309deb344c48e4ef3910a2012778c87b0d8d3bbe43d86a89ddb21ec3524eeb91061312774c88309353b9e43c82d89dcb21e41504ee3910607ea770c88b0886123c27f4e2391021e1c3c48e23122239a276fc21710e13b764248443092613fa76dc8690032226400d4ed9803a21a276bc23110e53b56181842b03be1192769c88909460fcc1f38e6b097a107426f4ed18de62202767c19110d93b363db88349d9720344174d93876a364c1dc4ec98b9e17647364ec782a607640de4ec5814200bc06b4ec3888211247354ec190e2021c1094e79985e39e46184ebf95ce39dc5744d2b876e2202755cea714363aac6954eb9815202ac4398e670af639fc7344ea79d463a9c75c4eab9d4e3aac4f44ea39d7a3a8c4e34ea79d463a9c4e54ebd937e270475dc08910d615a404688689d7327944fd89fd1bc2277a751cea31d3a26da751cea31a6a269a751ce9f1d46265a74fceb71d3e261275bc97d12fe3ac6758886b0a9621a4030886e9d6301944374ead9d5e3ab45384eaf94c639f45324ead9d5a3aac7538a5f14963ad475789ff13ce27a44ea89c9016a26fa757cea51d5a3a7c7518d351d4e3a7452f8eb514c2291c7598a3314323abc4c289971d62269c4db89ca9d6b293452588bf13dd3ace5268a4b1442230c5114eb19d3e3a8c69a8e9d149a) (ReplayFast.packedGroup 6 0x1f844474e099caa38227a6cf4d2089470e74383e4a3830c041da502d88de3eb4863902d10d939be737895aa37f39bc4ac5117a22e2bea8ded11715f946ee88b8afea3732d4c5ab51b796a62d628dacb5316a946ce5bd8b7ea3632dec5c051af96f62df288ad115171d46b688a8b90a35744545c65113a226314a888d11118f5443e8878ca4a21b443465a510ba21632f2874d0e919c943ae8758ceca1e343c467e51a9a22e2c028d3d117160546965a98b5aa3472d4c5ae51a196a62d7a8cfcb7b170546765bd8b84a3372dec5c35199a22a2e4a8cbd115172946568898c54a327444c62b5191a22231f28c7d11118fd46368878ca6a317443465b5189a21632fa8c3d1171609461688a8b96a30743c467f4eaf9d5e2a028c0d0e919cd45fe8758cee9d5b3ab454d517d9b3e36540684f4d890a3d34443517b90de0674029909ea2f3222425b842b09bd3e4601a80431f2221a28bbc8870e66192c41951759b420e7c7335173807e0104356517190de018c21b81bca2d321b405d9168a2df21d4053822522db41c4127516b90da03548b4c2210321459e796847510594596438820d1f6e3cb44165163a2be242486391569c4f222c7138e2910a145862568886a2bf1cc41ad8880a2bb21c47608087043603428adc52f0a6e21a404280caa2b321b42fb8e050be9455e2538886a2ab21b43dd91538c3217d2894c8711d76158c894820ca2a32034445514f814e21ca8a6c08f1ccd452e0e0886ea293121c258514784ae0a328a2c7bb0f8e11928a1c12101a23554147514184ae096c4458873227f20344284e099c1239b289ec823104217d289dc881026a0ed27bac881025a3dd289cc88b096e21d289bc4e31116448485d5135824e44ce04380caa2633edc6ae8f30a25f21b4323902ca25b0204733512b8b1616447344f678b923d9a892c1f1224944a60ad8868a24f187c30c828ca24b053c83d51238a1e21a2890c2630ce221ca88fc8731cda3d6c313863ea23b0ee4440511b858e0b344465119825e16e44354eb58a5214b443681531d693c260ad80831f6d3aae2da85b9050d3bde37886ef1ff53e263dd8f8910da3ad60ec818a9d4b0eec4404e7181d6399a75bc1e903ea21cc324880d1d373d6c31f4ea19d4227da756cead1d5f3abc74d8ea31d7a3a7469a8e9f1d6e39c4737895912a63a9452d8a4b1e0a02ec4ea4e9b9d363a9c7528a5b1d6a27da74dcea514ba3c4452d8eb3145d3a867508de11e0a27e2750cea11cde25647388eb71d3e34d474e8ebd1bc2276a737ce6f1d363bd448d89191dee24ac44d892c9d4b3a947558f071412281c7848a211182288a88bc86f15ee3dfc57c5115a22a21d488b88771716096c5c45115a22a222c5c5866d1711445e5c59063171144565c5905f1711444e6278e7f18a14446444911110d631dc1c48c78a22331e47dc8c76a21f32847428ca2a21b32cc8638cb0a21732e47448cbaa1e343c443a888919f63d0467c50f199f6413c67c50e9a1d22222875cce919d643ac822d045111543ae87590f1110d44260f48212a20f07c410750598ca24162882c55f1cd1440e7df8f369bdf37bc6f3888ea2033cb426b508790de11940e184691b7a053c84350ff82ba053c7354d8990d6043408588b3076a0ee46c98d891b52399a87ecf4d101a3cba87dc17102d6223287ccbc10d2a2f0a87bc0330315429e04e80a1111935fe6c28d831afe429a87ac63d10e543be437845d08c6070284ac86f212a43ba879ce831cd143c6674848519d543be2159082a1db342468550eb99d23d3467550e999c23cb467150e7911640ac85e88770ce20a22872c25110e9438e6a68e66a187021c86150e182ce058c44650df855e223286ec86d02a611ec86dd06b031d43660b481731cd5435e2198e6aa1ab21c41068edf08fa07b473350d390de076c0a981c2a1a321bc0ef90cf8856070a85ed0bd111537ae6f5888ea19b11a46e08464a1972a142eb8a86a193174c447508390de420c0e150c78806101c44387c510f94316076888ca18700fc06550c18a1621a285fc25904ae096c4458873217b203485a50bb9116411485a4f898f7a3e2444350b99ce23ada85bc88706b212b284ec86b00ba427285ac853111542ce294850aa0ab21c40f49054a16321c40a9907aa15f2f043508bc2a15b2f5c5ec82a905662232855c69310d142a60f48edea14f21ac83890a6a13721ac1a4909b214f399c040810ea12f425c84950a591120dfc21584daa14715ac2b78e68a143203442a509f837e232c0e2509d8122408284dc33d069241c27bfc1e11efe21da84cc86f03ca10ac0e0509790fe23cc36f50958c16068443a50938db221fa848c84f1115423e3e287c31eaa21b2846cbcb17bd417647c868ca0c7418c82e508b91120dcc26b508988d211946eb90879b8239aa842c6f30f0d420e437889f038142063e387bb08d941fe331866710ea07a4439507d87260e54733507b842a21c283ccf2d09463de283bc7670f1541d6438807f1e6141ce43685350f8617d2838c0df01ce399a837c8870e663d34419506d90ea09346a68250a0d705b40b28e6aa0d3136c444506790e207a410a50658d721b04447506384e2199443a506186fe220282fc26904ee21dc82ec66910e5416e031810aa0b321dc09682869f5f03bc7d78e66a0af22043c58e270f0d))) (q (q (ReplayFast.packedGroup 6 0x3c167829282a5033c1494050b9a1722832875d0eb14193a7e74f8a0ca50b42e45095283a1d6284a940ce9f14253a8674f8ea0a307460c6824e9799a23a5a93fcccf1d2d3a766688e9c9dfb333c74e518da31a331a781cf03198d464e8c98efc9d7b3af477e527da326322a73ccc191cf13c6e60c8f1aa4f7305c78d527997da300293bcbeb180149d65f68c02a30f461c5ea4e8b9d162f4a8cdd18717a546868d0919aa33346848cc4fe99fd24662939cb1f166949c658e8b34a4df2c7459b4ebf959a3afa874cacf1d7d464656791909d5b3ab455a4f119d5a2aca783cf071e213a9e75390e8a4db3c1c87450b9a17227ca74fce9f13e543ae74f90ea9deb341c6854ef992563be277dc92d1df145fe495917e9e0324b48bf510fa21e33128cad1951e013bf68ca8c8c9a6b46546435113a2263212780d11319113a7e74f89da9d473a7c75150b99d3e42e28c1ccf7230543c667a90f09d2f336474b4e9d99ae3a5a74cccd51d31463664d918c9e0732648c65193988e464a75ecc45232539e66168e789e3730ac73c4f2998523ca28decc271e513c9e6128f26a377308c7934f2598423c928d4cc1f1e49469e8d38bdc9dff3bfc5e451a79dfe2f12745cbb11d15461e5d78e8a9d2b2eb474a51af97563a52749cba91d2544565d38e929d232e947484e8f97463a428d6d1ad1d1d3a365cf8e8e9dff3bfc74651ad9dfe2e828cdcb79233546665bb919aa33b2dd48ce519796e646728cfcb71233d46165b7919ea3632db48d851b396d646c27f1cfe3236546ae5b391b29dff3bfc8d54fe39dfe2da28d0cb5123413fa65a791a0a3472d348d14fe79696468a8d2cb4923493e565a391a4a36f2d148db51b9968646da7eccfd9237146d659f91b89dff3bfc8da4fd996823bfe77f8b229faf2c9c77fceff1615444677f8b0e9d7f2b8c75f519195ca3afa791cae11e45463e56f8f229e432b747904f1d95b63c8278fcad91e3d3f867f08f1ca22f2b5478e4eff9dfe445a7f0cad71dff3bfc55d4fe5957e3bfe77f8aa0a21b2a9477fceff1511462e5468eff9dfe29da885ceff14f53c6652c8f189e2b295c78c4f1794aa3c5a8c4d1891e293c4e5288f149dff3bfc78951899dfe294a788ca311e2143a65178f109e1f28b47874f0d94563c3a8c0d1811e193c2e5138f0c9dff3bfc785518194523bfe77f8a0a9d433bfc5074ea39d463a82782cf051d413bfe77f89f0a1d727d477fceff13b142e677f89dc9cdf39bc85c51bfa37e42e2795cd0f1e553be648c8ef8a2ff246c77c4e979d2e45fa74cce9921d53a5e74b91809d333a64874518da31a4622887d10f221546368c6918aa21f443c886518da31a3f92887d10f1fc1463664f918ca21f32748875193a326463a8cad1952321444e8899110a327464c7eb5195a32a3f62889d1131f29464e8c98c6aa32b46546345113a226319a8c9d1931fcd46568ca8fe8a227444c7f15193989a464a8cacc4b2329444e62491129d1b2e74746519ba33646128ced19d232d467e8cf9198a36346c48d651b3a36644528d5d1ab16ca46ba8dacb3d23693afe75f91869e473c8c8d34f219e4246a278fcf1f23753c7678e91bca22f445c5698f1a9e27293c7894f0b944a3c2a74fce9f1d793bfe77f8f029d3f3a7c74e4eff9dfe3c0274fce9f1a693bfe77f89931dfa255c77d4ef99df23bd4497526b86ae49a68af887ca4cf3cb444452659a1a343c795509b867a426a8b7c22122dd3e4601f8f909b13362444050159ea240527a5c37f1e953dde7bb8880a39b473443752639f822222784cf0910e1450612c9140a27b44f4436515b8a6a456a814d0291111423e3dc908ea05f054c8175079a18e41e2930c28710ed403e80788769fb721947ed4fc990ca3f2276ed05f1db93d967b288809bdf3ac40334e0d9c1a37ba92fc21310e1427e84f886ea0bb417443b4ff39fe621ba92ece890835496e1298874a4b3093443a52579cfa052a92ac22910e5494e27c888a9cef39dc30852518d1a21da73ace750b55493e32e8874a49b0ba443f524b837e21ba924c2c110f9491e2538886a48b213444552439096222a920c01b10d148fe0c7886ca47b062c436523b8c7221ca91cc82f110d48de41b8886a46b18dc43952338c8221ca918c63f10e548be31d8872a45b1e3c440522b8f162202914c7911101489e3c68880a44b1b7443f52239d061d22910c6d710fd3ae604d8eb8a43f3a0419d521d89f6222a90dc24b10e9486627b888aa42f14044454ee99e9a3ba290ac6db10fd484e35a887ca4233a143d4520f8a1a21a2906c21110e1482e1078870a413070c4375207838a21ba902c1bd10dd480e1468876a40317f443651ff8956221a8fec4af110d3de67bc8886a3f720c444351f9850e21da8fbc28b10ed47d626f8888a3e717dc43651f18bfe21b28f7c5f510d947b62fc886ca3d7169c43551e98a2a21a28f3c51110d1364e6c98880a3cb17ec43651e3821e21aa8f0c2e710fd477e1da88809cff39fc19551dd8f0e22028edc01910d139ce739854ca3b31acc43e51d78d5e21f28eac6b110f9474e356887c9c13398c7044f35834a3cd28e8c1ef0c4a21ca8e7c86d0bfe3e4c29880caa39b056c0de4dbd9b7a39aa8e5c2ff10f9472636a887e9e83022c01a80caa09f413c7a08874a38f02640538e66a38b39fc38550458fbe) (ReplayFast.packedGroup 6 0x21bc84e8869110e43ec92f8f2d1af538167038e05246142367818f1f192a2c4469a8b29188246e48dd91b318223a3c8468bf4a51b1ee443e4d7b910221ac1bf92eb10fa0d548ef4d6b910221ac03182fd1b113e4e029924aa1f7220443591df223a364c6c48da71cce018c1a492bd10fd391e434912311e647a26bfc80d21e94b9e7ad91f29a7f21bc2d885bb10e234fc440886b06fe221c23a842b1f55354e18683011aa534fe2dd88810b6221ac1bf88711a7e11d49738faa9aa7485443f4d3f9a7e10ac43752e7885621ba84dcedf247e35847b752e59d62481269fc86f10e234fc97281590b6216ec2de88f5213621f4440886b06fe3dec97387c3218e076c6e98fab08f64ba284dc8810606101484d52e58d0221b42de85bb110216c4435837f1ef621c447a92e510fa1f0c973c68722ce3eaa972c5bb0b7a22042d8886b06fe4b9443892e70102478c6a98d7f1b4e0c0c4368f7b1a7e23d482786870d1219d47d5886f1e5a459c84e8f871ca6431c72385df228a21a47a690fb08de3e4c6b58d7b09ca39b44458eeb0fca2034267928d251e09fc229827b1b9a495269fcd3f085621ba69fc5bb110216c4435837f10e234fc44384751f5534fe69f842b10dd485643e852b25a71a4c8e94d3f8b7622042d8886b06fe34fc43884751f5538be0f58edea5cf220497283031b4e477c6c992e6a4bf21c4435808123c6353492f51d983d641ea69fc5bd0b7622042d8886b06fe21c469f8869213a21ba839c80d10e534fe69f842b10dd34fe69f86810d0e16f42dd88810b6221ac1bf8f7b10e223d4839830d06020c0c43f887d0a561a4c8ec8fab1e5a3e1c71792d320423ac490a91c91c6a4414976886ea20b159488252d39d7602449695073a0e61a042de85bb110216c4435837f1ef623d4816911d09ca222c84d90791f5541ce33a86890d021a1c2de85bb110216c4435837f1ef621c447a886d20e614a443e91ef0606431c8ef834925b24b2c7c34d3f8d0e16f42dd88810b6221ac1bf8f7b10e223d42168fab1e5a3e1c69f8869213a21ba69fc8f50b7a16ec44085b110d60dfc7bd868710e210b47d59167218e11f434486750d024b6484d830310fa34fc810886f0a5621ac2bf92ec9a7f10b475d809125a5426e7aa886ea5b33d34440886b06fe413c43690730a5221f48f892e525b20c0c6d3902d1b26119487d909b1af635ac2728e671a7e3bac4458081251a20348f1827f10e6354c697827b111a05ec92a520f8d42483a97ac3e707e639aa979d13910e54bc63eb8e6ca5bb320496e8c82a5df332c8088cc8a5db3ac4031805d25d9401680288689ca740f47298f86a5db4304349887ea5a721a443790730a56054c0ed92d325da48127f0ce6d202e3f82976ceb121814bae443873920454b36181887ca1372204181909b23bd3f8640490b4a00b14ac80252dd8ee64b72888cd9f1f7549ce436852922a949b61fe83f11cd5462666587e3199139be8c58e6f1e1a3c5c53e91891e262a9c9418f1f24da3c5453f8a93155a3abc7888a99155e43a4564918f24e644445628f1d16362c5c7f08b31165a2ca48cc91a3234a4a9c8cd9197230a46cc93b91af222a3a3c5e78bcd17962f9c5f18bdf17fa2fe45fa8f1b182a304496652e990da21bc0ed9209258248fa973c3491ccd4b96440904b11ae4472971c29b1f8543ee20e8dd708dd4af643e873910fa1a4c3dc852b2579438687090fb1cd549566a68d4724a94b862728468a5bf0a6473352dd8ee239a296dcdd708d94b5696a8880a5b32204435837f0606362296bcc070d7e3012967cbe917ca49ec96752d5a0fa412a969c1db240a45c402e887f10d21a4c43e830325a3101423252cf97fa2fe46098c0f259b46f48dd8c43188249f469a8c951e054b2e7968faaa27319843339138a593150444752c7896612f4962c88b0cc621d2961c3011b114b066af8e6b07d6373423652bf896e222c80b90b4a57b1bb48e94fd19efe21b47e888a7247d38067008e68a577122c8b052b990da00fc95bc40524794ad61a391fe9cbb489472e91c8a5670d7c39a8886a5634034957c30910f937564378dd5083e4822956c547111d4aae5f98c0ca5532fcc6044e8d978e2f6a77fceff17c13a465e38be0a35746ac7484fe39fc63a328dbd1ab1d193f5e7eb91b6a54f2c948db51b59fae46d2952cb252369445e88b8b0c9fc33f84589510da21a2af2951caa315793a7e8868ac2a5072a8c561510b94f22a2a789ca79152146068c08f129e173c2c78951a7a34e3bfe77f91ada35a3f8e7f18fd99fb23f5e7eb9111a2223f867f08fe59fca4436886918ba316442c8c4d18123113dde3998f76a3033a848c05147a28e21da737ce6f250546fe8df8e9ea50346fc9404ea3a37e3a8a950d1bf2505469e8df91a69dff46fc77f51ada37e46b27f1d1bf1fc53f668df8fd89faf46fc7eb5111a37e44427f0d1bf1fc13f968df8fe4a21b46fc886518ba37e462a885d1bf221546268df9188a30346fc8c050b9a37e42e2875d1bf21d53a868df8ea0a50b46fc9424f05a37e3c1294fc7e90d4d4a7642186c8a5370a0c1c852998506128294bc28305454a561d180b2a527115c189529188ae060a947c45708a94a3626584c8a517132c07c5289898e1272943c4c705b53a9e26380f69d473a8c75352839d462842942cea32509)) (q (ReplayFast.packedGroup 6 0x46f47358c4324aa49f2a14c2ff085e1192a13cf3f10e9509685d90bf206d508e66592f91991508604b8e66a80722046479402a83f30f47a78c3a9ecb3d9406652f9a5f23b0aa0ec19f21c94c9e21a9326a7f74fec440541b97b223545eb541997820a7c5e1541780fe3b7c6a480d0a82b022c0ad8fcea6733da429793390195504e43b826123ed504612b91f6a6632c1c8e88b08a4fb2f7c93e8bf51e063044998540f9412164c503540d950e3b24542540b95723cd455b5409a18e1eec8ab54079902320ca02c39f073a399a993c3f908ee05749935403a7464b3aa00c9d50152275a91ac57324694ffe5e58ac11d1e3c7c8d98b11165246e29fecc0711ba30129fdc76b0b5a48aa7b3c7b51ecd4fe67ae922aa7ef45fc2818ef8a7eb21c40ab8fcea7e72f0434d8bc2a7e349244698fa29dcb21fc43486a11dc94fbe6038c0505aa0b2c44653ed87de39aa9f5c87102a63f3a9f4c23b20814f9e245903aa7cb1ec43da8e6ca7c72f641568bd6a7c321dc0ef91f89e833d0443e4eb98aea3ae29efd17f0a0a3be29eec86d1f9e4f6c09380cb22ae45747b490c727b221ca9edd31f10dd4f6643691e511f647ba9ebcdd91cd54f5681088c102254f4e9b3846ea7a321b48f891ef0f6a3d6a9e7d1f111fa47b29e6c05301c641029e5ce6703e63cc29e4c76b1ce94f1e1ae887c9b1714bc7b4887d06ba032a694c0a31a52399c6c58fa4a6b300f49ac53b78e5a4eda9e2cc0705a630129e1d1c701a14f06335880d24614efe4ea857513ad4ef62e38e6ca7632ca49d853bb90e6471c81d84951ccd4eb62ca93aca71321fc3759388a77308648b5923f218e45ca83ac1ed20e93d667ac8872a76f1f0c76553b5901a192482353b390de01748e64ec99d923a2497d53b1a37246cc747539da73a221a9d7c87703ce480a9bbc881271e159c9bb53ad9f5e16349d5ce811cd14ea64089046a74f40f448092369ffb10147fe50f782ae43da9d2c05500b622329d1cc810eda320a9d0c0ab1ccd4e7e7ae8f7ca73b3e1c47f9236a7373d6c4089230a243448444550f38af643cc7334f8982a61ee479c8f88a7331de47be5397910e48dc823872d0c924ae443e539590da19247ad9356a727301c1678c04a72314bc43e538f8ac2159c734538d9b3240ea7a2c86d26ae47cc4348f691e894df69be8e68a71700fc936923ca7131a4c8e4538791021bbc79d91dca70b0d54861538390d621c40a98087213a408476f886900c6086c43f936501a2035443e8ff10f721bb49c0c69322e54dfe43b813526d14df67ae880b1ef94dee44086eb0e5a47729bcc881262e1c6c734505390fe4784829829126e544ae38d872522554dde38d9310a6eb17348f253738142027488d91c6a6e3149c2919044a6df4a3c7354e279116221c4058e271f0d3d663148f58a6db3ac42a4901f10fd4dae440872d21094da643b81df23f14d9e222843d1cd54d9606888a301a94d8e053834501a138ae44088870e3648e47159226a6c3022c0ad8edea6bf15248f5535da25621d473481e90b1a40d29adc5950b1a39a29acc02f11194d5e436920111da47ca7c2c869006a0a5402f8f84a6ab21d40f89353833243929a8c86910d64d3c29f8545111d4d3e434886b0ac247ac6ff91e8a67b161499e4dfda47637f4918534d9aca48229a5c86b0ac214fc8f553498356439299dd33b10ed4d1e86f921f1ccd4d162c3858f111d4d0e291888ea6832f0414b8bc2a67f2ae40d08ab6a67b1624447533b83be480a99bc7c3259937de6fb9336a673022c43450c98ba2432299bcdf321e94cd686392b122894cce43988131c5a48ea998d1bb192a310469a4f7f9efe21ba997c86b20e2478a996c873214639a43119232a657198c83f887504e23b5a994cfbf1d8640aa993c2931f854c960f3828ea647182c3028e6ca643077c147531f82be21c298ece49207939fe1488e7ea1f72204434852921f54c6e443880d25fa411a98cc871010e459298bc8811eba35ea98ac37f07120e14440887f0e663d2c81891dd10fa1bc4968531391021ba48ee531191023d74913530f83b61014238530d90d6150c8f585890b1e39a2711ce2d1c45426e4388fcf08f6426c268846c9a8721c443984bf03d2419c76f847b08fa41ac7dd8ed71a86367c733530b81863f3a984c95300822552983c30321994c166658ec3199138d66038c051c6a1aec4474d7b9af62202981ca8702de2a1286fc2a721bd3e4e437819d1f254c06029888c9ebb1d8c7ae52ff815e02b473352fd9e5a3eaa97dcf9720a14be673e9010a5ef030c76f5079829e41e4965cdc91cd5354e1818d52a5b31f0c9669144a0f3053c7b78ed6a05b02f481d502790fe017c81352ed941203a45034e35980e1b14602525597b20ac45eb528fa07637447dd4d7ba44e242c7a15027a04e21fa92fcd5920a143ee43490fb23ba3d0c3a587510ec639a488285831bf6391a87dc86912161b9c913876b0eba1d8c88285831c8e37946fd888f1cd2150434e90c09a7f21bc2dd88810b6221ac1bf8d3f10e211d487d4d6b9116221c431880d20561fbc82350fb88563eaa69fcd3f110e218c43885bb110216c4435837f11ea16f443790fb10fe10dc6b5887d0e721ee48b38faaa1f721c443785bd0b7622042d8886b06fe42744348d3f110e218c47a92bd06062204435837f10e2) (ReplayFast.packedGroup 6 0x11ec83491df2096413c17b8305276621a4437944b23f20a3c8908d5709d63f8473e945702a648149048dd300a649b46b790e1111a00c40c9545790da171c939545591020bf41be91de9eef22042dd944ca383220493591c0a5a34b4414750618e6641847bb4f7b9aca482a968c86f08624b44a278f7aa0b3053c9ebd0cd27ae11a27bdcf7b25a221bc218915d110e41644449029214a11ec8b390c725b211b44368dd702a64ba2a29c4690876421a8e7cd2511193dee968886f0862513c7bd51c186fa4702a27c88908ea40a2a1fc30308c93dee8ae88871ef60dfc44452d190de10c49d9886922ba2204968888b287e4f842dd944f239e4774a2690c707fe0fcc43e92151e9e21fc23480631f7e053c90251cf8e6e1cbc43e83ff262a13c481b544fa2ba2204a1f886f27c216ec2188733289e22048ae873310de10c4a1f92d111164ecc434886d111211d44448fab23ea0e142738f6190fe3fac98ac46911b211b2a1fc88922ba221ca2588810e6621bc21891f90b764774a1f9409262a21fc7d58ef7218e459aa1fc889110e21bc21893b310d221b42949437010e459ca1f868523dd4b46440886f0862457496893e10b763d84444847521f6473c805545187fe50a2a27c401289b4ac423250fb8e6e1cbc92383ff10f93d86440886f27c216ec399900b1112473e8e7887d07fe3d82968d15d10de10c49d9888725a22224434886d0a52221ca2588810e6647e42dd9437010e459ca1f91ef1f56185c309838521f621fa968c8810e6621bc0a991f9240a16ec031900b10fe4dec37892d110f9512e32891f89fc33f844455449a7b6171c8b88e6d0fae21fa839ca090b2e281a90ac87d0dd648529cfc88b1bfa4e7a846cad110de502c9828ac1211a3bf2861c887010e3fc479d80d12186412c43e84eb1b4e1ee444591c720e6411a89dcff11e76450c0658881005a0dfc89d888ca88f474476f513b85f644eaa22cff10195510e82389091f0d51060a68e2ea81321bc0a99170a78f1efc9e39408a26f413c89b543fa7b63f3a8e7c88108ea21bc8ee8f4f1e961bac80684e110fe0fcc844814f22e140e69ed8fcea70721b406880cb04363da49c191ee9c0b41a427584e7209611a4236872d11b221f2a1cc14f1dbd4f761bb8e66a13721bc050888d00a6452c69c901b02253fde8e3943aa63721b406880cb04363da48f69383a7b63b7a98cc2ff2289448682f9120a63b391498e53879eb618849185425847a452a945c52f23a5446e14b887ca0a735447f8872d01a2032c43e8d471a4600f49ac82f520a6478413c911b04fe4a2c079501b86ee0e0c8e3543ba6ca034439a8feaa2bb021c4378889087245740a98fb7051e21bc0a992091ade45c443f808723f250ec344867f110e406c445826727d63b7c23d847d1aca50947c4938726320dfc7f88f3b282e4b52a12d4251f7e4594863846ca037221c437815322e221fc90491f90d1219fc147808720363e249c3837f25fa41a4823823d101a21d4439865f2705406e443886f02a645c443f920923f21a2433f828f010e406c1bf90a52052374c23d8edf263635947fb909aa637221c96c931b22ce21cc7f8821b01a1406e440937b1e7621f480584051ded4576043886f111210e48fc943b0cf21a14344867f051e4ecc434886d22ba11d48048d8b1f5640a48278da3070a0e0c440887f2036450c06880cb27ba471c9bd943910e621f413284e31c0a40e43eb91cea0370d741b18f8f9e9621f29eec08727b950e64368d8b26f621f49b291c710e642f472c91cf105250da8aec86d23f21a14437888908724ecc4348087110e45743dd94391f1e406c43988750cbe416c43f87d70fb24e52a1ecff1209603446d391c6a873222c8ae888710da47e4344867f10de222421c93b310d2021c3fb943922aa3da429780cb10fa0d841aa900aa87322244378087263e50e47968fcea2bb221c436808710de222421c91f928761a2433f828f276621a48ae901b04ca099c43a865f20b621fca12943722ce459481491f502ba053c44091dd21120c247f55437a18e50daa12cff10196381443e872d26f60dfc85284eb209538169ac844b05f211a28aec88710da47e433c8689051e21bc4448439010e50e479692fd1c9240a47e78f3123ea0e14440815d029e08e4844887f10ea1bc48e8915d23b950e6445888710da021c4378889087247e4a1d86790d0a19fc14793b310d250e432f887504ae21cc406939d208e38147f890c71cb2396ca125439910e21b48fc86850d1219fc147808720b621fca1c837f214a4b6481491e326363de423e8dad10e63fc49e15439910e21b4440937b10fa4d94a1c80cb06c240f499a91dca8733554443886d1ed250e484091451ae60be49ac543b90de014c8a58d39033a410432f8874a873221c82391ef101a4c7c439821b1dbd3d663248ecaa0b70e1482d515d9e62222c7f88e211032208c38d80d122ba3d6443992311cd23d747ad883b1ef950de8a292d92563220495891dca39f47bc72593949c0b21b443990471f0e39147ab8ff11eb638148e753ed87f64fb2a1ac15d2867053c7df5431883e39aaa17c8812456241c913542d8aea033aa15c86f00be473293ec3ed096147660a791d89f8f3f1c43b535390ea07e49a9540397d22ff478d88812746323c5f2940317f2301c6028c1505a6)))) (q (q (q (ReplayFast.packedGroup 6 0x21fc3aa886510ee077c42c888b1f92096443a88890856420c02b889f00a23614438847508f623dc9338eb104c221cc7ed886d1db6243c4308fdf1d76168c7f09069096612d4273846d262a11a4840887d0de247ec40988111dbe3e347408d65245a42543048f351cd61a446e2922523a6484c71b8e0f0a4a3bbc355929d1de235d4773830f250e0c427f0c86510b2222c43b8fc904b23c1c435887510e2168c75d81df111210ac841847508f623dc93384d31fc20ebc8fc4fe190c22164445886510ee222421581df1fc221f498a8fbf1aca3b7a7f0cf0710d61d54432887710b2222c7e4825910ea44847ed886d1db6222421581df121e21843e186eb23f648b47a68fe1288e493a7f0c6eb11163cd40cd86911f7e4c5490b91d30ede14cc2928fe09b0b3ac4432887710b2222c7e48fdb10da3c1c43588890856077c48788611f5647d47dc84e7262a11a416f887f1fd621a444f8fdf1d763f3a7efc86510ee2164445825910ea21ac755917190d623dc8f54fc990ca21dc0ef92029fb73f6c7e488749fb73c1c435886510ee077c9018eab10e22164445886510ee21840ef888908564c74783886b02a63f6c7dc875520d23eac43f84b308f645c47354fdb9112219443b81df23f2054c4308859111610ac98e8fdb1e0e21ac48788f71fe643447588d3d23d63aec9f58edf1f6e11f423d8d651f7e39ac6dd931509660ecc43e90691e9e0b7c9168fdf1b0636141c5838f071a4a4c944830f1dd235dc90b4fdf91163f7c8ba8203242e4a6494d8ee91b020e2a75ac38b061e4a4c1c7531d88860fac2365449980e1b0c6024fe190fa3cd430486010d22223c7089212a187222425183e723ea34de2598e6a9db719247ed8872a483490476d8d3711193e26155921ea05321dc09391f89c5b38b47018e690eb6223a971c3f525c53c1e432887703be049c8fc4e81a242096443a924f288f511c43853978d2a474aa13c68f238945c64378ff31d6210a40f3920922e23ff443e8db31b6e06646af8d65033621c443a94270cbe23dc83d8edf224247e423a8ebb026e221c8f58fb91d5a3ecc9279397218e1f0c91f539790e241ec23a81e723f211f47968edf10de10a49cb888b096a139c1308fad10e60c0431188810e9a1d4c7348e8100fe399a9cbcedf1ffa21f4443937f016a02fc9cb888120263f7442c872d273b3d349ce4ea9a3523c94954d3fd25514e5e443880d1f1a220442c9396a84f0534901865f284d3ab682790689d6710a488051d183ea474443a4f199d463c6478a8eb31e193c467578f11153e2a747568a85118e2a1a751d4551d46288c5108ea91e0d4ff660d93fd1839512e631944b10fa319481492b3110140a6631926b18c9512e631915f18c944de661946119813abe757930994e64f6c53a545592aa515443e930910da14dc4a9545592aa010c4a94ead952e3ab2783d2a11e0d457654385db15094d069a093f310f94ffe9ff92ce9c3f387c8ae544f88ea3eaa70fc1df10dd45768ae8e1f289e47e4a2a9137111211d4443944b2052459a9d9d23f114e3b3aa05d33f281621d28aece1f289e21bc8ae93b303b247e41478889071244047d5906908ea221c7c4867f08ea221c23e90c322cd4ece43781df10da387c444915d289e0e247d58475110e1eec04393b323f221a430c864f22ce3f847f880cb1ed2455472594489a7f14bc8605177901a45da70fc86f0862077c9d9886922ba387c8fc828f224222241c491011f5641a423a847b209e34fc443944b20c2459c7c3931d218e11942368eb51bae139c4458e27101a4be4439909121ba38cc3e192d9220a21f4440858305fe21fc36986d10ea23d4c6fd93789c3f21bc21881df22ba021c147888907123eac834847508f6413c4438e1f218e3914232846d1af235cc6eb84e711164be4873887304be43743e1887d26ca0c1c84d4e1fa2ba21bc0ef8087111210c41c48fab08ea221c834828f224247e470f887f2812018c436914b27aa044c3278d6f047a34e48b391c11fe238148294e1fa2ba21bc0ef8087111210c41c48fab08ea221c14791f927661b443678e1f02a6434c9028d6f00b2014c89d91670c8a193c76f887325724ee443e4e1f90da021c21881df22ba1b4c3688889071247e499084751e5a11f4443864f22ce411c7148ff11c3e381406880cb11163da44068873238e4c6c9c18e830bba37d47345467834e3b8c7da81a8a8cb236c8fe543d9e7650f297fc9d525fe275a8aed15d03be21baa31c889209e47d2a30c42d1111517e5e0829d178545b68b68874a8bb0c0c18491dca8b7408469791e2a7a70be49e9545991120e147d55457894a40f26cbc0cb01aa365c6a48e669fc311d44438f2d22ce411c7f88e571e89440e881888a9de72d8c1248b60a53f4a7c4038ef2a5a347a48608dfb1c4a3d72942c0911f9d3c167828de1250938be0a78e2e9beb479c6fa90c0a2bb4574968944f28aa22247f08475226e47e27f0d15d110e512c9688889289e51548fc913722ce40a644387bb10da3e24437513791123eac8fa8d3f2061513e2168888a8ab51548fc828f1112513c23a88811f5647d439987370e5e0e14923916110fa21fc863840907f20fb427191370fb221b444587ed202e21bc326902f1cfa374c7355455910e1ccc39e8739110221f4a2a887f0fae1f64444902906fe) (ReplayFast.packedGroup 6 0x3a8c84a8eaf155e2b248c78b19166246648cd92a11e1a3c5c79a8a9515562b1478e8b15165a468c8cb91af179e49e485c8f0b1e262a9c5608f1f16222ca48d29185222a2f349678bcb1d1e46cc8dc92a716762ce488b90cb280244327c1c7611f0543e6a0c90f910fd523e3e1887d266e0bfc184888110fe52362da948b8eaa4772a44c86d007e05b41f88fb09ec721b40a98f62a90f3d3490b5485910e1f0c327903ca907222c82f8f2ea2ef45dc443548186a621f287bd0f710d93d7e58391d1161138ce43981e91c6538c67188f5f246551fe5f7941b1d194b0e440886b00c64b0aa3ecc411e0551ee0708e70a8f33ca47818c4128ef46ec79393fd181551d6202886ca8e7202c3908f86a147428c91d4d7f9afe21ca9c6cd9b27193db643f86931ed9351e6a38e66a11b221c1ae908ca8e3306c60e82e105c611c2a37caa715522a74981910a9c6348c47189232a8db3ee41d79056a8d721dc437946983b247e29c1cf6901994c6e9238d9523f94ee67c58da72205430e43581272185464e93d8c13237a310c60791bb1882464c60591a9187e46548c68c95192e323c7ea91129f5f2824503940f1f5e21d289dce6b07ce12048fe505382f22232702ce9927ab324c84dd10f1999439e4348efb00223c02722c9d50136275a7a9cf171e6938ce8e3903a9c4f0fcc23b91fc9b030a7c4344f039886464c69a8f02a537399c94cc1f31dbd45d6805888a9ecb22047b4852f10fa0d547b280ca9dd31c6c3928e68a5131cb49a0c13511013bb643e887f052e3bb270fc1271c3d5066a0c934110d14a4e0418e66a50f464c8ca8f03992a3c0a773d15f0e5a40da9d7c261275d4e9e9d388869cdf1bac7374d7589ce11a2778c4371f553a7664a8e9d1926443a832c5d10ba641947ad529d99a63f4c77e4eefa5f62a12707c257051d34ae83e8d2a9e2b13948344ebf86f610dca274e6f885221fa9edcebb27b63f3aa2ac8870f861ce481e4e238846435a6acc87303d63b7c6ac8ed6a0b3452c0ae90589be737cc7118f429edf357c7b75403a18e128c81e51378cbe21da942c87102b64a12a25d44b226e500a967d13728964b3a984d3092896515489b8e6ea32b512c8ca51a7a61251548d351ada61251548d64fd9a61251547ec4fe5a8aa4c247f2518ba61251548c54f119e223afa874cf1121d146fea2a91bea503515494050b9a8aa42e2875d45521d53a86a2a8ea09e0b51547824e9fa8aa4c2474f4f13a6123c4a8c0d45523013a8e7518f14a54351549504ebda8963af277fd30928aa3bfa7ebd30928aa3f5a8c9d44b2325463689b918ca2174c248854f03a26e3c0a887d137221d34d6a258d34a227512c889510da8aa4c2488651b5a61251548da4fe3a8aa4c247f14f35a61229f284ad30914fd3abe7578a98a50b4a144384e819aca39aa7f0c57d21e93d863279154a7ff056c4374eb59d763f3a7b4cf69008221b2965cdd7259542361ff91569c171934327864322c221cc0438ec1044603427cdcf2d209e3e6a9f9cf5d1cd220fc7be528b90fa1a4c9454d6fa40a48246988d6f1119507e7b4803323e5430e04391e2a56f21b401c92b6a89f513c4445187a18e1feca2653319e9a203479b4d858d7a1adc44751919aaa4d628f4c8690eba1d8c88291e92182160c34e8dfb1eb93c6623883e91cd53f26445880d24893b6e3f98ec326293f6e6e68dc708e13dbe6ec8f6e9e0f51547578f11261244dca25886510b2218448788771736222c66988891a02077c2158f2b21da3c1c4358a211fb621b454e8edb1f920964130887516c221cc59c940f21964a8454b8f191e1a2abc53f8a9315562b2c8c88d8510e22c849988eab24e229347f48f1714fa2a3c5538ac71e462c645988fe7232e46bc8c38ad1240a473478e931f029e05744348b151f7e2cb4236931508d242047ca90c310fa2fbc7f58f8d230a33c4a0f8f4f27e614bc60e8c8f222a460c5e791d327b247b45e692790d2e1a6470585d317d23d6ca058bfd1d122b0478d8e6b1e3e37145888bd716522f8c8dc8bf92366305474791bd1796310c5ef8bf5182246ec6209193211a3204641876f0eea1d943b0876926a239a27efcfbf26293616a2a8f111d5e4c24a2591371b0a3f6c54e886d10ca21dc42c888b1f92098443990cb152e2abc783886b04b221d4a0792a11e3229fc5498aab159646445108f0d16722d8479590ed111210ac7e981df1a0221846698b9b121e21c45908ad108f64cc423a9271231e33c47f48b1923062cc477e8fe7232e46bc8c38eab149a3c5c53e8a8f154e3f7c56388691e3a2c545968f8d1f2a323c8c2911517a23ad483484e709d64c542349081190221f45f78feb283e4fcc2978f4f24f221fc60e8bcd23a60b7434c8c0528164ffa75acf0710d62164445886510ee3f2412c887510e2243c7ed886d03be22247558fdf10d2361423d88f71d6210ac4308fb923d63aec75a8dbb1f7e0b7c7b04eb590e2053c8688d651dbd3f7e432887703be216444588891e0e21ac7e4825910ea21c475588611b0a11d423d847d11ee3ac47ed886d1db610ac487805f113e015c841887f0eaa3f7c8278ead23d63aec75a887d262a3efc6b28ede9d6b21dc4358eab24ce1f0c8fd8f4d10fe1bac435875523d63aec4458edf1f1a35946dd8fbf262a485c6d08d771d693f7e783886b00be)) (q (ReplayFast.packedGroup 6 0x445c60a92a51cf246dc7488bf528f33044a3c50af90ea07cc43a80df20693a6e74d88729ce33a848df8ef91412281c7d78d4b1ce221aa9f8d3f110f943a67578ad121d13abe7518eaf152642bc43990951c7f4c0c54e50af9d463abc54990952833432c54f4f5f9ebe21c287cd0f910fa5064857887e9c87390c71f886d1eb64f3aa2fd2052296356c9eb4ea39d46476e526907914954b7e01d8ed925be476a857d0af28be21a2a9dc5d7238554e69f190ad01b2399a9d6d3ad23d554de8e2869d10d151f686387bb2851527e443872d293d3716a958e871b8a39b45eb944917c6304c5fc91bd181e51f2730d29d230539967328e61216954d66408f83190554ce2cc8874aa632fa45fe8bff17de506c5f153d59a6a444c64a93d4a48718bc31592429de33bc4444552f829e05747358fbf07ce11b2896c0932259360634d8d80aa5b10742128e6a9b6336e46d88ef523064c1477e552b987a3d3c61d55299e9a203481b55279b36399a78acf1508dd5496375887ca95341f490e5461a8c2518aa1cc1f1287141664378f4f03be10bc82c94a89eb33d6444355238a9252bc43750a390e6204c70c8e150c96428a999d3331bfa39a2a72c8870c8a539298fd31f10dd54866b29208a70b04a49c2551f920a44e443a94e31a8554763dc87bb10fa00fc4364e7f88fa39faa8dc86d03b23d8a9fac87101164fd2a8ccbdf23762fec6074fef896e47d2a08d41110ed457e8af8feea5b7222420e92db20d1545e25f9068a1fb21d4406888b096e40d46d490fcaa2b1c6c9a055138dde4772a88c423097a41a2a87c87703be47e298bc88110b24c5aa86c25704b24544439550b910e3c1ca84c7332079511683c85811ed25112a83c875275a486aa82c3a5243953ae440834129d5540e259841d20d13a96440926b02523a92a7cc881025253e40685501819e00d443e52fb90e63b5c83592fb240153fe41e8f56a9fb0be444654fb87d648fa974c37510fd37564378dd508564ba2a21d443110d53e6440886b06fe478c6d4904aa753221c3d993a8a19f3dfc867886ea9ef2204181835506fe477aa7ac7bb208d53ce2028303085611c26a3c42b262936a66d48d9b1a8d4036737900ca1bb374c86e54f185fa477aa70cf871e9a5382a77cdc31cd553b67bf81d924a153ae4408395209553a643681db257145ce86f91c2a95b471ca569172a3234d948c880caa9cf21948528880a9cb221c406885b1f0d538e138905f10e619c444554e190e6471c81d54df90ea222c25b94dda6aa440a796cf2d08ea411a957c61922aa1eec2e48ec926ad4ef62e493bc9e9f3d3c957501f90de018c80f54db807e033a6cccfbf2206366490e54d9893241c2a6bd26b0e6e2202956c543255951a6a348876a9ab12d444554a990de077c80f4ebf9d7e2222921c88b1efa24549214fb99f7252a443554d3824e47e2842d0851101534683590d92461533e44091dd1cde5132a66d25b1bba40d2a65d0e51b5a496aa64cbf128362fbaa63c7bf10f95316444842928b1530e43781db02a6407aa60d4c1111152fea5f8888a98310dca5fc37b1f553e6e4448f9b11be518aa5ec887067e4aea8ffc87d06ba47fa949c095252552ee43691ef29733dfc30c91f8a96f120c8b054b590ee04dca34517da2fa0d1c8b051e1896e42f2962c4b5097e4b1272fce5f1ef945ce73391c7015635fa855c033215645ca6d5cdab23c139fe1a7808f070239fa7f8c72d1fe221f401f80cca76721b476793b3247e21f4863872d270152ce4459045111e1d9c92254b183ce47e29ccc80d273152be21b887ea95b026c6bf54ab9ed247ba88cc6ef06124f5a74bd253243a124469b54318dde077c1848fbf08ce4c541f49430a30f461c8ee510fa21e3a5a757ceaf156142567578aae9d473a8c84a4eb993aa275ca008eb910e552a61c48888a0f304ac43585b7026e21da9bbc56126ed4fce9f9888a9a53025c6944d43897a350a6dfcdbf20f13d962948f649ab3356443850fb8e6643eaa0bd41710e14cae333932aa7174e2c4364fd18c323f427a4cf4910e1389e7138886a003400443b5473a8e6221aa36c5b928d95106a2088709d670e1c7594e2f9c5e21c299cc535267147668ec8870a7834f044395125a24a21c26c5c5291b154d869b08870a4e719449395403a4ce500a9d7d3af10ed51ae32f946aa7674ecc43652e5a63e4b929efd3df10d147260ef8fdf88563f7a859d0b3110e222443f87571c2e385443b91c9026e04d444087251e0e21c48ee815d02b6053c37786f110d24e3c34e81df085647148448f2d23e9472643b81df23f134fe6d191f4a167222443f87571c2e385443b931f10e2054c0ae815b029e21b44348549271e1a7486090b31a7e14c443e835d226a4dfc440949d239252a488c93e0a95310e4440847522e221d480484bd096e39ac44583ed20161c9492354a789761382a52cddd23e934fe70b8e1510d215249c78d3ea16721a42a490b2a79f4f3c436547da37651f2a51c8690a924302a50c4bd23e9527e783903c9dab431c3dd8ed4a93b1baca4e887ca5e31f64978549d87fe3bda859c69d216551fe5fa8bf728fe2fc2a4dcd01230552661ac926b1ef1525e1b98379238d525643b861910c64172a49c6ed1ed938a67149046a92314bc8034f358966497278bd21d119e485a788cf1124e2) (ReplayFast.packedGroup 6 0x5696ad29558a7cf029c9f3529f9c4a4a7c7764e79829a07c476f4f1b9e3639e49fe8c12a32b21fc60e9194a77f4efc73489d50af6275a816cec1205a499c8374eb9958255ba8d4ce9128fe2fec6088c0b28ee46a49ead5192ac64f52ac3cbe91d1e49d4ac34e5b8156034a72cce591cb640aa84ad0951e064b5c75c55cd90da1eec9ca55cb8e961d447344f41a2be1cb47a04efb90ea2d84ab891b31df556968cb91aeaaef2d8c43a933f1d5e463caae8b3125023c347a98ea325da46fc7858f13155a2b1478e955f165a468c8cb91af2ab251bcabb9185222a556c5f48bfd21d246648cd927902ba053c98295a4ab93512478155c782a63d22988c5bb26215716757918f2aba2cc48748fe72342466c71c92a11e1a3d4c5478aad158a3c74aaf8b2d1f2a461488a955b17d249d45538ac11e3e559c59491b923663a3cab28be51e062ffcabf91b7254a445c951910b1e1646fc4ea89d70aee15e471a5595a37e5652ae1d0c70312454aae0c0e3033a496aaa6d54d10e156fe13590aca65f4d8c99755bda13203f492d55a5a81a5692861cda31b5a430aaddc1a51ddd48a6438815d08f63f3aa92c88122be0d74a929228a5c705849715439a87221c2adcc7bf0a5e4f6284dc86f02b6426a8bdc86f0e5a21f48af8f3b02a6536c202803f21a6049408f917b08d6064c0ca82f91a4e22327ebceaf231e557471c92a11e1a3d4c5478aad158a3c74aaf8b3313de42e4785910b15522b0478f9567165e468c8cb91af2ab24a8c88b8b2b234a461488a955b1e06559474791b323723f5ca008b38ab6f419484b55b58442064a943d1bd1e524ff460753ff90de3dfc9ff909a9dff4b3c8d38eff17ee3044a3b8ea92a32558c94351ffa18e1efc8ff55b390ee41e4988c90524a154ce83995329c0b381444051059102157c2b291050e3a4c42702c72f2109475e7868f52a427484c47791d6a32b4e4c78155a3910e1914ad1558fa502563a8c9d19318164a748d491832ac6499487691951a064e8c7025219a2be1cb49f852959d064e3a948c67d1ada54748b24d6d9efe19f4a01923caa43221c43986451a9221b40a98f7f0ce63f44a908f632412349c6b68f6f2716431c6e3819f208e3b8c7a6880d03fe08047da9291252a0a040bf827d0c6648646cd80b09c0b444c70290f0ab6321a4969c03f1ed25474969887cab5f219c44055adab36443aad5d02310f943ce4ea89d7015643caa0ec4bd2839408e8118886ab533054aa155a79fda233480952b589164ad2ad2d0951df9568e4069442ab433ee41bf9228ab3f3d74a1750f393aa275c9df8e4521e55676a038e7b2a6956567859594ab33566443650e1a1c248faacdd593236d56668358fdcab2f54b47fc5595a36e442cac9d0f9254956467a9958f9e1a3c3c511940f237d5636785910aab1741e42dd91f8ab132ae40cd8ab69df74a8c74791172aca4a945f291b71df5561eab28be51df54ec6ab393b12ac9535ea6b8733206d3a7669a91131d39561692c8d652069560e747956517ca55faac0d33708dd40ce437805d20653bee5ff957ea9ef04a4a7b4f0190d23c0477d800d001e2232abfce9117f651fc9d5cc151cf251e2a99ca0728f654cc9d54e05992a3812abed5331cd155ee7428e6aa8eb51d443e503390de076c8195579a352558a730ce6121d955de7ca91a516762ca4865956722164a0c78f5575a30a55ce88a955aaae32ae49918ab6a8f72824a3d8a06aadf3c7cab35271a30a46cc88a8e8f2ab649c2929d25308dd55b67479564aad7234490b52538752494aab4cf3d1cd6107c8a55271aaca3c0a788d533140d3d7e9418f1f2ace2ca48dc919f222a556c78195651d1e476e8d991b116c24a9499f90f9a546445a84dc05d2409443e7488bfb28fe303ca3b8c0b2a3246a469a9563192a444c649910f1fa6426a849ce372125542e44387bb2a1554aea9590f923b63d7c788547fa1f251fa7a9d1db1ea5464ea959192a89754aca255309a3b643e4a959308a34f3d7c8ed90f9234d46b67af91db23593f667af91db1fb13f968ed8fe4a317476c8c54e9fa3b63a7a8c0d1db23013c2e8ed8f0a9d1743e47454e8da1f23a3275ed52b1d793bfe7af91db1dfd3a4687c8e909faf3d7c8ed8fd6a21b476c88651b5a3b63d7c8da4fe39ebe476c7f1519ba1f2466a88bcf5f222d43a68748f5f24e149be7af90e924dd559e7af8b10aacb43e45e55563aa5630fa757ceaf15913a8e7518a94aac33abc565555f9ebe2c52aaecf5f1631556e87c8bccaab343e45e75519aa563102967d52b188538e67518a92aa7f2fe45ef8c152a7d5196a329160aa6728249769532a0af48ac82b8e391cd14fe6440885d27f1453603f914c9e0754ac5f48be517fe304c8de8e791e064b3c62094c92a31555e43781531e7d55560f4955390e2021c76f5551a90a1cb44434fa79f4e22228a9d15310d9553e8319250aa9b07a4760554ba0ba494483c905aaa933e8406755478e5a48da888d1111dad408e3969022aa8b3da406755439102323c9d19478aa83275445e89d69ddf3bbc543553f97ea51e6a959478aa7b21bc031914a9d534aac75450959d46476c7af90f92a562a4c5558ac51e3a2c545968f9525023c347a98a8f154e2b0478f8b11165246e48cf9115179a21d45b192ed236646fc7478f0b1796442c5f292a317f2))) (q (q (ReplayFast.packedGroup 6 0x41e4818887120d221bcae3847d010e054c76f922928824b4c30c9290a5a707b4437815310ee021cad9864f291221f437990d32066076c6ee886928125664969887ea91300fca448e6b0976471caa455b190e2222443795c708fa499c04381531dbe3edc9148f3b2b624e0421590d303b621cc6b2864529ca559c44555b1a0b621fc37795b11b2e0ddc8f18dad085641a279cd5511e72064aab3cfbf263a11b47359403096647d2adad1e31b5a41a29c0c88910e221bc0ed940910fe10ac84d8869010e3b7c7a493810c9e3faca01803f2b6956c601995b09a5312cc7a5cf4b09c13d4e7a783012015557e4458dbb1f7e3d3c78b907d280a3d0a9c0c871010e21bc0a98edf2452510481990d303b653a480f886927ae37548b5887d10fe3d3c8639380ab6b56d406a555d9d2251faaadce7b1dd155660438ede9cc33984445551997ea46ea97fd2a12502282450380eb25fd4c5e54e886d15824a0c9ef8eef2b1954ee1ae83ff248d4f969f2886c9e4b47a46bd54d1885e0a4c773c15d07ea3f0a9c5c2ff08e156de436887f0dde56da973d0c70f76491a9f2d3e525cd542644386532a11553e12b954e9f17234490d556b91163efcab58f8aaa534acc73586672a524e2c43e8ee71ba248fc32191930bce48c29c5d38b007e190ca688192a55355e49548f24a4d33d3c1d891dca5674acc9344f83a80a39ec7c151f190da4c7c8c691f1057254ea7bdc87102ba11dc7e7545390e21194a2983f527ae053c7bd5105888650cc79f53e982b601749f4909ea5bf4b7c820510790e2053c883547d8f8651f443e4e4790d2391c913875d2209576e43495db0abe4c5a964d367111a111c9644f77a5b23dda8c7c86f1e7a427aa92c35108f245828afd15f2a4a1df49454f23a0c6440aab1d071299b21cc43a81e924b653340d981ab1b7e11b2707c1df1c1d463623781b908cd5486a90886e9d7b3af48c64f259e4a558aab0d5611e453abe757918ea59f55848c74ea39d462ab271cce39155955967518aaa9e2738e45555181a3023c4a785cf0b1e2546ae8d595649e533ca49674f279e4e546274ace952ab13a4e749955a9e473c8caae518fa31e5572790cf212abd3c7678e955e9e1f3c3c7a952dfa5be21a2957c64f255d53e6a7c886aa99f4214a675569aad221ba74bce97111547fe3dd91fea9e7076ca794d999b32222a7f8c7331fe1348e6918d289b7f081c6df548da91a2202aeed5dd10d939e673c8870a15342a44384f418e663d02a92c3592a4956e6adc886caa23544444454b1a96221da7b0cf6110d94a7e726929eab4f569c43952e3884e4b8aae0d5c110e953dea7b8880a8cb51944434f179e2e222a7cdd2671f353c7ea588876a0eb41d4438505ba0b621aa880cfb922013c365b1887525da4a847868f53151e2a9c5608f1f2ace2ca48dc91b31d1e559471c8aab2ac22b14791955d16623f9c8cb91af2ab23c74aaf8b2d1f2a461488a955b17d22ff48748fe9233649e484a52919dbe21b47bf929122d2457c39694db10f9563e39290e91fd2466c5f8958f1ea63a8c5559561231e55745988fe7232e46bcaac927910fa54cc8df8f0b1e2651bc56395bb1e3a3c7caaf9567165a2ca47ca91b9230a46cc88a8e8f2ab655945f48be517fa2fe478d957f2a7e30548db9479254a2fd488b8bdf17b22f5c92a82b3055239ac9ef92a32216462c5438a8527ee3be48bf81771dd2223474180151ccd4f7e55c81a5156d394e5b090e91fd2466c43a958f1ea63a8c5559561231e55745988fe7232e46bcaac927911024e8c64788871ef2394c3db940d2ae22a3c9d88ac5154e39ac78e8ac11d12557c78f8f57165a559c9ef8f9516523a848c291b91e164454885955b17d23bea8b7d359019d45b60f490630cc645b4872932b2222374479e532ba0c64cac8b7903aaa87323c43a8bf12a7e2fe48388c152a862fd45ef92551e7a55a492d80532b7d37966f2888eaaab5554438553f90fa2fc49f1953e9d732ca45538eb8abbf1c743938e68a76343a4757918f2aba2cc48cc919b1d462aac5628f1d2abe2cb48d19197235e55647ca9185222a556c5f4927517fa3c6c6da92551dde2f8c5478bf9154e3054aa18ac117ea3c7c9d88bdeabbb1ed42e491eeabb722043998e46a59310fc7354e4790d2160c7238d7b1bca1dac3b392c923d140b6443865110e2418c83f902cabb3447c774550b910e194ca8555bb95824a0c55c8ab72b76442aaebcbfd2a622fc2aead0ad2611464e83c812724a156de43f95b726ad396e1a28e5aa37b21c483f8ec0a377303c8dd9519182646f49678fd319a6464a72fc88b101a397c7e455d38bba4ffc72355c7ab8e21c2ae8d1d120fe35fa875d31f02a647b2996c87102b602447e755c9a8923d5a977d2ef1cda572477e50a3a1464cb2abed1bd259d3bfe8d79558a2bb222c40686671cb2399491053d5920a53b29d5cbf527554fde9fb88689d534f147815477a8ee3aa49ea52879d5e463caae8b311fce465c8d7955925423c347a98ea315562b1478e955f165a3e548c291152ab62fa45fe91bf1e163c4c5538ac11e3e559c59491b923663a3cab28be517f2305494390e91fd23a2c93c8f1b27be457477f5073940e41ccabe4de1ab1a4a8a85cd0b91bc243aaae7c88b107a3bb29fec6550cb642d294fd267253d3bb6445866b2179) (ReplayFast.packedGroup 6 0x3ee443e92b328b2306c43f8871010e3cac933847509a64ea467890471e9a203444590ed2306443c5b0933f2546445c95291b12ada2f94a0f93e991162c8456894b1153a21b48658f13259e2cc47f38ac725063c845968f95233a3bfc444837f191e3ee44378c1b10fe21c48f792011bc6172c2e88e351ebe4a7497888012b6e113c43493e91e6d443e437932d10e63d246808871111211d46788f2b24ce411c40690ed2306222c7a694b110da4ea426994670e5a2fc45cc8b2115a22a748658f13259e2cc48748b391fce46848cd8725070643cc4f792812b222a3c5538ac710ee198482e8a230e3641cc8df958d25063c845968f95233a3bfc93c956f165246e48cf957317d22ff478d92510ef2320c3c185bf0b5e0dfc64783771f7221f49599459183621fc04391b32ada2f945fc8c152afa443ca0fce07253a556e781953f25ae556c7334e07911621cc43f8e071002113c90b95b710d2017401a90411b52034aadbc87f10da3d9cadb4e07a63e21cc43687d70fb24bc4ae68f5b22b2381c434941f2466017472d92dea21f2a7443690cb1e2627bc9409591151e2a9c56391bf2b1a4a0c7908b2d1f2a55bc59491b9233e55cc8d9956d17ca222c9678b311fce467477f91ef2402378c7b485cb0ba2034c71a8f5f253a443c97891b710024a942279117242e4a8c7f28d9b2ae2399c7b390e6a8cf21bc444842b1e9221c48b38fab1e9221c4444808729620ddc1c194aa9a9b21bc84d805d03aa492c82093231aca34e46a69466a95721c48b391651e62365c98f94aaa65b222421588771e9221c404394b11c5e48a499692b3019603447b4901b014e47bc98f8edf2aaa4354111821b10ea4ee4331905d2b694cb64448871010e10aca2c887f1e9252c44369167265a21a4a1d901b1f55516643b8f4910e252c44368889085251647bf8619203e54f4437814f02ba4f5c17f887d0e5a459ca6254599e9221bcaa5c88908520e1443b8871010e52c4436954b00c6416c089945924ce11d423e90690cbe554489c887510fa21cc9b190709e9352c4436864f10ee40a40ef886ea8b310a4a2c54b1a962571c43754b190e22224a588f490c96437423d873322ce499c23a906f22ee21d444593d520bd520e445887120c6520c857940520fa35ea82fc88b10ea21bc0a994df03b610ac82f82591e7e49443fe931ca7ab41e42dd9000aa1711b42739068a1bb21bcae3886f03b621c4444842b213621a40a9920929623d2432590dd0e66499c23a847b2806459c8bb888b2a164f542368fbf1aca4bda9eac87f27aa4af2a85d4b11e921ccc438888908f621bc0a981db0856482478f950b28d63594aac550b9e3e16ec23a926710de542caaf53d58f76546c83c87bb0c9621dc9ea8f62a1bb4374a2a555f8c964f5493392eb10fa1ccca018f62a8ab21dc2dd866124a23dfca0450dd90de0764a04551d8f8654227a4cf4910ee049c78f4f4990e23d2443a951d02a621baa8ed55510e53d264388f4902a621ba7a4cf492a3a52c4438887311121344328873322ce500c23d847524ce16ec43790dd21a64f54a2a908110fa3d567b7803f0325437643793d521b95476438951d02a621baa8ec8732a3a555443a551d9e92547443988711112554c0f68087288252c4328873322ce500c23e847b0b7621bc7aa93d5085650246ea909b240a557c43f93370bde17cc7588f24aa3b21c4a8e815310dd5476a5885bb0e662224328887110e6021c7a4955522ca500c43a951d0f7648f49ea886ea96321c4a58815310dd52c6a58812710ee21c444480871ada21d473c8fb71e923b7c854926708f611f48e881f310e619149ee9193227248ba9eed3dd1ada21d44388087215221cc4448edf23a23d2423d94b1024e21dc73c8f7f10de10aca3590d322f63cfc0cf8fbf1b8254a4445522f90e6191433390631116440c6cc8f4d1cce3e1c82394431d060ddc959887d1dd2536c01f8575245e17ac7ee950321b14f76a58812710ee35b443a8871010e42a4439864511123d249338fb720f24f74827951f096e35ac92853dd90e222247a492672962049c43b8d6d10ea021c85488730c8a3edc811887d08f639e49ee92b90f76186482690472326203479153dda962049c43b8d6d10ea21c404390a910e619144448edf03e63d2423e847b1cf23dfc8c9866720c611846cc93dd20d152c6a5888712582054c43752c190e2021c4448d6d10ea3edc7a48edf215221cc9608f3b085621ba79dc8891ada21d443880871e7656c444584b724ce4e9c23e847b1cf2374ca3552c183b621ba6e9d51d1b2e0ddc83455b1a4ce11d4a72546b8c8a499c23a940329ca3fe44455517a38e406ca8b4d6d9ada049ca35946910dd51ae6b6812728d656c26b6c871010e222443b865f10de054cae392291f6e3b7c93395b11ada10ac869903303b635949eb8869281248147a7887f020a41a46e992c11cd64ecc1f58f389adb21dc32f95b110e22224043886f1ada4acc396887d29b610ac08f907910e221dc43795c708fa499c04381531dbe3edc9148905291256cca7686191fa245a49048f631ac254846ee926ca91321c40438edf1a92193c32288732882406ca4490689adb21dc32f95b110e222244378153010e3edcae38d6d10e610ac9694d6da4ce21dc32293a72b661eeca8e8d6ca5a7222443b865f2b62)) (q (ReplayFast.packedGroup 6 0x21c421594dd25fa3b04aa692f309c13b0643a906308ea11ec23e90471e9a537c333907f10e64cac9628e32a9bb049cad9887510ee464c43880ff29ba46f48bc888aa9bb418c933847508f6134c82390351e9a41fca6e4f2d90e2021c1bb8383203621cc40694ad23a23cb4798510fa21e3b047bf868520513b06438910f1e92021ca58886d11123b04439916525661cb47a091351e8a21f44348f69005e00f42eb91ef263e17247f990d11f9e3edc76f886f272a014c0d681b524ce11ec6b293211d12450c8238d6f1cd64b247a682a707d2470a8b2cec110e621c48878f49010e52c4436888922ce4594798931f23de3da489a80d51a9252ac4378871010e10ac94284e110d214bc6c5887d1d9653547d054ab90e2021c1bb838329553b06438910f1e92021ca588ec1256644d40688f6923de4c7caa9886f04364c82760c871221e3d2404394b11112459c8b28ec1263e47bc7b480d504364c84437510f9e9221c404394b110da222443b910f1efe1864437842b2b6e54cc959872d10fa351c69c95c510e6516443a8fab22a321bc215926708ea11ec823910522a15166444886f2b6e10ac7d595330e5a2fc45cc8b21296221b443b910f15a22a744448871010e21bc959887d0c323dfc6a395b71a72571443990cb1e264b3c59890e916723f9c8d0919b0e361c9483992a11e9244dc51191d7151e2a9c5638f1d165a3e548ce8eff24f210ac84d9459183627bc795926708ea11ec23e8cf1208e43cc40691bf11165634ace8fbf220a4a0c0a78b612ade433c8c28b290336359cab991b915723be45f491b3235a469c5fe956d1d2251fc9558f1b17ca2fec6088f272af230547948d352226325c75e8d011cc1571671780cb1d8a48a49b2803d013a4b2269cc86f00a6044c69c9098aa6756dc438888910de10ac7a491671f5556dea58886d10ee443c43888891efe21bc215909b10d21864a2c8c1b10fe2e647a4808713de0ddc1c18ff710e62ce4adb872d0e4a21f46a395332b8a20343338fc310ea441c6bf9463227e40ac9cf93291eba39543f28e85223d35fe8bc886e9f8721cc43b8667101a52c4436861910de22247bf872d10fa351c392871b085621c47e193f31bee37f431185e31afe37ecae94fc389d247d2ae2c9ef1e9221dc5cc945910fe306c88794b110da21c44448f7f10de10ac84d886906ee021c1c18ff710e62ce4adb87250c321cb443e8d472a664acc1bf8c8f1e56222ca29843b0896113418388d928ce4cb4ae28875220a05747e1920b1f260af40f980d31cce348c04f888cab8b222c436887710de10ac56886191efe21c4ae28e0716c157165cc886910fe21b47fb8b3916422a7443990cb1e2627bc39290f3250246fc7878a8f154e2b1c78e8b2d1f2a44dc511958d250655bc59491b9233e55cc3968bf1259e2cc48748fe72342466c8ce8eff24f233c4445959d23663404ab6955b1cc154ce59094b110da2b4454e90cb1e264b3c5988fe711120dfc647838310de10ac30986170c323dfc4388f2b24ce11d423d904719e234044068e61111656747df9105029e21d45b090cf240a54cc8cb819b02123bfc55c8a232b8956de7dc94b110da21dc887887111123dfc437842b213621a430c945910fe3d2404391671fd656dc33d91bd28ba514c44555b790e222240438f4906ee0e0ca58886d221e3dfc437842b213621a4a2c887f1fee21cc8b38feb2b6e4ea2703d10502ba482c12190ceab6f21c4765835d1e62034471ad1d129594ea6a58886d10ee443c43888891efe21bc215909b10d2516443f80870c323fac7a491671f72222ca29868128b94cb65048a0728f60374072834526b2223405180d2a8cf21c4a978fb6a27f10ac89f510f911221bc215910f1f56443ca33872510de4cb459c8873111210ac56894591e9221c44f794b110da3cac933847508fa4ea4678904721e6203444590ed2b3a38d47d388749c6b4a043968bf10e4a1c6c5cc8b2129622a7443690cb1e264b3c59890e91fce46848cd88890856306c43f887710e21984839959124a241746808fa7237e2a3c2d785bf0efe1e14511909d23062d845538c8f2b1a21a48cb8ac726ae3bfc78e85cb0ba2174c93c8b2d1c6a3e547af929d25e256da887d46710de4cb44398889085621dc7a4910f10ea381c9f4913923e94fa69288779227f518c8bc913f1115381e5cc910f16c621bc9968b3916422b4443a933f29622a744368873219627bca33872511120e0c879928125da46fc7878a8f154e2b04ab78b29237246ccab68f13158a3c745968f95230a55cc3968bf1259e2cc48748fe72342466c8cb8eff24f20dfc64783771f7221f4959945910ee3d2443880871e56499c23a847b09a64ea48238cf11a023d3440694dd111643b4831959d2306494482e955b0b5e16fc3c18a231cc2381cac693e8a21f21bc996887328ce52c443b8f4910e2021c3309251221e511498f8fceaab72f943968bf117d22ff478d8c1b2ab621faa22c871010e51148f7510fa8ce1cb45f88b9916422b44a588a9d10da21bc996887321963c4c9678b3121d22ce47f391a123361c94444838321e627bc9409591151e2a9c5638f4910ee198482e8a230e3641cc8df958d25063c845968f95233a3bfc93c956f165246e48cf957317d22ff478d92510ef2320c3c185bf0b5e34041bf8c8f06ee) (ReplayFast.packedGroup 6 0x1c9440d8f411eba21a488f8e65212d3c864388087029e3b7c6b28d97038e014c9ac4d6990e22224a58886d1e921f0c43e910f10e623fc5cc925120ba288c6b495b10ef22b444388889296221b47a487c310fa443c439880d08f61edca1193a321962ce4680837f191e0e1460d887f06ee502c23a8cf117e21eec66988ff13de2a747958b211e423bd47be8e5f23063a6c77e86571e193c86a58886d1e921f0c5f88871111221f48878b3916422a7443990cb1e261edc23d940b158a55845988fe713de11f41bb8e452502475c5478aa715823c845968f95233a3bfcab78b292372467cab98be917fa0e1443f880d2bb24acca1193a321d246848cd92791a020dfc6478c1b09a610ac23a8cf10f76334c47f90c7010e3cac850908108de078c0ea82f9265a46fcac692a3222e4a948d8956d17ca556c5fc929d182a460cabe92651a0643c474c91bb23522fd48db8bdf16c62d845eb8659057252b406955d98f6e1ecc47f92d728925762850c7b71f7e4be427a8e7d214253fc9aa4d69973235a2976c86d0f862fc45908a9d21963c4c3db940b158a55845988fe7144627bc94091d7151e2a9c5608f21165a3e548ce8eff15a255bc59491b9233e55cc5f48bfd1e561eec730888b21d246848cd927910fa21c4043844d25da2d848d994072ada2f947818bf91902320c8dd83a11b522fd48208bdf00a6016485652ed911611345688f2b1cc22c847898ac52ac22cc48748fe72342466c511928123ae2a3c5538ac11e422cb47ca919d1dfe49e443892ed220a46fc0f1958d1d21501e43687c317e22c8454e90cb1e262b14ab08b311fce288c4f7928123ae2a3c5538ac11e422cb47ca919d1dfe55bc59491b9233e55cc5f48bfd1e561eec730888b21d246848cd927910fa1edc3d988ff10e2021c8d9956d17ca3c0c5fc8c811906501c1cf947b237e51fcac6914503c63a426b4cad1296221b47a487c310fa21c404393651ad24f4ca1c88749c8b27544eb8e4527413a465908ac12ade2ca48dc919f2ae62fa45fe8f2b25463d7c88b8c8119064a941d091b12ada2f945fc91bb17ea2f7c74890ad236e4f345b0547f96422a74511886d219627544f791bf2b1a4a8c88b92a51e5639844458f13158a558459890e91fce46848cd8f1d165a3e548ce8eff24f221c404391b71d2251fc8dd8c072892419473692871f22017406990410576352c00f4d69a96221b47a487c310fa21c4043936515a2288c444910f1a020dfc6478385183621fc3db847b281610ac23a8cf108fa2fc43dd87b313de2a747958b21111639849e98e7d1b7250e40a78f5716c23b7ca248d651ad207dc6a6924b1df2501c0818a072a554f4e79594b110da3d243dd88891a0221c423a8cf11cc2222c3e18bf116422a7443e910f10e6432c78987b708f6502c5629561166243a459c8fe72342466c78e8b2d1f2a467477f927914460dfc64784d306ee0e14215847d24ce23fc863808713de3efc9e9908108de078c0ea8f4f265a4a848eb8a8f154e2b04ab78b292372467cab995a10e4a5674879955b237e55b4ac69593236156864458f872b423d3499892171aaa50146d4809726024102887c08720364d927a4c871010e52c443688891e92443c83c8127025221dca6e8f7f0c3221bc215954d223246f44458fdf09c244e4963887328ce47649148fbf2112351c7a7887d0e5a5544796d10123b93f7e437842b1efe41e44388fb9070a041443f9099240a4dec6ad815d1fbe21f288cc88910de10ac7d58889296221b4093887710de10ac30c8f7f025241e44388fb9070a0ddc1c1810510fe4264902937b1ab6057443e945f2232351ca2e922b1bb23efc95987251cd6222c6e58dc90eda3d7473d8e671e5a487aaa6d4b110da443c093887729ba21bc30c8f7f1e9221c4043888924ce11d423d9551208e21f47a68d472a9a418c76086610cc6222c6ac8fbeaa9b3d2488794dd2a9a52c4436812710ee186443788891efe499c43884752aa221f46a38bf122ce1c9438d904719e211f423d842b21362b440948c8f1732049408f89ef153a3cac5908ead25fe432c40690f322a24ca4445887516c2053cace844d20e644dc867901f240a3404511819b1ace34c460d8e6115723be4aea52ff91123d2488794dd2a9a52c4436812710ee21bc2158ead0c323dfc933887108ea554443e8d4717e2459c3928cf108fa11ec84d8cd315a204a45cc8125023e021c4f78a9d1e562c8487488731676500471792ff260a3efc761888b1dea42449d18f5d27ee3a847879565259e2cc47f391a12336563c43a8b6325da4cfc0f4919723022b1477f8aa71e3a49e45608b2d2ade3e545949185237255cc8d98be92ada2ff45f28f1b2a863bf46809182ab1f52c4436910f024e21dca6e861910de22247bf926710e211d4aa8887d1a8e11ec04388731c5e3efc44593a31e563bd4982940116763d24aa690471e9a33c48b3847d0856426c6698ad10252323c5cc8125023e27bc54e8b21226e34048348a232306375c77e8e6b2b1e37345b09517aa2e569aaa6d4b110da049c43b861910de22247bf926710e211d4aa8887d1a8e411c7a6847b085604a483c8fb9070a041443f9099240a356c7b79119040e3efc915888b108e20347969012a9bb443c7a4888929ba21ba97ed06322724b1471954dd824e56cc43a919310ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1eec4f78a9d085639f484c8f7f0bca351c84d8ad1219e222c97c913710ea40ac831907f0cce56f44398dd91b7e5552815c87511164e8c7958ef51e9252c44368889085645146b48129191e049c5cc88770f862fc43dd8cd30f6e27bc54e887116423ab485a902b103621cc59d948f280255545119577293544de3db87bb0f8621f46a3887108f6222c97c94231e563bd423a8cf108fa499c0938b9910ee04a45f88cd311fe431c0438b210cc644dc68092db1d5a288c8c18eed278242d485d8efd16765004717881b1cd6394c6e69516a19f21c423d80871f7e053c8678d651dbd426673e8871111211f423d8d69024e21dca58886d1e921eec47f90c7010e464cad9906310ea4264333887322da38bcaaa92c725fa5334a6c8e6aa13321d42158fa7111539f6a58886d1e921edc438888908f6502c215847519e211f46b48129191e049c5cc887720f21f0c5f8887d0f76334c3d988ff218e27bc54e8f2b16423ee41c2837701fe041408384d3183639145038a231a0239f47bf85e51fbe42646a39335213651345438ad1240a222c77a8dd91ab64be491592b30e4a206c9d19423230639ac3b68f5d1dfa49546e58dc91cf64fdc7339309243e2d8c80d866320924e1a73ec12710ee21c48c995b320c64d5481a90af20fe39f26b4cd6910ee40a40ef886e9ad352c44368f490f8621f43dd8871010e22246b48f7f10de351c8f88e35237a50cc4454e35a3e22224437842b1c6a3eaa9e0c87311164f047768621202138d68f894b110da3d2444487c310fa23fc438808706ee0e0c71a888910e252c44368f490f8621f48f88d691efe21bc3dd8d47010e222ca19c8711f9e48a4a1951f19ad23dfc7a494b110da2224437842b228a1eec3e1887d1a8e21c4043847d23e2222c887906320fe198c333954b2b8221d49978872a21f52c44368f490f6e1eec6b48f7f11121f0c43e886f1a8e21c423d91f111164be4215914505f24cd496c85e511fe021c8878d391fee4c849b28d731f96464443992b32b613fde4448871010e35a4a58886d1e9223fc3e1887d0bca3dfc437842b25b24cd48f887b70f76351c23d888b25f2443c69c847d228a3fdc43a932f10e642f48279068a65f1f0c43e932f2b8a4acca474ff7911221c40438d69296221b47a488ff0f8621f42f28f7f10de10ac96c933523e21edc3dd8d4708f6222c97c910f1a7211f484d8869228a0c1ca3e887f0f6644dc8f18ff710e62034ae793869fef21c40438e2f1fee4d9406d80a12591443e4458fb9221e21ccad8880d217a3f243928dfd0ef2415a8f8d4b110da35a47a4886f10e2222423d87c310fa3dfc3dd8d47010e3efc0a790cf1aca3b7a6b4c86f111235a42158fab10e222246b491f1237a52c44368f490f8621f447f808706ee0e0c71ac8711e6238d49b2538790e64e1c73651f190de22242158d691f5635a4a58886d10e222247a487c310fa443c439838306ee23fc215888b0f76431c04391f5096621c47e78f3124524d940a78d491b2e3efc7358e671ed2123c8f84d6990de21c4444847d296221b47a487c310fa1eec86380871ad2418c74b86630cce21d4439955526c6558a74bd54b20c610ac43880871d2e21cc89c90689d2f222c215887108fa11ec71793651f7e3a5c8e38da720d1552e831887108fa11ec1bb84d3221e21cc333866126aa42bc73ecd991ccd35a6444842b10e211eca58886d1e921f0c43e87b70f76431c0438d691cfa552c7fd932103be4d9423684f525f235cc7e588731d5a42f27e5c7c310fa0be41838e0f214e21d432f945aaa9739f46b48889085621c423e94b110da3d2447f80872a96494482e887f1d5a478c84e88691f9636b443993992b6136b67fb8dad20d13f2e4388d69296221b47a488ff20ba42744348889010e408402c945b23c6288c2158ead24a2552c60d887f173239f43db847b281611f43e18bf110fa1eec86389ef153a2c848748fcb219656c44068f130e4a1e143bc8ac521e6323c42a95612502113c59891d7210211bc54781d505f22a9c9968ad1158246fc78e956f2b1a2cb459492a32346469488b91a1233a4a9c8cd8eff233e49e4ab98be917fa21c423a8cf108fa1f0c5f8887d0f76021c7958d0120d212d47798ff72a7246ccaec8be32ada2fe45ef95189cfb35a4444842b296221b47a487bb218e222c73e932103be11b427390689cfb35a4a58886d1e9223fc928905d0b5e16fc44494b110da3d2447f87c310e211f4445954b10fe3f2c043902100b2306c5cc842b10fa1eec8638a9d15a239f4840846f03aa0c0c17c932d191e1f0c5f88b2121963c4c3db887108f6502c5629561166243a478e8b2d234646848cd8a232542475c5478aa7158255bc59491a5233a3bfc93c909d10d2021c810805923c6222c23a8cf108fa21f43dd89ef1e5634048348e61096a3bcc7228ff7237e2ce4ac692872b923a4273ec889296221b47a488ff2a96306c43f8b9910e2021c445847b1f7e38bc59c886d1cfa3d5ca24814f085611d4678847d0f8621f46809069096a139472292ed191e0d5418183bc9f9721c484e88690856021c4398fcb1fed35a6444842b10e211f423d94b110da3d243e1887d0f6e1eec3d988ff218e021c7dc838506ee21fc88788731ad23bdc70f8ffb2642077c9b282f91aaa11b46b98f2123923b0ca35888b1f92) (q (ReplayFast.packedGroup 6 0x4582ad9c88710e256cc73381ed1a9221cc9ec852f1ed221f41ae80ceab67221c1a3917d22c2049c24588772b66190c439503190de21c40438889085621c480f888708ea3eac80f88871ef621c4444847522623f3c818842b248e4acc8fe958b1f7249a48c692cb23e940c6438886f010e41048188f7f0c3247e40938876a06321c4444901f110e11d47e7931f1ef644c4798928510d2562c92392b320624c6c8fe8e4720824acc23a835d06a221f4adc86f30f7e21cc94581ed091221fca538e669c8f21c404388711112407c443847527d621baa53ce6b0842529a820c8711112407c443847510da571c4375177910e4c6c24590c7225e21caac5d58b20f221c4444901f110e11d443791772082391c8fc85b50b5e16fc043905b1f9e3cc47bd917d250a21fc98f902110d23ac40dd8d8b1af6531ca9d887d0dd61a4c9c4922523ce37d4a309597218e474c8ea915f204a382c6f491ef0c263612acbc871110e11d4043913123fa11b47a695971d86222c8de90b4a98f21c4444901f110e11d443790411c8e416c43f80871f9e41e48be91f90b6a3cc481081bb1af6562c94288691b164c7ca6392471c16570c89954c786ba531c8af504190de41042dd81df10ed410683c88711112407c4438475010e3f3c79881b722fa40842da950ea043408482083770706438a8bed17d110d416e444887120f2021c2d2905aab1721b48bb886eab2f1204acb517790e2222480f888708ea571a80fc871203e4c7c8bb80871f9d407e80f958b1cfa21c4a58886d0ca61ccc44493111efe391c043917710de10ac84d88690a5240a48988f7b298a21fc6bd8feb28ba47a2a62d1772989391e83c85bb23f1562e80f8871111252c44368e7d2622562c7bf91770ca61ccc437842b213621a42948e47286621fc7f5952f1af650dca2e8ecb1ff621cc1fa91d923d135ee7dc8faaa3d3517c8448eb109c247a46bd552fa62252c4814886ca86745dca624e4790d214a443b86170c263eaca628fb906fe391c43f558b9efe562a80fc88b203e21bc8bb8871111239f4a58886d0e664c447bf958b010e3f3c2159433205254bc6a384b31e9621f2814cf7f0c3240a280fc889203e10ac437501f91164c448bb94b11cfa1ccc444901f10da21c47bf909b10d221bc04390290c3250cc796501f9116407c9888f7f0d1640a280fd3111efe45dc73e8733296221b4438888910ee16ec30c886f08564ffc434901f286a351c796887d1a5254ba80fc87110ee4c44a58886d111221bc21593ff10d239f439985bb010e18647bf9177203e21fc7f5945328ba3ee47d54f2d8ca64204234903d1e9e354c796531191124c44215886e9af70dfc6bd54059116501473384b5242d45261a19148a21344244385311a62239f443894b110da194c399950b010e45dc43781df20de50dc7dc8faaa62339f4a58886d0ca6542c988917710ee46f4928538790e620343db87b3270e1f94ae7550b9cfa16ec83c950f10dd4c464459177296221b473e865310e2222443780872622077c8379433210141be438902f1f9d4c46445886f22ee52c44368e7d0ca621dc988917910e945de4449177085621ba8bbce7d0e6652c4436865310e222248b391770bda17c47bf906f2a1641e423a92672a3a21f496c9187228a0bfc43f90290ea2185c30993ff2bb545dea858127296221b473e865310e2222423a926720de45dca85907910ee40b4928506f911241bc215886ea0df52c44368e7d0e66194c438888922ce41bc7bf888b2102433c437506faa16049ca859079296221b473e865324ce21c4444847520de11ec43b92512b66418ca6f886eaa1721bca878e7d10e2222423a94b110da499ca8e887d0e66194c8b387bb280616eca8595b11efe17c42f686170c2621bc215947d287e3ddc84d887f0ea2576aad8c86f10e2222473e87332a1656c443994b110da194c2dd847524ce41bc23e947310ea383c928887310ea07a497e932aa8e7222421588711cfa1ccca8595b110e6499c23a94b110da194ca3994830b76021ca8e887d22ce1eeca01847b2622197c7fd81df1daa41a482d945b23c60c1c9588d47264238bc861887f1aa2572c9648e7b1f423b12a85d4831cfa21c4a58886d0ca61ccc043888908ea499ca8e887d22ce1eeca01847b1116542c7bf85e510de10ac6a3947d1eee44147df887f0e961d4443a8e2f20d24bcc851550ba90639f443894b110da2224437888b0b7611d4933865320de1ccca01916708f6542c928931120c6537aa85c42b0f76077ca859320a90739f42dd8871111211d4a58886d24ce547443e87330ca6459c3dd8f8728063ee41bf84d528ba489c8c38f7f2906211c9288ffb10dd520e7dc8e7d0e6652c4436865310e222248b385bb0f7611d4933951d10fa5174a0194831ff621baa41cfb91cfa1ccca58886d0ca621c444491670b760dfc26a91871efe0e1443f84d324ce11d4837847d24a22414a414e7d911239f46b4886f08563eaa6b4ce7d1ad2049c43b812920f252c44368f490f8621f43dd88ff218e21c44448fb9020a464c7bf8fdf10de222c2158d47237a5134902881b029e057476194632169464e1c1837701fe049c43b8871232656cc83191bd10ea222c25b90af2b0a399c6cc842523e939f64378871111211d4678847b1ad2049c43b94b110da3d243e1887d0f6e) (ReplayFast.packedGroup 6 0x39ecac8919717323dac5478e8b1dfe4b5c5539279158e3c745968f951ebe563432f8a22ab4721c423e888124d6568c0a9888b282e4b52a1ed1551efe407c7c68880a14b407c44090a510dd455680f8881025221c4043901f110245549bf886eab47216c933847d08ea568ca1e8872a2ab455480f8881281249ac444837f209621c46bb886d0c9e3dd4830887d22b647bc98f8fcf1f6e505c933847d29f241f4445885b2932197c43a4d77a2aa407c440940924d622241bf904b23be35dc438906106164c940f39135228600b46b755c790b6568a6b7c86f02a610ac6b7515590e2021c80f888111120dfc437842b1f562e645909155153a21b44448871203e2204a04926b10ee193c1bf904b2b8e369c8308d7d10e6432c7898ad1259e2cc48748b391fce46848cd886f23be0c0c43e87290e3e2fbc8e08c1b10fe324423d847d08ea33c4680903110b6218c7de888b1cc221d45b08fd525aa197c83991971cf6288c8f1909d1dfe3dac6a5886924f24b5c77c852f1fae47bc2e4940aa06321c4444847d203e22041bf88772b8e5024935915510da193c8258da720c235f4439913920ba53e26bed3c3019635f47b4903121a9571e437901f214a22028aac86f203e2204a04926b11120dfc825887102a645546d390612b8e11f406894172a4d455680f90a511013cce79984b0a23b222c2478395242d502680f8881025221bc80f888111120dfca04842b1f555026a0491f910de50240ef8876a81321c4444847b2812407c440837f23be21bc88e931f02a6056c0a7886d10d2193c7b29155085642948448f7f23de423c7cf511da03e2204a04888906fe477c437911d270a364ca73908f06aa21f2a73c871111211d4933940910de459c7bc886329ce222c26892e09b27407c440888906fe50246c9911d10de21c43228873010e43546d3842b20d14e1643781df2709521632788630f76459a9c2d409203e2204444837f23be0d549c2886d0c9e2a745cc8f7f10e2222423a8cf108fa11ec933901f11020dfca048d93223a3404568886f19222c84874887d17de423ca428f7923f6218ca738fcd1f7a222c73084b309a244b47338b611faa3c541cb83991db247cc8f791592066432c31a8f1316724b0c6c492cf1fd221fc60d805d035a2cc48cd8869156e3f9c2e49395158a465ca248f1d1dfe2cb493c8f9524f64614ab995311b8a495c0fb8e6aa06743544394ed98a5e21a402e8ed90225495e0ea81e310da3dfc80f8c9123e647bc8ac85d7258621fc60d8d8900a601740d6888d10d217246e28e6b0026495a6c4c875203e22041bf865f1b114b0e43a901f11020dfc32f92c2a70b076c4375409a03e2204a04886f10ee077c7c65409a8123d3c437901f110222241bf88711206216c4318fbd10ea10ac18582fb06020c0c7d5944f10fe21f49339385010e40cc4369337251614d48fd886923a63d340ad805d21361a5484f846308b6075492091cf1a9e494a8e7c86910e2407c440837f0cbe4272819c889203e2204437940910c610ac9c2830110fe076c8198869239e354a9c2c8711112407c440837f10de50242158fab08fa11ec181887d060221fc42d888b1f9a3d3c9c28087025253ac73390ab10da4a2c434815b00ba044c76c9397208542ae43881532156365c76f540990de407c440940910ee04b40ef91f8a81321bc80f888111120dfca04842b1f55502680f8881025221c4437901f11022224a04865122ce4cdc436815308ea499ca01847b1e564bac181887ca81321c4444847b28124e1643788711112407c44090c7266e21b40a99385251a3caaa04c871010e222423a92671e9e21bc80f888122ce4e9c327887310da054c9c28edf10fa076c437886d02a6021ca04916b215621fa7bdc2412411354e438886f02a6407c440842b206621a46a990c71e5648f406392289e5721bc0ed8dd49cc339847954db19b623caa876d0ed1e553bd677a8f2a9f1f11bc4658466ab1706cc0d593d6aaab222c83e956aa39f3d3c181933725161ce443e54fb8cce3f2275bd07f1d6d49ce98f815302b649cc4345441a88241aca7d8e6a9ae348fc91e8d71239d55eeabd9322a933193c80f888102521f0cad1949910e6456caaa9031a63e47baab0cac52ac1534e5478ea2a96f0d1ca5b5285883a44ee89d88869f6b3ed4266501f9112407c215886ea03f407c942888b10be21dca6981df10dd391e7b48d971e614a169428e4710e222248fa84b3010e221c89892f523fa1204735922910dd4a1680f8f0710dd391e4388889203e11d44438f0710dd4e6e73381f11b3139064398e41273549a69599268a03f21c40438889203e221c723886f10e211d42158faaa9a7534c43b4e479c8e407c443886f10e2222423a928510d240c4ac58f8f1ef643ec1c2887f218e0ffc90a4f8fa566236c7c74f7b87060ddc7bf888710de3dec438847522623cc48b08dc31cd6108c8208e671a920344082914b1bba47d2820cf7f22fa04148a58ddd23e9391e4388889203e221c23a8fcf263e21bc798928510d240c48638e47208256cc0f4887327b214bc1ff887cab6721bc43a95b310e2222480f888708ea10ac7d555b390e2222480f888708ea3f3c98f8f31250a21a481890c71c8e4104ac58fb9070a0ddc1bf838310fe56cc817912f0c9a21cc43b81ed293a399c8ee91772566))) (q (q (ReplayFast.packedGroup 6 0x21d49928f3326723e74a48887d1f1e541479e94171f1647ac6a295071c76463c7a684f10e5656048fd54919d76022ca488868a6733aec18183ab075a21f499c808b200d3eb67d4886f110e2224a04886306fe21ac6ce91f508f6216c4458fad218e4cdc2378fbf2872197c43a4fad9f521a0c6be886f110e2224a04886306fe36748fa847b10b6222c4818fad06060eac1d6887d267247bc0ed931d2aae40c443a4fad95a222241bf886b1f5a50e432f88749f5b221c444886306fe21ac6ce91f508f62c84510837906e6216c4458fd519e2340473088651922240c7df8dbb1f5a077c54e91ef173241f40ad958b205e21a455b89ef1eca14bc72283a71e2e21cc59c865f21962d8caca507d910e222423d885b11163efc1bf886b06f20dcc76f865f10ea07cc733907d242e36547b491d124ce221c42d888b120619dc32f88751e6607cc83e8e67242e367c7a680cf1fc247ea6cec42b10dd35f6444886f0856221c4448fa91206216c4328c9110c633c46808e6110fe50246be8d9d10de21d498f837f10d60dcc44591f508f63ccca548549282e21a4221911d252552a6443886310b622247d4940923ea11ec6be886f264a222ca5484f11bde56068639580a953221c431885b11123ea4a0491f508f635f44818865192233c46808e611b3a21bc992820924ce3aec43a931f16420dfc1bc83731f72222ca5491eb00fe41f471d9105242d38ee4378873111621d475d886b10fe41f4ab58db703323e2ca83858d231e38ec0459536a31f21bc0ed8a9d10e6432c59c887504b22e6499f8ad11d762d8c510886b1faa21fc4f78e452b2a463ca1354a990de222c03f8f9d20fa485c22d91049bdf221c4448fa9281247d423d92671206216c4328c9110c633c46808e611afa367443a931f06e6222c7a691fb229a360c2478d9f1e7e221c444847b10b63ea4a048d7d06f237bca54886e9bdf2754443890310b622244328c9110c633c46808e611f5250246be8d9d041211ec98f8b2106fe0de41b9888b231f21d412c8b9904ea21cc8658b3916c628844358fd510de2b448c781db03c64cfc79e8a9d1f16022c6978def00d23a9c07a95070b1a38ec3948e8993de56526cecb6310ea4c7c59090e906fe28841bc83731f72222c7ea8fcf1dbe135423d91d103e607c40f4907d1cce3efcab58873167236642478d9d1e9a432c7f49063046a09d4139823704b2505c7358bd724622adc5038b991d123cd42f092a123363d6c54e91d71c9639442e4956510de2b449048a8f2442558456281e31e3a2a9c16b8b31165a2b047808fe71f2a55bc85c9197230a2ca4ac68eff2ae646e4acd8be72bae2f8c8d9927529ed35f66be8fa8a063197c4354d7d91120dfc32f886a9a5722241bf865f10d53e7683c807f1f395026443888906fe21ac42d888b096e197c43a4fa991123ea4215886e9f53221c7d48fab10ea502432f886aaa0b11941fa83e91e7d4576350915ca64b0de4a6f94a9264a3724a82559b90ea2d8c99f959aab0746dc8d895829f3b22047ce8d2a9adf22242158faa9f1f110c7c74e3b90ea1c8439c872b10fa39a4a8383031c76066479e93291f1f0fa47c7548d91021bbca465143a18244d67589568a0330dec80c5325911621d425b94df295237246e18f8ea933221c81e948f22893cce43a885b1112222c137847d08f621d442d88651f7a222c44084d329be1244a54541da83a21d26bbc3592096197c6bb8875224a45e497a888b10b6491aacad28123ae55945628f1d165a3e548c29573151e2a9c560956f165246e48d9956d17ca3abc5988fe7232e3bfc874919923362fa493a95d71e3654fcabf8faf2b29401698f815b200a21a27ffc4811ffe3cca7bdcf7b23e953e69498fcea90321b4a409152a2b73a9443550058ac64012906d14d1cce07dc9064f75a99645326bbc65f238221d2825c4751111505e758918e9f173e2c92d5591a7ce4532738c47511114b56437844d286a22349028d3124114e6e099812311193e5e0b48f9710d95506aa091beabaf2fa4aeb506d90ea4394836939aa95321d44458f3d26aa41b47df94a8a383222421184bd201145261f69148a7cb21b4aee85c727c9484e43e86f324254d4e83186670cc64d4c43953ff8d4647128aacc1d05c2306aa02d4052459568e7469476a14b429473351e1a09e4782830cac12b1a2aa297dc8732a9e4beaa7ec30729f9477e7a78468a87b1b9c91550dba1b621b26f0d1b9254e2cec88b90cb1bc1369e4379205084e463a852ce7b1eb953deab6957ea7cf4f9c4394fc190da174c29193cea427484c43e50e1a1c221b2a04c8712812221c23a8888a03f46a493f91829d4b21bc752901f110222241bf8fc09d4b5024443887108ea222281bd037259611b2973d2471b864582a40c7bf29024b9aa04c889203e5024752890929ee21f2752cea5203e2204444837f10de10ac7d54ea5a03e22040948871111211d423e92672812407c440837f1d4a42946d3943d24d6477c830830310fa021c9e188732b8e222c5908ad1203e2224438888106fe5024a1e90a520c249ac8ef830310fa021c43795a3153a11f47528da7278621cc43690cb1e264b3c59890e916723f9c8d091550c3213449ff89ef1c8a4a045f791c1183621fc680847519e232447ea84b709da13ac1ca92d510ea2d8473093211ce2) (ReplayFast.packedGroup 6 0x21b454e8e7128723644933847d09a2465c7898cf11d764e34888924b1dfe2b148c194e119023e5c6b18eb11e3a2cb47ca91852ae62fa4aeb92751e3641b43e187bb0f6e21f4669942327c63bf45f193611df23c148eb8a8f154e2b04ab78b29237246ccab6953f191e32443928781275941b69ab808b10d1417693581db10d94d5625b935529c609bc82e941710e53b46444886d02a648f47678dc71da211ec2158f3e9da322240a983f71e7e4494711533790b635dc4435413954e2aa454f90cb2b1936d644086eb0eaa402aac1c1df1a8d5236778887eab5f56bca464fe39112222c2408fe3220621d27fccf7f0d0a480a7f1cea51fc6456c4378ff91112222c435887108ea4024a2784b51f72560c43f94bf070236d41f3941310da4cdc9f5541390e2120423a83e709624acc440886128263b448ee54138f7621c423a90790b663aaca09887320da19248a6918f1e62365c98f8e3a9b6b222443884751b6e36bc4458db52275560e444888b10e2402425a944f08ea3fe4240958323fa51948b090c707de21f49598d8710da1bb494588691e120d1c73355839112222c4389009096a513c7fc8e872b064bc448691ff218e0fbc1f6915910d2056c0458fb6a2b321f4436928b0a5e171c4159289297547fe7dc888910e211d424084b11b0e0d6443884b12566220443091dd20f216cc75594b528263dfc436887323fe41b43249159229a391aac1cfb9111221c423a8ff911161204ac184b125663ffc44086ef03be21848d24fff9f722224438847506f63ffc1a98f0910fa524c43455839f7221c41f6887d0dda560c1bd8f6d10d2056c0458fb69fc721bc2158888ab071bb4440875503be218439691a59d5647727fcc88911163fe44375103911636dc6d78259096e440a7fccdb71b6a4bd46d7842b03be3fe2751ceaf2542475c8df8f0b1d462b1478e8b3323162aa4560956f165e468c8cb8eff24de46648cd92a3222e2cac8d291852ae62fa493a95d71d72560c7ecd18b2546445c9528fd921962cea750cea12b1a4a8c88b92a51fc540c6ac0828ea63b21dc0ec92029c5338a481e555787ee555a99bc15310ee51a40ec80bf0182064c6e884b0ab03077c4375457a4ce515a95fd04f257d35be43a887303d2507497d506d868e120c258525990ea222c25b8fa724b236948364e1391021ba44008e13245553c6440835529e1400e80188889f1f221c7d48f8e9da30d641ae8ed09a7f22242158d3f1add463e438914d1f6d4abe43688ed255d515e95994569c773da40c394baa127387470c95cb90fe2204ae58e69212648aa80fd3a3203d35164368d8b2975546e3dc951b10f939065428f97150d3ec65f28fb0a4c307649304ed19da221f29c3c8ff270d4416882886ea50b10949425547aa8e221aa92d525110d3c4670b8f10a76336bc9d852d588964b52a20d44110d93cae795886ca70f4e1c445520da41a21c29e8cf4711114abe957886ca8eb51d444353e5a7ca4f42aa3c8612a8d3a7674e886c9dcf109c7734dc19b5e370271ece3d1c81562e6ad958aab8f571c4434f8ba4ce518aa81d50311113fbe7f788889e23386478854178c8a3672935c64f1b39455e443835d22ad5066ab2941929a555ee0d2957aaa37431c3dd951aaa8f1ee4aa34f119e224d6c43552b3a56649ac44050619f2a469459d8b2921964184ab754cf91021cb4a675475a18e4e9c823872d0c9251d2ac3c86d07d648f2acdc46d1d8642fa777cb6310ea4cfc7578b312542475cab28ac51e3a2cb48d191971dfe27bc9379199233621cc59d94011dde3e548df91851d725634ab991b32b36561aa1ec8810ece50f2a83d50723d53a763238529279d53d6443880d29e93ae67858eb91bc141de44086e920ed4aa69a793f89eeb06ac7ba503fa67a4d2a9ddc87303d24eea6c8c87110ea3cf473581f12872449492d8d91207d3c9e43b826124054aae9558f2725523a72abdc19b2af555fe7d8957f275646dc952911725462ae455b81a3032e42b2a82c865110235dca608fa8a1f321cc59d9401254a462c87c53a190e207a49b0515b8cbe456a7f1d1b71fc6503c5b15599817e56626a4cd4927414b363998739259a22027c7c86511014a5675d926708fa571ca21887310164a549e14f9d9f723eaa99cd1f5209621c280cc88910ca220480490191f513ccea919324a6fb4df444553259d624812a25d0cb153a56529efd3df10dd53d6443864929e94656aeb8f1b17e221f44388c1d10fe323c5f29195289654fc8a68e2e9d5321fc60e8ea89a5727bca008fe49f5b50ac438535b94124d6c5034dc19ede370491f500190ee04d4800529990e201fc94c4dd59baa555e1f595569b3b367443853ab97ce2f7c5fe93aaa1af0b746024fb197f62fe4a648bdea95f3ee43aa94af20d14ad6892888710e607a48338f3102ba023c8a68e6b238e4ad42458dc7202536766ce864310da221c8258ea510d6197c444887510de44948e0815327d64fb403f808f23fa491c98d8e67018a12fc7d891f51ba2435a6cec8731d4a21ac443904b0cbe21d44379067029e05748e08e6b09124bd48fe4d7d86ea138295dc887068e4aeaa04d1d120f53ea6443886310b633c46808e6110ca32444458889120621fc7d48fb906fe0dcc1bc886b164250246be8d9d23ea499c23d886f1f5a3aec1058d2b0412)) (q (ReplayFast.packedGroup 6 0x3f147528a21216e2c8447c8ad122b6222483f8a9d276e21cc0f490671e62057404793051dfa3e1caa7941d1cd64a3c05c80b5014e4c847d78b991ddd3e1e680959122f23bd4678918319a63674892958111f24e4499b93b710e6419c0ae93051dfa07a4798808f1d76500498f936116763f1483f8a9d11164e8c8028c8f111210ac7528a21216e2c84568915b16c64cfc342867317323e1c2f185e51ef248e47a69143150a404c05c91c713de12fcaca8f9929224ba28a1cec902fa39348a14f8790d221cca008b3b153a222c9d18ad1267e2a1c7c38f4d291e47b4294852f1d11523e543887328022cec54e8ad1267e431c3e1948f2b2a11ac4f79367018e02e4064901d249240ec8098dcb04da09ac696956903024e940c292971dc93e1e75d888b27462b447c39239218e1f0ca4785f12b2a11ac4f78ec3018e03242c1924524924b446e59134a76f3f14802917911163d44444842b224a42dc7528667101a4edc7ac94e510fa431ca47846b1ff6494430986170be217b42f28ecb02ba056c9948ec310d2413c7e48f990ec61db47dc938f23ba48ec0f490751e62023c860929f0d9a38949a79378a183528c860887f1d620dd4ab491c71cce3e846e48dcb243d48ee4348763271e1d9c3b5923b26664b44712853f1bca448a765d06720f64744918507f911210ac0a98f7aa66f2224215958110da054c7bd5591a722367485b88f92b02456cac89337110e41fc436815320ce21cc7688ecb218e1ee491e803f10f93b2e765917911153b4643695810e5a21f476888a71ec541fe4438fc5216e222430c87bb08563dec98f815302ba056c9398f61240221a47b4907f1ade4acc3bd908b23ea3eaca3184b722720ebc1bc9243111652b49c15591ab2221b40a98db720f55646ac88ff12b022224ad792b3085644948e08f7b248e45840ae94eeab5f3fc46ce91251f8a23e4ac088892b5e21fc21b91c11ef63e7499c8fab02ba421425f83811cd64f2c43e55919fe236748928fc511f25604444842b2b2245f48e08f7b1f3a34fcad7908502ba21fc43e8e6b1cfe4f2e8a493caab23186485b887303d2553c7988d3f2b2145f69c88725103e2224215917d11161eec6ce8fc5216e3a9447c95810cce3dec99c946302b647847be81531eba1dac7ce8869263e454ca7dd3710b124d2a8bec889096e47d27f8cd9d27223f148ad8ea5216e23e4ac08889110e3fc430c87bb22fa4c7c0a9815d02b648048a988691ed241fc3928d6f29f6378c8bc8619110e222c72c94f51c9257326f1c5d11bc622242158f9d1c2553ee3bb91790fe653ec4454e138f7618647098527100245e444593f927f640fc9b84d6f8e4a1c6c89290b71d4a21cc0f4954f1e6250746b78ebb1cd612646e78dc3229a486474184bf10fe4d749afc75526bd41fe44488870c3210ac3dd92391e9a41fc6cc8872a0ff221c3dd8ecb1fde222a8bec88908563dea7f8c887272236747e288f92b0222244368ed127d600fc05f80b710fa3fc49b595af1f7221fc21b8faaa7233674ac0888127224016444842b1f560de48fa84bd298221fc8459179111642dc8928f7b263e054c0ae815b10da39ac8448869260e0eac1d6854910fa4014297900727963aec798917d01a2474483f94aca72322046ce88f92b02222499b842b2721371e91e8dc71d9d4e467e29125110e220485b888923ea3eac8458f7b097a12dc1bc931f02a605740ad927311163d844368e6b10d23da430c852f279621f419e93911eca49448318667229e4a3a7b2c52f10fa220409a83031ec94e4644391d1040a41fca40d4ad019d4cde85b95811112470489293371f56422c1bc93cb1ef64c7c0a9815d02b652044368e6b10d245249c84f7b9ef641ea9e5d14d27954cde21588889f8b3f14440933722f2222a6cecea510d536deac0888908563deaac0d5811d4a21aaac0d5811efe456c44488f91b6e367444394cb08f611f47de90e510e607a40ed886d24d64944aa7941d1cd64a3c9629349097e471a962d28f10e6222421591c7014e4b1481a8d8f20d1415643981e9110e415476f886d263e49ac3dd904d1b33553c6b750e591123674443915b11f236dca658fbd08fa11ecac08f7f282e494487290630cce44e46cc544ba89621b29a4d3491dbd3666445888908563efc6cc906924b248740d58da125353ef67de84d309aa076c80c886ca1cb0824a0b888908f656047bf925120c6199c89c941d21ca40d473581af11163e9c7708d8ea997532c0ed886ca997222444394cb216e56047bf950524a2199c8bc888aa99742dc7bf887303d242c48338f3110da06ac0ae808f2a0a553ca0e94cb1c6639ac24c914c9b3b36dc47c915b209636746bb90b7a82e49ac439886d03d242c26bbcd77209656047bf925120c63dd4333917911153dd643981e920ce3cc49f38f749aef3c1c6bb88809b3b412c4448d9d1f8a220499b90b71116120425b8e2323e936766ce95811efe222492890631f1e412c43981e920ce50740d594cb25693e3e825866722f2222a6dbc14f03e236dc443904b20f536de4448db71e0e3ef44408d7706f6076c7c7886c9b6f07c40a781991c8236dc6dc8db32b022e648ad8b63267e2b44757926f16422cc48cc919b1d4a288447c8f7f1a0222249aa888b1dea417492890630cce4d4ca65925b10e62cec6a191d91fce) (ReplayFast.packedGroup 6 0x3dcc25f93ca9d0f4bec40f88252566367443b815d029e22248e08e6b1fc63a1c23a87bb02b621a40a99079024e4a24435887d07da452425884891b9e21cc09a88810e4a42947b48fa327e2492443f8f4f0a923d9c3aa86a11cba4fe4ae6911f22423fe2852c88110d6215c0ad8153263e367443b888923de4aa47fc887f086e39fc8019463097e42948a0535fa6be21aa97dd2fb1d4a21aa97dc7bb1b3a21dc97d88571fde095c43994f5101a48e4a878e211d4a367443b825710e62034a71885702b621a483c9515026a220489e852729f621fc3aa943d0dde4fe49fd8dfd0ac24c3486454fba4ce095c43994e310ae222421b900327a23e6c8f091410ed653ec7ae513d9b3a21dc09a8e2120f23a94933825710e6538c42b815302b64c7c444913d255221fc80187f523c14aa644088690eaa152437792a89fdf367443b81df24054bee6ce887711164bec7f7904d23ee3c1c9a04fef9b3a3fbc0dc900ea09b222444584b70f76054c98f8d9d10ee499c23e820b040e515c8269127201e3cbc81791ef03563da412a8da9019d3676444915b1b3a499c825847b08fa3a94443886b11f24c144319581263e054c105815b040e49cc7b0886d10d23da49358619290a1eec9ab90552566411c31894f5019e5254445825921f956066ce904b110e4c1443188891d4a21ac47c915b08f6499cac08dc124d641343dd842b208e482479f819f2a9e53d488188889b83370444090231da2371a6e0c88908563702768c42b1111408e4368d9d2096221c982886324ce56048118ed110fa500c01f923c9b8f56046ce904b111211ec79f8dc710da48240cf8887260a218c752886b11f2499c8ad94169b8356044448d9d260a3a9443588f922b63702a0bd4170cfa21cc82a81e921b641ac05b8dc320254beea7182592929553e443886324d6413430c887320aa07a4aa792fb1dae05b4957808b10d13706904819d032a11ec79f904b110e218c752886b24ce37049358619209a4b64823910329ea21cc0f4954f1dae3f6c17d830b214d440e4459103096e3b74a4a4dc1a41206740cf81991e7e48144368dc12b0e555ca7984711a76436c91f887d05f621cc6e890e12b8e537c6ab956aa60b22246ce8ea510d623e423d958122b610ac9828881260e21b40a98dd4a60f2224215904b110e3a9423e847b24ce49ac96c93070416056c0a7820710d23e9c42d8f7928ae411c7a6880d10e638a4ac5908908d2517c843921b20d24d9c758843f1b4a34bc7dc9507292e4f0c809550790d61cac2b19506a7874f0c0678d25273538a6825888724d6499c42d9047101a21cc7a68e2928ae3de40ad8869040e4c7c4448ea510d611f423d830306024b3443e887f0a5e401c875938f252a3a0c1d691c72a22497e92f90129f4f412c443888908564b64935847b24ce222c25b8fa71b7640641d290471e9a55aa983d26b0856221c90492051e7e06640ca819d27ae4c1c6a0830105f621f47d494431e9a4a64853880d2aa9429e43981e9214e40ec809826d20a54c164448d9d1d4a21ac47c904b08f62c84933958122b62d8c982888710ca2224215933f2aa23754436533f911210ac902920903324f5c8aa8f4f1e7e3a1c758888710ca334c99f8ad11d5e49bc59891991d4a28844358cf11a0221f45f8930724aa0fa498a82ff191e3cac8828f6f1b92372c43f926b2932222c77a8a8529ae1d54959871b0e4a4e8c8c189ef24564d6c3ae8f5d2542475ca698a8f158a3c7459691a3232e3a2c93b93a110d237fc9fb93bd271e17242e390b91cba47ac83086a11bf246147d289d71d2a00fc54e8fd91d7246c48d58e9325dd4e869b0808b274200d4ae8942d10e54ef67438869277a37fa982d04b110e2194444842b1d4a21ac23d926702a6053c436955110fa4c143aa887f05fe4224a575305a096499c0a9886d111211ec0a7815b153a081c105931f1d4a11f4590888710ca55445f8887d24d64c14444842b19a628844358cf115a22d8c680933f29324c54959871b0e661c94882935b11163bd4950918323ae3bf496590692ad24c1c6ff5569a6ce21f47358f3d2ad2507421f921b1aa2369469793592322033c69e8d23259137fe43e931510d221ac1f490cd1b9650a47a7887f245615243ae8f5d271e4d3c8f58f691bfe483c7d152cba62a413c25e84bf21124b2c9948e6b060638cc4398b3b2762095c5cc4d9dab0222246ce88f91f8a4494ac8900508564e4444391c11ef63e7499c92f502ba51349599036a7232224ac8842b1b3a44949c88fc511f2560499b8ed31ef63e7499c846d08ca0574965926909614cde99b93912b2245e444593a31dea56046ce9005191e3f1447c8ad122b63404678918320fe1c6c399872d0e4a21f49ad90b721623a146d7815d1dce4b8ca688da720f621a443f8eb11d6e1d548ae50b1911210ac892931528c64ca285bc87d111210ac66991251f8a3a9451090b7164221cc0f490b120ce4e847988a9d263e057475d808f260a3bf47778b9904ae4c8498a91f5016a4b2c81d4eef97e22d8c99f8eaf24de2cc48cc8b3b1fce465c74592a123ae55945628f1d165a3e548c28e9524f227bc4399401237e3ae48d98e9310d23bbcaca956d283a2a1ca068ea92a9e178c34f94a2a0ff3404ac891791dea33c48c193372722222c9d195811b3a40146478cd3224a)))) (q (q (q (ReplayFast.packedGroup 6 0x50827eacfd525ba222aa7ac9d5014a275aa88c1a51cd539b630186071cd95036a068872a6bf4c5443f5283a506566a95cc86d03ce4ae28e0c86d02a64ae27b8c3811ee14a8e95190b92b19401e2979006a09f413c4444ea1a18e1f0c43681e721ed544ea898880a3c3478475091c09d4747847514db59b6a4702a25d1c123c2512aa09d1e128253a96752935e9d73478475c4f339e664702a91d523238143e68f090f89a574784695535ba6b647026f0d1e11bc14c5e8f09316ab1b4784ac64f0ba3c23c2a8ebd1e123ad3aae75591c0a2e33a948b85377a6ee47029fdd3fb2381503ea0791c0a68b4d148e0534b9d4a4d2a9a7cea5269d4db69b691c0a71f4e3c8e053519d4a4d4299ed33d238144ae89591c09fcb47847f2518ba3c2462a74fd1e11d3d44368f0910ca36b47848da5129a25247029f6ceab2381405680a91c0a00f401c8e055478a7e4702a74c54523813e067c091c09ea33d448e054b58ea6470297ac74d238144963aa91c0a62b15248e050cd91e24702931c5b3238139ce2d891c0a55b159c8e0530d8ac247026fbc58923814cce2c891c09ec723dc8e054cf8b4247028f5cea523d54aaeabe92aaa40f456c4445409a81221c2ad1d5a324fd456e8ad847510e1498605a9012a2b74704752915b03b23e34440926120f24c74a468871240e4fac9fa815310ea3aec4348f3322e13b36959928922c152368e08fb90eaa5232903c87108ea054c9f5907b1d7608d47678eb1240d3b3e75291711b3a21d26b0cd611aba3b3aa1cd15b24053cf679e91c09fbb21b40198fdca5f3474479854e3a2b63e34a7155358c9219fc79388729fab3f54a9a8880ab372b44ab750bfa38214fc7c2886e9d5b456c437546d9f72413c834547589c647d28add15b10ea36744384f3d9102217480a5261a4c221da8f0cea514414706752886aa353456ca87886ea5af4b5c8d44e3d90e6192471e4d8b90ee0964901544f95a23c72a71cf0723b936766ce88771f6e077c444914710e610aca87900f2406222ca71944f101a362c8e091e124ce11d47528f3d28ea11b409a946d1d5a42fcacd92f9029e50e405f923d0c923b32a36c42b10e62034a3a84651e9e21ac83c8fb928da5134a67922b27f61c9443e87670eba3d7417f8f6310fe19249998df7208e174c2e885e5261a17a49568e73111d4786a2788891b16367443b8fb703be451c439920329c610ac8fa91e124c63ee48e0950f20f243347a783ad23ba2204396887d262a449476151c19b3a21dc0ef8889240610ac0ae847b23ea08f4868544f9b3a21dc0ef8889240610ac4439009047a513c0ae90d0a89f22242158887289e11d46ce950f23824bd41d690cca5eb2224215944f1f7211d46ce887703be403c445950f20f2402c7a790cca383222444391c108ea4acc923912525e9362e7838f3d9b3a21dc44081352a1d43366ce88771f6e077c444842b219a3cf48fa84bd210d3ede7db88871b3a21dc6c5886d03b22224a3494b5228e403c7c6812710e6222c440886b101a215ca74887d2a8e1cb46da908510fe10dc88054e99b1621b40a994e89f6f367443b8d8b10da07640a9888908ea47049308fb7224a4fb405f923c9b17362c6ce8fc69b17362c44484752a2210ac804823920f5362e6c594f52a2241ec11c8889085647d26c5cd9d10ee077c90154f59b3a21dca7a888b04b24ceaa7acd9d10ee499c443885729ea21cc0ef9146a3b72b448ed551182ba053ca888e6b1b3a21dc6c588871fc6222423a94ef1d4a21ac0ad886902a64c7c743887d23ee095c43995b91efe47e47c6907927a147de6ce887702ba053ca888e6b1112362c44384751d0e21f40ad886902a64c7c8fb9127240656e40dc8f75221209148044d8b82ba053ca888e6b1b16367443b864910e607a412b928f1b3a21dc12b81e9111247dc90180b5035606e4798847d1f7554466c58d9d10ee4704443864910e607a412b88891b1612f40cf8255084653bc6ce8877238247dca8891f5110e04d46c68da524ce19244408e3310c24e72a77cd9d10ee362c0ae814f29de221c324887304ae07a44449411228e06ac0dc910908fa5074735928f1f77471c25f82551b4a41a2a0ecd9d10ee05740a78d8b29de221c324865310e607a4a08914703724424105888908fa4a2443e81ab03a604840988257224e207441388230f764acc0ad886902a64c7c25e941d2a2209546d291c71f76033c7b4802f23ca3b247b3887f26b249749fe93bb08a243129fec88b0fc64ff29acc2d105924d62884c87304ae222488491f5016a12f49b754efa566222423a882b23824584a7792469b17053c0ae88891b16221c23a91c11cd64f1c95992e6a78f362c4438d9d10ee05740a78889238239ac7f1847502b621a40a9931f278e35144358e8710fa14bca5d9079026a4f464408db510ba1bcc43f91dd086e4f42743c88707da455a6a2c127010e35126c5cd9d10ee056c4348d8b1d0e04d483c92fb02ba053c44491c11cd63f8c42b84750f76054c98f812710d6373c8f781df1ff2451ca718873101a390c41c90b3255221fc21b900327a247843f891dca16722248598803257e400a6e7c8810a5e3da443e835d07da12c46e793f1249221fc7a7948a9b1705740a792fb111236748e08e6b08ea1eec0ad886902a64c7c8fc94bb037214bc6c591f510fa) (ReplayFast.packedGroup 6 0x3bd2812d0251e795286a508888a33b467477f5279aaca4b3c5988fe723462cec59690cb1e3a2a3c93c5131a24a21fa8add15b10dd4716a5a91c4a7ff1c94a5a880327fd456e444915b110244c4a46847510e144c6444915b110244c442c8ead10ee4f8483c912710e64ccc91e9377024204c4438949d08ea3b3c43f91d920ea3ac4a91928910fa0d7473f932728a2489c8ee876d1e9e36ac733848b229212c473591c7243e0a9415582b7249a0b446ef888d03a6452a6d5c87f1afa0dd46d554519112456c440913110b23ab443b920710da527443f93e1247a41e4893887326664ddc4388ecf1d624a2443e94510f764c9c73f835d2a4611d483a91d910561ccc7d58375238e399c24591491cd638547bf828526ae4f9c7f68ec924fa57741029544a47b21a491e8888a24f2224a4e887f086e21c48ad8881226221647568877240e21b49f09079247a21a4893922723ba3d449bb8ecf1d6241643dd92e4a24f22248ad8881226221647568877247a21a4a4e887f086e21c423a880d240e21b432493e120f24acc41487330e5a21f4a288e7f1f560dd4972922b224e4cf47678ebb27b6367479891ef10ea47447b4866b2901449e89387f12242518c42a533d9112456c440913110b23ab443b923d10d2551ca4e887f10e21cb443e8e7f267a51449f09079240e10dc41492e524561bdc83b882508ea2034436864926ae174c2e890c9268a19bc9e48d9d0c5a518c92788551cc638243f593e50b921424908533da2b62204444913110b23ab443b949d10fe1cb443e945127c241e49038871086e20a4972922b0dee11d47d5837520ee4c9c43686491dd24ddc73d8ecf1cce3ac4aa391491a6e39ac70a8f7f26ae174c2e890c9267a19bc2b893c89c2b452c6ee8e14a5cb220442c907710da19243b5875d26ee3b3caa394e925c95276438888922b6220489888591d5a21dc9f09079293a48ac3ae923d10d24ddc98a8ecea2632224437842b10de22248ad88811d5a21dc438847527c241e4a4691311d9e3ac469b941510d24c5443f928910fa4c9c7f152e5a1924d5c7bf861525ca3f044475289910221bc783907925124dac82c91dc9a6f21c4437814f20f63594925545183be5142898c86f111221c423a8ead10ee3aec89892291fc7222c7f18d37201135d66ba92029c2b385444453e190de3ab49f054a59d6245c2a04d40910ea518c711cf63249d49f643791d924fa21bc71194a51f563ac4a84cfb91d9d49f6244927ca94b21bc7118e6b294a492a91ec87108ea50528adc86f1d5a4dfa9f6c87724063c9c89090f4aa1b543481850f3a80243cc4394e1588ea400a70cc71b1c32385470d888b26fa202cacf9462a63b3ab47c64d8ba91a567c44453eb90e23aec9f5847d02a63b7c75681d91b1621d498e8261288e448444093ed1e0e456c91e9509218e1eec2f58ffb246248cc7a7881b1be5542643a88731d76511c4408f072a124e9ca4f94570e4a21f401f94db080a064c2eb92331c623a0c6a4523d90e23aec0a9922903b22204783915b247a431ca4f92b910f948f691e8f2b007e56aaa89d1252a25567e9338475246d387670b8e1d11024bd4acf5333a66621ba9b8cf331d9d405e436901726e24dd4822533390e24ccc43f8ef7110e3afc8f588891d5a21dc21b8e171c3a077ca878f27287241e4445912128c63b6c4408f5125ea3d74396909110fa5344a174edba666530443f51eb9e0e53044404ebf9dee221c438933310fe385c70e8ebf25ea3c1c4448ead08f621dc0ef8eab1e4e50e48f5888b224221d47ae883f212250be4388ead10ee077c21b937f285e48ac43e8edb1f0a053c7178ef19e663aec7674ebf91023ab49bf4ef790e23bdc23a88889def3bdc44588711d5a21dc999887f1d06385c70e91d911123afc8018ef1086e3dc4440904f1f723d747e391211d860574884928f28ca122c10e8e6700fe3cc2a32c88122c25194959887d20163cf47a781df21114a3e4408f071efa207c91351099d5a41e4a874ec390e23ab443b8fc704ae21d4999887f11123bc47dc8fcf1d763b0c83c91a89d873ab443b8ecf1d623fca7e3cead1f8d3bde756887704c24cea752c87124523aec0458ea510d147ae756825724054cce99988889f0321f417f945ea6f72204783937aa6674ccc756887710de386470e8f811c2e077ca878f2720f2222c7c688810dde4fe2999c8711d5a21dc4378e191c3a3e040ef842b2a1e50e48a38f2720f221d44459333239a47ac75d8f8d11023bdc783888708ea5274798908d20160874766887ca39b3ac498a91cc9def3ab443b81df1e4e222c8a38875107e4ccca1c91212a1e41e42158e191c3a3e0470b88811eba48aca17909124463d3c77b887d0d9611a41fa91eb1d863aec7174eb990da2a7475c4f75954e2aa454e93032b19446e23a88869e7b1bcc79e4e73a0f239cc8fc531990fa10a498c55ada5664a249234ea9a4ce440475a9170a9934dfc7838880a4f32a9c56351cda39a21a293ad27524f253245f353c5abae3ec460a8c1d2afa21fc5f293df278a3aa4ad6505183be41429dfd3bf280221ca6c0cd8122354f4621b942aa0a33ab443b4e41950e2a147209050a3ef41e48fc500f83be403a743c42508f63eaaa06d0cb281947cea5c91f2a9df077ca3e51cd90de077c8e652dd97b20ad45eb54218146)) (q (ReplayFast.packedGroup 6 0x4c5443f93f907023eaaa01d31d10de53e44348e6700fe4c744378881291a498c8949171262a21fc9fc8eb11a6e500c7e78f31245240e40f688731bda533c8a5945f034a0bfc89d887d11161cbc8984ded90da191c440886f291a498c89491711bda14a4a748eb11d3a17548ab887d0e5e1bcc3df8583242648b42b68e11205d455e4379157218e4d2c9ec957b1efe452aa7cc15b29f13d1e44093f910fe3d1c9318e832bbe35f2a01d403110135f643f8d7d1b5612d47a79174a807498c98e93f910de44a4a4691711d623b1c438531da56e21bc438911b27f2533c98e888124c6500a739d3f91ce621bc9e28871289a51f495191212556415c8b88eb1229608fc71191d101863cc282bd3f91f723eaaa26d11b10e144c66da887f110221bc88d948d22e2402c75886f320b151f6a31911b10e14f16894911b10e153067d594c11f724f12a01d2670ca622043998f071aea500c3dd947d226251329e2d35f22e135d63998f0720794fe6215886ea03f1eec42b93b49e3f3c7c80f5289a5124fe2756cead1ae947368e693f8ab5b56b49fc54c99d5a5322763cec727f14cee756933aa40f481c9e253eba7d64fe2a77d4ef27f14da67569368a01f4fe4756900ea3ef3ab48fb52039d5a480a766cecd27f154d6a9a93f8a3c3481c8f04ea3a40e3a8aac1d58327f1512e903944aaaff481cabf51f99d5a47e2793cead1e4d400675690009cc33c7c730556da40e55b27afd2071ebd36c678f8db0a0b341649fc550f9d5a543a7c6cead1f193aae75593f8a24344849fc537f9d5a4dfa8c1cf1f230546de90391b6a28f3ab48a350d1a1a24fe27f9cff327f13e6e7568f8ca79f09949fc53f383ae4fe2a67c1df27f13ede09893f89c7b04849fc534f826a4fe2a78c25d27f1545614293f8a5473ab490152ab9d5a47e2746c1d927f14eae0f393f8a4ef481c5f18bf917be2fd460890e91fd249dc54e886d24f2445cad292a52bae4eac8db8c151d1a4aaa803d00710d138768ab924710fa4acc6da51d7a3ae4582823ce6710e245344388f311f9e07dc6de515ba2b6411a91cd15b247148de8ad9236a07b456c81e51fba2b647ea8ebc483110d466e19f8886a6970fb4443509387ce221a92fd31f24bd50dea1b92b69ed73ba47b54e179c2e424aa0ad41510e145168a292b6a103420495b5513aa262202812d02511013bae8278eeaa7ff4ab49ff4df79bee4d2a8d0d2072342466a8ccd2072332466a7f4d2071fd2466a940d28123ad4a8695091d6a33b481c8ce55a5a40e5692abad2072ae94096812885d1c393c4690391b723c24a949df91171e224a8a98cd2b70f864c62938d20724e13dae9fc8e691ed65454a78887ca19b505443853b5a2b64ed296ed2dd1d1938860a881eb1dbd497e9ec91e524be21caa3ac86f1d5a4cec2159474a96f52dc4434e0583be4fe2715cead27f24c7c0ef920322423e34783915b24ce52340a9886d02ba053ca0a88690f764dac715887d1c0a388440c90cd1d9e4d3c75d938f1e624ccc8e88e3d1f6e533c43a93f3279e3e6c82b943110fd4f3e75693f902a621b4933941510d25234767938f266621cc43a920322424c7c9a793f3279e174c75d8f3123a243d48f786150c3a493c9118e030eb638b47068e6d1c9a479a911cead27f24c7c0a993cf10da499ca0a8869291a3b3c9c7933310e6174c8f786150c3a21f47c6815d029e48ac91194310dd237c494f888f1c02479a866d3f91d5a499ca0a8869262a21fcaa390cd1d62054c8ad931f03be3e34783948d10da1eec7158e051c4220648f786150c3a4dac9e792032242222494f9425224621d46f38e01111e52cc3748f27245621cc3ad8e690c4637ec9f64e019d5a3e34933948d1c0241449154e019d5a1dac701875f111638049f64e059d5a4fe40a9886d0f76077c7c68f0724ce52348ee90519d5a499ca0a886920a23e343ff8881291a4db498f815323dd4db675a936ca97f4fe4437915b10e210dc93394bf1e0e505443494ef291a498c39991290a52381491c922723ba4c4c767858310fa1bdc75890bf1c063b1c817930b249640c4a5d950d23e6448472788751cae4c8ca04502fa05e43ac30a8dea9e3f33c48ad8cf2a84b10dca1290029f673c2c7ba52079d5a2e6a9fccead10ed5426a849068a56f4adc43850159102216480a8ee90e4a4bd49fc52b79d5a4adc440937f10dd4db69b68ecea56f21b47568877256e21cc4449207224a21fc2148fb91f663a1c78f81e710de434c0a98ddd2b325102903d207110e21b495b88731d5a21dc79e8889275e222c42c933303ce21bc0a98ff31d623b3c7ee88691f1a4dda7eec86d02ae4adc4398ead10ee079c9018ebb1dbe08647ee52b7a56e367443752b7a56e43dc43a4eb3a24a3acc43f50f7a1ee481c443886f1e0e22244368ead10ee079c43791c110fa054c9b694690262048479e9207110e3fcc868842b1a623aa49d390c7211e546c2368d791ae143de4369207110e3ab443b81e70e5a21f48e0886ea56f21b490388871d5a21dc0f3886902ae4adc43e872d111243dc445880d10b23a84045959f1f9d43de756887710da079c4348889240e221c0ab92b710fa1cb475090f7011600cc1f583f71dbe3584a968e6b096647d493393a71e0e21ba79ed0791d5a21b4a34886ea40f21b47568877240e21ba80fc88b203e) (ReplayFast.packedGroup 6 0x4dfc445908d11023aac8fc88592236480c89092b70f76451c43a8e1916c24aac7db8e3d2b3e52349b5926910f9567e7a7908d15a2222c9bf911b13de5004940940f237e3c2cab292cf24de3ecc563944f16664664a7892b723f21eec440885924ce11f4590901f165a2cec8d18f952b4a55d493a95d71e3649a443e872d2b3e20246808faca4d34ccc17f887f224a473498a926923b245c27d6cef52306222c84692b723f2407c59d937f202a39ec568940f0f76462488d89ef11024e8c647887d17de1cb46da887f183a3eb443493f70a5e474c34c9571281a2b04886956f222e2ca495392a5236646dcab6955d1f622f946088c152b523ca493f8f1f28ef51dc9c992dd27dd47e6445937f223627bc44093a3211a21646478ef5256e334ca6791f91c7a3edc444842b28724484680918323ee3ee4a46946d22024bd4a5a91251d0e41a459093bf26fa21fc60e90e92502386c98c935b276a46fc4398b3b1e163ecc8a394f12aca2b1c56893d110ea2d849678f1d10d24fdc7f48b31165a3f9c7ca95a524ea3ff4396852f2b3e3d3440495831bae3d3c8e986992ae25034a118ac1221a3bf4ab791171d462ca49538a9d24e2435ca614dd790e6533c6eb8468ab0721cc21594cf2b060bfc6ebcdd72112421c71781eb1abe49827fed281237e3c2cab28fb3158e3c745968f952aea307443f842b299e334c43e8bf12b063ff417f9429215a375c54e90891c823f94ac491b524ee3ae48d8956ca3ef533c444888b26fe446ca1c9121085622048fb908d10b24adc6ce88751ec648e498c9081228a498c8c3887f270e49a443e871b239a3a94999917126ee476675d886926c34d8401a821b019d48e684694cf1112222c9bf911b28724484215888123ee216470c923910e64ccc8ec847b26ee21a4045942b26c23884841887f04364f5c9bd92692a014ddea6791f9110247dc846885926ee4c54767887f1d624a247c051d9a666533c8fc888123ee423442c941523ea4764434936d26ee4c540ae8ecf10fe42247589289239548e6a67888911164dfca1c9121085622048fb908d10b24adc324880d276a48e49338f8b0e5a50548fa90b510fa21a4ac1936d1bae112487f511b9f1a2222846d08d22362222846d08d10e64aec83a8da3229a399c7989525043a4a8ca67886e9b4721bc444842b23ea368c7d5508da11a3e6ca67886ea11b423495194cf10dd4236444908d1f9e4adca5b8f3120f63aec045931f200e21fc437814f086e543c83c951501823b3c9238eb1229637748fa54b7a96e4fec9ec8f7f11023aac44588891f9e21bca0a842b10d24b9c70e814f02ba3a049d58f4f211247d29d5cb2127562a7495b90cb1e262b449678b3121d255047f391a1158a3c745968f95233a49d47e7908d111221bc4409371282a21a470e814f1d56222c0ae8ef108564aac66993a3191e27bc80587190e4656b49ad8de11a0247d4a508db12112376c6ee8b6121de30148aa9270a7b352dc4458881111242347e793ab256e21bca0a94cf10d23aac9b6852f263e4f64863916320194feea5b888b043e474489093fb10d2505443753fb90de2204a0a93fb263e38729fdd2b7211a14bc7e7888110ba1bcc9fd93ab2b723dfc30e94b90c2a3aac842902520ee3b346fb935121923d3491a54b7a96e2204444908d1f9e51d4a92916123fa389c95990931cde44ec8fa845f250a11640fb8eab2016501289dd4b7227612d46ae920c9cdf1bac737887f23ea3fd425990469c3b3f3ca678eab26d94b9e84992e723fa38749598dc910fe3d4c2374ef19102491c73592b321264036806900aa27712cc89d508da11a21f298ad315271e3b3aaa0d54122362222aa0c86f16722ceca6792ab2546089c10f916101823cc26f0d2a121962a3c5538ac12ade2ca48dc8de12a822ce27e7c88910de446ca46937f11014dc67c68888a7574eac88d8888a7574eac9b88f9b11014dc69d5886f11123aaca4693f49d6b3ad49b853f582a64fd47e78ef110d14b7696e8e669d032adc9ef8e80aacb559471f8e38a5af21fc60d92d69f1b3e3443a88711b3a21ba856cbd7215a0adc6994f8d90e23e3443e8d5b24c635d4440937f10dd498e3e192b69aeb356c6ba8653256d35d66ba92631ab63e3443e8739263a4fe44378f0722524334434921510fe3a34436910120723ac4a6094bf20b24772746d31d10de4fe47468153264a40e26bacd5b1aea21ba7c6c87110de3e340ae931d2616543a7c6c8711ab63e34399926326d221a498e93f9256e194c294886f299e3c1ca469039286e4db4a2e8eb11c56517aa1bd2b70ca61ccc93194cf1e0e5234a1b8d749f1b21bc44094cf1f194da6437931d2829356e6ad907926d221ba923d24725ce36f26add31d10de44a46ad94a527f2530443491f5211621c40ad94f91a6e492c83d8d83297a466c8eb8ddd048e3b8c7da8eea9ab74c749fc8fab10de4c7475891291f7245c483c950ea073498ca46912922e1529698e888124c621bca469129294a40e4437931d27f23fcca67914b10e2356c0ae931b1ce6424ca88503990e24c744378881291a498c894917127f240e473d8fab23ea368ca7c8e6710d20e049af5039a63a21bc440948d24c644a48b88eb127f240e48e68f46a07321bc98e94f910d240e4a0194cf1ce540e698e886f11025234931912922e2))) (q (q (ReplayFast.packedGroup 6 0x4db68008881291a533c755936d282a21a2895d2631c0a222443794cf1e4e21cc99d9121201e21d484694c908564004440926708f6459c8fd872d102221f47df912b209e12cca2b92f5224a3ba443f86232af70bfc711847107d239acabd814f21a1515e437888908f64234800888124c63e34a6491670e5a21f47df8e05225612cc78c904f299e3c9c439926723f620447a6945726764484a878fb71c7a3aac807887508564fcc8b88ebb1fe6567490494471a62388cabd83e921be11c48e182f929fa349c8b7559d9c0a2224800888110de533c7558f8d201e21d423d908d24c653248b3872d10fa3efc89584b31e3245c47f98fd3256e3c9c4399267276a43b4680918308fa1c94ace90cb281e27bc87991bf2b1a2ce459093eb153a4a84547941325062ca48dc91db2ada2b446478b6128324b3c5988fe72b4a2b1c78e8b2d1f2a55d4aeb950f1c7a2fc47db926f1fd249d45f2957f24fe3ec460a871b08564c7c0ad814f036247bc4348e6b156e141c9c783e922fe51c423891e12afa0bfc96b4ff39c0a4234444886f1f1a403c43a94c924ce40049f58ebb225612d4259904f08f6498c8b38fbf11021cb443e91fb28ae11f4a678f2710e64cec890950f1c7a10ac9f98ff322964c7c0a7920123de39ac3178f6907d2388c067847103465084a7e4f199112533c2158eb1239a3fcc43f814f05fe3c62895ce0520022204846926311123e3443794c922ce1c9423e926723f63d3423d8fbf256e533c7938873276a485c7c1872d10fa351c8078b6116722c8443a8ad1281e4a84a0c90cb151e27bc87991bf28262b1c78e8b2d1f2a55d4ac692cf24de3fa45988fe72b4a49d4ace90ed22564cec8908eab0856323c680906923063ee49158f4f0dde1ba437b847121a621fc1f48a9d1f0a4a0c9ab8b290c6646e473a91db219255b4aa3920722e239ac75d814f269a3b7a7dfce051112400444094cf1d564cec215943509ce3efc90492051aca3ac476f8ebb2a11498e702888910de533c7938b3910e63e348078875211a2b44a878fb71c7a40044408eab16c24cec2158c8f13de4adc3dd92630f6e1ecca7790812ae221fc27a84f309ce4b5468091f5224a47347308c8129ea499c590847d22e24faca255413a8263dd443951fba002220484691fb121e456a9f9ce0527e64f3c90150019c0a40049a791a910e938164378889085638149bf88811d5647e4439911b08f60574a468eb5219a21a28fcc88b26fe480c89088811d564adc84691f90f762164406901f24ce44047c5941527ea3df49728868a237222c9bf911b240644844408eab256e42348fc87bb10b24ccc70c8f1b228e21fca8992ab25664d8443451479e36222c846937f110221649019121256e47e43dd8e1926663aac7c292ab183a34049bf88811d564ccc445908d10b2480c89092b723f21eec8a388751c323c6c7c292ab271e39fc9e890252b3e53c4a4694631d6a41dc767931f02a63ac4aa394e9229636ac8e390b51e9a202440694011dd24054734922727fe1dac42293231c4647448098ec90ffe479473b9342a8034dfc4408eab26663e149559400a16b222c9bf8f8511023aac999938f1d9e53a4aa392ab2406448495b908d23f21eec42c8f7d216a1dac972923728032c84a0052379102216477490151cd248dc3f88803202d53c69bf88811d564ccc445908d10b2480c89092b723f21eec70c8f1b1f0a4aac73f93d1204a567c9338b21203e5004a788ee9246d4aae8929314a9e3222c8468f4d256e47e4933901f16424ccc9bf888110b2480c89087bb1c323c6c7c2938f1cfe4f44812959f29e24aac7db8eab28023ba480a8e69296a471476785091b023ac4799924d1d8e452c10393731bbe1ffc92f5401a28e2d8443a8ad111164dfc88d89ef28024a04a0791bf1e165594967926f1f662b1ca278b3323322cb48d195a524ea2cec7ca957517e222049d18e7b27ee462c77a91952ade55b277ac88b26fe446ca0089ef228e21d4a078b6115a24a048df8f0b2aca4b3c7d98ac7289e2ccc59691a32b4a2cec7ca95752bae3bd48c1920329e24aac7db8e3d23f2462444093a3191e49fc8698a9d262e566c59491b9236655b47d88be5182a55f495291b72aba3c7c6089476a54b2cec4f792a4a04b3c6cacf908d228e21d4568888b26fe446c4f794012502503c8df8f0b2aca4b3c7d98ac7289e2ccc5b0920329e24aac4408eab256e47e43dd918927462164647872d204a42143798db52836362c7a18d011cf63ee4a46887f183a3d34404880d0eda409c23e8b2116764fdc5968fe71f2a5694aba95d717c6434c54e93172b363a8c59491b9236655b47d88c152afa4e4c78f91b7254b4a9487c911727be390469553939f6e38f4602939327de4dcc7d08f891ccd434e0a990d3261e10147aa4ea3a8024a04a0791bf1e165594967926f1f662b1ca278b3323323f9cad2927523162cb47ca8fb71c7a3a8c7af8ab9156e30149c981a32af64dcc7d093469e37451c5b0908d10ea2b44445937f223627bca009281281e46fc7859565259e49bc7d98ac7289e2ccc8cc920329e24aac7db8e3d11023aac95b91f90f76216443e872d210a1bcc6c58d01291a4404404880d08fa2c8459d8b2d1fce3e54ad2957524ea575c78d8facaadf46cc8dc8b29250655bc54e93031d3d4d860459360ab3f) (ReplayFast.packedGroup 4 0x38f484694c908564fcc95b9209240a3b7ca238d311aca39ac1f490df08e2470c17f85d71c2e38c27dcd43524c63814444886f299e3c9c439933b2242403c43a908d299210ac80088811f724bd4a5a91251d6651b4743950310fe47ec81e8f6b10221cb4311957b10f950d6702888910de4cec21584e7286a3ee48345435911221bc2158e05299e50d49028eb120022204755900f10ea45c475d92291f7d44ae702888910de4cec215912b291a139c8fa548d911221bc800888122565234a678eab08564234a648fd310fa1cb49b591df29c53f4e702888910de4004440912b291a498ca678f27167221cc8078875211a53245688eab16c24ceca87842b1fa64adc6a3936b17e24db498f815302ba48048f785d7281e452c97c91cd1e3221fc2599002a5f33814444886f201e21d4a67936d02ba053c8008881291a4cec890950f1f6e38f4755842b27e645c475d92f923ea51d4a3184b31c4639ac0d183e922e5503e95b940f2542054c54e815b10d22c8493c95a52832432c5478aa7158e3c745968f952aea575c967926f1fd249d40ae814f1c0a22248008881291a3e347db8e3d191e27bc75881b122e22adc9868507255a37847ea917f236642e4788956d2b1a55747d88be52afe34048fa8c11182a12cc2778f291cd643b492a95a32305)) (q (ReplayFast.packedGroup 3 0x351c3ff922b25ca4db4933847d09a647ec9da8f83290d4b96800908d111221bca648e051102533c7558fb9225650d4396887d1a8e1ffc91587f90e4a1c6c9318f2710e610ac0a9815b029e057443492e5212e39fc17f8f8308e20fa473584b32006485c9338f4d23f5425e43f90971c6e4c52807cfb9286a44ac9318e0511124004440886f299e3aac8078875267610ac84694c91f563a1ca81906922ce138c38d872d0e4a21f46a38f190ff21ffc8b88ebb02b6053c4348e6b261a0fa49c595ca9d7738144449001110221bca678eab201e21d47dc94351e3245c475d912b1a8e1ffc3fc8f2710e64cec890950f1f6e) (ReplayFast.packedGroup 2 0x8711c0a423495b8fb92a6a533c4374fb99f7244ac9318e0511124004440886f299e3aac215908d2992403ca7191671e9e1ffc75691f4a01f403c7dc94352256498c702888910de533c793887320022204755908d29924adc396872510fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000201010000000000100020000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000201010000000000100020000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000201010000000000100020000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 113, 128, 172, 180, 189, 252] 0x1000000000000000201010000000000100020000000000001100000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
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
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)

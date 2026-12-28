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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x123896)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12a64d498)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xfbdf025c)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x1568fc)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xe75c738c)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1458da)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x112e1e26a)) (leaf 0x1c236464859)) (.fork (leaf 0x14622c42883) (leaf 0x11c888))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xdcdb224a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x134e624c2)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x108e0a264)) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc33837) (leaf 0x2023fc788ef)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x12c828)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1656c3298)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x11ee36270)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x340580a012223044010) (leaf 0xc6d8630a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 34 7 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 28 2 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 37 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 51 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xd85a9350)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12fe584ae)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x101dfc260)) (leaf 0x1151cb)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1722a44c889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xed5d3254)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1488e0)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11862926c)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19226444885) (leaf 0xc057923a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x12781e)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x142854)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x10ce12422)) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xf75e725a)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x173ee02a0)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x124e42274)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x16e2644b893) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 11 4 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 47 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0xd5da4246)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x12d653278)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xfe5f525e)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x2b7)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xea5cd252)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x150e9a28c)) (leaf 0x2023fc708c1))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x114e22442)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xdedb636a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf216424819) (leaf 0x1408d0)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x10ae0e264)) (leaf 0x1b635469853)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xf4de23c2)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x16c6d129c)) (leaf 0xb21240c809))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x12163b272)) (leaf 0x1d639471863)) (.fork (leaf 0x16a2744a893) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(inc h 10 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 35 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(start h 3 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 13 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 39 1 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 19 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x12589a)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13e8cc)) (leaf 0x1e23b474871))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x105603262)) (leaf 0x1be3446788f)) (.fork (leaf 0x1ea1f43c875) (leaf 0x17a2ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xf05d93b0)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x15e6b5294)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11be3026e)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x19623c45883) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x128820)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x145e84286)) (leaf 0x1161fb))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x10f617268)) (leaf 0x1c23646b899)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xf95eb25a)) (leaf 0x1822f4588a1)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x1538f6)) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0xba1342580d) (leaf 0x128649276)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644b819) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 18 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 42 6 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xd4da2246)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xe214426849) (leaf 0x12c651278)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xfcdf225c)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x158880)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1298a2)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x14685c)) (leaf 0x2023fc7c8e1))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x113e2043e)) (leaf 0x1f236464899)) (.fork (leaf 0x113183) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x12681c)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xc216424819) (leaf 0x13766727e)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x109e0c264)) (leaf 0x1e234464851)) (.fork (leaf 0xf21d434859) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xf3de03be)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x168eca29a)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x11fe38270)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1a62cc4b893) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 10 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 35 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(prev h 19 3 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 31 7 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xd95ab354)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x130e5a4b2)) (leaf 0x1fe3bc5786f))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1c23745089d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x12b826)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xda19431825) (leaf 0x15aeae55a)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x119e2c26e)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15226444809) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xe2dbe24e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x142e7e284)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x10de14426)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x102a03) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xf85e925a)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x152874)) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x126645274)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e25c49817) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 11 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 30 2 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 14 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 41 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 20 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x124898)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13d84a)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1005f925e)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x2bf)) (leaf 0xf21d434865)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x12a8a4)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x153ea028e)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11662526c)) (leaf 0x1f636c6989b)) (.fork (leaf 0x18e25c47887) (leaf 0xbe57523a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xe05b924c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13be704de)) (leaf 0x1f23a46c879))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10be10266)) (leaf 0x1b634c49853)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xf5de43c6)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x16fed829e)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x12363f272)) (leaf 0x1d638c51863)) (.fork (leaf 0x16a2744a885) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 22 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(start h 7 (by decide))⟩,(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 29 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 13 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 39 7 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 26 2 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 19 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xdbdb024a)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x133e604be)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x106e06262)) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1e43b857) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xf15db3b4)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x161ebc296)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11de34270)) (leaf 0x116a2b)) (.fork (leaf 0x19a2744888d) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xe5dc4386)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x148e8a288)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x11161b268)) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1ec3783f) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xfa5ed25c)) (leaf 0x2023045e841)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x181efc2a8)) (leaf 0x620b414825))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12964b276)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 12 4 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 37 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 50 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 31 3 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 15 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 21 2 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xd45a1246)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xe214427849) (leaf 0x13c8c8)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xfc5f125c)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x15787e)) (leaf 0xe21a428849)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xe7dc838e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x14ce9228a)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11361f43c)) (leaf 0x1f23846c859)) (.fork (leaf 0x3043085109211421841802) (leaf 0xbb56f238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xdd5b324a)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13f8ce)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x10960b264)) (leaf 0x1c234464891)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xf35df258)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14d86a)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x11f637270)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1a62cc4a893) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 10 3 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 21 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [36, 40, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 44 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 28 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 19 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 31 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xd8daa352)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1306594b0)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1822e450899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xee5d5254)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x1576a7290)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13783e)) (leaf 0x1c23746689d)) (.fork (leaf 0x15222442809) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xe1dbc24e)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x141e7c284)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x10d613424)) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xf7de825a)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x151872)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x125643274)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16e2644b887) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 11 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 47 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 14 2 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 41 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xd65a5246)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x12de54278)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xff5f725e)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x2bb)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xeb5cf252)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x1478de)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x115623444)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x12e23c44887) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xdfdb824c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x13ae6e280)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x133836)) (leaf 0x1b635c69853)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xf55e33c4)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x14f86e)) (leaf 0xd212414809))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x12263d272)) (leaf 0x1d639c71863)) (.fork (leaf 0x16a2744c895) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 10 7 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 22 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(start h 5 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 39 5 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 19 6 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xdb5af24a)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x13365f4bc)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x105e04262)) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d42a835) (leaf 0x1f23d45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xf0dda3b2)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x14b866)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x1388c0)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x19a2744688b) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xe55c3250)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x144858)) (leaf 0x2023fc7b8ef))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x110619268)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12e82c)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x154878)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0x128e4a276)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b226444819) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 12 3 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 37 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 18 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 15 2 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0xd55a3246)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xe218428849) (leaf 0x12ce52278)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12f8ae)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x2b3)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xe95cb252)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xc217428821) (leaf 0x14fe9828c)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x114621440)) (leaf 0x1f23644c859)) (.fork (leaf 0x3105209411822042804) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0xde5b524c)) (leaf 0x1ca2a452825)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x13866927e)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10a60d264)) (leaf 0x1e238468851)) (.fork (leaf 0x1f21e43a859) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xf45e13c0)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14e86c)) (leaf 0x5a09406805))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x139842)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1a62cc4d893) (leaf 0xc958b240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(inc h 10 5 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 35 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(start h 1 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 13 2 (by decide))⟩,(up h 82 [84, 114, 18] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 19 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd9dac356)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x13165b4b4)) (leaf 0x1e23bc74871))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1318b2)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1e43a855) (leaf 0x1e23a4588a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xefdd8256)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14a864)) (leaf 0x70060))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11ae2e26e)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x19623c4688b) (leaf 0xc257d23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xe3dc024e)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1438d6)) (leaf 0x3f43f07d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x10e615428)) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xf8dea25a)) (leaf 0x1822fc5e841)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x17aeee2a4)) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x13b846)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xd0599244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 11 7 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 36 7 (by decide))⟩,(up h 120 [119, 116, 56] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 18 2 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 47 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 14 6 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0xd7da8248)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x12f65727a)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1308b0)) (leaf 0x1d63346584b)) (.fork (leaf 0x1e21c434831) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xecdd2254)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1546a1540)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11762726c)) (leaf 0x1c23746d89d)) (.fork (leaf 0x15224444885) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xe0dba24c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13ee764ea)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x10c611420)) (leaf 0x1b2354698c5)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x12d8aa)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1706d95b0)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13a8c4)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0xccd92242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 11 3 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 40 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 26 3 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xdc5b124a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1346614c0)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x132834)) (leaf 0x1e2384688cd)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x1f23a46c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xf1ddc3b6)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x14c868)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x11e635270)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x13a2344280d) (leaf 0xc5d84306))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xe6dc6250)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x149e8c288)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13583a)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xfadee3da)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x1558fa)) (leaf 0xe21b41882d))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x129e4c276)) (leaf 0x1f23c474869)) (.fork (leaf 0x13e2744d81b) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 12 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 43 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xd3da0246)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x13c848)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xfbdf03de)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x188f0a2ac)) (leaf 0xc216428849)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe7dc8250)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x14c69128a)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11361f26a)) (leaf 0x1f23846c899)) (.fork (leaf 0x14621441803) (leaf 0xbad6e238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xdcdb2362)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xb215424819) (leaf 0x13f84e)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x108e0a412)) (leaf 0x1e2384688c9)) (.fork (leaf 0x1ee1e43b837) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12c8a8)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x165ec4298)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11ee3646a)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1a625c4a893) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 10 2 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 44 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 12 6 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 25 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 51 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 31 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xd8daa248)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13065927a)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1025fd260)) (leaf 0x1181cb)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x17a2d44e895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xeddd4254)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x156ea6290)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x118e2a26c)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1922a444885) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x12789e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x1428d4)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61f43d83b) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xf75e73cc)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x173ee05be)) (leaf 0x3a06c0a813))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x124e42482)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16e27c4c897) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 11 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 17 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 33 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xd5da4346)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xe218428811) (leaf 0x12d6534a4)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xfedf625e)) (leaf 0x1d2344648c5)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x2b9)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xeadce252)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x14785e)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x11562326a)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x11e22443883) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xdf5b724c)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x13a66d280)) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x10ae0e41a)) (leaf 0x1aa34c49853)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xf55e3258)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x16ced229c)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x121e3c272)) (leaf 0x1ca38c51863)) (.fork (leaf 0x13a2644a885) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 10 6 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(prev h 35 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 13 4 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 39 4 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xdadae24a)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13365f27c)) (leaf 0x1e23a468871))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x105603404)) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1d432835) (leaf 0x1822f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xf0dda256)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x15eeb6294)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x11c63126e)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x13a23445885) (leaf 0xc3d8023c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1288a0)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x146685286)) (leaf 0x1181fb))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x10fe18268)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xf95eb3d4)) (leaf 0x1822f458841)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x17e6f52a6)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xa21342280d) (leaf 0x128649490)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 12 2 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 37 4 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 24 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 60 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 20 7 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xd4da2342)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x12c6514a0)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x12f82e)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x18ff182b0)) (leaf 0xfa1b42e84d)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xe8dca252)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x1468dc)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x11462126a)) (leaf 0x1f236464859)) (.fork (leaf 0x117183) (leaf 0xbc571238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x12689c)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x137e6827e)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x109e0c416)) (leaf 0x1e238468891)) (.fork (leaf 0x1f21e43a869) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xf45e1258)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x1696cb29a)) (leaf 0x3a05406805))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x11fe3846e)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a626c49883) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 10 4 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 35 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 16 2 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 31 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xd9dac248)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13165b27a)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x131832)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1e43a865) (leaf 0x1722dc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x12b8a6)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xea19431825) (leaf 0x15b6af55c)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x11a62d26e)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1922a444809) (leaf 0xc1d7c23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xe35bf24e)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x143856)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x10e615266)) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xf85e93d0)) (leaf 0x1822fc5e8a1)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1528f4)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x126e46274)) (leaf 0x1d239c648a9)) (.fork (leaf 0x16e25c43817) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 11 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 36 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 14 5 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 20 5 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xd75a7248)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xba15429845) (leaf 0x13d8ca)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x130830)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1e21c436851) (leaf 0x63e)) (leaf 0x15229444885)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xec5d1254)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1546a128e)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x116e2626c)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15222443885) (leaf 0xbed7623a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xe05b9370)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13e6754e8)) (leaf 0x1f23645c879))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x10c611266)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1f43d83b) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x12d82a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1d21c434829) (leaf 0x1706d929e)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13a844)) (leaf 0x1ea394718c5)) (.fork (leaf 0x13a25442815) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 11 2 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 56 [54, 40, 120] (by decide)),(finish h)⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 17 2 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 13 6 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 40 5 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 52 [56, 20, 116] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xdbdb035e)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13466127c)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x107607262)) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1e43b837) (leaf 0x1c2364688c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xf1ddc256)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1626bd296)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x11de34466)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x19a27446885) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xe65c5250)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x14968b288)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x111e1c268)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xfadee25c)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x15587a)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12964b494)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0xd2d9e244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 12 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 37 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 50 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 31 3 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 15 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xd45a1340)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xe21842884f) (leaf 0x12be50278)) (leaf 0x1f23a454869))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xfc5f13e0)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x18c7112ae)) (leaf 0xf21a42c849)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x129822)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x14d69328a)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x113e2026a)) (leaf 0x1c23644c859)) (.fork (leaf 0x111183) (leaf 0xbbd70238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xdd5b3364)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x136e6627e)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x10960b414)) (leaf 0x1c234464851)) (.fork (leaf 0x1f21e43b875) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xf3de0258)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14d8ea)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x11f63746c)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1a626c4b893) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 10 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 35 3 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(bitC h 0 1 2 (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 12 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 31 6 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xd95ab248)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x130e5a27a)) (leaf 0x1fe3bc6786f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1035ff260)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xeedd63aa)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xd219431825) (leaf 0x157ea8290)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1378be)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1922a44c889) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xe25bd24e)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x14267d284)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10de14266)) (leaf 0x1b235c69897)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xf7de83ce)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1776e72a2)) (leaf 0x420740c815))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x125e44274)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 47 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 14 3 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 41 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xd65a5348)) (leaf 0x17a2744d88d)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12de544a6)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xffdf825e)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x2bd)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x12a824)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x15369f28e)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13683c)) (leaf 0x1be36c6989b)) (.fork (leaf 0x14e25c47887) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xdfdb836e)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x13b66f280)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1338b6)) (leaf 0x1ae34c49853)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xf5de4258)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x14f8ee)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x122e3e272)) (leaf 0x1ce38c51863)) (.fork (leaf 0x16a2644a885) (leaf 0xcbd90240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 78 [77, 70, 94] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 22 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(start h 6 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 39 6 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xdb5af35c)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x133e6027c)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x106605262)) (leaf 0x1e2384688cf)) (.fork (leaf 0xfe1e43b867) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xf15db256)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x14b8e6)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x11d633270)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19a24446885) (leaf 0xc458123c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xe5dc4250)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x10c15d) (leaf 0x1448d8)) (leaf 0x2023fc778bf))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x110e1a268)) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x12e8ac)) (leaf 0x1822f450841)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1548f8)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0xba1342280d) (leaf 0x128e4a492)) (leaf 0x1d2394648a9)) (.fork (leaf 0x1b22e44c819) (leaf 0xd259d244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 12 3 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 37 5 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 31 2 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 15 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(bitC h 45 0 5 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 76 [92, 108, 12] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xd55a3344)) (leaf 0x11219b)) (.fork (.fork (leaf 0xe214424811) (leaf 0x12ce524a2)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xfddf425e)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x2b5)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xe9dcc252)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x15069928c)) (leaf 0x2023fc788c1))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x114e2226a)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3105209411821441004) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0xdedb624c)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x140850)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10a60d418)) (leaf 0x1ae35469853)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xf4de2258)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14e8ec)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x120e3a272)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13a25449885) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 10 5 (by decide))⟩,(bitC h 12 1 2 (by decide))⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(prev h 35 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 22 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(start h 2 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(inc h 13 3 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 32 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x12581a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13e84c)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x104e02262)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1e43a835) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xf05d9256)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x14a8e4)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11b62f26e)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x13623c45883) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xe45c124e)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x145683286)) (leaf 0x1141fb))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x134838)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xf8dea3d2)) (leaf 0x1822f45c841)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x153876)) (leaf 0x16e25c1b817))) (.fork (.fork (.fork (leaf 0x10114b) (leaf 0x13b8c6)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13225c44819) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 24 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 14 7 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 20 6 (by decide))⟩,(up h 96 [94, 92, 32] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 36 0 0 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xd85a9248)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xba15429815) (leaf 0x12fe5827a)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1015fb260)) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xecdd23a2)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x148860)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x117e2826c)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444885) (leaf 0xbfd7823a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xe0dba372)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13f6774ec)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x10ce12266)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xf6de625a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x1508f0)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x124641274)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1aa2d44a885) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 11 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 23 2 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 17 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 13 7 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 40 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 20 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 33 2 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xdc5b1360)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x134e6227c)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x108609264)) (leaf 0x1c234466891)) (.fork (leaf 0xf21dc33857) (leaf 0x2023fc708df)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf25dd3b8)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x14c8e8)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x11e635468)) (leaf 0x2023846f8d9)) (.fork (leaf 0x19e27c4780f) (leaf 0xc6585308))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xe75c7250)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x14585a)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1358ba)) (leaf 0x1c236464899)) (.fork (leaf 0x14621c42883) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xfb5ef25c)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x1857032aa)) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x129e4c496)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x13a26c4988b) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 12 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 37 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 25 2 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 18 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 31 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 34 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2432590c2930d59312e623884318962c8262ec07d00fe1a8460483ed1842302a623cc43188e3172625cc471896204a621cc6118861fc2623cc43188e1fd2630c7e90fd6317e035869b07b601c434c4c5d901e208c4128ba11011310e6218c3d0fc1310e6218b290fa1310e61f8c430f8130fe62d8c3f0f5d316e3d387a918ab315434d83bd0d32010c34f4c55808e1a7a626cc53189a2252629c887183e2222626cc4d1896311c441887118b2314c413881110261ffc3f980810fd1314e6278c4d187e310c5948c47187a220c62c888510da315c42c884118a61ebc3e08c550fa21f843fa4c5990e621c4378881898af21cc43888490dea212a62acc3f18862ca461e887310e22104421882f1062208c4078c530f5e1f043e887e10fe21fa43f580af08221a6a629c831105e21cc43887a70f5202c4209869a989b313c626886e989f218460b8862989b31346238c4b10ba217c424884b189e1fcc4098b211082314641786f310612c865908826989f212c42487e90dd61faa625cc4718961fe2623cc47187a1f8a623cc4716521f4a623cc43188e1f0a626cc3f1899310e61f8c430f6130fe61f8c410f3930fe61f8c4918761e1c3c4877f0f021dc43ae87570d921d62626cc4d1886311c6258c3d1652211c5908827108a20c441787b10f861f4c3f187f910261fcc3fa87e90fd61f843e887c10f5e1e9c3d480b5082a1a6a590cc4b187e31046218c47165230f45d08b21188a1fdc3c388110f3a20a43d8880d0f861fcc3e987e29897312c61e87e49897312c59487d49897311c62587c4988f310c62387b49887310c620879e988730fc621878c987f312461f877298931dac608876c988b311440c4c4d989a30f45948c4b188e3104621882b105a20645d0881116421fdc3f287d50f8a1ed43cf878b188b1dfc3698780964320643f486e90fd52e8640c87ff0dda2002626cc4d188e312c61e8b29188230fc40a88170ffe20045d0879f0f6a1f143ea87e50fee1fe43f487e30fa61f0c3d8879d16421dcc3c380830efd2c863b58b210ed92e866218c3f0f161e343c0877317421db2626cc4d187a2ca46258c471882310c61f8c3b0ff61ff43f487e50faa1f143d987b50f4e1e7c3c5878d0efe1dd400787570eb9311e6208c470f4131063ca8c130f2d313661e8c4d0fcd30f63ec8c1d0fb531365948c4d0fad2ca63e48c150f9531366258c4d0f8d312e6258c470f6e1ee43d387a10f2a2ca43cb4c4d989a312c3dd4c4d989a30f43d24c4d989a31043c94c4d989a31143be4c4d989a31243b44c4d96322c5c3aa4c4b987a311c3d14c3d988230f43c84c41988a31043bd4c45989231143b34c49962e2c543a94c47987a310c3c74c3d988230f43bc4c41988a31043b24c45962a2c4c3a84c43987a30fc3bb4c3d988230f43b14c4196262c443a74c3f987a30ec3b04c3d96222c3c3a64c3b961e2c343a54c3995ce1abc5724c2d985a276261bcc2d13ad30d661689d4986730b44e94c31985a2742617c9cf185b1a944e64c2b80121c5c0054c2980121c540054c2780121c4c0054c25800a1c440034c23800a1c3c0034c21800a1c340034c1f80121bdc0054c1d800a1b940034c1b80021b840014c1980021b7c0014c1780021b740014c1580021b6c0014c1380021b5c0014c1180021b3c0014c0f8d621a9c3614c0d8d5e1a943604c0b8d4e1ac435f4c098d4a1abc35e4c078c26002a602c6110015300e307800a980318340054bff8c16002a5fec60900152fee2ef800a97f3176c0054bf7801617640044bf58016175c0044bf3801617540044bf18016174c0044bef801617440044bed8b32001a5f5c597000d2fa62ca800697cf164c0034be58b22001a5f1c58f000d2f862b5800697bf15a40034bdd8ace001a5edc565000d2f662b0800697af157c0034bd58aba001a5e9c55b000d2f46003855900092f3e003855700092f36003855500092f2e003855300092f26003855100092f1e003854f00092f162988002978710fc0054bc1887a002a5dfc43b00152ef621c800a977710840014bb9879a001a5dbc3cb000d2ed61e4800697670f1c0034bb1878a001a5d7c3c3000d2eb600183bf00012eae1d8800297530ebc0014ba7875a000a5d2c39900052e8e1cb800297430e540014b9f8726000a5cec2ed00112e6e175800897330ba40044b9785ce00225cac2e500112e4e171800897230b840044b8f857a00225c6c2bb00112e2e15c800897130adc0044b87856a00225c2c2b300112e0e158800897030abc0044b7f855600225bec2a900112dee153800896f30a940044b7780120a8c0054b7580120a840054b7380120a7c0054b7180120a740054b6f80120a6c0054b6d84ba00125b5c25b00092da612c800496cf08c40024b65845e00125b1c22d00092d86115800496bf08a40024b5d844e00125adc22500092d66111800496af087c0024b55843a00125a9c21b00092d4610c8004969f085c0024b4d840600025a5c20100012d260aa8000968f03a40044b4581ce00225a1c0e500112d060718008967f03840044b3d819a000259dc0cb00012ce60648000966f016c0024b3580b20012599c05700092cc602a8004965f014c0024b2d80a20012595c04f00012ca601a8000964f00cc0004b2580620002591c02f00012c8600d8000963f00640004b1d802e) (ReplayFast.packedGroup 6 0x6840d486b70d4238e63218e309c6f1adc6eb8e309c6b077c3638cc09a4717f469186b29c67310462d4e318d0a1ada717c247052138b61cf838c9c57276c28789dc9c5327b44f781d303b21ae2713c6ab18aa00f42958e2589fe1a62711c291169e0bfc1b74e159c2a384a710c6a302d2028c0ce4e1f8d6a09a417f83709c3b0f841f38c0a9c37052c37e81509c3308cc11e8dfa9c2f0bfc0a64e158d561c7c2974e138a521aaa708c6810d6d383e302860319de1a72706cb811819382e2a185c29c131a7c366814c9c0f181c2fd83249c0b09e413e8c089c0736cc1a58d149c0316bc2e34dff8d3a0e9c301846e99bf0b4466f86a89bfb035421a8df1018537ee05180a718112cde3518197166e066a6fcc10d020a30326fbc3710d6937d628c851b0d7537ce21484351b4237c613486ac9bdf02ac69e8c0897b71ab42e38bdb0b8537b6084810b0d7137ae34d80bf0dce03026f4c69907221c741c74dd79bae193c3504de783f61aaa6f2c24d0d65378e08c8c0c9bc3017c0378c089bbf377c1b386b69bbf19ac35a83630d45377635985fb19ca19926edc2970d59376633286b29baf33941a186b29bab031434d4b5796ae2da45978c089ba71a846e7848d02d61a8a6e8c65d0d65373e0c086a09b9b0d5438c83509b9718042fd8dc986a21aca6e3c15f0d3d3716242848b1b8706643514d119a221ad2633c69f01ee319a6e0c0f7029136fe139826904de1ab42e18dbd8a7a1aaa6ddc69d01fa040434c8db9873e11ba6dbc6b70d16190c27086849b6b09a41b74db3866218f43594db198ca0c946c9862d1a0d36be34f869b018206240a64dad8d3e03dc6d5c03d1acd36a60e381fa9b4f1a7426186b30042049463982cf058e2d146064da58ae615b46054b958d3e05240a88b45172a30326d1c6b30bf219726d0c0bd0d35367e34f83030291367609280f91a19366e034805d181136660ee86a89b2f069c0e04d9589b61a7c35186b506c2097c18383709b27186c30c8c0e9b231ab42e185c50b4616b46054d8f8c4618946074d8d8d6a097c1b08d409b17069c0df4d818d3a058c6c04cf788a233da6c4c6b5065e0dca6c3c5430a8e0c7a6c2c6ad0b861cfc2e54d838d6a0cbc1ba4d818d3a0b4c0934d7f8d320eec6bec4ff071935ee35a835b1af30dd438583729aef069c0de4d758bf617f46b64d7381f6112434e4d7182be0bfc18f4d6f8c0618146b6c1270d3935ae34e816305b6049a6b4c69d024e2dec1618c0c9acf057c17f81489acb162c6b1c2550d5131be359868918dd356e6ad8a6e9ab3356455c4d619ab629c26afcd5b14e535766ac8aba9ab729ac6118a6c9ab32ad46148ab69aaf1ad41b083729a4f349c5414d559a4e2a126a9cd27150d354654982831529353e0af81be9a9b1a740ad8c729a97309c1564d4985fe0dba6a3c313061630326a2c3d107ba302a6a1c5a90d6a09c43554d418d6a0bf41b84d3f82521a7269ec409015a1a8a69dc63d1a730dbc35a4d378d161ad435b8d3586b60dc2699c6a903c21c140f14d3183c21aa2697c2490d5134b61b986b49a57116c08a86a09a5304e417b814a9a4f29fc6128a809a4b03740dc4b938d3e2e4c5ce814e9a470b7c300869c9a43198c3594d1f8b3e169c6054d1d8d061ada68dc4850d46069c63e4d138b06344a68ccc5f07ae0f5405e8d17807a1a6268ac6610e861972689c5890b1a1aa410682909a230cb41b74d07984e185c6834d0f8d6e19fc5f486849a1b1a740928127167e342e5c48c0c9a1300941d286989a0f14342ee4d058d3a0b7401481249a072e545cc83249a031a8425d84b5091233fe5f08c0a99fb16ac6054cfb8d42121c22f84ba99f3302c24483e1097133de22c8c0e99eb0fa425c4cf38bd217d46074cf1898606843504cef85fe33b60ae831e99d7058c06e81b899d31ab42d5859d0b91339e2a382150d59339632486450d420d1435b4ce384e609bc2e18ce18a721aaa66fc2d305aa1a741d3846e99bb09c41b74cdb8b8a1ab266cc35d0cd61ada66bc69f029e335609a81391819334e07d869e99a316142c1857d012a333e01486a8999b317c03384a299970df435b4cc998523032663c23f046a3022662c37b0d6d330e3508451090e12ea660c1e50d5132fe0b181be997b2c2c58d4c1b9836293265dcc1b149532e660d8a48996f306c5234c6398c6246265acc63122d32ce63189149963318c4894caf98c62442656cc63121d313662688a698a7314c4494cab98a62242654cc53111d329e629888c994b314c4454c4f989e21b2651cc4f10d532866278868993f313c4334c9d989e2192625cc4b10b5326e6258858988f311c41f4c99988e20f2621cc431015325e621880898c331843f74c9598c21fb261ecc3d0fbd324e61e87dc96532ca43e74c9196521f3261fcc3f0f7d316e62d87ac991f316c3d54c4198821e6a646cc410f3131266248770991731243b74c3b98761d7a644cc3b0eb9321e5868748990b1ac43364c838d4e147a640c6a7070931fe35281ec98fb1a8c1ad813502da066a63dc1830d4131e6168820d05fe057c18f4c77834e136c3514c758a861ab2639c12f0d3931c62fa866498df190c32f4b5985222d6414a4c6d88a611746074c6b8d5214f42a686ab18d3071c0ee4c6782b60522632c3110632303260dca4318362912631c90b1832)) (q (ReplayFast.packedGroup 6 0x3b2e7658a7a9cf339e453c4ec99d92357a765cecb1ac139e673c8d5a9d93297c7644ecb94ba3b2a73cca5b1cf130be4db8c2e9da33b4475d4ed39da63b3276aced51d9d3b9e7738ee29dd33ba473d4ee19dc226047724eeb92b23baa631cc631d7932d665a8edc996732cc76f4cb199623bc2657ccaf1de539f673e88f91959329643a8ca4993b213464e4c3f987e3182648cc91192930fe61f8c3c992332446494c3f987e2ca2648cc910f7a323c3c18c8c9917322c643875a9efb092c7bdcea50d5136466d986b49b4f12fc6d34b5196a21ab26cecd9d0d3937ce21b8df29bfb37f434d4ce999d236426b4cd6918e5338e1348ce29d0717c47414d499a921ad2746c1a71d193a8e1d38ea29b6b36d435a4e0f8bf2383a6ddc0f51b75380e7218e029a5334a434f4c6b8a8631aa7bccc550091386e70d869e9b9b37343594d679ace1a7a608cc1100393dde61582ee9eeb06743514f73832e1a8a7b8cc1f01d53dbe0bf86a09833306423d4c17982e108a7b6c1ff0d553dae0a5869e9ed3077c3544f67869e1aca7b2c67f0d6d3d8e33e86b69ec304b434e4f5f82561a727aec1250d393d6e25a86a09eb3197c3594f578cce1aca7aac4b30d413d4e25e86a09ea312ec3504f4f896e1a827a6c5c70d593d2e2e686ac9e9317243564f478a5a1aaa7a2c5270d55317603c8c5c9e8706543514f418a561aaa79fc52f0d553cf661385dc9e770e3c34c4f39829e1a7a79bc1510d3d3cd60a4869e9e6711dc34e4f3186a61aca797c3570d65345668a86b29e5b19843594f2b86ea1ad2794c4710d393c9e23c869c9e4b11bc34e4f2388e61a72790c41f0d353c7e1c8869896b32d643564f1d81821a6a78dc4750d393c66061869a9e2f07f43554f1585221ab2789cc2104413c462e186ac9e1f004c34c4c15982a0f02786c5170d513c2e28a86a89e131a7c0af82fb02912dee34f8e95029204e409a8b7b18193c1e2fd86031c9608243544f058d3609bc6f54f038a4a1aaa66cc0230129377e6ef8cd90d453c062fb85eb181d3bfe03b807b18113bf6610856298d31aa41288209004631a277dc61d0c3e1aea77cc6290c4e1aea77bc6b306763aa26ebc69d097e33dc23b4ce599ca375a77ac20b0521312662487849cfb39f448f4ef39cfa2482778ce7d12453bbe4b789729ddb25bc4ba4eeb92de25c2774c99713353b9e4cb899c9dcb265c4cc4e7b9cf626aa771ce7b13593b8673d89a89cf339e45324e779cee2a3273ace75156139ce7398ac09ce339c45644edf9cfa249276ece7d124d3b6e4b789769db325bc4bc4ed792de25ea76ac997133d3b4e4cb89a09da3265c4d14ecf9cf626ba766ce7b13613b2e73c8a669d9339e45344ec79cee2a3a762ce7715213b0e73a8ab29d8339cc5614ebf9ce22b2a75ece7d12513aee73d89b29cbf397c57f4c5398a6229272dce5b15d9397672e8af2989b313445f4b5b96ce2d6c04d4ce5867a33943594eb98d3e04dc01b8e1a9d6f1ad41ad82ff06e93ad63598583099a198a759c38106fe1aea758c02900561452757c69f008a0c1c0a44ead8d36098405380c29d57111434c4ea986aa1aca753c44f0886303a752c581049e1ab268bc69f0892111468b8d669d470e8c1d5869900ca0252750c34f0d653a7e34e85fb1d3b11fc2374e9b8c8637626dcc69d088a36e274cc6430d6d3a5e0398c089d2b053434f4e93867e0d62748c1a1037d3a3e2fd8607063d3a360d081a90d6e1a8432186829d1700f434f4e89890e128a743c6b706b61a8a742c3770d6e322471b4e83889a341a740c0d100ce02526dcc69d099236e273fc401080e302a64dc44b1a0d2d1e079814b168e0052625c48308fe06fa644c1ab09ce1a8261dc6b305ba0d3a5d0c6a1181e33dc24784ba98b30a543564c4f81b210bc34d4c41885a10bc0dc4c5b8a8214f46b84d238bf6348c34e815b0249315e14b86ac988b311440f4c4d989a314e6298c571886318461e8b29187e316c6208c490f0a1dfc627887f10e2325c04287fe98af315c6238c4f10fe316440f4c57989e2204651887f18ae2152622cc451742325c4104c45988a31243c28c4118b630fc5948c3d18c22e844024c49989230ec64387470e8a32243ab86c50eb1313e6278c4b193220c44178c9b10921bcc4254e7d8d3e246c0b0891c9cf739ec35189a70352269273dce7b0d6e269c27189a49cf7269c0d689a49cf329846108a629cef1ad473b869b151209cc5454e779516350c5444e75955a309c5574e73957e390c55e4e71958a30ac5634e5f9cbe1a8c35a8afd19b22bea72fcafd1bbe2bea72dce5b0d6939765778af11cba375e6eb86b69cbb397472f86b29cdf351c6654e55808a3952736cdb306dd383634f831f029e0c8c5bd80f11c192d4634d80c1017a1b8c148829516b22d445b58c089cd7276c28089dc9cd3190c6904e6789721a82732c3a30d31398e6128c0a9cc3122c0b586a09cbf2bbc19e8af09cbb2bbc6728af09cb72ba46d98aea9cb31acc12683509caf066c3514e55860e0532729c1d70d71394608381131819393e1828c0c9c9b1a7c0af82ff029d38e671c86b69c970c8c5c0831e9c93054436c814e9c8f22a422d88aa9c8b115c35d4e098d3e38240a74e27808a389a721c2d505b21acc30286a89c831b2c0604e3f8d5614a439c85269c7b0e3434c4e3b834e) (ReplayFast.packedGroup 6 0x13d434f8d731f121a64221844f0d6e390469c8f9f1f42364c7088fa3183a3e5419584f108621c942138dfd1e3a31546ef835b0886113c35b8d931c6238445ef86ab0d3a1a7c6b986ad04d238bc0ae82d3173a1aa479c8cd70d4214ec1d084ff027630a47538f971f263d046698f0d174a12c460c8df49f471ab46048cc704fe376a7d0c32b0d3a0d7c34f8d7305a6388a7cfc4d90d461a7c6b98f890d322f9421a86ad08521a6c1348d39065639041af834b1f3e388a7c4c69f08523e2434d4e238d3a1a7c0ae8f391f223d825f2c69f05fe2f927cfc429086e10d4356869b04d21a7c6b984d90d463e543558e410d3a0d6c35b836109d613c427a8ddf0886113c7c68d9318b236dc7088e311c6e0a0413f82850d4218fc75386151f3e08346fe8f1d1c4600ec01b8c091bda2ccc0c5815d1e712f9621a86ad08521a6c13486b31a72390434e84d90d460d6c35b869f1ae61c9421b8d1302ba380c79c819317ca37f2720c4d90d461a7c6b984290d36111434c8e41007a064c70d4f899c8200f40c98f6a9f3f1ab4134835b0d6e364c7cf86ad1c323e2262cc6ad1bb61c0c62c4f89841a3c52720c4350d5a10a434d8269086e39046fe4b3b8d5a2cec04f8f889f3f1aa42fc853b0c693e3635485890d5213fc2fc83a11f193e762da8c0a9f372e5c1924b938d5a1a6c134820d16a1334e34e8cd3011a2e4c6394bd385020a1435c4b2993fe27ec5948bd29f3318fc6ec4b3396662cb47b74f97807a011435586990c2a3a9a7cac69b008a3abc7ca8f6a97a728445068a2714463b7c76e8a5714aa323c6568aa51d852e7634e8cd305fe057479c8b9d17a53a1e26f84e11d0d2f4e5e9869c9f2b04fc0c98f1c9f27389c79a4f91968a30341618b89064938be356820d1c5d2f960468f5c97a737e47b04f419e063d045e98be518153e3e1ad86b71b2638c25c9ccd3172637e472886ad1eb6339472c4f8d8a763c2a7c5c06300ea30227c4ccc71bb530fe34e802905ae3d7272dcf4718023c0a75fc2530b0a1aca622cd87194f08443544e718d3e340c1798f389d830ee435d4e73940e28826aeca07143930be4f089f0986727844fb4ee19dc230ca6afcd5f185d3bae7708c2e9ddb25047764ec79d8e3baa762c9411dd539f673e89309cef231c4704ecd918e239a648c89d115d329644e88b4993b32746524ee59dca32447668d5f9abe39dc763cec71d8a35747398ec11ce2329c6228ebe9bfb10a46fe4c45988a396a624cc49187d325e6248c96988731246214c8d98923232772cc491dc932466248c909d9b31247664d5f9892357a73bcc491ced3b1e6248ec69d8b31247624d5d98923572739cc491ce53b066248ec09ce331247384ca79892329a75fcc491d7d396e6248e5a9c6731247194c45989231127c3c4e90ce53e1627485229f0716e42904f818c560e227bfc651070d321e0d98276988f0da40f74c439886311a646cc431071325e64b8c8c9c6738cc41a4c3f987e20d2646cc3f1075311661f8c449cbf397c5814e5d95b63972779cadd1de53b2e56d8ef29d873b0c5694ec99d923b2a647cec91535306e5168c1a9de328b47784b2994563bc2649ca0114293b465008a16985b30b44f54e7b9cf627aa76bced71da13aee76b8eba9a4f349c75d4c3d9276254264ac93b12a5318e4788c62993f23cc6314c4d989a2362651cc4d11ad326664c8ca2988f311c64f4e339c66207261fcc3f103931865828b0699171d5c6454c398eae30e273ace7515a13b2e7658a9c995b3b2c54c4e799cf22a5a61fcc3f1009310e61f8c429c6730fc7194e5f95f2397a72ecae31cb93bce5708e5c9d872a9c7614ec994b23b2260dca4118353bc651f8c1a997728f465d4edf947632ea65cca3919713b7651b8cb8996f28d465b4ebd946632da772cee513e5324664889e29dcb32444ef4c2d939630b273dc9c9185930de4e38c369dc7271461b4c35938630d2767c9c1186930ce4df8c32986326f46194ecd9d9a30c2617c9b9186132466488c2e9d9b32444dd4ed1932a3b4275dc9931da13b4e4c88ed29ab7263c7694ed5931a3b526b0c98b1da93b9e4c48ee69dd3261c7734d5f9abe3ba2770c9831dd132466488ee09abf32444c24ed792da3b5a693c96b1dad3b664b48ed89aab259c76c4edb92ca3b6a6a9c9631db53bb64b08eec9ddf257c7764e779cee3bba775c95b1ddd32466488eea9cef2574648cc91127d3b1e4a18c91992224ba762cc911265318e4848c62996b241c65a4d59920a32d2659c903196532be4808cb2996323fc6584d5d9aba32ba73ec8fb195d32466488e7c9abb23f4648cc9111bd39ce4718c9199222312760c8c9192332444564e7191623246648889a994f324444f4cab90fa32aa654c87b19513afe75f8ca6994b21dc6534c919922329275fcc9110f1328e42b8ca2993f21546514ca190a6328272dce5b193d32764278c9e9923324464e4e5b90a232466488832988b324441b4c439886311264bcc971889324640d8c91100538ce6488806989331247194cbd961232f2645c745191530e63a38c8a9cbb397461c8e5a9d873b0c75f4e759cea39c2761cec31d8139d673a8e729d873b0c6ae4e759cea3562761caab1d8539d65548e749d933b247624ecb9d963b1a73cce791ced3b267648d529d973b2c6aa4e799cf2349a764cec914f9))) (q (q (ReplayFast.packedGroup 6 0x32260d68c88a063062c74a502f87463c2a816c1c90d5140ae128825719c61aa2813ce43204d40a61028f0ca04f3a3c75990258d5a31147884fed859e3fb2811c69f05ee408609c8e94a03f394c7f9501d97d219e433d8d00a0371ab47a6873b1e912d1e34c8b470d3d406619f8dc8a02f0b1419b8dc8a02b0824181831ea027335c351501195ae3e3456a4c698d520b446344f8d9f1a3192800d0010d59403e4f7870113d940364ed81cf13b9402e0d081bc9a7b3234418882f081634f2804c831081220ba7e0c8ab1f8222a2803ce430bf63a82694cf6b1a5204d460650058ffe01f44004b7b96f60bdc606813501e63cda69ec819192e34f43ff500394361c2450c50018b6210947a64c9b8be2326a7ffccfd1e993c8e2228f229ffb1a640208f349a7b206464b8c8d100220bc69e8c5c9ff71adc6078d930c9638c27fcc13700723a52798cf310c3238da7fbc9db0a0e27727fac5ef0a0a3cf25b2c6a905ba00a404b8b651fe73da437f8d309fdf1ab46d28efd1fdd3fc67418c0e9fdf1ab467e8da51e953fb61638c0c9fa700a47e94feb8bca17c46074c6d915631b44544fe993de07544f64fe782be06e27f2c9f5141131761f48c5c987330e41c18c8a9fc735cc34f4fe18d3a3c6c3958f249fbf2e646064fdd9f520c9a793c69d1e4e3c942f88cf69fb73c9c3968f229fb300dc0528dd49faf09443544fd5874634243548fd384a202527e8c4470882303a7e7c07918113c360138f0c9f9b1a7468480231d563c92637c57d18dd3f2e50d81e914313f2677f809a9f8f190c7a84fc58ffe0fa44004fbd88163ef2637c60318dd3f0e32184cb1bb13f066368c2b1a553efe0b181be9f7b37bc2018c2318153eee54985b315293ee606e86ac9f6f01fc6044e3399fa3472644cc890d6d398e1f68e6318113ece2318fb29c53310c65588a3191a328465488a11172233c4748caf126e25246a98d611d9e279c4fc89fb1c5227945918c3119163ba47198eef193a25146528935119623946584d2381ea17e46678d229f6b1a742658cf71e8133fe2838f0a991f27ec5068a291dbe295c6478ec3154a32b452a8edd1446289450d8a191412079c4fa8c0913de076c4f64beb97d633fa7d9c45f181d3ec606e8faa9f5f1ab429c857d1e213eb6356857d1c153eae0af81b89f530c541868c0c9f4f026c368809c9f4b0eec7904ba58816100c6054f0d803e1ae2669cccd00ca3aaa7a0c69d1e661c6c7944f938d46059c09a8e569f2f1a6434d83cf1e422edc78f4bb59eb62ed47a84bbb8d362eec35d869b079e0ecc7904b9d8d560ed47814bdf87f6101435d4f9593b607244ee4f9f91ba04ec46d4bbb97760ffc35d4d7d82be06fa6ffc15f03752ebe0e380411e1d2ec65d88bae9c8b11547224baf975e399a5c9ce43188a3a3a5f0c6a10c8e2f847ad4c1182c21a7a5e9c69b1bf63c626a3cd4718ca36da789c1c31e252cce1348dbf0b061ab271ace350d5137b631d85a10a163bf2598c6ad19fa3d226fec69b076a3c841ff84051815384635482091b312d365968b671811386616b86a896b31dfc01587809a2724ac730892c9a6f2b5c6328ad498b322ac08788a89bc71a6462a80451c7a143c3554e5383a2394a67ec5ad19f934ae6958de29f1b307c6c74f6f970e3032759c6031d663a3a5afc6ab008236a27d1c831015220ba6d4cda90d5533fe5d98cfe998f190c7334b3b99ee3ca2597c4ff1e1537ce2f385f3181d3e867d082ff0d3d3e862788fa09c830afc1658c0c96a318546074d1995263e7454a4be595ae363c56a4fa1886a10dc35684290d3609a47d08e2f0d522f9439284f509b213ac69c8d110d3e1a8c1978db31a32128c7308b510d3200f47208df30d3a0e9c7934b518d3e10d421b86ad08521a6c1348e2f0d521c941d08f891c8237cc7934f8998aa011401e8f889be70d841ad869f086a1ab4214869b04d210dc6ef8df31e3a2d445978b3b1bf6064c052818d040e084c6638fa31d2a376c68e815916c22d7c25686b91ede045c3504fa19f4213643514f899c7a13fc3554fa189e23e82759c20d0d513e8621a86ad08521a6c13486b31a760d6c35b8be50e4a1a7c7d08eb30d323e2407b869d1d3e17ec1f98d149d673e8421a84370d5a10a434d82690d661a7c5f28d191a7613ac21a84370d5a10a434d82690d661a7c3928eb31c8201143558f8d18b200dc01d803d18aa0d6c35b8d3706c20d7c6ef8d1302ba083416b8dd11a423c545ac83290c5a33943208643047a38645a68e110d4230246fe85b5050a30745988b2d1bda302c599850b031606bc71e8f3917a600ac07c80ed1822075c6064fa18d3e10d435684290d3609a43598d3b1a6e2f9439284371a2637447218fa10d323e2401e80f7172637fc3544fa1886e10d435684290d3609a434f8d1917ca3e847208cef18aa00f4022820d0d561aa41d08d7c9f4310dc21a86ad08521a6c13487251bfe1aa410682491e293e762db8f9c9d671a741cf8e9e97832b5c3108ad49a0f18e42f68d06977f2efc1c08bc106fe3acc77d8c189c831a7c78e81931ed61be474a4be58d3e0bfc21a86ad17ca390426c86a306b61adc1b0869f1ae613ac27a84290d3609a421b8ddf1a2234e47c486990886113c7d08d931c223e8c0518435086e1ab4214869b04d21364351836117ca34446ef84eb06b6) (ReplayFast.packedGroup 6 0x142c3548efd0aea1acc06880db1e422e7c78183091fe20d7c5928d830916128a5cfc2d118b53fc635585a70d3a322435181a10d320eec2858d73216e1aa41ee8efd0aea15e47f88f3b1e422ea43598e3d073a2e7c3508bc917963d1c6008e8320860b44833907b063e33941978b7f040a330c2518c0d1cc22d045a18e9519020e2c7bf8f851f0e103c5df85bf1df22eb41fe8c831e862c9c5b68f7918fe311c0254ef98d462f245e58ef9081a3d8c0c68c84977f32248008ef91d0a321471b4e838d3a1a347418f4d200233dc2d786bb08fa3ccc5df8fea9fe31acc3558c29058a372462d8ce5170e3d1c661904318023fc25e1cca309b61a8c1ee86b50d56169c6108d7301ee03d437c8e1918821a6425181b91b0a0eec2858e610aea15cc2bc8f3b1e8e3c0c35986a917860c2460082dd01a2036c6e48f21164a32646148b87181e185c8214b258d460d7c09c8df71e863a5459280ad190d328e26d86b50d56169c24c893d194615dc21584d11b0a386434e4ca39a2623dc3518f9f194630f47dd897f197a2a7c6278c431ede314c355903b16020f7435a85a718422f244da8d73145e206485f8ff7097e130c34e88c30d662bdc07b80ed01f21be470c8c411afe234c34c81b9037e362c6c288ed1c560eec28580cf01a2036c64481a1034631842b985791ab23cec7a38f031092255472f86a9140a24e45d583091802328469382dd129a32a473d8dc91ada355483e8b8d1ab622e46068ee3119e0d7c09c89e911d237dc74a8c93195e24dc4a48d531ac23b3c4f389ff14223bc48608a191eee3e0c5138c6515be3b7c56b8ecb1d92295476e8a23141a3f8c4fc8fe9212d3e0e3468f4d0b5e320c3108f831c6e19c464250c1964e07ac643cf7904ea321c02650bf8d4206840af81bea17b3cf46c94c2f9412282c6178a04a1772bd485ccb011cbd35fe68480291afe1aa285bc69907b20e8c6bf50b581ee1a62735d00d1cd61aaa859c42d2163169478850af8d66180c26a8dd09d6b3ad43594b5d812a2d7404e50918d4205948484c2f9406403c6174fc79f8e1a82856ccbb1d922954855cedd1972400c50f50a984fe42a2663ccc70d4142a613d8f9d214f30746045085a10a1aca59acb351811429683386b2a0f71acc128907aa1473d5c39a8f58a143056c0dc509f8d5a085478a509d8d3636846ea826d1bf5426e6848096a0d71a6c068906aa13308241688326a12f20c441790091bde1a8a73acaa31cea2b6284ac7ff00f22002849cca920f9424677f8dce99ff3c2c67f8ec3839e1a62833c2d120cd3b2652b8ec9195a3b0a847c56f0aea302a846c57d1f2b0374356500da01a3e5434c4ec3954a3b0a845c8ab1f6622a2844cea50afa37227a7ccfd0d6d344e495892d1a2612343514c4f90e6313c4384c4d82c631327a9c6a11ea61cdc7a7507f8a7241fa843c3071a7142161698f669de72a947798aa31ce937d622a84571bea33da841c9ef0a2227b2840c1a103813e2601e8699088a3e2283fc2fd0d55393e17a8e4e9957010434c4c639ed207cc6984b99968a2e62714c4d90d461ad434f835b1c3d3a2e26e8e8b0d352ca6721834b1ba141a62a485431e2934f61b986b49fef3fdc69e4b5996b241a45944c8fa0d22d646474fe39fc63fdc7144ee59fc63fdc7724ca39946318a64fcca3193d31267fb8c48992f3fdc64b4ca59fc63292621cc43195532367fb8c8c9d9341a47644c919fc63242761cb591d8539d65ac8e74995b41a46564e79a0d239e2763cfe31fee3b1a6afcff71fc6357a83ecfe311413dbe7f188a298a7314c45e4e9f89aa3a7a684cd0900561a725cbcb971edd41ee1688ea09a5b36cc6ef8d2c99eb33d4350507989a61a843218cc2a05f1aa427f902ea0d7019c78c4c678d3e01046335065a0ca1ad259ecb3d1e19342e35b86431ec933fe35483a319fd2e665cc8d0a9d1f180c74790270d52169410486aaa0eb1a2435b9075034e1a8c83584db0d3541de34d87271e4141d634a815f037d41ce62a8f349c3314e470c8c5aa0e3073428086a8a0df286c28e8a18a0db03440dc506b8d2a057c06881b8993303b407c8c0c969713ec77e4d5da006357258fcb1f16961ae2628cddf1bed3136169831e99c309a41378ce10d59328e6298ca31186230462688a90df622aa621cff71886212c4248c511931400e5179003146141a653a90690d5229dc8358ebf0d5941ae53a8f7d14ed41a653a8ea514ed2d6656790591599314e6298fe3912e3f8c44c4ff78f023fdc3548b590d3a0eac3bf4ff78f0200b43bf4c4d9176313264ccc8d19313e567ca8ff70d51419e1288dc89deb1ab41268ef4a0cb0cbc69c5063874638f275ac6431d6941863838f2ea0bf1ad46ef826f1bed41762818e3ca0b71ad46ef8f2a9b5308246d4505986021ad26d4cda90d55415e4ed81cd13b9415635483a9073e38440e386989b5300fc6d45053841a08447884fdd840a3f72828c2511ecd413e35a826f1a71413664483791c71412e1a68dd09cdf39bc35b5049838e3c3a823c6ad086a3c427efce4b1fbe0c8a77ac2671de94116168820d063d410e1918705064941061689014a07f409418f503d8866152c60a4e338d6e2ed4719503b94a2150452750398d662d6c11d8dc8a06f3ecc7a850359bb21cf469050078bfe3f5c8034e859bbe3a12819c2091d1d)) (q (ReplayFast.packedGroup 6 0x136c3514b99890e3d4a691c8f51f3e2392807c9ff1422284c501900f13f12e562328b949ceb32b473c8aa51ce93ee625684a91785421e84386b4a09f0c1c8274ec38a0e3b0a595ca5119ce293a710cce50c8637225cac4ab094531366738c4c96f30eec600869e97c32f845da8c0a9ae735cc34f4b85970a3cd45bc8b949fdb3fb41958d4aa0d314ec2a190690d5609943564f078bf217ec35480290d393c4e19a8f129b6727d476e8a0f1445358e1ad8f2a9d4b3a946b14b4d812a2d3404b4f9b8d6a0bc47cd8df69d731acc1288f7896532ca434d80d11d7136ae6d5869ea0d70d846fb4eb99d722c9434f4b2996523ae4592869e96532ca424c906b1d720cbc0bc83331b661aac34e84db0d461a7c18386b302be335c7838e20965341ac355832f02f20ccc59486b30d3e056c1838f351e7200e426d86a319ae04cc5954d459a8a16747dc4b2982c641ac35582fd093205e434f80df065e1acc1998db301ba1ab483a8dd11652348c5cc8e8f1ec12cae0678b2b211a359435482c91ca600a4631506d8a7a3c42835d06b1d721a7c0af906ca0d73ae434f906b1a9a1694356815f1a492d6e17a835f1bed41ae34f80df164b057c0dc4d4d8e4605e46a68e291e41353626d86a30d3e1c8c2498499093a3ae419786b302f236cc6a68fb102be0bfc3568d8b037e3a44710907517263a3c35b8c891e9a15d45924e9b8d0e3a6a710c6b31a4a362c74886ad0d6e1a843448e9a9a9b1a7c199869d1afe056c6a68f5d170a0bfc66b4d2b8afa1aa274cc1a1034e3a643504e2998aa359a75cc32f0d663ae434586950d6e38a43564df98d463ef47a14c878d5a034c643809a9c531374714869a98f71a8463d8df91a563cca599c2050d7139c634f8e7105fe388a81ad0350d65321e356869b04d23c645b58dda9e2b1ab4106824904d23c526c3c5fb1bb12cd616b820d05fe0ca25b0c2ff20852dae5b58b61166941fe83f8d869d7305e434f8eb906d6321c0af8f38990f321c26c86a31d720db426e869b02f6064c06b8f18990f13643518eb906b61adc0bc84dd0d360dac1b0836d09260cbc35984cf02e60cd40bd8db30d5a321c2c1857d0d522ccc710819320d538863518f6b1c423dd460480b116b52cce0c6906a990f136435184dd0d66133c643818d1e321374068869a9d73137434d869f065e1acc26781791b663ae470f86ad1666368c2be8d650d523ac42fd847f1f9a3a026d1c6b31ba2368c2fd86a91d631a740ae8c3e96671a7c26e869b1c3e1ab475c82ff065e1acc21a8b331bed3d1e77f8f471d6142463548d091e1a378c1028cc096b72d6c7d3909109c23ac2643cd21190e33948484eb989ba1a6c26c86a302f23ae434f82ff065e1acc2678173066a05ec1998db31c3e37dc3568261189e370c72b8f93014202e40598cd502663cd40ae869d18fe15f42c186a916ba0b047ee8f0c989f1ab434d86a31d721a7c3598c4f1e86335409a8b49207615f42c186a904aa0b047ee81b71f4e2cf404a503b8d6634840d386b70c8606843504c4f831202e47b54c878d66190c3458d20988f06c40d686a109ce1ada6e7c6a11dfe373a63fc17302f20ccc3598db31ba217ec6908ce51652136434f8c7f0c862e6463d4c7f8d461adc1ad8f931cdd2e6634f8e4d02be0bfc5cc83249f673ecc7284ca787b2008434c4ce799ce329a7bcc6b305ba3722760c3b51d81367e34f815f1b3d2f0e35b8d1d0e823d8a6a1cd4317861a6a593c0ef02ce05f27d9cc2b1f65382e70586ac990737e47288f50a07f1ab4788907f207d40de81b86a0975b28148078a029df33be435a4b2d965a1ad277cc307165b099469c4b678a1e1a6284dcd0921362d9c5968094977f1a747928f87982211fc0dc4b679a12426c04a8b671d2d3e1619c8ea89eff037c8504e3986b638e2601cc031a393ac66048eff00fe331a7e3c113021a3f1a712c0211c4a3ac2789c24300e609ac78950678afa35943548029012d3bee35b8efb0d7616bc7b24e8382c606e2600c3070d553d1e03c8cc696bb02745ae8b34964b2fac6634c5398a623527b7cc5311a5310e6218f6e978709cc35a4b7b80822dea694cd290d3d35fe0108d7ea0ab0e9c82a4fcd80523f327fccff90d3d3f561cf8fd4a02f405c3594de3807a378a6f6c5751bd92ca66c88b28a147428c3594d07889e341a61ccc390d31328e34c83d31945306660c80dd17861ab260cc15f0371311683b86a29fe3142479e4c218c8619a25a5c18b1e55328e1cf8ca29fb73f6c34e4ca38d320eec71e4bd786be3caa5e1c6ab0d6a2f0c31d86b3173e2f5c2d38ca30d6e057c6c584db0d45328e6c2815f18812e7e29c8b9f0d512f0e26d86a317861adc0d38d7c97872f0c0af8c409787057c5e1869d1946136c35186ab0b4e0f745a586b51ae606e40df8d8b19122ce40d081a30d42308407e810301e6128c2438ff105fe03cc08186a10d521aac2d38e09026e04ec09c8c0d188a14f43468d851e9a40045ea85750af215dc2d78f030d660ed41dc82c501b6008c7228dc91ca634c467280111eb602641f58efb0d7611f460c4b4b97922f2c6d28b4a9fe32f245e583091c1204e46068c2916a2392c62285410d5236946c24c459c96410c1608b87188a36142ba85791b912d4630b8b5098431a8c0d086a10d3a0f7435585a7184235cc34c90b70776) (q (ReplayFast.packedGroup 6 0x3b3c4ff8ed1193a232c4728cb1128a3bbc7748c3d13f63b2450990c520de3bac84590caa17f30a466a4e1b8d3e3cd417d8e1a967b03cc0818c0ca077307467e4b49823e025267cccf90d41356634e845707363f6a73acd73088a3d7286fc6a90bfe011401e86ab21be1a62730ce610d45397635984891cba39d265acc991e7139763238489181542ae8558e5d1cbd3a7674e869ca0fb37245cb83249d3b17fc74e4b839ece2e0c7544d198d3e2dd468c50df8a7640ba7bdc3051a71435634590d49a5b34b468e4cb799361a6265ec1911e7139c634f815d1ce131866308cbc9a330bcc66b50afa15e1aa2595c8e91951310e4598c429f0b08ec7c24da98d560bf46d44e9384723a4a7dbcc071c2942563ff8801212a3eda7e5c50b19f92cbe0108b2e9cd7339c1058d84986730cc7354ef193fe27ec5098a0d145234dc7788fcb1d962cac60e8d189f9734dc6068fcb1d952cee59d869c9abb056c6864c15873a3052686c0d103812cee7f58b3a97232e446864fe99fd2357465b4ebf9d7e3dea6a6c6031a9a1aa27d4cfa90d720c5c86f4e1b8d3e335470d5049a0921a6265bccb720f932a66548cb498a7314c6ac50c199523562621cc4311a1329662188ce9fcb3f944674c9d993a3292770cee1218132ee65d8b48997332e481d4c37986e2cf261acc35217d32d665a8ff69ab335647fb4cb399662eaa657ccaf1755424601b9090990f321c34d503f9c1640fa7cccf990d65395e72b86a29dcb3b9434f4b7b96f61a7a5c2cb850d3d38d671a86b2972b12945ca4b3582ba2cd25b9cb731fd9419e2c19066a16742cc35650c7a18e1ad25adcb5b0d693a7e74f869c9e2b3c543564f05a0b23c12830d0610d6537b61ef8dec9cdb350c7364c15876e305275ec94511963af261cc5710aee302a86cc9ff142227ec5068a2921b22d2461c50e1952642a454a50df861e303286ec50b0aee3bf2807ca11201e28126afccfd18071adc3218c031a152e9e79f8ba71e052f965f28c0f1abe3b2a76fcedf16913b8e7718b3c9f973f2c76450ad80523662801cce71b31306e8648e769d4b3a943554ee79dce2cf2734c4c31cd13bc67788c1b2006289a68ccd1921592ffe82e8cfc9f8b3f1460587ff07da200273ad08f1a413af64728cb0a15730cc7358a0f144a287c8558ebd207641f473a4bfd97fa2ffc6db50db8d3a17ec7da4edd84fe366a618c59b0b42302a773cd5b1dc5420e8418ee89abf41bc7644f99981e33cc7cc4ec78c0615f43344c6d9912343a61ccec91d962b5c7658ad517ca188c61c8c6d1d8e357c7738c31218227ec6198a0d14123b7272bccd5181a0d9472b50cb993a432a86ccedf1976400c51150498046412282bd0570d5932462b88b30a0af15fc7054ca19942415a86ac6b3098e4352752cea50afa3fca597c699005234247838b2f0d513f8e7f18c90a1af1a5c35650839dde23946588944a15b42b48418c0a9cc71ffc400807f1cc52e1601e869d0d3e03dc0108fdd170a31ca7eec69d00423f7272ace550d3d34fe34e8d6d0df234fa670cce11e95435632190349e97350c1348f4aa1a733f480d50d1847609146fd50cf8d5200a47084e638ffe20047e290951cc5433605c8f42985f30bc77550cb992230be6178ec4a013402462450c9993a32426d4cda90d553bce76a8ece99930cac6644e179c2e057c34f4e1781a2385a73ccce71b09385e35a83d70d320f5462f81b903823a2c26c8dd50d3e1a8c0c48e169c6b1aa411c8e351b913b765128a1f1dba3af481d907d195b32b473c8ef2a18f0cac17c8db49b831a7c17f869f007a370278ac0d31e2943166198a0f1cd628a460d90aca1870b443594dc18d3e05746e04fe99d7a41f27c1cd611d9f3b3c85f4cb199623e0a647cecf186242fc6474fe39892327261ecc3121813b9666a8c0d05e63a52647d0c11d91424e7748ee712fa3b147cf8c2f9cee39f26e5cce51b9539ae7358c2ea0af415c8494b2b9656323a689cd1320ae39ac7724c9da0ae3272616ce6b185930ce7358c329d8f415c6898ec69abf344c82b8d5e9cf739ac73d4e7d9a2639f264fcc9f1a2630f264acd13193e32527c1cd131269430673589e4a0fb2cac5294c5398a623b2621cc43117132a662988ee9757344c49b4ff79a2624e285fce6b13cd2cf673589e8a0772cac52a4b499656295a7f2cc43116d420e8418fe4a0c341847544d4b86560b340e583050206352a7eec0f71eb92fa67a68bdb17d2302a71acb631c6936ce2bf858718761aa25acc32b1e553ffe356868d1ffd3a5e0308e969d932cac4ff89fb1426289c76f8c1b1d922d6452a8bad1b652d76169816306493c1634f8f0509b21a8a782c0451d2a1ad41378df7032613747824c7f9a6a1ad27c9cb8b1fe53a7674e869c9aeb3c1c6ba4f6f9a1e302a7abc57d1ead38ae3ff86ef100142b65958a2521593fce7f986a8993f314c47b8c9e98a7310c62988b71c561a847b78c59118138ae6218c53116e3dbc806ce47118539ae73586a9201a38ac3554dc397ee2fc434e8cf71fb5313e2828e3c9d0335cc6944fcd9a6a1ad27efcf351d2a2d047ef4c439886415e43980df10e138ae71590570d312ebe5d786989b47062c7044d4d9c8617ec80a4c059b223caa603cc07180a38c2631cad717ca19d433b8cc29acb38240c581baa16f1a6422290b69d1f) (ReplayFast.packedGroup 6 0x33e42448cd31fa5407635b90790d42190c2618dd919e611b4601901d1c652c9e35086b70c86130c68c869d164e40d46478eb51cd237643548ebf0ade390c014911b01a206e435a80951ada3d7459f8d730d3e333426e84f701f2122472e8bfb19fa343c3558c651c3230c459a8f4ca237058c34e4b278d3a2c9c34f86a10d6e190c261911b220233443348e431fba1a646ba86b505fe0c947af8d191be62eac1ef8d0a9be7390c34e86a10c86130c61383190622188c0148c990d523d8467d8df29a171a8435b86430986342c5d58bb119f9334634e80d119a12fee34f86b504de01141838deb1bed440635a869d1ebe1a8435b86430986317c37380650d321a7c8808bfb0cd23afc2c1856f0afa15d483386a901060b746828e7501da03e42518489211e30946878d9b18ca2d945b086ab1a0e3dba5fdd1010d42130c88d869f00ca1a6462f86b50d3a3d7c35b86431a32390c6ba82ff064a2eac3118bfb184e0c641888ea71a123fdc8108c991bc62dca5d5c6b50d3e0bfc35b86a1098634646858e391b6e2d6482f8e710d5635cc6f68baa9aeb390c34e86a10d6e190c2618d750bda178478385f919f63d743548d93181e03b407c82511a16343c6158c0d1f662e3c6808ff31ef9440634f815b0d39446e34e80d121421a7a7afc6a10d6e3d7c34e86430986446c3349101164f056c34f5101a2021a7c7218d190d3a019c59386b50d421adc26180f502fa3d842458fc71c9e32f288dc0670d3a03446684f5f80ce1a7473480d119a131c631c8c70984f1a7418c83111fee32646138f5f19f6363a6d0c03d00ca3682873d0e70d55446669586aaa22f00f484e5115883a106c7a64cdb9862361268cc0d11a313e2e6c88f8a97c73c445f18cdaa1573eec8554f1d8d3a3f545df4d2fa09e1ad26f8c53d0a7637c469786ac9a331a8c26c8b250d3d43864fd90e09e1734240118f0a9e4f1a740ad8d04965f056c0dc4d2b805234ac5974c7598ea1aa2640c0cf19014086810869e9eaf3d5c3594c8f991e1aca7eccfd90d35321635a8ddf190932a67668ca89903024c6404e719ce21a7266eccdd0d693d167a286aca043057481050e9a1d21a6a72ec72f1cb9427684e869a96772cec7935103a2061a7a876d0ed0d353d5e3498f56991f1a246474b7196e2346274dce9b0d6536ce2c18db29cd339a43594b7396e22dca86ad0d50d65427e6c8905a9ac7358c35a4db59b6a1ab26f8c53d1be2427a621c6b304a23a82806cca5201a310a744ce171d113d5e2fc8f5696fb1a742228b7c9c2f0f5470b4dfb858a0b3466a4e179c2e1a6a7becded0d553afe75f8f7d0d593a262608e88a2231ab48888d849f172ca4251509da13a01d47c58dfb04c23c7266cc06519b1444e710857719f144462bb8ffe9e131a7c0818f08a21f1ab42be903e98371ab42d78c1a99031aa406d8091203d2df6264839f1fb5361e35986431b0d3af664e8ebd1dd9380635685371c0132b67cb8ffe9fd308e416683589e371a7478d87211e65328e34c850b194532e634c844b0a1a328a739ce7319723fa46564ccf99ce1a7483f8ccf16f943f66f490fc9f033e046404b7d96fa3d725acc6b505f22d627decfbd1061323e31d85751cd1424e6a18d389dab2de476a4e7f99122fac73f86a303423d525d1cf511746331a76acc551e69407635984c31cd215d480e4d878d66132c6c35009965224f2740ce8109452e964188ba5105d3b3664b8ca11166232c4728ecd1f3e432480486a299533f9464b8ca11166232c4758ca9129a355465989491aa63b4c7718cb1128a3bbc76a9093191d43865078a0d175a27d2600cc011bed443635685a3221935466a890e10d6d2da65b48f72a21b1ab42b98e0aa0e742d4839510b9cb21ab25a4c349169143368668e94a213008407b8130a16b0eec85a869ea20f056c0df4fe3991a328465288e9195e22cc46588e51962252c6a98edb12aa251c73e90051fc530be351897f1f3e30ba882c6ad0a7a42ca65eccbd1e553ef67de882ea1273ba4849897f20124322881ccd51c91440619786b4a1ff3de43544e499c921a7a856d0ad0d5143f63548f3b1e3e07246848d98a1f707246cc4ced85a633b287cc6470cd138ae7158c48a01f27fc80750f799aa01047b550f38d3a131423f8b3b21e543d635a82f506be360a749c2c51d252cee34e8441088e2cea879c69d08fe131479350518d660b748284f9d9f3a33f46ed50eba1a208ec87550f199ce150c18f50ef9a2219a42bd90a8a1db034c120823721d143ae6cd8f189bd737ac0c98e94a15f3df41268249215d43a66cd8bd2a1cf0eec2d28f02a1cb02e474a50e38c7619a2822c1631bee31348228d431e9940ee81d8c089b7b09a46de4bab9756128a7f6c4411d112eae2448cfc9b7b350c1378dbd1e993dbe35b84870912364c7b74ff78d3e326466b4e399bbe38e27f1cfe31ced2c7e58f8cc0a1971ad417f8d389e8b33f46d28cda972338fc5c88f449667083c5994f899ae611148245021a0423e22845c3611b353e2634f8c991c35340e1928b870d3e3cd474a8d03193133661288cd89ccb00f47328f88972307343544b7d863e0c845be8b909c5b38b434c4c1b8a663d32776ceef1dda255c73e8e4718353bae0638f19007a42da764cc53129a35546ad8ca511d232bc4a48d531ac230dc64f8d27185a))))) (q (q (q (ReplayFast.packedGroup 6 0x43925c8c1a706b63712709ce131722400a872c6430d1218e42fa866897331a842288b98a17f1a7c82c8b51217e3822702ce0519893c766b984450d3e32ac6b34cb385a643c2691ccaf1a4632ca637cc6f0d65360e0d381be96531ad45948d830d6a3c74872910702be3a4435081bf188e0bfc7958e391a92350c87a8b2501be3834673828d1e221ab42be86a92086319418c8f7ea1eb43940af86b5037e0bfc07f83331e56062c7264d83a1ca057c35a81bf05fe1acc6c1818b21ea03fc72650f58d6a0bfc3599065065e439459290f517060a347064b838d6a0bfc8328d43065e43940af8d8b0d6e2c9406f8d8519ce383287ac6b50d6643d419782ff02be3afc7b38b831c823dfe0788cd69e3b41d487286ad01ba2c92706d10702be1ad417f8e4b19aa3cac1af8e0ca20f441c35990e51e3a1a740ad86b521423dfc7488d8b1a4a034435086b70d5a1a6c32186871d621aa47ab857d1eba382c35583071cd93ac678e869d01ea3ac2883cf1d0d3a439435a8f7f220e43d419780f50932124c24e849f0d3a056c6c586b7188e2cbc7938d2501a21aa4356869b0d1a392435585a51eba3ebc6bf8ebf1d523d9c6398ce5059e320a78ed0e51a9e1ad48728f1d065e3f5462381a1034e1a8435b8be7182212040dc8d2501be0344356869b0d1a401c24c8493093e39243558b9f0b4a306c5ed90011e223afc7548ce51ea2330c22c8e4516a22e745ea8dfc9c9335e40c58e48a00f43940d386b703421a8432184cb0d6a3c745f38c111a4a1ab434681b901a2037c240847d188e0cbc80390f51faa124c24e84a1093e2e8c6638f510cd23b1c22d84691d7e15d45ee86a91bf60d646c48361030e3a5c0be4d898d6e1ab4346869b0d6a0cbc6c48d791a861aac5cf8dfd20023bea74bc6ad0aea1a6c06f806d1d2e02246568b631d4937ee34d82c51bf60b348818f37181a1aac0b38f71195a00340be4be7834e1adc0d086a1188e3c7435a832f200e3f5417f8d8306c2062c0c3817d0932124c24e806d00e63a5c34c823b1e72056c0da8be7213636e404b8f471d51426e6728499092612747338f2507de426a78ec6b31e3a1adc3438f1303421a842508d869e2743940af81be9e3b3c7435a82ff1ac53c7659486b49fab126407880ff0d6a3f54359832f21ea303478e8ebf17053c767ea86b301fe03c435a90f5181a36f419780fd0d3203d46b990071e3a1a6c78986a907462efc06f80dd0d5a3d7434685430d563c441838cdc9e271acc1628c429e3b03440338f1c9fab439407e86991faa3c4c06e80df1bba03fc07886b521ea30346de8687065e17ec07a8d7301a21a6c8588f2502be3ad47488c470d42190c6e186691cb632b435583071af2337471c862f1e21396e35a8c190c6e3e3c6bc50b18d5a0e8c68486a904a20b141ac8b8b1fe63da43558ce721613f566ee85fb01fa1a6407a8d73177e05dc7ea4f139bba195432b8ebf01fe03c435a90f5181a36f4614832f0bf603f434c80f501be0344846869b0d520b14749835906822e2c35080dd0d5a15d47898d091a623fcc7b486ab19ce0eec64d85a50a1e396c7ff90db1742322475a4f138d5a1a6c34380fd01ea35cc35a8f25195a3ad435583071e2635e482d836120763a327d2cfa50d3537766ee86872096068435084a11b0d32b635686990b4a0eec29e8caca09743940af81be9bbb439435b81a71bba412c0de90751f2937768728d63028a362a825c6b50d6e0d6c2fd80f51ae643946c8833502ea05bc8258ddd1896362c6628dbb1e4a04f4684819f16d60262872c6b5165213748724fa58b4a3e92872c4f9213a1ad4872817105fe32f2872c4ed093e128424e909d09b2439435a82ff1e55439634d806702fa03f434c80f50d3a03c407f86b51bbe0d7c1ad8c0d0d6e0bfc87286a11baa399435490611b0e03447ea825121e60b1474f8f30a0c31a8435a8ddf20862e1c6a390609bab1a6c74a819301a23752872c1a10d36019c0be8d3921ca3dd40a180d11ba943960c990e4967f232c46688c31c8e43227aec6ad0a7216946c2511b82be2d82737d0870d5544160688fd2a1af435c8824dbd8d6a1adc19b8dbd1cde1a8a75acc1109e606fa822c4dd203a1a7a6dec6b709b21a7c6de90271af936f626d869a9cdf1adc5bb8b6f034e0d6c7374fd3a13a070280ec15b037d413e6738d910d6a037c7368d39051a3c42702cb371c092ec60d08cf8a13b057c34f504b9b22412a745ce8b09ba427287bc09500ca137434d4e61891a39827c7cddf1f1d2cf659e90f69af335e435a4c75849a094463a4bfd8656303263ecc7d202e395a825cebf20952f9e6848123177d409e0d38d189b531aac1378da897f7346435084c30d6e190c76386a920f2345c5fd82ff02be409c2c18e5d01a237641688fa719fa423c68e8ddf20be2f9c70f86ab18b63d327d3c6a10912334c67a8fa698071a8435b86430986300c6038bfd0b7a33f42dd8489176238547c5904e9cbb1adc83c86a10c86130c32c8cf31c0e300c31185ab19fa38e472e8bb11f163caa813c6430cd2409c6798e071a86188c71c8df697f715d4334857505fe057c6a690270b421aaa593c69f02b61ad417f80d103721ad435084c30d6e190c5938ec70d52346426e84f717f61aac6d686991bda40747e98d1d1bbe31446de90449fa71a842d685ab19fa) (ReplayFast.packedGroup 6 0x31e46c8836d16fe37147728c89164a1a4427b8bfb0d6608ec15f901898f33cac0c58fd298ff1a8425f8d1918be1ad47c58f2b03163f4a5c8c6b51d6e2e447c551178d3e346435a91170d662fd417f8df702be31fc35680d718f240bc7d586a9031a3bd43558eeb18be13747434c7f98fe057c06881b898ff1ad40688cd90d42445c3598bf505fe37dc882818d0346069463f86b70d2213bc1b090cb065a36440af8d1709ba13dc6f58d4121d643a478c86ab1846317c6698b9f1cca12243548c3118f242941688f111e9a2d8c67e90910aee2d327bdc6b506563dea83ec69f0d660b4c0ae8ff716ee41f288bc69f222e0bfc35a511781a2445c3518eaf19b21a82743ce651bd53abe6fb86b5222e1a8c1ad86b71d5e1a2c6ef8d3b09a63a1c3218d1d1f421ab478a80d7215e42743548c571d6643bc86a4cd983423f4a7d0ceaf0d6a37dc74391170d460d6c35b868b1a7603447d0869f17f606848824fa19bee1ad488b86a306b61adc757868b09a634ec3218ec70d523a1c6ef8d1d1b6e0d8469c8fa10b8219a469090e50bf63444195834d19b23e3434c90990d5637b47ce8fa70912334c7e44bbd977a3cca757c0d1164a1a7a86bc5f51d66363c35686891c75445e6fb80d11a3213640c7869f02be06ea845c4d9164a1a7a817c0d71fa542060689080a1ff3afc2bf90fe96672ccc35450df99ca190c7974dbd9b7a33526d0ce55037d2fd65fa8d18a1a309b46884bf581a22fd460884f303712fd634f80d117ea3afc128823b21a2368434e90df05fe40bc355826f018e422c6fb502f97ea09443548da10d3a17fc88290270d6e093463a823b1d7e034434f902f0d32445c20d8f5c9b4344148138bf5049a1ab475f80d10d3e06843508da102b6435c72ac69f04de0c1c72a818b1bed2fd65fa8eaf1d46441481386b701a21a7c597868f02b606843508da119120bfc1698dad1c421a646a086ab1be236c46a1826904da1ab486b8d0716b23cac6c884d9164e372464d84dd1f6e30a466a9021219a02ec7308e6720730fc481c4fb78d562d447db8c0e99371aac30b8c9b0a1a3fd478186a918aa00a48108b8d1b01341e1b68f8f1a0e42126d8c2d30d3e0bfc35b8d3916b637dc6c8832b1fee377c5bb8db11c613a8e34f910502be3a8c3558d4184de35040c58e549d4744140d086a1204e1adc068869f1b423abc5928ea30d520b44710868f05fe1a745fa8c891be23a7c68490db1a7237dc8328e2f1b223e3c87b8cb6a1b73abc068869f220a06843508da1164a3a8c35490270d6e0b447108df11d3e342478a868f02be3224134826f04c209b486b83f519b22d3434c8dc91a0e436c6f68c029d3f3c5488290270d6e1a7c0688b250d1e057c17f81a10d4236846448e9f1fc22cec852862d0c62301c71b8e851eca343c82f8df70b5a424c6a18e151e7e1a645ea8cf919b13a8e34e8ea31d393abe7578d170d393abe6b98bf5220a0684350869f204e1adc64480d1165e056c3478eaf0d5637c46d58699088a113c79386a91696390c2fc85e31c423d846e48c0f16a22e346038e271c352d2e34f8d73220a409c35b80d1165e1a3c0ad8eaf0d5637c46d58699089e364c17f86351e722d2c5b88b51026a33226d5cd731b552fd634f8bf517ee2fc47e88ea70d3a1a640ad8b8497e344140d086a1090e2fdc5f880d10d3e368481386b71912375c597815b0d1e372c6e690371cce0b4c69f8f6100521aa464380f520d234bc7508d91065a3a2426e8ccd2073026c81c8ead1f9d34be1a382ff1a5e44646da4c878d42121c1ac8dc91b220cb41978e89199a2c9c26e8c869b9b121c60f869f19ca190c7108ea91b9a0b1c6c8832f1c9e3a246668b4919ad372e60f86a10d3e330c83c8ce51c42373416381211c9e335a6ebcbf717e21a8434e8dd71b96330a6d0c4ef097e428434e50fb805243ec77e5093a20a409c86b90931ae61a7c726818b1c3d424e882902721ae09a4849832d1b2203440dc8269204e1adc34681a10d42322406886ab0a7a13dc26e869f05fe387c6d08daf06c2063434c8c5521d23c646118ccd090e12247828c311e063f2c2e750939a921a7a86bd0d705fe1a7a86bc6b7220a03440dc86ab21ae14f484984f71b092d2e8828d730d3e393417f8b4aa1af1aac34690d709ee36fa86bc32d21ae14f466d8df705fe1a7a66dc1a10d4203441b0818d031643a478c8c2318be39346b98f8b09ee122466d4e2f9fa6409c35b8c891c2e3644717868d188e08e468c81a10d423fb468b8f8b05a2388479e862d1c62314417f869e9e7b3f4c0d086a1204e1adc71084890d1a3e1c6448f3d20061aac6d48d4120aa072434c8f8f1fc2141486750038d6e1a3429e8f050c6a364c801850d1fe213f434c8cfd1c6a347418d8c509e7b3f4c0d086a1204e1adc710868d1f0e322479e86ab0a7a3c1485e86349e0b416430b861518a23fea79ecd4120aa3e3c7f08dc71e7a3c147414c479a32311c355832d1b1a43a426e8fe70d3d311e7e990271c5e0cb46c88c891c2e0b4468b8f8b1d221a8c0d086a11fda122462391150d323a2c7f3869ea22b14f435b868d1936364c88a85ad19fa30c486e51158d6e44547b28bd3011e3882623cfed05a21adc34682471c42311c34c8c9b041a364c14c85b31ec9311e7458fe70d3d3a463988f8aa20f0f947ad50038b06)) (q (ReplayFast.packedGroup 6 0x408a65acfe717ea3c846f48bb71a4a44347ff4d1983f22d6a72cce1f037d422e8458bf4a0e741cc5fa4cc797722ecc6634b9781ba3f4a632cc651ce30bfc1924e1f89ba2fd2702ce050d6d431e34e8c731a7e0b1c64c508b8d5a1a346744de19bc21a626aecd830d6d3f7e7f3884897eb1a6c7f3c6b51fce1acc5fa869f1fbe057435a82ff1fce1acc16983251aba1ab484590c71c3e39c40768b971cb135767f386b30d6a1a7c7ef815d05fe0b4c1928d5d2116431c70f8e591ce203b45cb4d5d9fbe1a7c6ae8d19196a36448404cb58d3e3f7c0ae86b505fe3f9c35982d3064a3cac797835f03162e1c65a5081a10234643508fdf0d3e33646ae8c8901a21ccc7f386b30d6a0bfc67690d105a6057488b90270d6e370426e84f71caa350c81590251b9238846818e67017640e272acfe70d661ad4195869f1fbe057466c8d5d1a323954355873305fe33b467390d105a6409c35b8f9b1bee336c75f907c9b833f9c35986b506561a7c7ef815d19b235748408d191caa1aac350873305fe33b467382d3064a43446e08699222e409c35b8e61090a12248668b871b92429475f86a9216613fc7a58cdb1bed3d2e81386b70d6a350c7a585ab19fa0f7c7f750cd8d3e3f7c0ae86b505fe3fdc66a8b5b06be4332840ccd91fbe1a7c0ae908109b21a8a66cc69f1fbe057466c51179fce1acc35a8bf50d3e3f7c35a815d204e1adc88b82690d5a1a4466c51179fce1acc35a869f1fbe057417f82d3064a409c35b91171ef637dc73880ed172e0344597869122153f9e35a869f05fe3f9c35a8fdf0d5a409c35b869f02b63364345910501ae09a468c8df71bbe0d840c68e8d09ba43b478c8edd1bb53f9e7f38d190d3e3f7c35a8d0d0d5609bc1838d3b164e056c6d04d0d8d3e3f7c0ae8d0d1fce33ec593863b0c72409c35b86a109c2410c2be90870d12190c26186b5219609841368ce119c616ac67e8be1183a122467a8c0901be409c35b864309861a7c7ef8097013a08ec05d8f59213a3ecc6b750cb9fce33ec5938d9121961a7a686cfe719f62c9c31d90270d6e1a8427090430afa1a2432184c30d6a10d46868ce31a5933ee34f8fdf02b63362821c69f1fbe410c0ad8cd8a0871aa48218fe7164e18e481386b70d42138484386890c86130c68c869f1fbe1ad417f815d180a0d7c7c78c1f20f233ec6b45043a10e409c35b86891fce1a8432184c31a321a7c7ef86b51b820bfc0ae82d70d32410c6f690a10c72427c71284e11b6e38cc613862319ed389634f8fdf02ba3362850cfe70d3e3f7c59380d121412c9e81386b70d121a847ef84e1164d421e34f8fdf0d6a421c3558e2519ce14e429e86a90daa33ba843d0270d6e1a247f386a10c86130c68c869f1fbe1ad41378307210e417c88b8b5b1a7634ac354857d206a380c334832b0bf2388c37c80ed1caa0c946a38cbe9a5700a47ef4e259fbe389401486a89c4b389481386b70d121ad42be8d2b19c637cc06881b89be7409c35b86891fce1a8434f8fdf09c22c9c6c890ca9c4b1a7c0ae8fde9a57037c7f386a10afa409c35b86890d3e3f7c35a81b909c234ac7128b270c060bfc7218fe71a321a8434f90270d6e1ad460283251be638e266cc0d103713f9e7ef869f02b6034484090a109b21a8a686d0271a1a1ada6e7c1a11b9d3f7e35a869d1fbe445c13486ad204e1adc348869f01a23f9a815d02b0d69305629f8c14a1171ad413491169fbf03447ef8fe70d3d3f7e34e86b501a2445c13486ad1fbe1acc5fa908b0d46336435084bf220a06940d18bf719122d0468b826f0d5609846a190270d6e137427984f70d3e3f645cf8f111e9a2f6c75f85ab19be026c04a8b1d18ba34245cc8f251c863c045998d7099bf3afc350902719be1ada5fbc6b50d3a445c13486ad1fbe1acc8828c8901a22fd468b8adf1602409c6308af71cbe1adc7dd826104da42541378a2f0d562a7c6a188c117ee2fbc5f9869f11ee2e7c7f387331a323e8c66c8f9f191a1a844aa8c531c8e32547f288e9195e253c6aa8ed709ba2ca4279908b09ee212c49e897f1e223d345ed8ca11292356c75f85ab1166354c61688cb1ac2239461b8cb1128a3bbc7748c3513fe3b445f28ee11d8a39f473b90c91892206466fccdf222538fe71f8e129fbf1a747ef869e9a1b16b42d58cf8a13b1ad407c83051e692ef634e84411779409e813909d1a1937066e086b49fbf034435a911704d21ab483a826f0d56350c0af8fdf0d4234647e98b251b2e32247038bf5173e411c6ef8e391d1a2fec32b84f71e212fee35086b70c8641e435a911704d21ab483a84d317f63b1c2e086a921ca435a823d1171a861ad413486ad20ea2c9413786ab1fbe3f4c7038b9f208e1a8468c815f1b2e1adc3218b4117ea06940d18c8905fe134c6028f2b17f63b1c1a6834b085a1aa404a8d711fb240a2703cd190d421ad488b82690d5a41d417f84d31912409c35b864320f231bc63886a91c0e376484f8c051c763e3c86bcd8f2235381e35a911704d21ab435090270d6e323c64490791a32057c68b907505fe381c86b909f1cba39a27efccd921161a8a784cf091fbd2d060328b40a08f1ab42c190469abf1adc3448d5e96832d0466c908b0d452d0688b80bb0d6a359c34f82ff02be3a545a082611b3602dc62f8699088a09a435686a11a3212fc5c886b718fe) (ReplayFast.packedGroup 6 0x33b434681f11eee188462a8f211ae6322471090fd1c622edc5e38be896733f9c5fa8da70d323b5464c835f01da393c0ad8e1f165e037c5b78d91065e0f6480e81a10d4237dc1958cd51d2a315479084db1b061adc6158d73065a349435680db19122ce43558c191c3243ec6bf8cb51bf22d7473082d31f16437c71084bf1eaa360469f8cfd08be04447d9846118ca3ea42868bed190a304c5918f3b1f0219ba76acbf51fce387c59780df16de0f64195815b1b4e3b5483b86a319aa39325b7cb6f1c3e056c69286ad1cde369c80e8b2f01be3cbc63386989e5f2fd47f38d7907b23cbc64c8e491daa3112797cbf506be136c3514b6f97ea2dbc7978ce51c3e056c69286ad0d5638647378da7165e037c7eb86a905ba00a462190750cae196c2ba8f4d221e1adc67e85ab19de42d48398f3702622d147274cef97ea3f9c1e890771e4233bc3518bb91cce128a7ebcb6f1d7e387c597908d2109443e5fa8e1f02b6360c26d86a296df2fd470f815b1a4a1ab43558e191cde2cbc06f8d850d6e360c26d86a29e5f387c0ad8d250d5a39bc59780df05a63cba737ce6f17e9369e5fa8e1f02b6369c69286ad1cde387c0ad8d251b4e0b1c59780df16de3cbe3568f2f06b241d48878fd696df387c0ad8d250d5a369c1638b75203a322459780df19ca0cdc1a08b8d17162e1c35b8e710d1a2dbc5c4903f1d7e3d9c2ba90c70cb62f8281fc6ad0d1a361481f8ce718ea300435450c79fce2fd488486ad1d7e3d9c2be86a9005204c47f990c71ae61aac2358cac97133d2480d8f4d1d7e1aa46738c0180523da25b7c3370d6e387c0ad8d250d5a0b1c6728da716ee2dbc80e8c890b5630046324e6f9a8616947374da7858e056c6d38b891ce22e345ba8b6f1ca2387c80e8ca70d4606843508d830d6e39fc6448b2f01be349462686ad1b0a1a3475f8f4d1c4237242d58cf10aea2f826d3cbf51fce387c80e8ca70d460684350815b1b061adc73f8da70d320f641638b7716de322459780df1a4a1ab46268d851d7e2de47108ed502623d84790802b005211147cb86a91b4a16ac5d94c4d9c3e056c69286ad165e036c65386a3203a068c59c8e190d560c1c7fc8c4c96f32fd46b98e1f02b634943568b2f01be36446d38699065e329c3518e7f203a06843508d830d6e0b1c5b78c891d7e38845bc86ab1832386465a8e711b022e1c67e8dc90d123d325bccbf51fce3afc70f8b2f01be369c34c83d9194e1a8c73f815b203a2ce419681a31b061adc69280db16f23c846b986ad058e0c1c7fc8c4d203e42242b98de9170e2edc7ff8e7096f32fd435682c718aa42d45bc86ab1ff236546268d851d7e407c8448573067e340c8538ffe989b0b1c6268cb318ea407e3548029203d329e26d8bf49b4f369c35184db17e9369e5fa80f7058e387c59780df02b6360c73f86b71b4e0f741e88ca7026234945c486ad1ce23ffc635cc7518d5369e07b8e4d1c3e40740d086a102b6360c35b8e7f058e319c3558da719ca190c6f64da79c3e056c6c186b71cfe0b1c3558da71bda2e348844da79fce1aac70f901d03421a845ba815b01ee369c6c186b71cfe36441638b7716de322459780df069a008417f8fdd026241cc6618e511f22320c79090bf1eb62ed434385fb092238fc5f58c07178e3fc47fd4ded9c3e2cbc06f8dc91d7e09346f64f3798aa3cda73fcbf51cfe1aac1838e1f203a0684644815b1b061adc59782c716ea2dbc62f8c0b20ca168c06e86ac98172fd470f8b2f0b3a037435650658d42407416383071cda350c6c18b7716de349435690651bee34446ef818b06c23ce46b98c0b183a122460484a304760cfc2618dc898171adc6058cfd0c9a319262fcbf501be056c62f83d907ba0f446a28699179a03dc0208d25209244240a986ad0d523e4434690f11e8939fe5fa8e1f165e169406e86ac97d7387c59780df02b6360c5f58e7f17672fb46324e679fce387c80e81a119123c8424884951cce056c5d98e7ea1f7037c75f828b1bd9300617f905a99df3f9c83b8b2996521a8a5e3cddf178e33bc17f905a978f2fd45e38bcb1a86347c6004cef97ea0cac677815b21f631545ee869916f23a5426d86a318b636f25eecbf501ee43ec62a8cef0656056c26d8f370d46316c6de50fb9fce33bc70f8b2f01be056c83b86a31b06316c35b4c67860e319a677ce1f165e33bc06e86ac99df2fd475f8bc91796387c0ad8da50aea1aa461d8f7905ba00a419584db0d460bfc5fa8c5119de30640988b8d19ad33be7f98b8b1fee408c0fa81f71b31316e5fa8e1f02b6349435685a3165e037c6c28ce705a6316c67786ab0d1a31d470583070d52427c87d50df97ea2ecc6b980f70d320f6486f8e1f165e037c07686f901f22fac6328bed18162f7469286ad05fe10646c28b310d1a313286fd0df095e129c7c54e7f9c3e360c35b8c0b17ba34946f6c6ad1c323612632cf63178631926c0cbf51fce0f641dd8f210d4212245d98bb71f2e128c7aa8f3b005612fc2868fb31b0132d67f38bf50b4a0f641dd869f0df2310479081a10d42069c35b80f901ee35cc70f868d196a1aa416e8ded17962f3c2448bb71f2e3cec015850d1a4a09447a68e211cfe11ac7d98d3e9bdb1adc5fa85a507760f6470f8d730d3e03dc37c868d196a1aa46928d7f04a23ffc60c8ded1fe63ae45c58c991a32))) (q (q (ReplayFast.packedGroup 6 0x3b644ab89491c8e32bc4598ecc975b057c34f4e639cc61a7a77eccb51df9398e35a8e630d5a2eb43448ed50d3a3c246a190fb1afe39bc3558d91068e0cac1838df709a6377c6a68bd100821a64597844517d2434c3518e6106be36542be85bb211e1aa474684892082312c63d4d959cc61ab43448ed50d3a35342698d910cd2190c6ca4bd18d6a398c3568bad0d123b547848e6f065e0cb41a3834d06962f4406f8de719ce3b1c6a28f770ade33a2763c6b51cc61ab476a869d1e1239bc76390fb0d563c746cac6a11daa1a7435a84d3065a0d1c6c890d31d2239846ca8dcf0d453b1e7318bd10d6a2eb435686891daa3c24737834b069a0d1c197832d1bce1a7426990fb0d5636443218ec704121aa26f3c69d09a61ab46a190fb0d560c1c6fb8e6f1b2235fc3448de71e2e35c45b685fb1dfe1a843218c211cda3b1c84786a909122d7c75584a29dff3bfc34e85fb1d861ab46e98699038e1aa484685431e1633fc1d380990022367a6e9c69d09a62cbc2228be921a61a8c7308e05034206146088dd308b63d02784cf0917d21a8c350815f1c093c2635a8e630d5a2eb43448e1f1daa1a745e880df0996190c78485751eaa1aac5cf8c1b1e9a400467e815f1a9e32247478f4f1c0a115c22a8cc71d822d3a7aace630d5a3c242be8f5518d21a627aacbd101be398c3568bad0d12387c784857d0d52410470085750cb2195c3218ed50d3a132c59784451ab22ca47aa84a30d46122467e8fff211e152c60b8f411822312c3178d8318d9305e22a84ab09522f7c60b8b4f16ba3912784cf090d6a398c3568bad0d12387c5e880df1e222e7c355830719ce3b5434e84cb21ca3d246b8815f1a9e0d2c165832320b635e47c6904c9e932eb473186ad17a2037c3448f490d3a132c2228f550d461ad46ca8d111e22339c2d88bc521ca190c2fd8fad0a9631d46ac8c2121c61aa46c88c0516620d7c60e8c091d263fa46068c1f1f1e13945dd4fe98d520b340e28fe916c63302784c6b51cc61ab45d6868917a2037c7888b9f0d560c1c6738ed50d3a132c34c80411e1217ec7d68c210d5230146a581c7004631ac7b682c517362d1c6064f098d5a1a247888ce71e1141060af90409cdb3ddc6bf8e6d1a8a423c87c4bad8d3e387c35b8be91b161a8a869cb2909452f4634f8e1f02be06e2610c6871841398e34f815f1c3e3492802d0051cc61a82836d0fb20d9428e359908d21452cf659e869e975f35cc2228bae97932f245e886ad1afe434a702ce1f034206fa784c69f02be3c225a7cced1e41347e5f486a302be068472c4bcd979a2f4468f8bc90d5a14f47ff4ebd8d3a230475e4c59919623344608c5921912ff619786b2a117150c84550fd81be43f40dc50338d520bf48194fcd9d7e42347b34cc59f6241d43564d15894224f2883c6a11c8a441c35d4ecd919623aa594cbe91651324e5f4824d1926387c3598ecd1a2a331469d828b02be387c0dc4cc585fe1ad268ac6a30d6a1acc75f8d151e5a1adc6728e9906b6331414382891f9a2ff40dd8141169e3812649c24d0d66180c12486a89d9b134c6f24edb9aa63b6c4aa8945200a3b346584b6f8992133434e8b6f0d653b467688c93175a27f27e2cfc5200a1a82761cec3205941c68388b669e9f32240d381a1176a3d3a5c0d0df02be1a7a607cc890342069c74c86a1176a330c35b8c8f1abe303a75bc0df0371362e0af8d8a96d31a8c1b08b691aad38c635b8e310e7e3d8a7e0ce471f8135360af8d4c9e471a741d18f22a177364485d8eb718c1332e6658b811b913e966c88eb69f833f043504bfd86b634f261fc69d02c630fa738c6a302720d7c6fc4e41827204d47208e711ece37245c38bfc9a2309ac6884c4f8d32113c6274b3f9b1e0c8a6efcddf0d6941b683686ac99231ab45db8bcf19212fd626d8bf4a08b41145fa4f5d9eba2fd27efcfdf167d439e8738bf49fcf3f9c7d24ebd9fbe3af2651cca317e93ef67de8bf4997332e45fa510da21a2fd2654cbf51fbe32a27f1cfdf1fc53b365fa8fdf1d992e965d28bf49ddb3f7c7764ec99fbe3b22864cfdf219132767ef8c9c99433f7c65050d99fbe436285bd0b717e9360626d8bf49d1f3a3c5fa4ec19d822fd26a2cd4517e937e66fc8bf4983330645fa4c4198822fd27aac4db17e9425e84b8bf4a00340045fa4bdf97be2fd26fecfe71bf92eee7f38bba9f2f3f9c7cb4d139fbe344a86fcc4117e937be6f78bf499d333a45fa4d959b2a2fd25aec3b317e9347e68f8bf4996b168c5fa4d7f8b3a2fd287dc5a517e931de63b8bf49c330f745fa4be989b62fd25e3c72917e92ede2158bf4a1fb10a45fa4f7787a22fd2856c3d317e92cbe1ec8bf499db1c8c5fa4b3987fa2fd2727c41717e93c867f38f209dab3b5435a4da797ea03dc1ec869896df1ad476acbf51daa350c70f815b1a4a1ab42d286ab060e37dc5b7832b1b4e393c809cbf509b6404a727cbf519320d7c26d86a29dab2dbc195815b1b4e3b5407b8e4f05fe335a727c6a309b62fd276acbf51daa136c3514ed59b4e1a6476a80ed1c9e326470f8b6f0656056c69286ad19aa0d7c74a8df7167207d40fb8ced165e0b4c2a18c7521592cbe1698fe717ea387c59780df02b6360c35b8d251b0a3afc3568da70d323b540768e4f19320d7c5b783d9203a06843508df70656335474a8b3903ea) (ReplayFast.packedGroup 6 0x46c34f82ff2025421670f8e051b0606fc64486b721461a8425f845b023a38845da4eb79c3e058c75b8e1f1726058c70286a12146421425f8d1b21ce372434f82ff1ae239041928d031e722e1c6b980ed1b4e32645fa8b7499d7387c5c98ceb2146058c74190e71c0a43f40498ea11b921a8468d84c90d3e360417f8d711c82385c1928d031e722e1c6b980ed19322dd65ba8f9b03ea3062675ce1f19d6024c7414ceb9c3e33ac35b81a7203a1a7a675cceb1f861aaa675cceb0d5a1a345db906d179a0fdc2bb90ff0ae233948228c8917613f0e70f8fc3012233ac3568b930d3e056c80e8c67060e38147fc81a30d321a845b790ad19ce150c35490511c2a346c6cc8c811fee2d6c0fb9022a15b42b45c98e050d4230ec6c88bfd1a3633a41f0848909463d4c6b9844f1f6611146394ce98d5a1a345db8ce9222235fc61c4c3b8d423224356868d176e30ec7548db30d5233945f18ce9221a2f3c2608cf89f87387c7414ceb9c3e33aa5c9c69f1726056c819ce1f1a492e4e70f869f17261ab483a815b1b061adc8518d9120663f0c70286a0a0671a7c85184d302b61ab472185fb1ae240cc67386ab21f62e025c9c6ad0d3e41d40ad90a309a63e9473182ff1cde2e4c5c0ce1f08da1ab434f907502b62e042ba8653037206fc06f8f4e9cc7387c7318e99037d2e06356816320661aac87d8b811aba3c427a7cf4f1e99357670f81630d12357269acd350d69398e7318dd89ba3398c6e84f2d9cc63cb2690ce631a412cb619b86b29beb08ec3594b39859a1aca5fcc2c50d65385616e86b2a1cf0b4c3594e57865a1aca68dc32b0d6532ae12286b2994309443594e7b85961aca5bacb750d69390672086b29e8b2f247a24b939726428a87fc58321fd41b683686ac9b4b36943564ed79fb63b5c73d4ebb9fb63aec73d4d279fb6349c73d4c97992e3282646cc8d19413b4e7ed8ed29dcf3f6c7734ef39fb63bca7c1cfdb1f0537be6a18def1e4136966d2868d17913a4625f8be91d221a8c6b98445195634a2748cf8b1d22398468d8e56982b1aac60a90e71c2a3f9c5fc8b391be942e67c490b918c139ae7378e6b1ae138ee70f81b89f4b3e9434f5033a146180c8194fa59f4a2fa43514fa59c3e3e9435b8e631c761ab435a8d9105fe2cb43558d3b04c6345460890a31926427c602863b0c721cd406e81bf1aca402c6448e99216e330c354820d164242a47b18bc3167d3456731869f1c761ab45f486a31a2a06845cb4d159fb6345464f8be912fe23dc34f86a31f3e314c4a68ebb1cf61ad47318e3b0d5a428c31d82ff1a76098c7de8c8d1942364477c86ab175a3e946028e59118243046ad8ee31da232944748caf12921adc75990bb145e18e435089551c8e354c4598d6111963b3c8418c3d1aa21a1c82d4d519fb623dc34f8f9f11823ef46468ca11cc638ec35690a31c8e22cc46588e5196225147778d5115422b7c76a8699216e36e47da8a05103241bc80290d89dab387c34f8e631c761ab406e8d649cb3387c34f8e631c7633ac3564fc39cc63f0a7c2cf850d653e2657a8e6315ed37862228de11f1131066c886b519da2fa43518c411cb23b5462a8e4f20621aac7f38d4f0d3140c618390311af13b5635a8be90d46364476a8d4f85fe353c7954ed59c763b5434e849b19da3644731901b0d5642dc354825105a23d9a80dc6991c763b546c88e6f18821a747318ef920f61aa41d1901b1f2e2ffa71dd0a31c3e057c71d8e9b037d38ee5f486a29d37322474d8e3b0d6e1acc35a8d3905fe134c83a8e99034231c46ec9035198634843508f990bd21aa42ba8d5f181e446c7bb848908ce3e2a74dce1f1c761adc35986b51a720bfc269815f20ea36440df8e9b2236068463786a89d372fa43514e3b9c3e057c0df81a717d21a8a69cce1f1a721adc0af81bf034e2fa43514ffd9ae611147fe4d398d6a0bfc70f86b30bf6134c69c8be90d4638ec6c88e9b20161a8271dce1f17d21a8c35984d31c76402c637cc6f0d4134e669c86b309a636442fd8e9b1a3e1a8269cc0df0d6641d47378e3b1a720a3c7d64e3b9ac61acc35a8be90d461a7c35b90750d52446c82dce1f0d66134c0af905b037e32240d08e991c76330c6388d92a237387c35984d302be416c88d81bf1912068474c8e3b198631c46c74d4f9c3e1a7c6a7815f1b45371e6b98dc71e69358e5f48d630d453f6e70f89b4a1071a8c4bf8f9f21053aae684802900463aac7ed50a397d21a7c34e8e1f02c6428c7218fdd0d322cbc35a8d250d5a2c9480e908b0d66331417f8f090d6e3b343518e051d3233c43508c8f1c1e1aa461f8d7301f203b45ba8d6a9c1f1acc2be8e0f209e40d25bac6a30d3e0bfc5ba8b5b17ae3b946a18f8b16aa31547308e71169d35ae34e8e1f214600a46b5908b0d661ad434f901d19e23a640b18e051a4a1ab47218ccf19123c2435b8ecd1b3a39445b08bb5211d428e70f86b50d3a1a7c80e8c8902c634943568b2521161acc66282ff1e121adc5f486a31c0a3a6467886a12146376464786a91b22427c16b8c3f00522f5c7198d6d01f23942847c6ad0d1233a484785751afe3ffa784c69d1c3e058c6c18be90d45333e34e81630c66333a766c0df1c3e2c9434f508b8d3a3b5434f50ab8d6e42ac6304da59b4a422a5ebcbd70d693b4e7698ee2a1833294860894d1aaa)) (q (ReplayFast.packedGroup 6 0x1adc0d38d631af6360c7c28d3d06b6312c82c8147028a05043558b371e4a3ccc7b98b690a7a30246848b5719562d4c77b8f0f182a1a82620c69f0d1a057c6204e2b81be1a7c70fc15f1c3d3bb65f4897e9d772fa43514e3b82be38ea646cd911f4a41ea62ccc591919432662c90c8993f327c75d4d27993e349a76dcc591db53af662c8ebc9fb731647ed4ec998b23b2286ccc5921b1344e62c8d1296532ca42514eef98b22522658cc5912992e4e35a8b9317d21a8a64fcc9f18b32ca449e4fdf9fbe31643504b2996521a7a646cc8d1c8e22cc46588e5196225147778eed1c56255280ac15f21864052851c69f21462fa43518f6702be2c940498e411c0a1a840488d8b0d6e3d743558b930d3a3c742688e171e5a1ab45db8c2f1c123a5434c8c55073e38b478f8ec31c2215fc28183f907c638746bf8f211b0a2ea42a285350a2639147914e118d52430c7084f5d9ece3cb43568bb721462fa43518b930d3a30bc34f8e1702be362c5928e0519521adc04986a119123d7472084c90d52382479c8b3920f62d848618699197235cc6c88e5717fa3e347108fe70946328c7188e611bbe37e27b3cbe90d461a7c7b386a102be38127b3cbe90d461a7c7b3815f1c093d9e7b38be90d462e4c34e84d11c2e3644608869f1e5a1ab45db8d351d021aac29e8f2921a635cc63b86b70d1a38046748d8520022f6c5e583e107ea38a46fe8f53207a391263bc69f18ee35f2794cc111ece2fa43518b930d3a428c34f84d11c2e346c79686ad1cc2122479490ab0d521adc6508c7718f93a0669a8c1117d21a8c5c9869d21463d9c2688e171b22346c79686ad176e30bc74084891e521aa46508fed095a12ac25490170d6e33a46738c910aee3bf47c983f91d8634241cf8d9917f22dec34c4c918d5a1adc34684890d3a13445db8c9116623dbc1fa8bef1675405e34f8d1b18ee405c7484feda1461aa46508f6717fa2fa43518b930d3a134470b8d911fda304434f8d1b185e2df4755869917f2010459e8d29185635cc7f58f1a9f27057c34f4bf98d522fe47c98dc89e532edc34e83a70bfe15fc79484ab07f13a067b38d9117d21a8c5c9869d21462ff434f84d11c2e346c79686ad176e30bc86984450d3201047408f6b1bee097c6f085430afe361435b8c771aee2cb40498cca9bc3111434c86a91942071c0118bf91bc234c45b18dc89ed72fa43518c2f17261a746b9869f088a1a640208f6b1e5a1ab45db835b03161adc7df868d0116024482b8baf0d5134d634f815f17d21a8c6178f2d0d5a350c69a86b71bee377c87d86ab196a3d9c5c9869d0d3e134470b8ca91ffa062c7c58e0909121a6467e8fb916f930467b38be90d462e4c34e869f09a2385c79686ad176e30bc6088c4b1c0a1a847c38d4321f632d46bf8df70d5638740c58ffd1c123e2c34c8489073e30e27c3cf2d0d5a2fa435190a31822360c35b868d1c0a1a845c9869d1f0e02440498c4b19123d9c70b84d10e5a2ef4240847d176e415c70086a91ab230a45fc8dc91c422e2c7f98d311ed21aac8388ce716a22e9c80091069ab32fa43518b930d3a120423e8c111b22428c5fe869f09a2385c68d8bb7185e335c66a8d731c123a547c5869918aa12241cf8b7d1ab23c845ca8bdf187330e41fc4f679ece3cb43568bb721462fa43518ebf1bea32ac65080930d5235dc2a186b7178e36127b3d0a31ece374418e8eb69ba3428c5f486a31e5a1ab45db81a70d6e1a3434f8e6f20ae41ec3544f2d9f621a7a851cbe90d462e4c34e869f1f4a135c85186a91e5a1ab45db85831ba241d472185fb1a9a35c435590fb20a53cb634f815f1a49428e5f486a317261a7434f8fa509ae16248518f2d1ba23a6435680dd1bfd428e30190a2a1931a844aa8e47219142ae356853d19d137462c190751ba130be17f869ea19343246174bbd97261a745fe8d911fda11043508f8b0342312c5de4d3d86b634f2621ce430bfe310c3544b399a362ce46214f5d8d5a15fc5db8f5c9f133e248554e1f9c3e06e26c1ce1f1b05362e70f8d8a9953387c0df4fdb9fb632a2617cfdb185d3b267ed8ec8987b3f6c61e50d99fb64362592ce1f1649306670f8c189bff387c6ff4d7d9c3e35f27d8ce1f1f61344e7ed8d129cbf3e2472f4d779c3e35da692ce1f1a493ade70f81be9f7f387c0de4b939c3e2e4c35b81a71f7d2e4e5c98eb71bca1ab465086a91bea32ac75f869f02b6437c7ae86ab060e425c2a18da51b0a30746a1906b1811425e70f8f891fb623dc34f8f9f18a62e4c75b8df51956425c646815b1c0a1a8480688e9195e253c64a89551aaa3b5c67588190372021c3ff8c49193a3f7c4728cb11296354c7698ed11d7e379465086a90d5a437c7ae86ab060e28c46c18c61203a3eec54f8a0315be439c83f8e6b1b0a402468d8d43196a35fc4a28f9b1bee2c047778ff7031e397c7798b77210630f47784bc78d5a1a342a18d43196a2f1c6ab90a71e893ade0b18e1f1d6e2e4c70290331b0606e435086b701be33b48428f791d42372472b8d1b214612fc5f4869f22121a642228f8b1cc212246d286a9005204c417f905117162d8c66a8c991d2a0d7c5ad8c551bde3d0a828ce1f1b4a1ab47f98f690d56306467390fb1ffd3de65c990e6a10b387c5c98eb71b0606e406f86b7206642146d286a91ef241445c68d1b2146) (q (ReplayFast.packedGroup 5 0x1ab406e8e3a9ddb3bb406f8e3a9ddb3bb47d886ac9ddb3aec7768fd320f62e4c34e868d18aa2fa43548ca11f6230bc0af90c3214a38146548ce50d42322425f8cc31c6e1aac87d853d1ae6335c79c8c29170e2e2c09b8b5106523c0c10290711e1a34ca6b9cb930d3a35cc60c8f771ffd38de75d815f1952322470f80db0d5242948618c2f19423bb47e9907b04120ca43108b871c6e33547fc8c511d2a07dc58f8e109ddb3aec0ab81a319512fa67d88ebb17d23bb483d868d1f762f0485188191726230434e8f9f153e36948868bc9179e3f145d28c971892329464e8fdf165623a46918cb11dde3b647738dc71ae6111c7e088f71fc63af47c18ee9201e30f44fd90e1145230bc0af8f1d1c0a335c3558a2f0d4225548648c2916023b7c7648fd120de3e226e3cebb17261a747bb86a102be381262acc5520f53dde25f8f769fa73aec0d280cf1fa5315675d8c5517261a746178fb11c3e057c6e380cf01b6381465486a1034612fc7bb8da50d52430c65090a51ace3a5466a81371ca62e1c828902906513dde6c88f7709122ca283dcebb17261a740af8e050d4212fc7d886ad1f7632a470f80df153e30bc56f907b1a36395c85c8e411c9a382474a8d730d3231545978f8b1c8e39846fb8df91a863c82720cebb02be32a470f80df1f6230bc0c58cd51c8237dc7258ebf1a8639e26fccbe902be30bc5c9869d1c9a38246fc86991832405435483a320b9391e75d8be91dda25547cf8b9311821a743508e471fca2cac6588d551dce428c47b881911d232bc7778edb1f06403c6938ed102be30bc1b0818d031642544178e4d1c12312462c869921923ba461e89fb21c230cc8628a29144a3b2c65d90111a6e2d0c6458d131ce628141d18c4ea0f73aec0af8e050d4225547d88a9f0d5a2b7c83d86a914063aec77690a311ee2e4c34e8e47103223047cf8fe511d232bc7778edb1f06349c5958cb11aaa3b9c7688fbb02be32a461790b91a923cac0c6818b105e39347048e9518b235cc34c90b718aa3ba459783a30d5628c46278c3d1c7a09ac0f88503200a286486c4d919d7636446768e1917b21ad45c9869d191a30bc3548f2b0d3e057c654818b0936382474a869918aa418a676cced0d5a037470f869e99db3aec7768d9119da125c24d869f11ee2e4c35a8b011f3e314c34e88c1214632c440c8c9f1f4a2b7c68f8c8d1f62362c0af8d4905fe1a844aa86a9153e1adc6308ca91e56391c6aa8fbb1cbe062c7738e951c123b4462a8699216e0e8c3558a31189e09ac0f8901b18c6401450c8fdb1d953e9675d8be91f4a1ad45c9869d0d3e36447378e2b0936125c6768c431882) (ReplayFast.packedGroup 2 0xd3e3aec6c886b7034e35f26c8c6b51d7636440d3815f1951364675d8d9117261a7483d84d302be32a464481a11d321a8483c8d250d12398c6908cf30aea357c7bb8467176934960af8d250d5941ee83d8eed1a362ce43548e3b0d1a39bc7d88e1f1cf6037c7e68e0a9c77))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000202010000000000100020000000000021100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000202010000000000100020000000000021100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000202010000000000100020000000000021100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 65, 113, 128, 172, 181, 189, 252] 0x1000000000000000202010000000000100020000000000021100000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 32 ≠ false
    have hv : Q7.OrbitH7.ext p d 32 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

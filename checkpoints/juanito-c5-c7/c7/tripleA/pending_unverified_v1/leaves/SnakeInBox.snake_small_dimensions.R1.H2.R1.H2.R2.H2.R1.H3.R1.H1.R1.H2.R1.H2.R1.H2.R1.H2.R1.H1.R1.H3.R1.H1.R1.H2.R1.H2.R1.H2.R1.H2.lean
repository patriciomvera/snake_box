import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x11862926c)) (leaf 0x1d63346584b)) (.fork (leaf 0xba16c2981b) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x15b6af55c)) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x19a2b44888d) (leaf 0xec5d1254)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13e8cc)) (leaf 0x1da3a4728e3)) (.fork (leaf 0xe21bc28831) (leaf 0xd7da8248))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x63e)) (leaf 0x1ca38c32863)) (.fork (leaf 0x16e29c51827) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x13b8c6)) (leaf 0x1be36c6989b)) (.fork (leaf 0xe21a433829) (leaf 0xccd92242))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1776e72a2)) (leaf 0x10a20c02803)) (.fork (leaf 0x1422744d88d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x145683286)) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1f61f43d83b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb4561234)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x10c611420))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 29 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(prev h 48 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(finish h)⟩,(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 42 5 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x11fe38270)) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc5d84306))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1696cb29a)) (leaf 0x60040)) (.fork (leaf 0x1aa2744a885) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1408d0)) (leaf 0x1f23a454869)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x2023e4708d9)) (.fork (leaf 0x1622b454831) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x12d653278)) (leaf 0x1fe3846f85f)) (.fork (leaf 0xfa1b43584d) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x1568fc)) (leaf 0xc216410819)) (.fork (leaf 0x15a2a4528a3) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x15069928c)) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xba56d2d8)) (.fork (leaf 0x1fe2fc5b83f) (leaf 0x13583a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 31 (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 45 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 2 7 (by decide))⟩,⟨(up h 95 [91, 127, 31] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x11c63126e)) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1742a84d) (leaf 0xc257d23c))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1626bd296)) (leaf 0x2023e4788c1)) (.fork (leaf 0x1a626c4b893) (leaf 0x12b8a6)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x134e624c2)) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1e43a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1c23745089d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x104e02262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x12a64d498)) (leaf 0x1c23746689d)) (.fork (leaf 0x1d21c434849) (leaf 0xd0599244))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x17e6f52a6)) (leaf 0x12223c0880f)) (.fork (leaf 0x1c22844e899) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x14585a)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11b886)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x10e615428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 50 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 34 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13a844)) (leaf 0x1c236464899)) (.fork (leaf 0xea1a432863) (leaf 0xc958b240))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1706d929e)) (leaf 0x7e07c)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x13f6774ec)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12689c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb155b2b4)) (.fork (leaf 0x16a2944a835) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x12fe584ae)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1de1c43786b) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x18ff182b0)) (leaf 0x19231c24847)) (.fork (leaf 0x15a29442825) (leaf 0xfddf425e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1546a1540)) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1922a444885) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbc5712e0)) (.fork (leaf 0x19a32462845) (leaf 0x114e2226a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 61 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 40 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 36 4 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 46 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 98 [100, 102, 34] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x11a62d26e)) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1742d84d) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x15eeb6294)) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x19a2b44e88d) (leaf 0xeddd4254)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x133e604be)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x13a25446885)) (.fork (leaf 0x1d22c454829) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x12964b276)) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21c434849) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x17aeee2a4)) (leaf 0x11e21c07807)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xf7de825a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1448d8)) (leaf 0x1f23d45a875)) (.fork (leaf 0xfa1d43685d) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xb5d642c6)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x10d613424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 49 7 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x121e3c272)) (leaf 0x1f23646b899)) (.fork (leaf 0x1c21842f85d) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x16ced229c)) (leaf 0x6604c)) (.fork (leaf 0x16e25c49817) (leaf 0xf35df258)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13be70280)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xba14426845) (leaf 0x119802)) (.fork (leaf 0x16e2d459833) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x13d84a)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1da1c43684d) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1578fe)) (leaf 0x1c628c31823)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x15369f28e)) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xbb56f238)) (.fork (leaf 0x400608be1782e050040) (leaf 0x113e2026a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 46 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 3 2 (by decide))⟩,⟨(low h 96 [95, 94, 92, 80, 128, 32] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x11e635270)) (leaf 0x1ae34c49853)) (.fork (leaf 0x1ba1f42e81d) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x165ec4298)) (leaf 0x5602c)) (.fork (leaf 0x13a25449885) (leaf 0xf0dda256)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x13766727e)) (leaf 0x1f23c4748c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1da2b4558a5) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x12c651278)) (leaf 0x1c237c6d85f)) (.fork (leaf 0xde1ac3184b) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x15587a)) (leaf 0x1a624c29813)) (.fork (leaf 0x1c230450899) (leaf 0x12e8ac)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x14d69328a)) (leaf 0x1f23dc5b877)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x128820))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb85692d0)) (.fork (leaf 0x1fe3045f8b7) (leaf 0x110619268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 95 [96, 91, 127] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x125e44274)) (leaf 0x1c23644c859)) (.fork (leaf 0xde19c31847) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x173ee02a0)) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762744d81b) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x14267d284)) (leaf 0x1fe3bc7586f)) (.fork (leaf 0xfe1f43d85b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xb355f2bc)) (.fork (leaf 0x1ee2dc53897) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x130e5a4b2)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1de1fc3886f) (leaf 0xd65a5246))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x2b9)) (leaf 0xfa1b42e84d)) (.fork (leaf 0x16e2a453887) (leaf 0xffdf825e)))) (.fork (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1576a754c)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1922a444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x11d80a)) (.fork (leaf 0x1ce32463847) (leaf 0x13683c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 55 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 36 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(start h 4 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 47 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 99 [100, 115, 35] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x13783e)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf616c2984b) (leaf 0xc057923a))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x14a8e4)) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x19a2b446885) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x13365f4bc)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1d638c35863)) (.fork (leaf 0x1d22a4538a5) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x128e4a276)) (leaf 0x1f636c6989b)) (.fork (leaf 0xe21a432849) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1528f4)) (leaf 0x9a11406805)) (.fork (leaf 0x1ba2744681d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x146685286)) (leaf 0x1e23a468871)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb4d622c2)) (.fork (leaf 0x17e2ec5589b) (leaf 0x10ce12422))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 30 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 42 7 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x139842)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1be1fc2f857) (leaf 0xc6d8630a))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x14e8ec)) (leaf 0xc3)) (.fork (leaf 0x16e2644b893) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x13ae6e280)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ee1e43b837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x2023e4788e9)) (.fork (leaf 0x1822c456831) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x12de54278)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xfa1c43684d) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x188f0a2ac)) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x14785e)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11c888)) (.fork (leaf 0x400608bc1702c050040) (leaf 0x11361f26a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 32 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 3 1 (by decide))⟩,⟨(low h 96 [94, 92, 88, 80, 128, 32] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1388c0)) (leaf 0x1aa34c49853)) (.fork (leaf 0xfa1742681d) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x14c8e8)) (leaf 0x42004)) (.fork (leaf 0x1a62cc4d893) (leaf 0xf05d9256)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x13f8ce)) (leaf 0x1f23c4748e5)) (.fork (leaf 0xf21d42a835) (leaf 0x12581a))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1d62b45582b) (leaf 0x105603404))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13c8c8)) (leaf 0x1ba3344e85d)) (.fork (leaf 0xda1ac3184b) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1816fb2a8)) (leaf 0x15e23c1780f)) (.fork (leaf 0x1822844e821) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x14c69128a)) (leaf 0x1f23dc738b7)) (.fork (leaf 0xfe1ec3785f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb7d68236)) (.fork (leaf 0x1fe3045f8bb) (leaf 0x10f617268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 1 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 44 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 95 [96, 93, 127] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x124e42274)) (leaf 0x1f23846c899)) (.fork (leaf 0xd219c31847) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1508f0)) (leaf 0x2702e03c04005006)) (.fork (leaf 0x13a26c4981b) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1428d4)) (leaf 0x1e23b45686d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb255d2b8)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1306594b0)) (leaf 0x400708de1b834050060)) (.fork (leaf 0xe21bc3384f) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x2b5)) (leaf 0x19a32c2684b)) (.fork (leaf 0x15229c51827) (leaf 0xfedf625e)))) (.fork (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x156ea6290)) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1922a44c889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xbd5732e4)) (.fork (leaf 0x19a31442845) (leaf 0x11562326a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 36 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(start h 2 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(inc h 47 5 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 98 [102, 66, 34] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x11b62f26e)) (leaf 0x1e2384688c9)) (.fork (leaf 0xfa1842e84d) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x14b8e6)) (leaf 0x2023fc708c1)) (.fork (leaf 0x1a626c4a893) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1346614c0)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b4558a3) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x129e4c276)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21e438869) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1538f6)) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xf85e925a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x14968b288)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb6d662ca)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x10de14426))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 43 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x122e3e272)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1c61ac32863) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x14f8ee)) (leaf 0xf3)) (.fork (leaf 0x1422644b819) (leaf 0xf3de03be)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x13e6754e8)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1f21e43a859) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb0559232)) (.fork (leaf 0x1762d459833) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x12f65727a)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfe1c43786b) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x18c711620)) (leaf 0x16a2cc1a833)) (.fork (leaf 0x16a2b452885) (leaf 0x12f82e)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x153ea053e)) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1922a444887) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xbbd702de)) (.fork (leaf 0x400608be1782e0580a0) (leaf 0x11462126a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 54 1 (by decide))⟩,(forced h 56 1 (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 40 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 36 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 46 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 3 3 (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11f637270)) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1842f857) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x14d8ea)) (leaf 0x5b036)) (.fork (leaf 0x1aa2744c895) (leaf 0xf15db256)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x13866927e)) (leaf 0x1f23a4648a9)) (.fork (leaf 0xfe1e43b857) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1c2364688c9)) (.fork (leaf 0x1822c4568a9) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x12ce52278)) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfa1c43686b) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x184f022aa)) (leaf 0x13a2540e815)) (.fork (leaf 0x1c629c528a3) (leaf 0xfadee25c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1468dc)) (leaf 0x1fe3dc5b877)) (.fork (leaf 0xfe1dc3783f) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb956b2d4)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x11161b268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x126e46274)) (leaf 0x1f236464859)) (.fork (leaf 0xf21c434867) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x151872)) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x17626c4981b) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x143856)) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11a884)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x10be10266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x13165b4b4)) (leaf 0x1ce39471863)) (.fork (leaf 0x1de1fc37867) (leaf 0x124898))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x2bd)) (leaf 0x1ae34c2b853)) (.fork (leaf 0x16e2a453827) (leaf 0x130830)))) (.fork (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x157ea854e)) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x19a2b44688b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbe57523a)) (.fork (leaf 0x3a06c0d019231844048) (leaf 0x11762726c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(prev h 36 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(start h 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 47 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 4 1 (by decide))⟩,⟨(low h 100 [99, 104, 108, 116, 68, 36] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x118e2a26c)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xbe16c2981b) (leaf 0xbfd7823a))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14a864)) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x15a27446885) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x13365f27c)) (leaf 0x1d2394718a5)) (.fork (leaf 0xe21a428831) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ce2dc53827) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x128649276)) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21c434865) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x152874)) (leaf 0x11221404805)) (.fork (leaf 0x13a26c4a88d) (leaf 0xf6de625a)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x145e84286)) (leaf 0x1e23b474871)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xb45612c0)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x10ce12266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 29 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 42 6 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 1 2 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x11fe3846e)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1be1fc2f85b) (leaf 0xc6585308))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x14e86c)) (leaf 0x43)) (.fork (leaf 0x13a25442815) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x13a66d280)) (leaf 0x1de3b4758e3)) (.fork (leaf 0xf21dc2b837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2023fc708df)) (.fork (leaf 0x1e2304588ad) (leaf 0x108609264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x12d6534a4)) (leaf 0x1c237c4f85f)) (.fork (leaf 0xfa1c436865) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x1887092ac)) (leaf 0x14226410819)) (.fork (leaf 0x15a29451885) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x150e9a28c)) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11c808)) (.fork (leaf 0x1822fc50841) (leaf 0x1358ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 31 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 32 0 (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 35 6 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 45 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 3 0 (by decide))⟩,⟨(up h 96 [95, 80, 32] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x138840)) (leaf 0x1b635469853)) (.fork (leaf 0xfa1742a81d) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x14c868)) (leaf 0x2023e4708c1)) (.fork (leaf 0x1a62cc4b893) (leaf 0xefdd8256)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x13f84e)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ea1f43c875) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1622b4548a5)) (.fork (leaf 0x1762b45582b) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13c848)) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1b435863) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x154878)) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1c23045089d) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1458da)) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb7567236)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x134838))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x13a8c4)) (leaf 0x1c236464859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1706d95b0)) (leaf 0x7f07e)) (.fork (leaf 0x1762744d893) (leaf 0xf4de2258)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x142854)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1ea2d452835) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x13065927a)) (leaf 0x400708de1b034050060)) (.fork (leaf 0xfe1c437867) (leaf 0xd55a3344))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x2b3)) (leaf 0xe21a428849)) (.fork (leaf 0x16e2a4538a3) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x148860)) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x15222442809) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xc216424819) (leaf 0xbcd722e2)) (.fork (leaf 0x19231442845) (leaf 0x114e22442))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 54 7 (by decide))⟩,(filled h 62 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 36 5 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(start h 1 (by decide))⟩,(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 98 [100, 66, 34] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x11ae2e26e)) (leaf 0x1e2384688cd)) (.fork (leaf 0xfa1742d81d) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x14b866)) (leaf 0x2023fc788e1)) (.fork (leaf 0x15a2744680d) (leaf 0xee5d5254)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x13466127c)) (leaf 0x1de39c718a7)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x18e19c23807) (leaf 0x15a29446885)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x12964b494)) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21c434829) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x153876)) (leaf 0xb21240c809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x148e8a288)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x12789e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb65652c8)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x10de14266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [51, 3, 99] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 34 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 43 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 1 6 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x12263d272)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x14f86e)) (leaf 0x73)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf3de0258)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13be704de)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1f21e43a869) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x119882)) (.fork (leaf 0x1762d4598a3) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x13d8ca)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1da1f43684d) (leaf 0xd45a1340))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x18c7112ae)) (leaf 0x15229c14827)) (.fork (leaf 0x15a2a452825) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x153ea028e)) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x12e23c44887) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xbbd70238)) (.fork (leaf 0x400608be1782e058040) (leaf 0x113e2043e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 54 0 (by decide))⟩,(forced h 56 0 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 46 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 3 3 (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 128, 32] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x11ee36270)) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1842f85b) (leaf 0xc458123c))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x14d86a)) (leaf 0x5a034)) (.fork (leaf 0x13a2644a885) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x137e6827e)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1ea1f43a835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1a2334648c5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x12c6514a0)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xd618c2582b) (leaf 0xd259d244))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1558fa)) (leaf 0x1322540c815)) (.fork (leaf 0x1c230450821) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x14685c)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1822fc5b83f) (leaf 0x110e1a268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 35 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x126645274)) (leaf 0x1f236464899)) (.fork (leaf 0xee19c31827) (leaf 0xcbd90240))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x173ee05be)) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1b62744d81b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x142e7e284)) (leaf 0x1fe3bc7386f)) (.fork (leaf 0xfe1f43d83b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11a804)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x13165b27a)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1de1fc3786b) (leaf 0xd65a5348))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x2bb)) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1005f925e)))) (.fork (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x157ea8290)) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x15a2744688b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x11d88a)) (.fork (leaf 0x3a06c0d019231044048) (leaf 0x116e2626c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 55 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(inc h 36 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(start h 5 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 47 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(low h 100 [98, 104, 108, 116, 68, 36] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1378be)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1842e85b) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x15e6b5294)) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x15a2344280d) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x133e6027c)) (leaf 0x1da394718a5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x15229444885)) (.fork (leaf 0x1d22c4548a5) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x128e4a492)) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21a432829) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17a6ed2a4)) (leaf 0x6a0940a805)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x144858)) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe218428849) (leaf 0xb55632c4)) (.fork (leaf 0x1f62ec5589b) (leaf 0x10d613266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 30 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 49 6 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 34 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x12163b272)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1be1fc2f84f) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x16c6d129c)) (leaf 0x64048)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12c828)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x13b66f280)) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfe1dc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10c14b) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x108e0a412))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x12de544a6)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1da1f43886d) (leaf 0xd3da0246))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x15787e)) (leaf 0x1422741081d)) (.fork (leaf 0x15a2a452885) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1478de)) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbad6e238)) (.fork (leaf 0x400608be1702c050040) (leaf 0x11361f43c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 35 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 35 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 3 1 (by decide))⟩,⟨(low h 96 [95, 92, 88, 80, 128, 32] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x11de34270)) (leaf 0x1b635c69853)) (.fork (leaf 0x1ba1f42e84d) (leaf 0xc3d8023c))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1656c3298)) (leaf 0x4e01c)) (.fork (leaf 0x13a2644a893) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x136e6627e)) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d432835) (leaf 0x12589a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x12be50278)) (leaf 0x1fe3846f8db)) (.fork (leaf 0xf61bc35863) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x181efc2a8)) (leaf 0x19e23c2780f)) (.fork (leaf 0x1c22844e821) (leaf 0x12e82c)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x14ce9228a)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfe1ec3783f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb8569236)) (.fork (leaf 0x1822fc5d83f) (leaf 0x10fe18268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 46 [38, 62, 110] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x125643274)) (leaf 0x1f23846c859)) (.fork (leaf 0xee1bc33863) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1736df2a0)) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x141e7c284)) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1f43d86b) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x130e5a27a)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1de1c437867) (leaf 0xd5da4346))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x2b7)) (leaf 0xe21b42884d)) (.fork (leaf 0x16e2bc548a7) (leaf 0xff5f725e)))) (.fork (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x1576a7290)) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x15226444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf216424819) (leaf 0xbdd742e6)) (.fork (leaf 0x1ae32463847) (leaf 0x115623444))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 55 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 36 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(start h 3 (by decide))⟩,(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 47 6 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 99 [100, 107, 35] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x11be3026e)) (leaf 0x1c234464851)) (.fork (leaf 0xfa1842e81d) (leaf 0xc1d7c23c))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x161ebc296)) (leaf 0x2023e4788e1)) (.fork (leaf 0x1a62cc4a893) (leaf 0x12b826)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x134e6227c)) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfa1e43a865) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1422744c895)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x129e4c496)) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21a424829) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x17def42a6)) (leaf 0x11e22c0780b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x149e8c288)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11b806)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x10e615266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 50 6 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 34 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 43 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x12363f272)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1c61ac31823) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x16fed829e)) (leaf 0x7c078)) (.fork (leaf 0x13225444819) (leaf 0xf45e1258)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13ee764ea)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1762dc59833) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x12fe5827a)) (leaf 0x1c236450861)) (.fork (leaf 0xe21bc3584f) (leaf 0xd4da2342))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x158880)) (leaf 0xa213424845)) (.fork (leaf 0x16a2b452825) (leaf 0x12f8ae)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1546a128e)) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15226444885) (leaf 0x129822))) (.fork (.fork (leaf 0xb215424819) (leaf 0xbc571238)) (.fork (leaf 0x1aa334648c5) (leaf 0x114621440))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 59 (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 40 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 36 4 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 3 4 (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x11f63746c)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1be1fc3085f) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x168eca29a)) (leaf 0x5d03a)) (.fork (leaf 0x16a2744a885) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x140850)) (leaf 0x1f23a464869)) (.fork (leaf 0xfe1e43b837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1c2374688cd)) (.fork (leaf 0x1e22c4568a9) (leaf 0x132834))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x12ce524a2)) (leaf 0x1c237c6785f)) (.fork (leaf 0xe21b43584d) (leaf 0xd2d9e244))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1857032aa)) (leaf 0x13225c0c817)) (.fork (leaf 0x1c62ac538a3) (leaf 0xfadee3da)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x14fe9828c)) (leaf 0x1f23dc748d9)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xb9d6c2d6)) (.fork (leaf 0x1fe2fc5d83f) (leaf 0x111e1c268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 31 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 35 5 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 45 5 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 95 [93, 127, 31] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x13b846)) (leaf 0x1f63746d8d3)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x176ee62a2)) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1422744d895) (leaf 0x12d82a)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1438d6)) (leaf 0x1e23bc68871)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb3d60234)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x13e84c)) (leaf 0x1d639c71863)) (.fork (leaf 0xe21bc34831) (leaf 0xd75a7248))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x2bf)) (leaf 0x1b634c2d853)) (.fork (leaf 0x1ce2a453827) (leaf 0x1308b0)))) (.fork (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x15aeae55a)) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15a2744888d) (leaf 0x12a824))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbed7623a)) (.fork (leaf 0x1b63346584b) (leaf 0x117e2826c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 56 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(start h 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(prev h 48 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 4 2 (by decide))⟩,⟨(up h 101 [102, 109, 37] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2aa6535866c95032a043294aa7950219424c3c9870c852a964c38640947b28f43194aa3947a18c2533ca670c4529ee53d8610954329ec3074a3b947617fa54fca3b0bf928e651c85d4953b28e42e94a6394c6170a54dca630b812a664b985ac952f148c0d24a958246146a549c2cd0a612a461f58520951f008c28a4a8d82661472545c3650a352a260b68520950f01d402d81eb01292a161ba837f146d2a0e0ba818c930709c413b8a349487224c521889494831db4520876e94e729bc3548a73130529f603b80790a3a28c41958a49146529be5358a6f14f929ce5378a730ced29ae5408a6b0ca929be5358a6f0cb12a06326864f14ff017428b832300c2145253ec6730d121a2c4f4866c94d729ac4c3864494d729ac51e863494d7299c535862494cf29ec533861294f7182c3068a7194e2145c185851894e300f428a83070a3129d65348a750df929a63778a470de129d653a8a7314de1bac36c8a7914d21a3433a86770cc6195c03f864c94d328fc53a8a6714d628f453789870dd629e437686d514ee1b043538a690c26189453886350c8a196253cc6db0db2158c33e4a778db61b6435785670d6129c65338a6b147a261c36d86d90d4e1aa434a86970d1219cc53486130c4a18d432286550c9a193c054833f0a2d29a634b86950db61b64305860d01560d0428b4a75947e29d436b4a3f8d9228fc3654a7594ea29bc53986c50d8e1abc3588a690cae19dc4c186a714db1a542b286969307260c3464a698d621abc326855d0c9d29ce5378a730cb929be53789870c8d29be5378a3d0c6d29be5358a6f0c4d29d65338a7494d7299c535861494cf299c51d860094cf299c51c8a630bd617b42f185e50baa17042dd85430b7929d653a8a6b14de29cc4c38a3d0d5a260c34686ab0d2e1a5430a86270c6e191c32e86770cae1964326864f0c8a18d431286130c16183405683430a2d260e5398a67147629ac5378a3d130e27a44c18a650cb617ac33a86010d1e185433886270cae18dc3234a7394e6261c3244a7394e628f431c4a7394de29cc3144a6f94d629bc30c4a6b94d628ec3014a6b94ce29ac2f84a679472299c2eb4a398b9e28e42e84a6594ca19f253aca75130e28f45398a6f147629ac34886930cfa27a433a89830cb6192431c86290c32180c2f78a658bc615342f249838cfa19342ad864e93d319f4331855f0cc929d653a8a6f14e6261c51e8a3b14ce19e433d86630cca27a430186190c5218e4324865b0cba193432386370c4e185430089830bae17ac04085e29307173c4c185d093d329ac53385ef0be217942eb89e90ba129d653a8987147a29cc5378a3b14d6299c531865f0cc2193432486390c52185c30c860b0c0617bc2f885e30bb2006c2dd85c094df28ec5378604947717e451d85fa94eb261c53a864a930f18f4522863e94eb28f453a863a947b18b451e862e94eb29cc53a862a94e729cc537861b0c3a182c30285f9130e17ea53aca7514e6187a53aca7514ca182253aca7514d217da53aca7514da178253aca7514e2173253ac97f12fa16e2539ca6514de181a532ca6914ca17d2534ca6d14d2177a536ca7114da172a538c97d12f616da537ca6514d617ca532ca6914ca1772534ca6d14d21722536c97b12f216d2535ca6514ce176a532ca6914ca171a534c97912ee16ca533ca6514c61712532c97712ea16c2531c97512e616ba52fca5f1281298649f8a5f8a5624f252aca55105d297652a882c94b729544154a5994aa20a252bc82714ab148c4124a53801216140054a518012160c0054a4f801216040054a4d800a15fc0034a4b800a15f40034a49800a15ec0034a47801215a40054a45800a15640034a438002155c0014a41800215540014a3f8002154c0014a3d800215440014a3b8002153c0014a39800215240014a378a5a149429f4a358a56148c29e4a338a4a14b429d4a318a4614ac29c4a2f8956002a516c4a9001528ae253800a945312940054a278946002a512c48f0015288e246800a9443122c0054a1f8912002a50ec4870015286e242800a9433120c0054a178902002a50ac00b08fe0022509c00b08fa0022508c445000d283e2218006941b11040034a0b887e001a504c423000d281e2108006940b10740034a03800e106c0024a01800e106400249ff800e105c00249fd800e105400249fb800e104c00249f9800e104400249f786be002a4fac35d001527ce18a800693e30c4c00349ef8622001a4f6c30f000d27ae186800693d30bac00149e784b600224f2c2590011278e12b800893c3095400449df84a600224eec23b0011276e11c800893b308dc00449d7846a00224eac2310011274e004822f00152746004822d0015273e1028004939b080c00249cb840200124e4c1ff0009271e0fe8004938b079400249c383c600124e0c1e1000926fe0ef8004937b077400249bb83b600124dcc1d9000926de0ea8004936b074c00249b3800a074400349b1800a073c00349af800a073400349ad800a072c00349ab837200024d4c0f10001269e0688008934b033c00449a3819a00224d0c0cb0011267e0648008933b031c004499b818a00224ccc0b70001265e0268004932b012c0024993809200124c8c0470009263e0228004931b010c002498b808200024c4c03f0001261e01a8000930b00cc0004983804a) (ReplayFast.packedGroup 6 0x2f7261ec4cf0a6530ee0318a309873126c2508284986f051c0a585330a3a133c27f49f793ee28da61ac5330576147a5f9c2d30a66298c5f94c3393da2cfa618c3670a3130be4e78a30955b26445184a7382ea14a254dc333066e28ca531c15107c2147253cc36b06ca2d2251fc197033614d251dc35306ae059a5dbc517176e02c453dc0a5146129de57f83c094cb29943424a7594ea29a65348a7714d62a044c38a3d14ce29ec51d8a390bd2178c51f86e70db22aa4041866294ef29dc5378a3f0dce29e43424a77947e1ba455a86e714ee1af2532ca6513d22aa43434a6594ca28e42f48a3b14f6299c51e8987150227a43344a399472298c54c85ab0b522a6c2dd85410b7928fe51f8a7315561a5c34a8aad0d5e15943584c2d8a321dfc1d0877c985730ac28f8c2d0a42201c0a58804985730ac299880707be2012616c80717762012615c80717722012614c8b3149222d2613c531184e145c46d821911b9309e46e8b3b11b5293e4818a4f1209309648a8bfd1225308e48d8a531239303e607851f0a62256c5728958981f256c5d58958981330242984c0b929625346058ba3974614ca605cc0b181e14ba610c103023d307e5a08ade983b2b441654c1b90620fc44194c1980420044006853496eb2dd41ce8520982f0efc28e4c1586ca1462609c51714e20c145c280590a2930461d481130a39303e4a582a1129930364b4896a9817252c57a894c9813250c5688944980f14cc5c88bf50a420f840b54c05828a147a4cac99514612fe602d8bf89807146c08e8a950532041c5184bf597ea14ca600c06703ad2ffe387837d0e212ff612682510a5e127c2934bfb8a5210142cd840297f300bc0484bf78292051c0a585330a3a2fd62678bee97e714cc5d18bee97e328ec53d4bef8a0214ca5f6c83107ea20ca5f5c83f108206040c2853497d312745844be782062a525f2c51f179628c4086813e97c70c941938a3297c314cc27e85970a052f7e202852897bb2e145edc0650a292ede28b8055013e02c25ddcbbb176d2f6629481b10a8a06da5ebc4a109360a2a5eac3d507b2147c5e9c1030a392f4610d821d14612f3e090851a979b146c0298ada979702740508a30979314bc21a8af509cd2f1e28e83d307812f1628f8141132a05125e1c0e101be28d25e0c4b5177f0b342984bbd8a36040c0904bbb82b20f5c28f4bb982ae05742908bb787b61472503c475140e11c25d1cba309ba14725dac1ad0a512ece0fa852e976303a451a4baf869e145a5d6c1f114612eae5d582c30a652eae27885310582147a5d4c1af0a512e9e5d1829f174b13a42974ba395ea0a942974ba18166145a5cfc3530a2d2e76270852e973704c428e4b9986ca14625cbc3650a312e560a1851e97270864107821508e2102c2944b918a66142426783d90a012e3e10782ca95a30a4c568852e971b05d40d64b8b885610945194b898a2e0d342c4834a970f14bc24c84e0970b02bc28b4b83831a149a5c0c517069a16341a74b7f897212ec51b4b7d8a62082415f8b3495ff0dcc57f4b7b881a103c1424b7986ae0d4c0b64b7788e2168c23c4b7581fa0e740b34b7385a215e41674b71829205b25b7c1c105092db6298820916892dae21e8b6983f6149a5b3c12f0a392d96283850f0a662d041464b638a2a151400f851496b32d644604b5796ae243a5b0cb5911852d7e5ac88c496bb2d5c4884b5b8a2e112419b834a96b322f452588be96af242c528890c96ab14740a7812e96a714c415f82ce96170e445854b1d963a23525a8cb1d11ad2d3e58e88d8969b239410f88e6969724ac13c892c93ab0a1414489d516812d2608e851a968f145c1a3834b140a27ac5194b4585720b325a1ca4f04652d06139826d14692cfe1e6851e967b04d428e4b3b88aa14c410b85289673146c148811c966f06542934b158a660b8458a827314692cd6298826505992cce19c80a70a3d2cae24e84a11656149a598c2cb0a612cbe15d82cc965b14841a9851307c92cae0e08b298326149a593c527032215cc0ca4b2583de07a45184b2387a60faa569cad309c2287c24a8a36964307b40f38a30963f0df4073851c963b234452688d296370d641f24b19829e05c258bc5210182059a58ac2e113c60b92589c4e70a5d2c4622e8a32961f112c2298a32961b13fc2994b0b871a28da584c4e50b4e1382583c02d05e61452582c28b0aee0a1a581c3650a312c0622b8a3295ff0dec51b4afd8926125c51b4afb828e05645484af98a4203e4060816695ef115c224847695eb1364268851d055214ca579c219042a11c4578c4090a512bbe02d811c95db085c1654aeb80be0242574c36906c228da573c3530a2e00ec02c80ae95cb0af4278853295c710dc21a842f01222b86017852695bf0b9c2994add94a228d256dc11f0a352b66172853295af148405e83e495ab0f942904ad38a5e139c2d284e495a3132414d851a959f25c44c04a4394862272566ca4311352b2e52188989593290c44b4a4194821dea563ca410ef12b165208776958729043ba4ac194821dca55fca410ee129d653a870c94d329a437d4abd94d21be255dca690ded2ae653486f4956f29a43794a3f947e1b5255aca3f0da52ace51f86d0956328fc3674aaf947e1b32539ca730d852ab653986c094df29bc3524aab94de1a8a535ca6b0cdd)) (q (ReplayFast.packedGroup 6 0x28e46114ab994722ae262fca3918bd315e51c8c5697e328e45f84c0b9472302a532ca3914c933c651c8cf0955328e45544a6f82be069a535ca6b14dd33be535869e99e329ac6784aa9955233ba54ccaa915312fc65f8869a9817302c34d4a6794ce1a6a678cbf10d4133be60586a09533299c3504a6594ce299262ccc5912c9297e4998a5e954f24c452f4c8f9262323a631cc6312513236646892898d331a45534c7f98fe2a9a54fcc6911dd2a8663f88ee948721f45214c7d90fa31f251ec87b18f92a96428886498e321444334a5594aa20f2637cc6f107931de63b8c7098b731dc62d4b1d963a316a4c3c79d0f6930263ce87b694831d545204a7594ea1cf255aca750e752aae5558ab494df29bc6044bf197e21a02533ca670d01302e5338c0a957f259c4b54a9d8b7a2a7262ac5bd18a9293e527892698d731ac55f4aa798d623c2540cc6b11d530a661488e8957f30a44764a6794ce19a2535ca6714d52fc65338bf098b3255c62c4c0f92aa303a52fc93b14bd323e49c8a5e94c324dc5304c6391fa318a646c8fb18c531a64558c6898ff22a46344a439122290a63ec88f14852b364468acc98bb222c5664acb91122b2a615c88715952b264428ac89903220c5644a5590462952637c82114a9297640f8a5c98db207452e4a5b9036296a52cc81914b1295e40b8a5698e31fdc6384c5b8fea31c2639c7f318e52d663f88c7298eb1fbc63a4b618fda31d2641c7eb190532163f48c8295472a8c6424b5f8fca3212551caa30fcd31de3e88c76963b1f3c63b4c798f9a31e25a8c7cb18f131ee3e48c7a969f1f1c63d4c898f8a3222645c7c31911309e6138c8a990f1efc6454aa39546321a613c7c115472a8c3d14c678f4e2a8e551879098cb2a8c3ca4a418ed62902563c769158d2d5e3b38ac6958b1d945624ac18ec62b12561c76115852d765ae8ac0985b1d745604aa3954630b25aec75f15472a8c3a14c258e8e2a8e551872898c31cb4551caa30e25308e38b8aa395461c0255ccaa30e092af63728abc95771b8c55d4c5f98be2ae255bc6df15712a8e5518ab698bf2a8c3704ab58d7e2ad2604c6bd15692ace35d8ab295631ae45594c5798ae2ac2557c6b515612a8e5518aae98af1adc551caa30d312996551869c94d729ac5324aa995522992551caa30cfd302e3418aa39546199a5f8caa30cd528e651c8bf0959f25bc5674a9d8b522a7262ac5ab1539297e52f8c5494c329846054a5f94be315a530ca611811318e6318c5e949f293c6114c6398c63182527ca4f1849318e6318b5c949f293c5ab4c639202318a527c8ff149d31a66348c6498d731ac6334c299852309a634cc69169d31ae6358b50985330a458e4c6998d2233a635cc6b119930a661488ca98d331a45af4c6b98d62d82614cc2916b131a64588c6898d722bc6354c29915a30a2638cc7118b531ce6398c6c98eb31d46374c8399063202642cc851855321e3de8c869483290462e4ac7958e31f2562cac518fd2b0e5618c8c95832b046474c2d985a1d6c55f4ab78dba2ada557c6b3155d299e5338a8095472a8c5534a6794ce261a551caa31549299e5338a3c95472a8c3108aa10bce2a7a54eca9d153216fa676c4330a4d33ae5688530980325b44b78ace95a72b4c2974af3841e2bca609c309182529265248c0097bb0c245ee4ce986ca146261bc149186d2e3e5c7853096472c8c2904b1b96361482573c35b15cd2a3e5b8852096c72d8c5474ce7948a013a672c1410a3d338e170853299c30f4428f4cdf87d2148266ec39b0a31336e1f3852099b30f2428f4cd78796147a66ac1b30a51334e0c7852699a30abc2974ccf89f614ca666c4f90a65332e1a6851699930ef428e4cc789c614ba662c4eb0a5d330e1e7851e99830f0c28e4cbf8782147265ec3490a2d32ee201852894fb01b453e4cb985c614ca65bc2e90a6532d62038528996705a42904cb182de1482657c2b30a5d2c26584852e995b13942974cab82ce1482654c16d0a41329e1688530994b0d2c28b4ca3868e145a650c0b10a2d327e0d88528993b29240eb4c9b836e14a264cc1b50a51325e0108514992b007428a4c9387fa149a510c3fb0a4d28b65168a20992304241d7851c95cb017c015809097572eac572851e974701ac03a8a3093ef292420f4a83838200ac5414a21944227da57acaf5174528e651c85e8985b30b43c04c8f985a1e0a646cc2d0f09322e3e987d699131f4c3ec4c878fa61f52642c7f90ff5320e3fc87fc985730ac4044c819856202a614cc29116d309e61388de949f293c4834c25984a245a611cc23123d302660489469817302c4a74c0f981e257263fcc2d0f0d31f6616878898f71f4c3ed4c798fa61f7263bc7d30fbd31d63fc87fe98e71fe44004c718ff2200a637cc2b101931b6615880e98d730a445c4c69985222ea633cc2711c1319661388e298c7293c4844c61984a246262fcc2312413176616878a98b730ac4084c59981e257a534ca690e15315e604894898ab302c4a84a7594ea1c92629c3a3074a0a12628c395071e28da627c0d301ae28d2626c1c3045526ee4e289bb01292bd61508af50a5d312e297843509cd312613d827d1469311e5e58142988b2b4414884e09887145c10580a10161310628d811d16722b442704c3f856214ba4fac9f507152f7628b8a71060a) (ReplayFast.packedGroup 6 0x14bc6e183a3096612b41f68529042a2d9c5e08ad105322eac50b8b87188a2b4c29384bd17f207a45fb851f14760e345db8cd6942f14bc02d8ae29b8714bc28c81710a62099c6dc8cab00b6370c50b8dc51662329c10a820b042614a42578d0716320b5c15b851d05162ff41238241198e28d426a8a47146d341e5d5852f02e2298c29980d9169204942b6813b1986342c68384cb19f22fba683c1471746341c28f4dc59b7214c41338dc3142e14bc5688297188a2c4c50f8bfd050a0a2c6e28bab14522efc51b820f148e2d046798d7d0a6537166dc853104ce016c28c8dc315a2287c589852f188a0a5c50b817114c637146a785331632052428e851f1b7e36ea6a7cbfd0516298c2678b7f0a3a2fdc28f8b0b1986042454a8d0b095e14a45b78d4e9b8b03646dc4dc38a5e016c5714dc1948e2d026dfcc91074e2a526dec51f1b772c2c6614d0f81a6343a6dcc05b1b7214bc28c8531052229e26dbc4b31b6d36e6298851916ea36e424d84b3095a14a410a8b6705222b446228ba516d62bac5128ae895ff0d9c28a4db984ce36e424e84931872149c0e08529095e2ba26dcca1d02e2016c6dc851d15fe311453c4db7966236d610a852895ff099c5ba8b6b15d62bfc2578db50a5208546db4db980b636e45b58c4514f136e604a812919d136de5df82d705120a2c21785730a4d36d65138a29180d33a66748d6f1529286e0e08c3894c72ee45314a17942e286a6d9c1770a4d36c62798b129b5f082c1098ba29a2f2ff461c8d171b5b33cc2384dab8a32164c66e4da98a3233741b58a711929369e23a859d08ed36960858da381aa2a526d0cca313d632926cfc51706062e246518a0d193d367628b8303063e328a6cdc10b179d351628e82250446351254fc84f10c221dc62e8c7d114e2a7c67e8c8d106e23dc52c8a81190a22946458c2b0f5221cc3cb885d158621243a48841107e0fe468f4d9980d228c26cbc8a1081e227a5bfcb7f130536564208571107d364e418817f1065364654d8cbc9b1f2ae45af4d8d829e32a26c5c1471951362634b83390d2934be64287491a5e322a6c3c711150a1c3a697cd2f0f51361647288e71b0708941118a309b03198c03b86649aff21ac2ba88689afb13cc23d4d7b90620fcc4194d7990d621a40d081990a69342e685851e9aef21040c1883e9aeb2b942934d73990a229452c8c2b106e21d46b8c84510b129f61948a7c9adf0dac28c4d6d868a2e126b5cadd18a134ee69d828c979b016c5438ba3146202541568bcc9ad321ac0cf88689acf2e8c04a4d658cc60ca43324b5597462d5269acd351625358e5c189d714692f360838bcc963f133c5d24a85950a294c58f4d618a4203e46584d21993e0c846904b6f849e2dba6afc8e508c2239a64cc367178e29e24f0c9e11931357603c8a309ab7145c53f805f1946356618185149a0f34e45858d070a4d355e5808b0c9aab14bc5d284d515d1354e29080bb151132fe57f84d5197d35462658cc49a9f12742934a6394c614ca6a4c3831a9134c657f8d309a9b21ac0ce886897530fcc5104c9f86320c845194a3f8a5228fc64f856f17512bae698838b0a2a2c1c5754d479a8e28ca6a5c84b10ba21e462e88a7153e323447b8a81114a30ac439887510d621a442c819d108a28c44208187107d35261c08a369a8f2c042668b0c9a4b34942138a32993f14a464f8bb502e628fa6a2ca311746041c5cd4d43884e10b454d4d21884e34826a0c1090206336269fc10902062cfa51fc07100de28fc5d14c49925a31244954d3d8a2e28cc54d8319175d34ee13a826f146934e604a854b013134de03a81e9012934d627984769a670cec19a8a329a63161c1c54d2f95861e5a4f8ccc913e232fa696c83102ee20ca684c49d1a112f1e02f8514945b28345194cf98a3a147c67c83a7145a2f1a695c3a50a3134a628b8bcb1941286e50d8b9c9a4f05cc64e4d2596023452691c51706060c6c6514d21960211da4dccb2913722e0a68fc74118a21cfa68ec52703822e0a608c78d18221e3a68dc92d130624aa5d8c71101c61c3a580c45b16012c7e58f8bb096ff291c5bf4d1981122a5268bc49d1a1230e259ec69701461a524eecb9b13ba2cf268ac4770b3e11ca5c6cb8d0a512d9e1358b3097872f0c5b34c17899e305a689cbe309ae305a688c519095e0e4466e4d0f820a2a52683cd070a5d34365ee85289a03239468088e69a1728dc1d5838d1985287e5ce8a1f162534260e385269a03119c6804b4382f22d0a683c4cb0922331a682c4911a0713546564cf98a3e2eac61a8cf89a0311945194cff90d60ffc4344cfd909e212c51e886110ba21dc4398c5d1856229c4528a9f150223dc6464c3587a60f6461a4cfb8a660f5428f4cf9874e330a67bc9db146930fe1518c3e99eb07e421b852e99e72dec533c1c90a4d315e42b887098bf215c4364c87906a210a52bc835108d2a8e5518a5696bf2d7c52b4c898f4a3222633cc67190d2ae63d28c86985b30b43c94c618e561d125aec72b0e9531963818714956f1c0c38d4aaf955e2ada551caa3184f309c633cc6718ca2d74612cc2518c2308e6118ab918be299462b4a399472299a54cca39153129ae51c8a6a99df28e46774aa394722a8a613ca39184d319e51c8c6698cb28e46324b5d94722d72612ca391849318651c8c609847))) (q (q (ReplayFast.packedGroup 6 0x5f45244add9a3e372456e4cf1990a320c3f18ab91bba33c2599c69716661a52530ca611bd323d46f3ca4f125d379628a8a9d002e31526f1c66300da19926f0cabb16312ea605d80c319492e6e5d18b9a944328845d48ddf82fe14526eec74107261cfa6e7c8a718d22a046e74ddb863a28ca6ecc10d1529375e5128ae89bab164c1c54d91884e10b45194c9f8a2e327c6c84dd38176342a696c36d0a35364e6c98d2d0a29374602b8a309b9f23dc6464d498e2235243874dcd960214ca6a8c4911aa1372e0a78d6098231e343c78c11075a147a6e4c7410e7e371e1c980ef0a3d36ee2048a469a9f0b5c1444cd1849633426bec9351696323a679c84107ee20fa67cc2d5177d291e1328528957b0c2428c4a8d87622a524cdc51d020a2a544cd8a8c94832c3c6524c2796b6145c64f8d3d089e328a516cca51b4228b26bdc02b1746026a67ecbfd05562e72674c05f01352dae5b58ce919f92a7e6748b6b153d352e6748b6b1a9531ae6748c6a9adf35bc6bd8c26984b35ec6b78c24984735bc6bd8c22956b2ad45204a399af628e254ccd7b15312fc66bd8bf0981735ec6054a659af62992554cd7b15512ade6b78ab694d729ac55e4cef9af633ba63fcce918fd31a66748c6898c72dac6314c659ade3192646cb6b1919293e5b58a4e954333a45504a8199d22a02614cce91851319e6b78d7b18cd2a8e6bd8d6f15452c666b787069a0f35bc3844a6994d21c8a5edcbdb06ca146a6e2c39d0a3128b62388a0708ea10b45164afb977214cc1ec83d50a3a2bec28f4c198a2a06ec0d481ab18312ede583802907152fde28b8a9b19952fe620484789b87370c2984b93807608545c24db594e20c146da8b849b5b2ff42628dac97e72bd42678ade970f2e8c0494ad3847e28d25d4c52705e22ea26aac27304820a2a515c86b080221a2568c2b714692d0e14b8b429557148405d8caa968709145a14dbf9b7e0e9c28d4a6d99022b2462fcd7f18bd2bc610a8af094eb099460e4c91821e324428f4ab594d22ad43938a750e1e15ac3884a6b9af629ac35886af14da2aaa6bfc87f1afe2202674c8c719d2149c67a88c899d3231c21988c896d724945b3892294d329a46b7cd6f0dfd35ee2f28d7b0a4e0be42f14d7b8bca00c42f14a758e4229d2555ccef155534b66968d7b0a4d342e685853104322d9c5b58b31052214bc28c849d092633a42934d6d94e235b2674cb6715d212bc2948367038233a428a4b6b96ce342c5b58ad116ce14bc2988219183a10d45ce4b6b96ce342c5b58a2b0a612dae5b385191a1614bc298821916d62cc2568c531145708646e1c29116612a1e1ea83ec9897133c6254d0b9a162a1c6e1851d0a3212cc25685310a5228ac2618ad1052235524fac531175608545df4dc39b86342c5438519096614c42948a2b05222b44297843509362e726e1cd0b150e370c02d85190b2a12cc25684b10a6214a4515829115a20a6429789f501ee03cc5718ad3170e2fcc29349f5852214bc24d89f5172628da50bc5311756329a685c5191a162f6a5e0c529042a33de0e08ce893cb279467b4b6784ce14c2674cce90a512f6e1b38bdb14f12f36418817b1065342e685852f052214c2603c52705ee0bbc68e81750a29311e623851e972301ec03e8a309a17342c5c88529086a09a428c8531042a311424e852703820d9c28a8ce980762e325c8cd0b19d614642578531052210d450f8ae897eb071c0e48470947f0aec56f4d3b837a34ea685c5191a163262515c531042a2cc2685cd0b0a5e0a442984a279ade2e6454a49e381da147a685cd0b13c609a402d8dc30a3203d407d8531042a0a6459a8bab16d62ff424e8afd0a4e289c51584af1a7207041468a3f0a3a2fd46a98b91186a0aec28f8cc3192233a25faca6305ae2fd251fc2150a3228fc01d8afe96d731145b5842f0a4e2b9457f4d0b86c2146268bc3d307d935665388b85171a35624facceb13ea2c1c0488b6b1b730ab45ce49e39b86146407c80fd0a5212dc25789e3193126f60488099137a2bce4c98a3093c714c4148852f13c62bf451b8b93852214bc5688c45174a2dac5128aea93c70d8428c4c1f983e14ca678cc6118592aa655489e919e12e3e0ba8c9497e714a410a851917e600ec1b1851497e728fc69c4dc39b862fcc5438b8f0a62278c1488b931955278e6e1852f17e614c45438b8f195605c45318b93188a13041ac83ec972714c4598835917252a1e1338530971f2e3c29882911662085429484b30a312e3e21a852e97e7370c298826717e62e3c1488cab16620d6454389e315e636e2543c435150d2fce6e1852f0a6210d41338bf31a2e0d646554bf39b8614bc29884350a32311402d836506d62d224f1c3591b592e3e2988291171d32be1448573051536b66d68284950f10e42188cd11b7309242934db799ae27cc6614d578a6627c46ab4dc38a62099c28c8dc3052236dc2988dc3052214640b88a6304ce36e402d824b05162a1c65789d905ba14cc5988ca7042a2eac4f18bf30a52313c51384bb096e342a543c53104ce370c6dc824b05160a4428c817114c6016c5988ca7042a082c1098bab05ae278c2948533096e12bc543851d180e12ec5bf80d71a172d24092813b1a152a1e531805b028e2a1c5e68a311a16041c5288c4f0249370e28c817114c614c46dc8cab00b6) (ReplayFast.packedGroup 6 0x2ac45e64c019a9a373a6becc6910de35f46408c591c7a30046068c6b12c6357c6144e519ca23922614cc2914c2303a6f0cde118c939467288b5e9be737cc6798a3295e72bcc6234e5581da28d2729cae31739274e5808da6962336145228b1093a327444e94e51985a2ae26f3cc651bce2ae2559cbcd15622acc3588d891471393e6158b6a9c9b2abc6324e4b86ca14625cac359073a2a1a67bccf70a51309663a898696bb2ad46778ab1179a29ac3998e3b16ae38dc3d88c5b18de213c6388a39155e2adc3978c6516ba2b0c72087a91916321452c8e3f1096373c431886b10d239240cc8b5f18aa2ae46128c2c98cf2d7c7168c66950f14345434d3b9c5a34ec62a49a599ca26945ca4a9d94b238fc4258e4898ab145462a8a9d001e004c29a4e4994ae217c60d8e4790f2391a716ce2d0a29344e28e8d131465391e5218df294c323dc5304e45990238f2717ce2f18192a7e5b08987153d390e5b0898794b638d255dcac31c8134be5b08c8514b6296471a8d2e9bc328e45574add8e822b7439f4d9794b238fa697ce3f1b9d379e6308c2c949f295c42f8c1b10e637c44378b6b19022a0471e88f7185223d45278b4b1bcd30466088d2e9837306c6cb4bcd979a3782714cc11179a306c7148aba98d338a46344cf1982233c254fcc111c522a7a6a5ce291a9535be6088bcd1add30965e68c2498472f346114aaf979a2aba52acc1b14a9321e60d8c8698ff38a463f4a579836295a550ce291541319e5e68c1118cd2a8e6088bcd154531be60d8c6e985b30446164ab5956a30444c34c0998222ad46044e4198221e5a71fcc1b106d38f671488a294d329a43a84a6b94d61c7a71dca690ea538e660887989c6f30443cd4e35983620e2711cc1b10752dae71488a4933f38a44534d7194d61c725f6c85d108a21e45f64cf399e635c24cec99d133e301261dc0531875373e714884f1096218c43b8c5d1486373c5b588a51c12388a719cdf7085e14ba718cb2f0a612c96592809297db21646f9ce291be529b662b8a6c9a0f29ac5e68c11183638a438e87330e9a2b043cc87ad169e2a645588de10e321cbc3a48ac30f2e1ea46458c7514b620e428f87e3167a321451c8a59155e20dc632884b18c2217461688791572290c5af8a5710b237ce43a8df29867147c086851f013a2e5253bca770a392ad65348757156929a65358a690e3a30cc28e8d071b272ec43934c3394d629a45ff871c98233044619851a9837306c2938d9317da14a2535ca6b179b1b6c6f686d897db2fb45e685149497292c54d4e2f9afa3162716ca9d00323152588c8e51622239a6cac84f10c2218c4298d95109137a65408c2911ee37a26efc3f31bbd38ae12e8263146938a64508a67113d389e1b2851899f333e41464dd79bae3752712c12514e62a525e1c51d17462f0a4f0c9e1176937ee6fd8518992b145c6518c951701349e14c8d269c472114615885f10e5388615d8ca69b17362c2904b6988662da2697c51f0fc237746974d738a2e11446b94e158a3e2c2c70a8dbc971b07045c64dfd975637f270fc209177d30f60a38149187a147270ec43517393416682852e9c370adc12e8bbe9c330ae41038bbe93a714cc4e98e17856e307a64ac45315352af655e852894e7046c08c8e0f0a3136d65388db5061214545398c949c2b28446704b7b876e2eda4c7c517038e083c1158ca1139a27044c74dbb9b762dea700c3ed19be34ac0b84a5f9746297c7004e138a5e133c2848b129c2302ec56b4dc197fa2bf46e0828c9c1f37ec1b28a9495f7058c6958afb152138361ce8a909ae70c246514a67881e299a4dfcb41183e26fc65c4b3b967635cc28b4e0b961e328a704c8551b2a214a703c531041a2cc2702cded07c6380e5318ca89ba3019c6e84cfb85720afc67d4e0194622e8c03c8c169a4f07bc03182111a4d36d61818db49bff03e46554dfd857636f252fc06d182d2b466718cb9054e2b4254fcc1b153d36b66d68470949f293c52f4a6994d21ce2683ca690e6d29ae5358d0694fb198c3328d8114fa14726fdc3710a2a03741b7851a9ae708642984ded817a145c1aa80c30a4130660e28c189a430c64690499b9336146a6dacdb50a2d2bbe577851a96e32dc42904d0f9a1e146a5c9cb930a2d29d610b8a74980f0bd46034b4384c62d0a6d2cda50a35356e02d8d5a96330c0c28c4c9d80c6327267ecceb19f9372e6e585209b2f216442d8d9710a92aee6778ab115762c6428e87bb1b022d3c51c8b61155e296c55b8ded10721d244248ac310ba1e5c43c87a918ba322c6b98dce941328245d24acd9092211442e885910f22b32588c4591621306e6c98c1b0a51342624e85271a1207040e4852906a611442384c53850a314c6fd4d2b9a5637ee07e85209bf3145c1a88ca29bef14bc24e8b9c977314cc5dc8ad89897312c2974df59a5603e456a4c338f1a32443c74b9b8a3a040c5cd4c9d83e20a5464e4bc3978614726cbc8531b2a321a566c875159a37c46be8d97114a373a4f5c9eb186529ee04f8a7a9be72b346e788a51be330ac5658d7f10dd2b760768adc982f305c28e4def948a28c2668ccd10a5d263e4c78a309bdb1cbc3988727176231926f5c517170a2e841098bca98d328f443b8c5d114e21cc61588a518d221bc64088a318d6318c47b8b4d91f223cc5a68c289493)) (q (ReplayFast.packedGroup 6 0x2a445188993144d26ee4dd839d0a3126ee4dd8bdb0a312a464d88d8517d926ee71c849d0a4e146c02d8531053226ec5488bd507aa0f6428e8d37188e34e2548c9bb0a32146c29882991c72127429384970926016c5488dd3167a2b9c28f8a430a3a384c5b483670a29290e52183ec967b016c69c85190532082c52f8c911c1d26ee28c851b0a620a6471c849d0a4e125c249805b0a6626ec5dd8b3d1ba634e46ba8d290a3e0aec4e28bcb016a33945388c511b5534a628c8b57143229c45ee8dfb16472e3c2944b3d937614cc28c851b0a620a645718e39093a149c02d8b2d167a2c8c28f82bb1a5207a44e2809700560d9c28a4b23970a29c428c849d0a4e125c2498b231616147450c8d3715d2383c5148a7b1a812cf6299851b0522254c24e852709362b3c6d789610a3a38bc1e98b3c937714cc28d8531053238e424e8527092e124c02d8a911ba634e46ba8ae70a3e052415d89bb1a520d4c1f64ae78a322d5c585851507da33745738d0c9aeb34e4299820b058e35d428f814915e626ee4dd89c115b135d628c8b0b1aea383c621c515005626f259ec49d10aa204c3f187a10926125c28c8d1f0eae29a43d887270d62147c59e8cef18522dac3a68ac10f5a31e45ac8e5b0cfa146c14c805b1886378c51c8aaf0e5e1d2455d87a918f62d844c3884f10c22ad462d8c6f154a0aec14889530a4e126c5678215041e0b246d7852910fe23cc28e87b917fe322c7268ab11cae318447288e71b0a365c6168227044a30cc4258ab917ca37ac0ad82df10ba2d7c4c28bd714ae306c4c48c2b158621a408089e714de2a5a6aec9bf1461378e33186651bc635726d7c05b1b5e34e271cce3901761484708839d0a3138467088e398a3614c428c8bdb1c7231124e2c9c1138a2ee271ccb6906ce14525abc3670a31276656c89d919712f46299851b17762ee46198d8317a23452680c855109e218463e884b1b0a34026fac49d1c392b8e571852101762f32571cae306b214646fa839d15aa0fb45318b5695c72b8c05d85211bda38e428c4ae39bfe146c02d8ae31a1e14c46bf8dfb1671384e67582911c252ce628f851b00b62ce45778be719d61474709853301f233b26bfcdfb0a36016c57185311a1e147c6bf8b3915de2a545f38ceb052e14747098cfd162614cc57a82bb1ca62d0460f8bbb15f604e466f828b06a60b246504b2597462c92687cd0f0a4202ec6ff4d0f9bf6146c02d8d0f01762b8c2988b3915de33ac6078b6705922e7450f82650a3214a46098b751433286428c4c0f9a1e146c298805b152a2bbc14b8ceb167202ec5718c4119fa303c28e8e130a66126c6aa80f9134638cc57080ea9aab03e46aa4c0f81f2303c0178e330a4d343e28d805b1a1e2b8c6f68ad5073a1462687c5311a1e14741e98a911bf638326aacb411aaa0a2c51a8cfd056e329a706c51b00b60e246204d0f9bf6343a5a2c20b1689343e28c8e390a3237b45ba85191a1e0f547064d0f8a322c8c1a98ded0a3614c45778299052e33ac02d8b391a1e14cc5a08e0d17762b4458989c715ea27445e149df977e277c56f4c0f981e026271cc39d15a938de52b8c1a9433337450c8b0a9a032fb46314e2f9c5e14ca6a5c51b1682016c4cd4a6d909e212c431885d10f2346c63e8a6d191e352c5228d0094db346c51a8a6d191d2d5e05d81709c3b38742974ced81762b1a564cacb191a23dc6358c5f9c8a317c5644cf599ea33b2563c14902e138f65fe849d051a2fd42934c63946236146004bad975a0ad25c7cb8f0a29394e297849b1ca531fe63f8c62991b31fc6464aa195423232564cac91c7938ee71d8ac694d329a45ab4e239c762d5a535ca6b0e6935c66b8873496d729ac3994ab79ae21cca557caaf156d2b2e5658b6a94bb29747114ac7958e38da5abcb571c6d2b165628e3895832b0471c4a7b8a2e29ec6504e019c0232a2568cad10a6536a66ba8da8937f26fc2994d7f9afe146a5f3cbe70a352da621a8b689c3338642984e0d9c1a1482720cd8d0a4137fe6ff8520958734ac07f4bcd9bfe14825a1c0db1685307659d8c1c95631f8c28f8b3d19de2ac45e687190e5e1d245618e410f52322c6428a591c7e35c43998e3b0e9a2b1c71b87b116a22d646368e23158238e43d68b4f16c2296c71a884f10c22ad458e8c6f154a341a6b3cb211acd2fb629388551aee2fb267fc7a90e5e33fa62ec8611b2a2152615c87318562dac43b8c5d133e2d2c49a8d7c94ef32440958a769cbb31744cf4e5b98da388a6f4c84b108a2134431885d1c8f21647234a6d9ad2373a6f8cdf114da37a272cca671705395e3ab8519182233c459e8de094fb2394473846308be14da605c3d907d927a67268c6097e32fc44f48c0a99e733cc7114df386ca146a6bfc0d302162a52521cded06a634dc6944c7d98fa290c6bf8876980314a44408c009a0334046f94bb594e22ed26b2cd651466198c195866499ff1d2455d4c4780d6311a640ca571836217c43a886f1be232046f4cb6b1c7a37a26a8cd510a5d341e6838dcf19fe29f2623cbbb146233ec6234d758a32162c66e4b6996d210bc6ba4d6d967635b2679cb5918d9394614b8b4898cb2abc52c8c651c7e31844258e509a4f349c2934de7955e379a607c12d01d52e3e0158b8e938f271c4e68ca097370a645cd4a618a5222046bc8dce9853) (ReplayFast.packedGroup 6 0x365c4258dcf10c639245158b5f1a92379a6a6c5291a9a220455d87af169e31cc72d8aa50f52322c5b08cf1130e365c6ca8c01109621dc5538e5d185a363a542c38b06d22a12640cc81154e3162567c51109363112717ce2f159d30366068ace957f2afc5674d038926340a6c7cd8f19012dd65ba8bdb0a3138ee3a68e3a95571c645354b758a3614c45ba82910a5e144c5558b750a3614c4148852f0a262a2469582650a52141c16485190a661484297805b1aa602ec5318149029e2f7428f851d1bf60da46df8cbf1a222ba25e0c51301f21482544ca890a36016c6fd8b489513146c2988b75052214bc2898a891a562aaa544c5310a362dd4148852f0a262aac28d853116ea0a4429785130a4202ec5444d5d8576042c0868d5c944b28c408589be9593315c5644a898a36016c5ba851b0a620a4429785130a0e14cc5478d8d0a32147c290851d1512298c6fd83691b7e289465fc51d142a32fa512cb750a3614c4148852f0a32144c290850f01f228942838533151e2a241b3851500562f0451383691bf6363428e8bff0f72055428f872701f603d43ab8acf12a62584717881505320a5c5748b0b14a612bc5158e2d155227d45c98db51b552e4e3f087a10a3e377453487b116a22d6472d8ab5163a31bc55b874d15821eb45a78b61130e213c638885510c231f428d86b11726263c614887f11e61c643978c111b2e212c42e8a9118d22e1442c803717d527d628d853116ea0a4429785130a42141c2998a890a322a3c5748d8d0a3a147c6fd8dbf06d2298c4fa8b449c5b38b45698d3a931f00ac0f9898f19d128965ba851b0a620a4429785130a4202ec5ba851b0a620a4429785130a4203e428c8b450a4e0da424e82f5071633ac2d08cad144a0d9c28a8065144e32446eb85070a662a3c5448d8d14c627d628c851f1616330c6708dfd1c2a27d45148a2f177e14a466e8b3b15e229c41848cb517420fbc19e8d12968b2dd428d8531052214bc28985210a0e14cc5a285190532016c05d8d05144e0d9c6214d0596ea146c29882910a5e144c28c85070a66148405d80f905322d1402d8d05160e26f47074d0599d6146c298829116ea14bc2d085070a66144c29080bb1b1a1474293849d195a146454787b90f421d5c28f8ddd0e4e2ffc55b874d15821eb45a78d0510a6354c531867d0716375c1b4837706f20ee41da866515322acc38c872f16ea14bc28c851f0722144c40a87e10f421d5c6ee8a690f622d445ac8e5b156a2c746378b61130e213c6388acf12a6258428785071c5e14cc2988dbd1bfa27d45148a2f177e14a443f8cdd10d6083c17e830111e629f454f49959b0611e24d2c9a5183d2dd628d853116ea14bc1488bdb0a312e165c28ba10416084c4ca4beb97d62112610cc210a352dd628c8bdb16ea34ac6e28aaa96eb2dd405d8ad716eb14645ba8d7b137610d428d8531052233ac50f8c4515c6312c28e8bc90a42362c6858df50a4e147c28d805b1a5135ee28d853113760a446758ae3189614746fa85270532082c02d85191bf60d9c601851503d235ea571cbc90a662b8c547851e95c72b8c4dd851b086a14c41488ceb143e311428c8e1316ce09942948bdd1431384e2998ae31c2626ec28d843500b614c45e48d8d0a3a14841488ceb1bea149c622849b19fa354c5ab8a63172a14545fa8cf7088e11345f18cc095c726ec28d8ae3086a384c02d8531052233ac6fa8855179220543d08a1f188a125c28c8d1f0eae29a43d88ab50a6636343dc8b5118ee31bc393851d17fe2adc3a68ac10f5a2d3c6398e5b154a1484293849b12a60a6414b8acf16760854105820f05922fd471e852910fe23cc4b08dc1168228ac7178ca905be23940a48a3d0a32146c3f08b61130e213c43088771cba2a8447b8a811c9e21cc42e88491aee28c40888e0e972b0a3416b8bbe9b1b36342904e13937614cc5e48521086a146c2988c4500b60cb47208e05198314746fd83851b7e33025e4c51b0a6226ec21a8bc91c26147402d8519172a147c0818e0e97932f241ce8518979314cc4dd851b00b633ac298829117920a5c58d851f057638e40a48c1f133a042c54a4e398a6214cc28f82bb1c7226ec1ac8ceb0a360a445e48299086a336c5e88a471c612c6e28d8531137614cc21a835900b6311424d8ceb05222f2450f82971636345c28e814f1336342c5a08c1f14320b146b68e3c9c7326ec1ac851b0a620a446758435188a2c4c59d820f059211dc6d68d2b1c7213dc1f64e39967626ec21a851b0a6231141ac820f059236b46958477093638f41488ceb058e2f2414c82970a6638e40b18ad91b0630cc68b8d4a9c732cec4dd84350a3614c46228359041e0b246d68d2b163526ee4dd80bb0a422b5c1ce8518937714645ed89bb0a42146c2988aab0a3238e402d8d2b1ba633ac1488d391b5e264c28f8d8b0a3a133c5898b6906ce14524c9c49d0a4e124c6944daf893a149c69584930a662dc4694851e9a73146c298829112a60a644dd852115c638e424e852700b634e46a98a630936125c249867d0e4e1e84105820f1b5e378c47989610a3a1ee45ff899314be3244513499390aa20543ab85191a3e29a43d88ab516a231dc6378ab70e9a2b043d68b4f18e6396c5528a99159e14cc7178b710a3e1f845598b610e32261c397884f182221846cb8c7d1096)))) (q (q (q (ReplayFast.packedGroup 6 0x323c59f4ad395a62d924d6c14f139538ee6da8514935f26bc71d4a65935e29944d64a6b935e29aa641cc83135935be4d78d6e9c9339247054a4f935e293a67fc9af19fd2e067248b80997726bc65d4c019c923002508ce49142134ce69989ac9bb7376c4d64abd957a26b2520ce49148137864d78de09b9f39246e74a5594aa26b2632c9af18ca26b252ec9af14b92cb659689ac9c9b26bc7264aaf935e2aba614c9af18512d764d78b5c9ae739246b94c959c9232526fcce491bf138a64d78e2896672ccc4d64a2d9c9228b264fce49193d309e7248c2697ef39245fb4ca39c92328a690cd21135936266c489ac9b3f39246cf4da19c9236826cece491b3934f67248d3c9a4739246914d439a8626b254dca9b135928ee51d89ac971339245c44b7996f226b25adce4916b5347659689ac968f39245a34dbf85fe26b2529c2fb1359332e7248cca961f2c3c4d64cbd9c9232f251bc30913592bde57b89ac97bb113c4d64a1d889226b251fc451135936d618189ac9bef0c744d64a1f8b2226b2700c351135931061a989ac959f163c4d64bdf863626b2647c3371359305e19989ac975f39245d74ca59c9232924f7ce491945366e6cd851a964726b4538830916452b1e0608b9907a60f6428f8ac70a65342668489ac93e727cc4f78c1697db2cec5d58bbe98eb03044e549df93be28d2541ca830a4d292e06089ca987739244d68a7f1876292c65e4d77954614ca4d7ce490d5d26b672485169c77215455a872719de30a45b58e3b0f62316c637874d15821eb463c8b591cb62a944d689af1aee378c4268a3910c22abc67f8cbb18fa31d464289871b2e21245f64de99b2e37a46474bfb97f62f7a72cc02b012527a60a389ca97bf2f7c4f48e589aa70d9428c4b198a362c645a44c6786ce0e6428a8cc300be32447074c218a362ef42a38c20954714840a48cb0958b2b0456287591bba1d226b7c73117fe3932641c40908a22dda5aacb550a3931ee6958a9c98470d8428c4a6b94d233bc6148a39155e29ac3a68ac10f66308c398874915761ebc63c8b591cb6302462d8c6f18c230b43d58c7b16c2261c4278c7118ba33fc6418c2318c230b455c8d6f17fe1eea532ca651c9a31846168ab91545293e62e85291af221dc72e8a391c9a318461687ab191632146cb884b14c2323c5278c671891272e4e58170941328245ce4b6f81f22dba4e5cb99195136e66758db89ab307ac14e82b4955b1454538852902ea2ab46ac4c9d82fa084464e4b9f80b62e7c6ad4e318a3e14cc15d8e3119ca272c5e24b75820a14725b9cb730a612e665cc8b750a2e0d4c5cc851b0a62059428c8d53193233ac1b38515159e37ec0b18d2b0a36017c54a8b750a2e14bc28c851316d231047008a1f162637dc5ea8af50a4e14cc0158db51432147c6c78a3e959f354c28c816302ca2b3c5cc851b19320d9c28a851b0a5e33ac50e8529095e2ba45ee8b69143d2f76289852e943b14bc28985310a360d9c28a8361143a2d9c2978bdd146e294c6df8bfd093a149c0e0828d1a3a146c2988dbf093a149c0ba81c117fa0a5c14c8b750a2e0d4c700854b165626e44ed8a35191233ec70f4d1d8a4e05d4297851b1b7e2ff40158d1c9b7f2da46224bdd99d614bc5b48a1e959f2e6428c8d530a5e14c40b2851b06ce326428a8b69159d354e28c8b990a36391464c49df8a6614c415b89de9b7333d46dc4c819abe32026f3c84b1bcd380e1e98e029b8f371c28d4b1980b62c62544caed0a6132266e3851a9a07340c2974cbf942632fa68bc39d1a2d285e6758a169c37386c2984e219c4214c2727cbff155535a66478dc91ad2393a556ccd5192e27245564cbb969e31ec3dd87a917fe32ec55d4cff955e33fc6444bdb8a42053c6584d8f952a2d24085829716812e065d78b811769357629981491ab92e365c6852895472d7c5518d890fc5284628b83090a2e11445164e0b8a2e0c247054a0d946628345088b0c9803109c2168c9e9a8f351c2994dc99b9214626cac7a114e61e7a678c52101822dc26ecc51b00a63762723c84d108a21847234de790be21747048844967f13bc59f4c3f8a5e07ac61f4b198a2e29fc02f8b189a93014c6014a2b95ea2b62632c51f1b1237746324abd84ca2af26e7c517146611245fb4de199de30a45b5874d15821c64397874915761ebc5a78c7b0f721eac6168d811bc131963f08cef18522dac71d874d15821ecc38c872f0e922aec3d78c7916b2396c6048c5b18de1ea463d8b61130e213c6388c5d0a3a1eec6c08c11147231926e3ca311ba2368a54ecd1115d214626d1c1111b45320e5af8c831539376e18b8dda9817142460549e393c6371a520ca410a2d29562978b9d1a13342461c4a4195362902722c2910a612a366fd8a7f15192c6628a8b191945289628a805f1c1d35ae28a8029002a2d8a6e3cdc71ad5278e1c989e298bb213c62e4bc58a3e30145e28a24991b0d9464c851a9c9314641b28b74962314cc7178b111c9137866f08c609c9f21cc6308e4f185a323455c88f716be39146354cbb8e9239343984b8b96022e2c2394e559b8e39524f4cbfb13d232ea722ce451c6e21ba4f4c17b0a4d32266458c890f7630b45ff89e894bb29a43d88b5116b22dac3a68ac10f5a2d3c5b08a5d156a2c7452a8987109e31c4557872f0e922aec3d48c8b190a) (ReplayFast.packedGroup 6 0x2ef428f8c8f1c8a1484587852904ca370c56d81071922293459f8a631c0a282c52585151602327461f8a309c2f090c11e8a350a660a7c0a78e169b872cec6e14bbd9a82146c1488dfb17792fa6297843b17d1350628d8d410a3e14640818bc7978e289a6a0cd410a612b6e28d8adb179e29fc2a38e3b197935066a085330a5e2a3450e851b1c8a14842778519191e30ec56d8d3f14c631d45808ded1b9d2c0628389fb14062c0450e8b0f0a52369c6938af69b9f39144e58520951b146c72285211a8214cc2778519191e14bc14c8a8d143a2bdc61d8e051a7e289a61dca4d13f6017c71d8c3a95ef141c4fd8a03160228746478a4d13fe2bdc6e78b891b4e33d421a8a7f0a2a149c0158b86951b14646a0853309de323c7228521151a37b44f48e0519ae0e441c6852f15fa33ac299846f16112a3650189fb13fe373c546851b1c8a14846a0853309de323c69f8a6318e92a36546851a9a83146c7228d41137e37b44ff89fb1406373c0818a8c937f27a42904b738a0e2bda5a6c2611699282e6478a1d171135067228d8d1a8237b428c839716b5350628d8e450a42053c5878529149a27ec4ff8d411756282c27785311b1a2dcc6f6829717ee29fc6fd851b152a300c08289be9a83146c72285190a42323c66b8d411c0a37ec5d78a94961f14645878e450a412906722814719612c3e58783650a352c3e51b89ff14062c3c5208c6b0a3e281c4f28a8c948327fc50189fb1482147c0818a8d1c912f1e1b38bc6940f323c65e4acf991e2b3a5e9cbd30a3533fe3938cfe97631cbc3988727176239324f2ce450a4227ec4ff8a031922040c28f8a411bda36342998e05167d2b3e51b89ff14062c3c4fd8a41159e32f2704c2910a5d286e293826514352a967228cb0931b1cbc3a74acb86ca146262bcc571595265e4cb898d16c531c66388aa51c1221326d9c14f14952ea617a8dd49803350c6008ba916d214525d7ca7f00be38ec5d74d659aca360428e4ddf9bbe36ca520ca37148130e624d849717fa302c531814918720a1c2998ccf04c62dfa56cc53302922b62594cb2906ca146a594c49b0a6228fc294826517fa127429381c115fe0a3459d8c411bf60d9c28a805f02ea2f645138b631652269c4f24d9d9b3a281c28d4d9d88e233d46ce8a110a2a2c642944a0788ea281c24e8527145a356c6cf8dfb164527c65318149028e27c46e64a879476302c5bc499d857626745a04c0b893a149c6958c0b14c6146457f8a8719ea07dc6648c67029230f42998507162633ac6464c678a32127429384970926147c5858a9d0a520d9c574851500be05d46d48a2918cd332628c83650a352a1e24e85270a322bfc54383650a352a1e28c83670a2a2c64543852895ff00ac57f4a879a56124c5438a9d0a3e30f45318519070a051c6648161093a149c6748ae506ce1452674c55f19d22bfa54ec519146e2a725fdcb1917f52a1e72285209633127458c4c0b9c8a1482611ca37147e3292666cded19552fbe2998bef0b463332620c263052e2cc26c3cbff1b0d31ae6f689e8996703d40a98cb295b30aec56c4c5f9082062441f4acb9596317c6354d9980e636625c0c8e711ca088c6af85329997332c59d8b8097a7374460149eb8a3e2a6c51989eb19792b26176838a9b0f361c28e4e5986ce326428a8db900be3962512c367144931ae6358ac89c8b391428c839d17a6144c6208c2318162a1c28f8ac717762e6460a8b6714aa28fc298852919f62a245be8e330a4e070461c8ba515ea2e6c1b2851a94ab310428c8a550a36356c52a851b0a322f4c2898ac718462f547074a5586ca1462722c51919d63232611c519184639146758c989c8b146472283670a2939166118e451c66149c6208bd30a262e6428c839d0a6630545b3805f14aa14a42598531195e2cac5a18e0f16ea2d0252ac519073a2f4c6118e451882144c5cc8c1516ce295402f8cf51c662cb45638bbb174e2cac2984ba78a3a149c2998b1915062e9c11f8245133628d44e88530965b0d9428c4c238a320d9428d4bd38a3214bc72283650a352e0e2938175005606fc0f98b82982b30545e94e338a5e144c7194bd38a36391429785130a3639142978519073a30c428a805f17a6147c6118c41165a2b1c5438d17177614cc28e8531135a31fc67582971a9233741c883c51c1e2ba457e8ba9020a29445d38b3b13bd352628c8c310a2a3914719852700be37ec5914c7f8a32326428d4bd38a3230c428a8dfb0a36017c1ce85310a362cac5e98a94969b0adc5df4ac995922d3463f49b18a3626c44d98d489a7b36d469e4ac7873a31041f64b2b9c8a14bc5958ac7188234741f68c0b17760f4c61a8519139634242948a11147e28dc5cf8ba9141230c428a4a098812149c2058a670a3e14cc6208b991c8a2d0c5048bfd050e30546d28b40941314bc5ce8a09174a10b457a8d33134934265958e451c6630c428a805f1c8a14bc6208c0b0a660fb41e9851f0a3230d45dd8b991656342467a8b19174a2fcc6fd83651b1d2c665fe8a829a1314bc5ce82651a112b1e7228ac70a5d2cae62083b319d62cac6fd8b18958f310468e8ac707d933ee28c8e4506ca146a56ac9a716c52e666958b9915a939167228c41165633ec6fd8b1899f70d9428c4b2b947e14c4294826515d92eae5d585309c1703e46584b3f8a3e)) (q (ReplayFast.packedGroup 6 0x283c5b98d151626116c5a34a0f9a422a1c67a849d0a4e124c5fe8a3f146e36846118d91141e0d9c5748aff0a2a12bc5fd4c05980a2c0c28d4c059a422e5c2998149180a0aec64c8ceb15962bd460f810b178d301651b8ce5092632345748299095e30144f18daa99cb0d9428d4b979a423914283853302922e5c6584c059a4214cc15d8149180a33945e28e31021627344ec8e2a972f309c7228d211b36141c299814915f2334428e8b9706ca146c65480b901ea03ec69582970532365467582bb12c2143c71787570b4223cc3dc87271bf60d9c1b48bc71716376456e81171aba28546c28d8f16662df454e8cb919de21fc3f1822114b92e2e1b08ae915fa13546564b97972e326428d4bb399d632b42d38c4499a30d9428d8103144935862678b1295f339146908af90a6605246b04af98a3239146908af919a22ecc5c585271bd230a467a8b5301f237fc4c38dbb14822a8c6588ccd010e021428e8a6319062ddc2948b3b17ba28745828b3516fa09945d5813b027a28c45448ce7148a38245b08a3309b62fbc6968983134235aa5a9caf916a638241b2851a96a7391457c8cd117662e2c2938cf5081a30a46f48b5316ee37b46ff4b538a16103459d8bdd143e2d4c6f789fa99a32be46688e090a360d9428c4af99c8a2be45064cd38852135c65649f393e614ca506ca0d0a3130e62678b129aef133c6634a0d941a35dc61c8ceb191930e67228d21187232c461e8b12987303e46904a0d9c8a3484506853302923582506ce451a4228340a48d60941b28342ce8527005e11ac2d08cf514ce30e47228d210a4e299c07c824f196229046698a63187a30dc28e8ccf163e12fc6758df3142e0a1c28d825d04c6276c62789829873348472284df1872382a506ce45141a37b46ff4a0d9aee28344f88471131a2e724f8cd2101f2286c2948a3f150e35dc2384a0d9c8a34842d0842d141a0e1426f80f9147632c459489f108e928367228d21141a14cc0a48d60941b34842d080f91482147458f8ceb191927ce4f98a0c9aef39145e085071aed2b7656e85189ca3146c6e88c891ca228d2597cb2f0a612b2e5658ba4998f2b2c6634cc5959633125cecacb173932b65658cac96272b2c5894de983d614ba4c3c24b0a5d2d86147852e985307c42974b8b83ee14ba556ca371559363e6c7851a93f727ec5c54c6f86ce14626d1cda30a3529261088a48964736d45914c779b3631dc6374c5b9b36316c6374b1d9b362c746374cef99de30a2639cd9b18e533ce6cd8cf2984b366c6124e439b36390a6b4cceb1be62d22624cd9b189235a451a4ac986f22b226b5c51500a235aa6c0cd21184e366c3f08cef185214743dd8d81029e2d3c51c8abf16c22ec462c8987182237a250dc49d143537ce1b285189a5f366c69749ef89da33ac283838d15fa2c7c28e89ef1be52c7e5658b1e93df27bc5e34e3b9a42287c6f68b691c7630024f7cd210a0e33ac56583c709de14c408a811713de396c63a89cb16f2308c294826517da32945388d3d1a6927be7228d210a0e2b2c1e384ef0a6232ac51d8b17184614a41328bed13de32945918a710a4e34f46d88da69cb7396c53c8d211c822eac081851f0a0e34ac0b08531186204ac565810519d6365414b8a73022a2c4c68d84cb153a14a459a820d041223cc6058c031c3a34dc5ac4e419a42040c28f850714c605842988c311922330c1c8838d15fa29e457484cb13a5396e08b8c9898632da4618851496b332646908e45184e366c28e81030fc21eec28f8ddd0eae29a46c48cef18522f343938b6b0e9a2b043d98b5116b2396c65481270e1e1c64397874915761ebc5a78b61130e31746088d971bce21e442588530a4e390429985071abe053465580fb13522afc6c08c09163a31bc5658ceb14e6045408b8d5117d22a7433e8529110228e46328e5d1c9a31846168ab916be38dc43a896118b232046a68aa71af2300c6f88c5f190d394606d8e509c4b03540828e24984f2b2c4a94a498532292252ecc5514b9327e64f8a1f184d2ec65578bb09b37391440a4d219c8a148252ecbf114b927be6da89ef162e34824c6ca3f14ea14a2640c53319022afa639cc731cb5388e5b58e230f622d4463c87bb0f5a2ffc5608719131927de5ee89f6989f313c6cd4d4f9a9e32c2565c519159614c41488c9895972a2c28c4c8f991e2b2c28d8e450a4215846a08b0f1a5633d467582910a5e363428e8d03151e147c54e8881102a1ee46ca872717fe2adc3ab8e230f622d443f08b591cb637743a68ac10f5a2d3c5b0898718ba36246778c290e321cbc6088d971bce21e472e8ab518ee31bc6388c7d0a5209940e1820d1396254c14b89b512c22efc70c8b4d05b607cc2938853093a0d9c0f38b21188a14546f28dc70a1e2d945f88a351c5e39344eb8c61107e30b44228ab910b22d7c43a8c8718ad2c3e7228caa991f15846474d4199322b2c28d4c8f9c8a37fa64acc3d139537e65ee8df8959f2b3c6ed8c949ac7391458b49e19b6a309a5c7c9d30a6134f66f6842f084e10b42938d3d171d274e67582911989325651b8c94977b2ef428c49fb93f6280c50e89d2977b0d945de4b37966e27846b14bbd8a62146c28c8bbd0a3e323c6a082911c8a14845878529149a09946e18adb020e041459f85331c2e0a7c6ac8bac967f146c28c8d410522) (ReplayFast.packedGroup 6 0x2f7c28f8d191929308621a8a8b198e3114610851506ce1462610cbdf0a3e2864610851d099e38842994a8b951614625efcbdf151614625efc51917be145456a8d731bf6017c5a44d7386ca14625efcbdf1b6a380456a8a191ae6328c576852895ab14645458e0915aa14cc4dc843b093a2eca4dccad50a6633ac28c8a8b1c1226e461c851c93732b5429985191516382453989b9086a2eca4dcc5270a3228645fe84930b262a7429481c106ce14540ba8dfb13722f4c1048bd9139e2efa4dcc52715fe26e256ac5191516382414b8a7314322b545ed8d8d1a5629345fe849b093a124c2938a9d0a520d9c0e08515051a2d0408280d51a31293628c8ceb1516382456a843517b634ac6688297053229cc5268bb3173a32b457a89af0a5227545e083670a2a2a1417a8b070a4e05d40e089d1058e2b7c60f827f13723222542caf5150a37541dd8b5493a333444e885291b1a28645c68175038200e464d898b162a041406a8d1893172f6c692898b19a2266467c89ab0a6a08fc5c88a35020a039409b4a4d99d614645458ad517b634ac5268e08945738246758bb3145632b2526ca1916da14a421a89af19592b5667585191516382450c851d15aa29346298cd31bb62db42948e011ae5314e28c849d0926149c62981c10a52164c54e4c538a32124c24d8bfd1432314c54e8b6d0a512b5656a808d19d614645458e0915aa323c14b829914e6365450c8b0f179a34ac1b38e4f1917302c6544e4f8eae14646ee8a690f622ad43dc8b5118ee3624677851d1c9e1d3456087ad169e31cc6388bff0e321c9c397874915761ea46458c2518ba31f428a8c39181a38044798cf51516334c4ea8b9d195a2b3c49a84d500be023c294888112c22dc47018c591c5e1f846088d971bce21e472e8a6715360bd42938d011bca368c5f88b651c9a08fc6244a678a32299c0e0852705ea2ea46eb8a21076a0e446d48a2919852b5628e8ceb0a322a2c7048e01086a2b545878bcd1a560d9c28a8c9319a632b456784d50a52332c0e082830a4e301c5d48b711c063852665cceb0a322a2c704843514322f345878d2b06ce14546498cad09aa334c700829900be2dc47018ccb1537375470ac36907720ed41988e151bb5332e7008acf0a52145417a8b07065e149c04d8175164e332c4e18a9b155a37e2649c493153a2c642944ad58a322a2c7048ad517fa12742498593153a14a46378a830a292b5669888f314762d6c56a85191c0233ac5458e090a3a334c5678529086a32b426a89e113aa30e453381c10376149c42982f519262a9463d8ce505022ea45f98369076e0ed46fe4aa592c238bc28a85290a3236543ab8ddd14d21ec455a87b916a231dc6c48cef0a3a393c3a68ac10f5a2d3c6398c7117fe1c64545829914e628645528aa316e61f8462a8e4317e235bc6088d971bce348c5df8e1b05b223945308e47107e317c0c58e509a4714645458b3b058e348a56acceb0a322a2c704851d143210d461c89d5195a2e747008cd3159e14a46988b5b1476022c479896113c20a5c56a8ce3154a39145b98bbf1676348a671c5150a522bd428e8ceb0a322a2c7048c39086a38046ca87571bba29a43d88ab50f722d4463b8d8919de393c3a68ac10f5a2d3c6398c7117fe1c6414c8a1918f63394692827f0e4e2fcc671872f058e0aec6088bd90fc2365c4d58e431096315462e8bf11c9a31846168ab916be309c6fb89f695ab145402f8b6501aa2b5451349d5886a143c5ce4d239bda348c28a8e0919d60a5c14c8a731432286c10684350112022c6568af513aa035456a8d1893ab14cc4ea8b4114ce30644ca8cb693ef2f744fb8ca31bbe2ed250cca191c96146a50cc519193214645458e09086a2864690851e943333ac5458e0916ce32b47008a1896cf2d9c24b849316162af46d54a199516382450c8d2b04ca14a456784cd09ae14cc5ed851c94332a2c70482c50592286429989af166a14a250cce0916ce2ecc2658abd143126be54e84d509a614745678ded1b19348613285291a9e146254ac9971529353e6028d4f1c1232326a7c3650a352e5e24d8505163d30e621a8507187130166028b971a622a2c6788af90a66302c1b38c8d0a2a2da45d94e459c8a353a543ca871a41325664a8d209b6736cc6904ad995b23482551ce45154532ce6908e45196532c67228cb09b37366c4d74c7598ea3482532cd9b14c929ae6cd8a6a949f366c5274b5596aa34825b7cb6f1a4135766ae8d2097b739145ed4cf19c8a33c2701ce031a41309e6138b109b1b39146c64e2f984e38ba6cbcd9b1b2d2d766cd8b5c9c53366c7144dff9c8a37fa5e6ce45179938167028d2096e339145b84dcb9c8a372a531ca631a4132a67228ca8962f391458b4cab9c8a32aa62ccc2718b12d7e6cd8b5e96e7054c6904a0f82923482502c0fb1a41349607a8d2096b702fc6904a3b81723482698c0c11a41389e0a38d2098f705846904c3d82aa3482668c14f1a412be67228ca899cb03e46904c059ac62e5e5cb8c0519ca0a5c6464b97972e2be4668851d146e30f46958c7b1a22284c24984d51c4e34c4565851b0a2a33ac6fd805f169130f66908a3f146e2a940a48c3d147614cc5ad8ca31b4236446928a05162530161b48b9719a214746028a0f163e33ac6464a0f9a42334428e8b97180a133c51f8a37150e))) (q (q (ReplayFast.packedGroup 6 0x37b46b18c8d1c4626cc15c8b6d0a5228fc54e8bf909aa360c28e8cd114552db66468b6d0a613746711850712c2143c71785311b2a1d5c28c8a731bf6289408b8a0f0a3e377414b83691b0e36246778aab0e9a2b043d683670a2a323442a8dd117020ae45a58a9d0a522db61328b6c9697358c711850f126a141c3f08ab50eae146428f8ddd14d21ec462d8c7919e631c46c48af5191a2d2c47985311aa619f451184d5108214746c08e25183d374642a853114e637ec6a98519144a045c50787e11b2a2ad43ab851f1bba29a43d88c5b052e0da46c38d8919de2aac3a68ac10f5a31e46798c710e320d9c14c8d6311e619f46468e231bc628e465d8e4318ba31f46e8852910fe2a7451184d51082147471489b11b0937462988d530a2a00ac53982991b2a358c479867d191a09946e8899716de36146cd4c458a62354c1b38515005637ec5398299191a388c6228db91cb210bc6a18c230a5209945b68175161a3742507c531191a388c50782bb1b1e040c5f9851c96e7326428c4d25991a34945b98cb0995714646468cab16e2363457c8cb31bfe281428f851d0e4e2da455e8d110a5222045318db5193214c46a9851500be32345b887e11b1a14745ff867d0a32147c6ee87571b12378472187b914d22adc3a68ac10f662d446798c5d18122c746388cef0e321cbc57c8c3d1ac623cc7118d95053231145d98c110a1e365c4b08b6d1bce38bc6cc8de316ba35e46c28c691bca299471b4a63991a2be45b88d8d16d2298c648c51d0a3e14647118c99144a0da46758c91171632fc1c88dbd14523372688ca630a32388c54e8a371a22284c26a8a7714492af628c85311c46099455e8c990a5233ac6888b8a96d3388c5b48c6f0a29358e2988d53191a358c63a8c8b1b6633c46988d2b0a3a147c6ff8519191e2bac1bd8a9d0a5209941068c4d05b22a4a646c531191a14641b38515193233ac51285331c46141c6a781030a5214746b08b1f19ea2c62646c519144a32441b08c990a66388c2838c8d0a3e13b42cc89ef15d22bf467084cb1a86274a646c519191a388c29985191712377428f8c050a52141c39f8741072a0e3c57e8ceb0a620a6414b8b1f1caa1474713810313ba2df45d14b89971238ec2998e230a0e14645438a0113f227fc266845b1a8e298c6638e231952322c6f68b2908ed2a1e5c48e3b0a66388c283851f0a3214c454389e10a2a305c28e8d771ac226346d64c17971238ec60b85190a622a1c28f89e10a2a2ef45198bdd1b5a0da450f4dad80be14cc71185070a32147c24e8c8b16ce36b429384771a5600ac6338dfb09ee35a45894a1f971238ec60b8e230a3214c45438a1f177a28cc2998b8f195632a472d8a24971f14cc71185071c7614645ee8d3108ee32645128b8f192213dc6de4a1f8a3214cc71185070926132c4e98c98950f388c28c8b891c7614cc2838ded195632a45438d770a3a396c5124c17982e287c5c489fd140614647028db7072e27aa60bcb890a3e27f45018c171ae2146464f85151aca36845fb89ed072e33626b2cb890a3e305c28c8c230a52362467789fd1406359433e8a39155e017c5228e3b0a66388c28387e10eae29a46048abf167614c44b0826514ea316459a8b31188235846ca82990a3a1eec3d88e251762364c58e8b510e9e2b146088cf30f5a365c6388b4f1c862f642938853093a33142658d5f1a62359c0e18a949abf147c60b8c23110214a450189fd1abe23cc5368935073e103423984f709ea36dc26384b116152f66294802b03822f644e78b249c77146428f8e2319ea10d4213842f1a86149c71d8c2313c22ebc294851502ea00ac0498ca5167628742988d91149229140e08b27166a09945ec89c3185d329628f8ca51c77388c28c85331bda38ec5b48bbd0a2a14741ee89f2994b388c21a842f0a4e147c6a1842719ea146461189e1175e3294294851514e22c8c0e08a8302ea00ac64b80d501b608fc5938093146a2cdc4e1899104be33544e48a31149214c2645ce231a62322c58b4b89971238226bbcd771c45301660285309c1338246758c990a3138262998e230a0e358428c851d020628926b0cd611c452e262998e230a0e1464217842d0a4e2e242988d4f0a52382414b8c770a3a133c5cb8b1f17fa286c24b83851a4207041468c0b1aae38145bf8c7516522f842358d9c98ef14640818a249c13326428c4b898a3233ac64c4b0d93862c9a4f9c42d084e14cc28e84cf0a0e27cc586846d08d22e22711ce231c1214c26ccc0271b320262711cc990a312a564e78bd8993f36d464f4dd18a2a28c46e88a949b9333bc6e48727147233fc6e48a690f622ad46778e2318ee28e45578b6b0e9a2b043d68cbb18e631c45358d2f18aa21ac0d188689b97372c3dc4d719aa614c26c9cb6b1b2635c26a9c5191aa62f7c28d8e0919192f7e5ef851f1432380456c8ceb0a32353c703852895b338045ef851f15b22ff424e85191a9e0d9c2948b830a292b665ef851f086a380450c8b9d195a141c57a853315b208a45974e018a320d9421a8e0117be147c50c8a8b1842389c507851d0a66141c61c8c1d181636b2610ca8b093a2ff45ef851f15f2023428c8d4f06ce14a45418514951710d45458bdf0a3e286461085070a3214cc6a78a0f05763884597852919d626dc14b8209195a357457a8adf133a) (ReplayFast.packedGroup 4 0x14546c38a0f188a37b428f87e10a4e214c5298a371b7e36246ee842f136614a44408cef14d22e745d98de315561c643d8850f181a28e43a68c5b126a38bc62c8e4d15821cc43d68749190a31e465d8abb1b2e33cc7218c7118ba26c44cb851d0f7200a45db802706ee2b243938a7d149d317662e8c7d1ac623cc6468d8514c228c2656ce23195a16845654ded8a622dcc14b851906d2361c1b385151aa6289408b8dfb12c2365455a8a73053233ac6558b5b147637b43ab8d251ac623cc33e8c8d1c46283c28f87e11bba36245348cef0f622aac38c8c5b0e9a2b043d68c7919e631c4622852710a610bc4d98b9d1766378c2878c0d15ea28e47178c590a52393465d87311c86317463e8c851b2e2dec6318d8514c3298462f8acc96f714641b385150a6228946fd89b1132e14745bd8c90990b147c6c48cef0a3237743f08757191a32146088dcb19fd311628c8b7314e637ec5128117141e147c6558ded188a14c46a9851906ce14540158b7314e637ec5128117141e147c6c487e112c20a5c14c8d9519562d6c51d8ded0eae34946b188f30cfa3234711850f0a0e16847178dd11366378c57a8529110209940e08b63132e2dbc4d38d851b922b4a57acaf51ac632347118a3f153a2fe426a851d19a238946a28b14936714c45b982991956)) (q (ReplayFast.packedGroup 2 0x2a746fd8c99144a0d9c2948297022e07045b1828d134e2d026a7ce23093a149c24d8bfd0a3214c46a78d210a5207041468531191a37ec64c8365144a045c6c74b738a32164c5b98ceb195a25842988d95156a29cc14b82991aa632ac5ad8a3b0eae14646928d6311e619f46468e231bf628941b38369022e) (ReplayFast.packedGroup 1 0x51906ca146c2988c8d1c4614645b98bfd093612742498527070e2bfc6a7851f16ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000200000000110002200000000100020000000000001100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000200000000110002200000000100020000000000001100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000200000000110002200000000100020000000000001100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 60, 113, 128, 165, 169, 184, 188, 225, 252] 0x1000000200000000110002200000000100020000000000001100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 82 ≠ false
    have hv : Q7.OrbitH7.ext p d 82 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 17) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)

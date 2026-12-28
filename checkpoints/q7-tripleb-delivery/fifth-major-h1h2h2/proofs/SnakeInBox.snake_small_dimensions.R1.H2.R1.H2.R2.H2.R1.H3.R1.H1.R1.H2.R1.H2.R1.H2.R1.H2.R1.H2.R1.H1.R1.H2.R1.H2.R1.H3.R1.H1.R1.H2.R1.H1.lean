import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b7)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xe61ac31843) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea394718c5)) (.fork (leaf 0x16a2744a815) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635469853)) (.fork (leaf 0xf61cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x107169) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23a472869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2022043e841) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1ce1dc33847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c69897)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7)) (.fork (leaf 0x1da2c45682d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1942682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d439855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045f8b9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xced96242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f636c6589b)) (.fork (leaf 0x13623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b448831) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d21c434867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2c45788f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b232462889)) (.fork (leaf 0x1021c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718c3)) (.fork (leaf 0x16625449883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d22a453889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf61bc3584b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63746d85b)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e434839) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x6704e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1101b9)) (.fork (leaf 0xde1a433827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1de3a473867)) (.fork (leaf 0x1422644a889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1aa3144a855)) (.fork (leaf 0x108175) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc5582b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19631c61883)) (.fork (leaf 0x1da1b435865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422744681d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646b859)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1cc31833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x16a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0xe619431843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2e45b837) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bf)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca19431845) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3a472865)) (.fork (leaf 0x10e195) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda1ac3182b) (leaf 0x120810))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4d897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63746d8cb)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1762cc5583b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1762744d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e43b875) (leaf 0x12b826))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5a034)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x10f1c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844e899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf61cc2d853)) (.fork (leaf 0x10f1b3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c718c7)) (.fork (leaf 0x13225c4a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b23544a855)) (.fork (leaf 0xf21d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10ea1b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x202304588a1)) (.fork (leaf 0xe21b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15626c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11620c05803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xee1d439863) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x16626c49883) (leaf 0x134838))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1d432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x121892))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219c32829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x7506a)) (.fork (leaf 0x1622bc5382f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a232463889)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16629451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a22c448889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10915f) (leaf 0x2023e440879)) (.fork (leaf 0x17a2e45a895) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x1b22844c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e460881)) (.fork (leaf 0x1622b45282d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xba15426845)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f42e83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d2394718a5)) (.fork (leaf 0x16a2744c895) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1da394568a5)) (.fork (leaf 0x1722dc4b837) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bb)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1c61cc35863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca38c62865)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e635469893)) (.fork (leaf 0x1e61ec39833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3746d85b)) (.fork (leaf 0x20220430841) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a2540e815)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1dc33837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4e01c)) (.fork (leaf 0x1da2b44682d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21bc35867) (leaf 0x124818))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x11018f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10d197) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235462855)) (.fork (leaf 0x1ea1d439865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b435865) (leaf 0x122814))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0xf21a433829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2c45782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b234464889)) (.fork (leaf 0x1021c434831) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce39471863)) (.fork (leaf 0x13625c49883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1722a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf61ac2582b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622bc48831) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62744d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x72064)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12589a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846e8d9)) (.fork (leaf 0x16228448889) (leaf 0x133836))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf61cc35863)) (.fork (leaf 0x16a2cc52895) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ce1a433827) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2b45582d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c632c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0x123816))) (.fork (.fork (leaf 0x102145) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21e434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646a899)) (.fork (leaf 0x104a07) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239462865)) (.fork (leaf 0x13e2644b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622a453889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf61b43582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x14227c4b81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1762744d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e43a839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5d03a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744c821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xda1ac32863)) (.fork (leaf 0x1722d4598a5) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f22e45a839)) (.fork (leaf 0xd219c31827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba35462855)) (.fork (leaf 0x1ea1d432855) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762bc558a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762d4598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe21a432829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1e23a473869)) (.fork (leaf 0x1422744a88d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x14620c11803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xf61d439853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2e45b897) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc4c839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be2fc4f897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe21a433849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2fc588af) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d232463889)) (.fork (leaf 0x10a16f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c62cc51883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1ce19c31827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de39c718c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x5)) (.fork (leaf 0x1da2c45688d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b43282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4888f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xea1942a845)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xc658523e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da394718c5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b9)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac31823) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61bc3686b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3746d89b)) (.fork (leaf 0x2022043c841) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ce19c23827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4e89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ee1dc39837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429813) (leaf 0x87)) (.fork (leaf 0x1da2b45288d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca35462845)) (.fork (leaf 0xfa1b42682d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x101147) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45a839)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235462895)) (.fork (leaf 0xea1cc32855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f636c6585b)) (.fork (leaf 0x19623445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf21a433849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc3585b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc4782f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d232462889)) (.fork (leaf 0x1021c434851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea1b432845) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf61bc3582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e2844f81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c698cb)) (.fork (leaf 0x13224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c457891) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe21a433865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1762744d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12581a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227448821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2d459895) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x10c175) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762d459833) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a473869)) (.fork (leaf 0x13a2544681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0x102a03) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10d1e3)) (.fork (leaf 0x16a2744a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619431823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722dc53897) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x63e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xda1a432825) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3a472865)) (.fork (leaf 0x10f195) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61b43584b) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3945686d)) (.fork (leaf 0x17e2844f897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f62ec5989b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de39c63867)) (.fork (leaf 0x1b62744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c63897)) (.fork (leaf 0x1021e43a869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844e899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x20238440861)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(finish h)⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xee1a433863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422644b889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba35462895)) (.fork (leaf 0xfa1d432855) (leaf 0x129822))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b435865) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63dc798b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1962ac45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d459833) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744d895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439853) (leaf 0x12689c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639471863)) (.fork (leaf 0x1a62cc49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19226444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1d21a433865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x79072)) (.fork (leaf 0x17e2c45788f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b232463889)) (.fork (leaf 0x108a0f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16629c51883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x202384688a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xce18c23827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22e44c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023c460881)) (.fork (leaf 0x17a2c45682d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43284d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xda19426845)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1aa2744c895) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2dc59897) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bd)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd219431845) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5789f)) (.fork (leaf 0xf61b435863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c63897)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4f01e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x10e1c5)) (.fork (leaf 0xe21bc3584f) (leaf 0x124898))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844f821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12223c46889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10815d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3a4738e3)) (.fork (leaf 0x110197) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ea1d439855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f636c5d87b)) (.fork (leaf 0x15e2b45582b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023045c8a1)) (.fork (leaf 0xe21b43584d) (leaf 0x122894))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2d459893) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21e434867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x16625c49883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ca1b432825) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea39462865)) (.fork (leaf 0x16e27c4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x121812))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4778ed)) (.fork (leaf 0x17e27c4d897) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6589b)) (.fork (leaf 0x19224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4568a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xd219c32849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x73066)) (.fork (leaf 0x1622bc5388f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19231c62889)) (.fork (leaf 0xde19c2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023846c8d1)) (.fork (leaf 0x1a228448889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1722844c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f460881)) (.fork (leaf 0x1622b45288d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac2682d) (leaf 0x123896))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x20230440841)) (.fork (leaf 0x1e62d459893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2744681d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43a86d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae35469893)) (.fork (leaf 0xf61dc39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x10e1a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d2394718c5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea1a432845) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2644b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1ac3182b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x10e1ed)) (.fork (leaf 0x14227c4781f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63746d89b)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e434859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224446889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea1cc32863)) (.fork (leaf 0x1722d459895) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xee1bc34867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22644b889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3746a855)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc5588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3282d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14227c4e899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x13a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x1f61ec3585b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x10f1cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1d439865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e27c4b81f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f636c6985b)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe21a433829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2c45782f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a232462889)) (.fork (leaf 0x1021c437851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e639c728e3)) (.fork (leaf 0x13625449883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x85)) (.fork (leaf 0x1622b44682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1b43284d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15e27c4788b) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x104169) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec39863) (leaf 0x12781e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da39471865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc638189ef0dbd0dae3c08bff0ef50d965ab83e9080a2d54574836086c7048409181fc86c323045318a1c86bf0fbc4f58b5486b72d4c49a81d712710d661a1833f03cd0d5e1a3834503cd0d5626984a086a70f3c1ea834f91e226ba1a6c331066e07f2197cffb20150a3e1478e4e86430a3c726431d851e392a18ac28f1c910bfe1478e46845708ac6b142fd8456358217dc22b1abd0be61158d5c85ef08ac6ad42418482355217ac2411aa50bce1208d5085af09046a742d584823532121c2431a6d0b4e1218d3485a3090c69942cf848634c2166c2431a5d0b2e0058d26859309b466742c784da3332162c26d19950b0e1368cc8858308f465642498492327215fc249193509861308c8e84e70984646423798fe09cc11b8c70857709cc63642b9967e231215acb3f0de90ace5a1862285632cfc30342ab9686170a0bccb4102f1058659e816081372d0404d405f9682017a023cb3d008d0a7e15888c316a90a6e37e877e85331e0c374874e852f1afc3608b6680e301c40f34295840a17dc47f85ec8527045c5a342919cc22354731428f9c860004722428d9a721bc469d428b96960a0438388068513022404141b7836e1d42012cb4f0606009418542878e9e2f7c3a64271994a329c133c6011691090e69582071a5909066a48d4b04771c2c5ab42359a722e7469d42339aca1c9c6b3422b9aae08346ac40d78ca6035c5a641099a2e34546748b9719d5040e67f81031a01002e0058d1119fe3404111800b04d609b46888109197e333c670800b04da08f468881091a2633dc67c8ce919d6337466682871979088e6698b9319a904266808cff196a2e2465b400b851204241368cd104d6330c1338cb30492328c119822b046a08ec1208223001640248038c328017002c62042238446313a120c24118b108ee11d8c66846b08d463b422b8456321a119c24319290426136826b047a09241308ce519ce334c66a8ccf197e330465a8cb7195e32746478109046e08cc6378c7118d6317c0958c5c821331fc63c8c7b021209c2144c26d04d608f467d8cfd19d233ac1428ce1199e3304143ccad194a2e14653428599d633a46698b8f19a909ce1398c5b04023172139c23318bd09c634a8b4684db33141058cc684d708f41338cb0847b09ac136823d046e08cc6408c8318f631bc6388c6b18be047c62e426d84c23242135c249193d099e13382610486324a133c2491941098664480031915092664b82051931090e115823d190908ae11a822b18e908d611d823518c908ee120823b18ad09061208243200e40146184243801630fa120c223189908f6115823718e508ae11a822b18c508d611d823518a908ee11d823d200a400c617423d801630f211dc223189508de115823318c108ae11a822b18a508d611a8237200640046164237801630ea11ac223189108ce1158c51046608d47ff8ffd185108d60058c368467088c622422b845608cc8008fff185508ce0058c388457311c111cb411885002e59e8c34801300245ee800a842f00245ed800a842700245ec800a842300245eb800a841f00245e5800a800f00245db800a800b00145bb8006841b00145ba8006841700145b98006800700145b88006800300045b78002840f00045b68002840b00045b58002840300045b4800283ff2d0c59f8b6283fb2d0459e8b6083f32cfc5a18b5e83cf2cf45a08b5c83cb002c59d800883c7002c59c800883c3002c59a800883bf2c4400541dd91d2001a0edc8e7000d0766471800683af238400341d591ba001a0e9c8db000d073646c80068397235c00341c7916a000a0e2c8b10005070e45680028383228c00541bb8e3a001a0dac71b000d06c638c8006835b1c5c00341ab8e2a001a0cfc711000d066e3878006831b1c34003418b8c76001a0c4c639000d061e31b8006830b18d400341838c66001a0c0c62f000d05fe316800682fb18ac00341778c52001a0bac5e9000505ce2f2800282df177c001416d8bba000a0b4c5d7000d055e2ea800682a7174c00341518ba2001a0a7c5cf000d05362e680068297172c00341498b92001a0a3c5c7000d05162d58002828316a4001413f8b4e000a09dc5a5000504e62d1800282571684001411f8b3e000a088c0070b3a0012087c0070b360012086c0070b320012083c0070b2e0012082c0070b2a001207fc0070b26001207bc0030b22000207ac0030b1e0002079c0030b1a0002076c0030b160002070c0030b12000206ec0030b0e0002069c5790011033e1ee800881870b5c00240b585aa0012059c2d3000902c61688004815f0b3c00240ad859a0012055c2c9000902a61628004814f0a6c00040a585320002051c29700010286149800081030634002407f8316001203ec187000901ee0c2800480f3060c00240778302001203ac17f000901ce0be800480e3054c000406f829a0002036c14b000101ae0a4800080d302cc0024067815e0012032c0ad0009018e055800480b3029c0024053814a0012022c0a3000900ee0508004805f0204000402d80fe0002015c07d000100a603c8000804f01cc000402580d20012011c027000100860028023000d007e0028021000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x170e75a83391d6d16b66f4881b1bd50e165a48b67070a20643f245ab9e0e258c78445a993962d1a2d3c00503f91696714827d1c4d168e6fb8df91bd237ac6ef8bb51bad16864028b4a860f0c1c5a7459f937e2d3c16e83028b3b197c429459b90ce2152269c4d316a116665a785978616127e5bd8306892f0ab41ba442b855a2d4a1c2cad1159e2d9a194cb5515ae2b6c5a982ad083d0b2e2158b67159e2b1a163c49f1786125a160c95f12b62d9a142c5ff0c0603f65a280fd16f603e2140cb55055a148c20f427d91262d3413e8281169622745a3426d969a097c127426b83ee07d40f342438c3a1a82120c7070eed08f61c2896316a508d61948b5084572d541f484ad083d040e10085ac82032d243f48bfb0fc9037e5a586ff102a2022005c2350b2e08ac12082491a8e090c16382c1001608f4135826d1a4e34546948cd3050a040466a8cd31a2e34546528ca701be19ac5a24101995a33040818cd519a6345c68a8cb5196e04043448b468207333c65e8ccd19c633dc0818d0c85830b0466e82cb021233ca163c2cb02120b1c67b8d0f001634a22cbc2331ae108d66c18d810b2e08d46b945978492350c17a82fd05a708cc6b7424985a6165c1628d0f04920b1c67c45979a4a0b146848cff1a02348c68b8b991a290b161248cf519e60a14130c23719b1092611b82c119bd08de16285970b3209241308595046d16661388caa8b2f160c65d45958b2a2d1c63d85c118f1165663c805d18f5164e71a80071c6d164673780051ce1163e73e82f11cfd163679e89cd1e75162e2c58b551f3e2a2c7d0458b9f3e12c47d0443b88763f2c29f8fc888772d5421d45899fd6085c7f642c99fe600247fa42c78582338c164858304d632fa160c2c70b1209c416045898b0632f2138cca51692329c13883f916890a461488b56842b08545a5458796922b542c2c6ef0fc1160e65a8099196d160668a8d170da615f636681fe8af3082c0fe45778b6a1d422b9c6fd0ef915be5aa81d5039628622b3cb490dde2d2456a88790fcd15863f38b488abb1bbc3f3446f9f0611bc7c245538c8216cc2d64551920a17d42f6454f8476026440182148a9b18fc32081f88a972d2456b87e28a932d5450f8c151441151e4998b528a8b1f7c5a445438eee06343bd45419bd237ac4168b48843f087c5a5453f95d62d2229dcb470d4a145c29ac6b103fd02d65a7830b004a2d54213841f016a14d229ccad313be2b2a29ac07d03f914ce25384b316c914c63418b44849b2d340f481a70ada09e4126452f818203140f34527880610040f342f196b20bc45a8452596a624e460a893a8a2f2d1c352817d0d4114561a683048a2724d45a9451194362d52202c957080a2532287c6cf0da22d9a286ca6514c2297c53181ff0d921b2c5b345019f06299c7c244f192ee25ec0ff44e993622fd44d944b189622d62272cb59093e2f1424c405d80ba2d421afc35f0931138e5a5850b09fa0852270cde9045e37aa1fdc91707f5137e5388a6b16cd13365a6886b099910ee7e48fcb08762b645a944dd8e0e2d5a26cc77f17c21df226bc86b10a913564b9896d03fd13365a687230c86223c216403380662d3a193c32716a111464e78450899736746d944c995fe243c262c8d1097b255c5f589508237046c5a344bb969a1c8c42e44b5927a2d4a254ca95090d10ae579842a894b2d140c381830cf5093e1278b4c891f11d45b2411d968e09fc08e4451913e1142243c48716b105de0bb8442890f125c5e6849a8903125c5ac447b9f6608447da446d975e093a235cb4704f20472202c181080911a64688a5288cf3e0c7c28a7514ee07fa232c11d168d118e4e583d888c3225c44d8292822f2d1c5c381168133026430f8b4688bf3b64777445d9e8e083c7a4445b9faa116a21bc4371fbd116e21b8fdc88b3298452f8b6688af191433f44558e421c0c1f2445387922d92228cb1f1665113e3ab87670ea1113652c8b5688971a9c5f086a8885f10bc5a544498c7e17b2223c6eb03fd11163d686de88872bfc1ec83f5030a07fa220c651164626ba21fc7850efd10f63c2878916cd10ee7e4852d1f9510e64b78b66886f3f641098fda886b1c1c52944338f8a1f0c0fc443187522b02217cb010e0e201220ac911082910b642b8c1310b910ae57e8b6688331f043df81f8882310445a2409d8c9619f200cc0190139105e5a681ed07fd105648781f888271ddc6018778882319f45f7867a881f06240ff440d8e92300c3a3440b88462ef4212440583ba07fa112cde9044a37aa128c25116990e4e1c98b5287ff09345a643fd911e215a1fdc91503f10cae1958b50813302643108b4a84af2d3413f825685bf095c5a642d985be0b640f343f9811e180c5a943f78f121d3a1c3c2e7070d022e044808b15ae2d4a1fac94d03a6254a1f3cb4b160620121f2c2070f6a1b8c36f43e395ae2b0a1efcb4b02d6087a1eec8d112990f664aa8c1712a50f5e57f88f512990f46390837087872b3c57783b0877320843cf88aa876b2b5c56d837487632b246108ac4875327b44f781f8874b1ed460681f913da2b2a1cfcb4d0aca07d40d3824c873b1a045a2439b938e27245b343998a862c3c5a5438f92ba0e3a1cbc9bb136e2d9a1cac3490696079a1c9c35b12720e3e4b081fe871b1a145a2438785c2079a045c08b0fc1) (ReplayFast.packedGroup 6 0x30404481eb01050ee643880070771111639689e3040e1c0c3738444889324442f982050f6e186422445759656189a26dcb2b0b8911fe59486f687b72ca4304404d87b60132030c4db00c1012e26d804a88f715d423f417b8aea05ea11bc2370d7d09ce11b8d0504e6162c68e42cd846e0b342c48d06887711ec21d45958b2a10ea355c47b0d551c5e2ca86aa8e2b3dfc7c847139f023e3a388cf7f1f1d1c3e7ae8f6e8e1b3d747b6470b9e560c82384cf031e351be67828f188deb3c0c78c46f39db23bc2370ceb11d8d1b7e7598ec68dbb3acc76446db85f63a72147ce11051d1b66709828e8daf379c6fd46d59bce37f2363cdbb1ba11b166de8dd28017002c6d546c1801636a235fcd05059908de35f823719b51afe66b8cf085933f8c16442fd9fc20b2217acfe31fcd0b4e7f08fe68447088c6c942bb84463642005c22300163652124c2bb1af5088e35f82d305fa0bd411182491a891afe15d8d7e8d5b0aec6be42c99fca0b2221bcfd7086d10ee7e3843a8d573f1421d45c99f861722354cfc10b9111ee7ce847a8b2b3e6c23d458d9f2e16522c1cf950b050c8679c8320863b3cdc18e445d9e6a11742c68f4088bb11747a646a79e161a9677a86a39dc21a86767869d9d721a6e751859185223a3a17dce5f05f50be672e82f885e7396c179458f9cae0b5a148c2ff0b1e164472a82911cc916462c88e728b1f163c740428f9c4a0a3a167ce23059d169671082ce8587387c16145939c360afa17fc69905fe164c70c85a51c55164e2c98e388d33380c34bcded0d2b3764347cdc30d1736c4344cd9b05ef361c16ac2331ae90b3668d82728467162c11982f705aa34f468c82cc846708cc6b4458b9a06162666b8cec84e331ac138432f98d209c2164c32f059216247f842c985923fe2197c32f0b1616247f7458b85923fda23dc47b1f62162c7d3447b88f63eea2cac5951f5e162c7d2459588f63ee22c1c5831f5a162c7d1458388f63eda190c3210b1a3d12190c45d1ea10c7618e858d1e850c7622e8f4e862b0c542c68f3e862b11747a542fb85f60c541488e6c862b164473d42fb8b1e3a2217cc2f905f60a4473542fb8b2239e217cc58f1d0d0bce17982f9052239a217cc5911ced0bce2c78e8485af0b5c17982911ccd0bce2c88e7485af163c741428f851e0b5c2d28e3285af164c72042cf86420b3c2d28e30859f164c71f42c3863a0b0c2d28e2e8587164c71e42bf862a0afc2d28e2c857f164c71d42bb85760bec1118d4105e50aee1198d6c84e709cc17c82d7059e34fa139c2331ad509c6161858304e20afc13982bb0b2916de3798b488b3b16dc0218b4487df2d5c1f789e516a912867d484d31f55126e7988f2f09363cbc1de8f30893726fc5a943d593a62d1c1ea8b5080e32d645918b25169a126c25081a900e10556103819d02e205522bbcb4d032e09b22b9c7830ae510ae5a6888f0b39109e56a8b5515b62b5c21584268aa71e1c2bb4551840a02dc04b808286532b54194450f840a1542286c2010aa5114652f8a610a1e1432004c00908a11a1616e8b50851709e41454371840e0dc21e8c20707a10b1e1638b588cff2d1433f8be507191a0e5a487e917ce1f9a08bc1170235102e2058b5488ab27bc22a442d885a2d32340c80d169519f64048b4a8cf71f945a446718fc62d22336c7e9169119ae4058b4a8cb7201c5a54653800e22aa1bac37516a5193600088b68c9328745aa464194aa2d5a31fca5d16ad18f652b8b568c770014475463994a62d5a2bdca5b16ad085e10b857a81f303e45a246378cfa2d1231ac67b168918ce33f8b448c6321545a6462f841618f2316c93b16a518ae49b8b52856702641594179847605e204dc09901350a76000829c8c5324e45a945db8006176a107c20f13b9107e20f8b548c47081c0aa437386e62d4a1bbc37716a50de61bc8b5286f70dec5a943e1841e0f82310c20d0e3d187e102808281f703ec5a2430386062d3a307c20100610c061808b4e89cf109c5aa441d883a2d52211c42316a910862108b54884b10945aa42118422139a24cc49916b1127624e8b588c17126c5ac4607840e1b7a10cc2191695086e10d8b4a843b08745a5430b86162d3a184c309169d0c161828b4e8c0b12845ac4603943e2d52300ca2116a917be5118b54865b0cb45a845ed864a2d422f5c009166517a642d8b4c8bcf1f845a445e594322d5208ac115168d044e0898b4684a7094c5a6425584aa2d322f1c6a7168d178610285ec8bbf1aac5a345dd8d422d1a2ecc6a3168d171e42e8b4c8aff1a945a342d190a62d32130c0090afd010e0218b4e84470b441118d1f1a42345c68a81090b8e088c68f81091a2a345c69086b7168e34046828cef04c2334c06b8cd48b8f2d140948b4719fe34146778261058b334c3318cd48447171c1628d0119fe088c1628cff0bb2171c2eb826119e2335c161858304e20afc1398595057631a45be8c6a8bb30b1467f85c7168a33ac67785d704c1088e6748cef044609822ebccd3017e33522eacf0709aa3c222e9cb4d10aa301c42c42e985d20bbc0f345d18f420e3a2e7cd970f1636622e6c3ed03cd172e004855f0afd046608c8b4685371e0c14d454386d6150c3c381fe8b2b165463e42c5858a342221dc43b1f9d172621d8fcc8b8f0b14685427184e232a22c1c5831971))) (q (ReplayFast.packedGroup 6 0x246e2d18dbf1b9124665a381070b7a14ea489c5530b6a1e1c48948279056209c0ff410196921e8c40b810081272c045698092922b1d44489cbf90e95243e5ac84d103461202451c9bd1145241613e88970435240e5a78337007a0c221fcc3f9169120a65a485fd10521512480cb4b16021c1c34048f99a2e1adc68a48eb93be1d8c30048e98ada15c44d748bf8e7622fc0fc48e7969a068413b825482fb25840be895283072b4c0c184b511cb23040ff48e38b6621d43a448e1969a09e405d825285ab09c414682d50b9e132a46fc739075e26c246ecb4d04be065c16f48db860a2366199833516c916e62dc88d78b62040a469cb59096e064424e456f8e9a1e1c2b781fe91973a845a88ec31d8a231e2e18ea91d163a5232dc65b181216823d5c7ab169123165338b569187219c5a448bf96aa2b4c360c8bd0a21002e14686c1118636140e788bf0015230e15d800a839f073c6b944a196b23d4c1f78f54851b0a345a4432f89422d62138c2710b3a0cba40fc81f169d126e24d8b4e917f092411148b98cb2185c2f0418f969a02ec13f818e806b02ec0ca8034916f099443f85e6916b19742df81029167345c0948d1483ab07542bd48b187560e82457c6590cba07e22b7c8ad0ade10142f2403580ae00d2456c1d70396255a01ac0350c1d047e095811f0bb922ae2f181490bb922a65f18632914f1acc35a8b66914b2d4c14f88a38bfe144a450cbe5096922765a386af0c22178a44dcb49102a1bb42b0467b89622d520d5c5e7035619ea3f8cb4910ea1fc21dec89b077a2d3a44dc9c516a505a6061838b03f9054e0b481530c6907560ea86388d77146c28c46b98d761ae45b3489596b2065c2578498912709fc5a3409393be2b12041c097010502160498084901b2d3413b880c91231e0c0ff488b8f0a1dea441cb49102e17f411b4273969221c44098682846f2d243388bf70cf5042611b810904e5220656a8b4890ff1bbc5a4487d865e010c138486d9d2a3aa23cdcd970f3636620e7cd97039e3662432c20f16cd218e1c784bd07b2233c30981fe90c31bf42bd81b50efd21764b0861312a5152e7b28f7683072d245a981830bfa152a42dc8cf03fd20fe1208707107d201621b85c910091e566cb87951b3121666e08dc890af10bc5ab485582462d1a429c5f70a9513c678384f11e11060e0c581830c51061625a81850a25212e0f481eb03cd063e5a6825f031e09420a1cb49102a050a0c0c95703022532420c26304ba2d9241fc14b0efd20d640988348f3b2d2c40a879c907b09942ae8b4882872d2413286e90ac104f668b8d15027a050c0fe483b8c0e07e241cc1ad0ac120d640c8b6690633bfc78a482f928a18a2042c0850c3d20b678a8f26903f39441578e52901f2d3413f880d83420ffa15ec2bd053917660a781470bb1202e13c841690131d240a8874e847b08f40fe48078e2e163421b86a9100b0b4c22d82fc90071bbc3a34801902e07fa3ffc279168d1ff6390872503f11fee6e48dde8eb31d645ac47f78bee17823facb470c3a254c1fa840f0bc51fce2fe893e8fe31ba42f347e98be617823f3cb4d07fe2e8c12947e58376067c34047e38bbe2fac2bf47df96b2065c3eccb59095e13923ebcb470d5e184c2f147d18fa22d623eac6190bc11f4e5a285ff10ea18da3e8c1a109a212023e5cb4d04ba09bc12947c996a607fc1c785fd0c591f1e5a587070c3a2c2c2d047c590d61e5a296caed0a5a2d4a3ddc5e7030615823dccb450d5e17e41ce47af96aa1bbc54586008977219c25d42af853e0abc5a947a19372270422c479f969e12dc02083028f3b1bfc340479990ce1e5e391885e8f23134c305475b8a461d6a397c72f0e5a07e23c7c19303cd1e365a284510ec616d433f478196aa2d9c22c8a870c051cf6395872903f11cde39b873d0a211dde1828bbb06111dd654580248ee72d142fd86af07391dc637681fe8edf18040ec85108ed727844f181f88ed32d4c2fe867b031618a23b2c1a110ce1c9c2e3476394c629940ff44d783421c9c26b408f811e099e1338b448eb714b4561475989322e9c30245cd87d617323a9c2a105391d165a780390a7d0a96152829c82e30a8c0f3815b07e607c40b886228a7f2d3c15684c1060514b629f852d16a91d065a5816b045208621afc9df06be12b45aa473f806e068c30746578cae178239dc9e713d207e239ccb4f137e0ef45a941c7838a071c31c429f853e2d3a38fcb4d0e46219c2f4471d969a1cbc33382d08e370ce45a74719895a0b7424e46f79ec63dd218acf571e660c5235fcf0d1e3d0b5e16b8efc8d4f3b8c77e46a59dc63bda351cebb1da11a861488ea48d3b3a4475245939d223aaa2c7c5930b1d1a6e6f78e048d3337bc70546978b12376a34acdc51bb51a3e6e28de085ef0bdc6d9468b9aee363a119c2331b111a266bb8d888c4f16443538f208b230bfc3528f0e85ff0b5c3518ef885af0b5c3508ee485af0afc34e8ed2857f0afc34d8ebc857f0a442c88ea685230a4415f82d705fe3962148c2911d250afe30482bf0d323872304c5c50d2e381a2e2c58b0d2a37c22c5c5890d1e37722c4c5890d16371a2c4c2f70d1236d217bc2d505ee367a16ac23305aa362a144c20500260d5c1444233859a08cc6bc41a583422d340d2859a8063003c006820100ae0b640184083840a) (q (ReplayFast.packedGroup 6 0x12b439589e90cd2197c14f8b4713d61f540ac815d1692220443389c30f76158413381bb015e139c15682a903fa0d8c001803d03fe03ec0ee873909691f5627f8565169a2d3c4ac8b2713d2199433389eb16aa12b41408b5316ae0ea43ea8ad7169102be23b8b5703fa29d405749eb8f622d221dbc3b716c927a65a689e90f622d224f4cb4d0ba6219c5a4488195ae2202395c207169a252439549e78e7226ba4f2c9231ed1256628184ef00d627645a789e50aca2d3459389590cce199439d87d50f622d224acc565169a25643d88b4892b32d3459385d310ce2d223eac2070faa2d5a395c207169a256439543e187960f824bdc565169a2c9c328897b0ba615945a687b116912796569888093b315945a68b2713b21ec45a449e397720de24eec5fb03fd27665a68b450ca227642e949db89a21c624ecc8691691275e333866503f1275604c894c8e7b2d34333873c93872d240ae88670bcd264e4c98565169a2c9c4e1896b1691270e5a686670cca0ea45ab49938aca2d344e18667040e19940fc899316ae2bfc4da49d396062b3224fc4d316ae2bfc31f429f8cce081c33281f90ca22d1415789bb117a2d5414f815916a22d3c5aa84ad05ba0d3424f80b4939b099c1bb49c585ba2d42157c2af169d270e2b28b4d164e25ac5a449bb96a60dec5c1837691032d4c4dd82ad11022d524ddcb5307760dea39ec0ed01ba1cf45a648a5914a2d524dacb570c7e2ffc31e406b8aca2d34593806b12d62d224d6c051022d267e5aa8ad313be22924bdc86916910fe643485ff0c6d099e1fc82668e3b1c745a6473d90ce1cf431849638f622b5c56648a58c922fe42f748558f7a2c04566459b8f622d222cbc03d0a2b2d3c16e851480d701ac5a98565169a199c3328b5707522c9c2cb8b48853f0a7c1158b4e8b2f081c5a687b115ae1f520b3cad70bcd02be00181fe811f02bc059859680d7081c2b28b4d164e15542ad84ef09fe13e4282850300d6023c0b384d30926124445289490ca219a432f86670cca2d145a381f9169e21541dd859b12f62d3a2cdc86f0e76258c0e2899716a2131c5ab8aff12ae071c1c4823b127a166c07e496392c61932452c565169a2c9c4b58b4890df2d3c5aa82ad0169166e5a6862310de1c8c452807b16921ec42cd499d91a219324b1c8d116ad166e0fe80af01862d5c484896309cd125656a8acc82cf023c0358565169a2c9c27784ff0a0a166c24a816692b3219c5a448558ca219a442a897882cf2d240b38b4d10ce1ec4103872312d616541fe86690cce2d145a3895903fa0d8c4bc8b4e932723445ab48a5969a22942f487bd131f2d2c10e8b870431261602d8b4692b302bc061895909ce2d5c56a87d492cb2d34452871e82cf2d345a487b102ce188c484896493072d3c1dd879e8b372d344c18b49169a166c33382070cca1274036898515aa1cec3ea8b56930b0a045a749838f622d224bdc2af016a0abc45e837492f32d1401e83bb01f525de1dd89428b372d344b68b490f62166a4b6c727093925ae5a687b110ce174a047c565169a2c9c047496582b22d245aa8b570f62258e56a8974811f2d240478b55095a2d3a395cb4d157e0fec395863092ab0fec56648c392ca2d320b3cb4d02ce25945a5435d84fa1a02047cad5169a1ec44848977159a277c5ab406b80d6023c2b28b4d11862d3c2568b5512aa2d22035c35d011e15945a684ef09fe258c4bc8565169a2c9c27784ff09f214144618b4d12c60d74047858716aa107c0ae85e7154e2a8403588550ba501ae1ae896d011e161c20f8b5502ba19b40358b49000625aa4bcc8c30b0e2d5420f84e702b224ea38ec8890e3925de57f8b5692eb277c4b9caff15992156328865f10aa2d124b5cb4d0ba619a44b5496d969a1c8c1fe8b4700a22d424b5cb4d0e460ff45a6871f04fa22942328293104e02641ea83f492cb222438f49638f622d224acc0c309ce277c5ab49558f62161a022c293008a044a4a4c66707f502fe05f8663168d1f5657f841515991eae32c87d483df1eac0f78b4a9117221c44545358d5e14d21dacad5076a0ab45aa4943969e0ab4256830292832d3c153830a927b04940938b649277030c0fe4939895a2d543778a8b0e9124de4478798926b2a2c30582dd169d10c658084309267042416688b319fd229613e8889043922865a7830117860c221fec65f07f921f62f48bf50b8d201e5a98ad711491c2e5a988a10c5516565a686511646174a119c28d1b0a2d1443e8ceb0466173c265432f865e201a250c32f0b29126e24d870a862b128424d83148b070cbc2c1445d89361172356c28d0d59163e40f858e85230a3440f827105223aaa179c81f05e5171614682710b8a382a17cc81f05f11b6e40f86da85770a3415d4249851a0922111c28d04451a86138828d103e1a8234bc28d04e21a5a2c5c28d04e2162a17fc271103e0a3417f42bf84e20a3440f82bf1da124c6138828d0465182614682710c1124ae138828d0b8a381217bc28d04e20bda166c28d04e20b32084c28d04e204222c4c28d04e216246f046c780161b1a362c00b0d890b5e146881f04e20b5a38bc32f0e2d10ee197843a8d570cbc355458d865e1632387c4a10e1d1c36250870c863b126c18e432189363cb4190492989423d62491c4a11eb5247e0d381a903cd247624e8ba90c09) (ReplayFast.packedGroup 6 0x94c13e88569657019c5a488af08aa2d5a0bacb1316a2142c281834516a6028405280a700022cac55e8175165a1ed45a44b2d8cc62d3445781f9168e0504327812b168a2cb454c8a8b09ca18142cc8231062e0112596cb4511c22d2c4e98b4896570d145a98ad3121a25d45ab4b298c0a23540ea879b0ef92c6625c84ad0ade1e0c3a64b1781c203cc39086e50e0220ea58ac1f90dce2d22033cb471696025413c846b00ce086a589cb130f622d22589c90d068a2d4c5698b2312ea2d5a3accb5116b2140c05380a50eb20d145a98b4f095a2d543e88b57169a2bfc4ef8a5d169121565918854962308341a64b0f812a28c2582cad715f62b3214ac7b705292bf65a8832d170208d2402cf870b1a160c4024afb8f6a1edc0fc4aa18dd220543c18620900b10ec40243b787820eda382c7050c0d1ffe3ff87e68ee714b42918ac88d9f2d145508bdf0ee51b2636486cf08cd2bce5a383cf00ae183c07382928cfb206433e49239c2e21e470a42239246088c5788d8c8447088c6d24af19b2e36645d68d8495df3e0c0578f8495db2d2456a85e690771cec41d4aeb96921ec456b85ff0de221a42f34ae78bca2b96611851095c729945a987630d8717ec1c946bd8d7a1b0c0ff4ae191aa120256fc4d30af51cc65a688890e620b4256ecb4f095a0a8c181483d969a20f454a4adb81f60a223d9c7b3169129665a48ad710ea1ed452c4ad98b9e3682236cb4d08da09424dfcb53137e18a2405c80b16992afe5a58b010f521e744008680956b3e1c7bb8f65156328842d58f108873259c21c45c18f061bac3a7405d8b8201745a3470b91821c2a557c38f03fe233c4ab4aab831218d21d6c3ad16c92a865508b44954f225c1204aa18bf61abc29848e596aa2b4c3b188eb133e1bac4724a9f9212272c4d44a9d8b660e3236bcb4d049e2e4412a46d58dae1b546f48deb1bc6375c5da8dd495372d5456a85108ce32d2456a87ba82db19c40b6867c952b07b44704a5b8cc218c246dcb4719fe0b14084470f969e14cc46d418383062d4a386cb5508b22d9c56f86488937126c387432186421c3a179c3210e190b0e16182f285770aec6d249238446369a387c9230e1d189e4918f6a862b11747868f2485f70c5440f8271051a189a17cc2f9103e0bec74f4a5785f23a6a494c2f91d31117622e8928863b3ca418e4a4b81b2292a0dbc59d036d23562698b588c8f02fc3238b468cc702fc3318b4690f321e45a44661817e19845a3432596a22d5c52d8a57152a23541924a47820a291a50dc8cd143523ae4758b54917f22fc5aa486190c22d5a3b4c76916911eae47885f70f55297647e8a5c93a723d44e949db93b62d6243ec87d169924e625b893884cb097c132887f0e9d246608289189533097c132887f0e911ebe25687ae8e331c645ac473f85ce1cfa1b0c36116a90a260068288811f023c5a7450d8b7e14324bdc90b0f5502be23c80ae923b25ec5a647ad923a2d62394c7ad0dc61ca430347778eee2d3a424c1ef0e4e21241ff42b184ce0ac215cc2af05711a2e356868a952f26f432289ae951f2b1c546c57116b104665a38095023127c63d389f0950b09f413c865b8cb62d2a541c27916952a0657f8aca94ff2d1c08d8b91022929f656b8ac694f71e6c48a4a7991121cbc42f4a5d9646258a52cc6e30bcd295632888890f7a1f1232acb490bfe21d42c344e995fe0ec2065c9b109d2094432a80cb1689294e5ac838714a312b424c4a4f9e4e0c72523ca4716a9130e2618216949b035405d80bf069e2d12152c2a503cd292e06d81e6949316741814a478ec61bb432446e78dce181a521cb5714c6233c31e4a4183aa07fa51fc8d90615274e56b83f38f52274a1f8c3f107e6079a501cb491406179a51ecb4910f21bbc50188b693e317dc4f84a3b879e0e821a7c9bd069d035e06680d103cd02fe05f80d7168928e624d870c946b14045ab438b871616ac5a94a31968e04645c0846494473c44510c9291e46117250fc095169524be09686b7168d22465a2839d17be14c23cdc787112117466cb8d990f361742496c92d125e14420dac1b503fd0e2e783838b1e110086010801f1a2e345409e812d168a23e45a3482d905a0c7250ec46716ad0cf675a833d1d6d286e3b588bb0c990cee75b8eb506762d4219ec33d16a11afe35f83148d9b2d3439188890bd115ae2b58b27169904a609486cd168919ae3358bfd0cf914b62968b4894332d1c13c8118941f192c2f987a713e1280e6048544940302cc0fe49fd969637542d689fb9bbe37ca499cb4519d624ca451cad7114527e64518b5293ef13841128b6493eb1e0c37d877e846f2d2440a823687333f4c1cc8fd087cf2d2c30d87c107cd27ce483890b03f127c6485861b0bc127ae5aa8ad511d527a60d4800d05ce00dc39549d9806e0c0a4e1cb4d164607e4219866505a1168e6fc85a31baa377a4c9cb4915ae17f42a2497b84aa2e341ff497396ae277c4acc7630af5112e2258b4691032bfc29c47d581a2183a395c1e70a5e183a334c7250b66040a2b0c8fd137a26aa286c7250a190ff61fe8b4c891f3e0c7c2846f091d13fe6f488271bd5125e5a7830717720c1214fc3a912e505765a784ad0a29056639c89bd169e125c5a940fb816e02e40f3406b8aca2d3459384ef09fe140c035899313b225ec5a7895916aa)))) (q (q (ReplayFast.packedGroup 6 0x192c287410b969a26f44d78a4d0c96094c0fc827d021505f65a989bd16ae2bfc033810d0dfa0a6c4b98be109ce0aac53b84db0af623bc55b88ed136505d624c835f14a612e425b8b5515a605340b78b4502ea26f40fc87210e061b942bd82870f0e2b8a0b7cb4d16ae2bfc48e827d02821c843b381f90af60f9c532827902de16f45a34141923a09f45a68b5715fe21840b785bd028e2d1c0a08b4c82df2d5c57f885b10c60e3c5a3895304f218545a5410b8e061dfa07ecad71691012644886350cc603f200ccb5707aa23545ac8503002e00441ca890d068a2d4c05080a5014e05dc24287270b322d144de8441169a05cc1a28b53002e00441ca890d0eb20f5457f8b45137a11045a6816f0ae613f4285850301420294183830b0b3a05f4067859d16a62d144de8011002a000c3c380470efa0124025823b0e0e00641e3821501360f1408580d304a505f64318aaf00ce2d1c0be85fb154618d452680fc82ef23543ac8b590a16140c00b8011072a24341a28b53014a029c000801509320d7c52984b716aa2b4c0a68b4d02561c840fc8175123a09f42098707169609e45a388af0c3217720bacb53168a26f4325834f0bea2ae458d8b1f0bc21494448894708a2127a095cb4d15fe2d4c0b7891d168a26f4095416f8ae609f4120836b16961e1c13c8863168d0536591843312e9050654c86d68277248c5ab8aff07aa2d4446a8f710b863a843ac8d851f262d642858dad0a06005c0088395121a3b341cc834516a616ac7798edd1e3a028405280a7002a04ec1ea8b59002e00441ca890d068a2d4c05080a5090a16645a289bd0c9e26c409c87d3169104ee24c835f14a612e425b8b551ebe35cc56985010b9e1c9412482bb1b1a36e46d086c51b6e373c36a814d0e7226f41848b4519d63a3402181410e4a04ec2df813f13522d1c59186d7169a2e345a68b590932093c25c8a98828315cc0a0838f10b6218c4a9817d168e340430a817f1a2e175c1198dd71bd6372c6f18ddf0d2e37cc6fb86991c1e1b6416182cf0db6295c74a86e11d5a3aa422f8ec31d7e1bd476b8ed514723bac77387111dfe3bec78a8f11149e28844f28f651ef63ddc7c58804829b053409d8b16829b1c945a98ad316ae2bfc2b9812b168a05041c9817710b5050639280ff020e1e1c2d885430e9609f448e8b23106625d2095c57316a62b4c57f870b0882019c07f89130a8621e413e825481fb21e4129406796a60e4c2fd8aae80a727741c9404596a22d6427a834516a60284053804516a21d6428180a5014e2c4c5a6812b02e6050426e80531566215c5a44053814a140c3ac8b13169a04ac0538b5102e6050426e8053155a215c5a44053868a2d4c569890d12ea2d5a022cb55045612b4273804515ae2d22022c50316ae1d6405380a516b212b400a801714a61c9c27e850b00220e54486834516a60004022835310a605d40b780530c9607e422a8b4880a72d4c4de8b5700a626f45ab8aff0c0a2354393820b156e2c6c58f8b290af6075453b8a6d14e61e6c0ff877f0b7a16d40a4814d166a0f54033888505822192033cb4700ce02ec3e98b4880a70d3c14f850f0bea20ba022c503014e029430288d50e4e13f4285890d068a2d4c0508001168a0b445a28aff0a06029c052875909fa142c1a28b53014200045a486f108aa15842818b450c0a235439384fd0a162c545a380bb00ce014c1188045062e1662029cb450a06181446a8b15168e048457f820b121a03f457f85030c0a235410584fd0a16243455e87b10f522d2c4708b47139616fc594857304762abc083854304fa014a07ec28501fa08dc01d811b08ca0f5413e883f155d15860ba81f902de1eac2fb8b470176019c4f8861b13ae2a14596825285a32d3459188530cce166418b873116960b441a28b530eb22c52168cb4702422d3404a811504fa0b443d88b4886a70d145a9801700220e544de850316ae2bfc05380a516b212b430288d50eb20054529872709fa142c050864f165e2c542d98353156e2cd418b85990fa62d221a9cb470c9e26f42b08353027e2cc40338b3300892cd65ab820b1662019c022870704fa1dfc0ea879a966709f41204b31968e02ec3e98b48965f0d145a98aeb16991cc65a687bd0e61214e5a68b2308660a7c21580f30cca2d1c4e1873104fa2d2c04a821b169208b43788852965b21e42f34b1595fe082c27e850b121a272c2df8aa70ae62abc08387870a861df413e8b14965716fc5534b17827e26c2385cb5312ba1c2a42bc72504162d6427e850b0a061bbc5ab86550c0a235442b885b0b760dac594827d17fa2c5611d8053843a014c271485b92e61d8c37e885b0c7d215e3c3879b0ec6233c31f46558e4a12e425689eb0f0e16c43a644dd93be2d5a0a0c4fd0a160d145a9800102ea13740a0873a89bb05bc0a081f90e422c520bac00115f62d220b9cb59096e065c2724141828205cc4f88b4882e72d1c03380bb0caa2d120b7c23b16ae1c0c38381f9169605045a3809504f208520a0c7ab169104ae5898b4d068a2d4c569875909fa142c281890d014a029c000866302ea2ae45568ab7133204ac33186450c96193c0fc80670e021c8458a412b96562d643318b450aee2d3458b88af168e05bc1058b59028204ac09d817304162c643778b4882e71374594416f83f205bc0b988b711c2) (q (ReplayFast.packedGroup 6 0x1745a88b590a060294053800113be29745a68173008a1bbc030401f96aa12b430280cf11aa1e1c3be401d95fe006402e8b510eb22d6427e84f50a16140c486834516a6028405280a7000208340ba815f13be011409d804b16921bbc00e8707046a03fc030401d814e028427a8b5902ea0d145a9890d0a06142c5a8815f09fa006457f8045000204ec0258b490dde11545a6820d1696027c5a5834516a6004448685030a1613f43ac801915fe029c05280a109ea2d440af804500022d640ba813b00962d244ef8ad3003e0074106805d002a218c3c3836b04fa042c03a8221044e08a4271835300be026a085caff10c6041c22a817d04760b3a04fcb4711c2019c43c809912a6042c0fc8afb0bee2bb2030cb29097212b4120405f80be018404f413b93be2bfc52e8b48809701745a689cb168e27244ef8b5315a6083457f8b4908aa1bbc024813b1692272c5a3820d16a602644a2806713a61ea44cc804a8277034c3d48b4b11c221e40858951119e03f40ff85fd1052264c3148821072e2a1c1fb40fd8f0e03f2085c96112ba0e3c3cd80fd8b622452069cb5315a62b344cc89950096040c2d8838e80cf2d2c13c821b00ea0852025cb490dde2d4c5698acd1302265446b818280932d4c0fc8afb160a17dc4c089990a4a25142f04045803201743ac850b0a06029405387230e4e300c3928b4d09022b8448e817704fa272c3bc8b470e0e2a0a00ccb510eb22d6427e84f50a16140c00b8011072a24341a28b530142028c05280a700020064022817516ae2bfc4ef8049019e1c8c393872509722d342408ae1123a012c3838767169605dc13c85a88097247413e821d02de104a024cb5902ea2d4c5a8815f041a2bfc0248b5902ea277c57f821916a62b4c5a8815f041a1c1c42a8b4d009601dc5a486ef00ce277c5a989d3163e2c6c3d486ef0e0e2bfc5a88b5915be05045308a5f0852166419c8285046a090407f8a07165209cc0a4839705561e02033c7ad097212b410e824080972d4c5ac817515a6277c42a8b4d15fe2d440af820d0096019c46a814101a61c1c4ef80ff107e2ca45a488970b76115437787a910362d1c0fc883d02d9034e42d82350c2a20744e58b4701760a2c129887910fe264a033cad313be21545a6870715fe08345ac87ad097212b410e82410dde2d22025c9df16a62b4c5ac8b490dde08c41198b1b097212b43d7824114c2297c1cd88710f0a1d3a024cb4b009201d4110822704522d2422a86ef06a62d1c4e588af10c61e1c2de836b04fa227c10a809908c6112c4af814f0ea21d3443b8a87052d01265a58b5902ea277c57f8b5316a2057c1068b4908aa29740be8b4d0476290c02483d5139608745a380bb11c209e4168829280932d343778b4b13be2bfc56982cf168e238413c8879043602644a98961071e1e6c40489151516051c5944045803208345a88b5909ea142c281890d068a2d4c05080a3014a029c0008b4500ce0f544e585ed168e23545ab8aff009601140b98b4d0276277c52e8b48808b2d5c4e58b4716a62d144de8b5901fa2d4c5a289bd041a2d6425c84ad090a2d5456980d30b6a1e1c024814d008903f6085807d0455019e1a28b53168a26f44868019041a00045ab8aff01fa019c02483990c9607e422a8b4887332d142da89bd0fa62d221a9c9df15fe2d4c5a48a5d169a1bbc5698b5911c220f443c826315f6264c32a8605099e23642cc42d181ce03ac18142cf95fe2d6442e88630f3616f4594836b0efa1ebc4828a2f01320f5a155c2c1041d0a16139839a828323545a98ad313be21543838aff097208742428141025508765a6828484332d4c5ac817515a62d440af820d0b6e01ec0398b5715fe277c11984b9095a08643838855169a0a141204219843a263c10c827d168e02644e5885d16321764431428587aa272c2f68b4711aa121431c891d12962a145a442418e0e277c2a48aff15a608d407f87870ade051c2d8877d083228bc41d861b07ad08ce5a985990672181446a8b5913be2bfc5698b4908aa08c455c8b1b163e05f4383888304e6075456f8b2903fe11640a489b7138e08ca11bc5fd072508d61c78aaf0c2a0f62119c95b041d05f610e898f043209f45a38099139622bc0be423195fe2c144e9821d131e086413e8b470132272c32e817d9156218a0bacb55045612b403e415f96b205cc5a68b5715fe057c4ef8a5d1691057e5aa815f045504ee575822a80fb01f4273410b96ae2bfc1068b5315a6277c08588751691042e48986c310b5034e5a98b5515a61b0c472404b8a16140c4868345014e1c9402540cf8e4e1392025cb53168a26f400b8001002a1c8c390872703f2294c36b864b0bea2d5443c8525112218dc0a7838e80932d142da89bd0c9e1f4c5a4404596b2126436b84b910f21d2a00ccb510eb22d642858503002e00441ca890d068a2d4c05180a5014e000400a8045069a08d41958b5711aa0f5457f813b003205d45a88045069a028c0528b59046a028424285990eb2140c05380a516b2028c5a88045069a08d42428727065604ec00c83d511aa2d5c27e84f50a16005c0088395121a0d145a980a100022d144de8441169a05cc183830b0b3a033c07e817d00061e1c2de8149008e2d1c02583c7078a034c0858ab9046209f402485ff169108c641f877f16961c0c13c854f03f2) (ReplayFast.packedGroup 6 0x16622d2c699057d168e5e083008b232d3c26083008b1f23f453e456f96ae3f445868fd28ac33b2c4868ecc8a8f37942d145258e5e223c42f45218a4614b43ad8c27158d143e0dd88388a17206c1168b4a89fb2d4c47889bd0c51138e6d681ef1b5d136e5a58dd71bc6246a067c12b019d040e2bf866f020512ee01f8337092d102e3aa875d03a90fbe4f28f7a87c7043c083876314ea2d5425684da86ab1674181432f872e12d212cc3bb13b106665aa8a630bdd05f61dd84e282bb2d54156822a81d706643c74005800a2d22073c69b051d029e5a781fd007a0572002c90903a607645ab810f020e04440028afb119a19344da8b4f16b21d8c53a8b55095a029c5ab800515f6233448481d9020e26d43268111132a1012053cacb07d2006425a897f080900665aa82ad09f9001605f87a91bae1ec47008b4d1212074c1f181ef1b5a2d5c083811116a2001458d8b2515722d647c98fbd065e029c6c280e703a6076400c84ba81cf24cc35682231b1a36e456c86c51b6e373c36a8de304ee246c706828b05f20d540be8485119e2d1c4da8951080a238405d809907aa286407380eb04b22d3a1aacb5716aa298c46789b4865f00145928b1b0f6224240e983e303b22d1400c84ba84b30b744a1417d9d9a073475b81d31e12076476e83ef096a1f3c4c88e8d1bd636fc78e89291b921b7c6ef845f1be6382415f8e9502fa3b5c77586f904b23b9c76a8ebf1d423aa212cc1d31e123f4c087810716ae119c7b88f011e2a293c1908711065e3e2c7bd89e51ec2233c12c425d8f12229a00cc64f169e2d645ab8b51169a074c0878107022212144678b47136a2544202827914de1d8c53a8a6901320f544ca839b16aa21cc00c83eb07da035c12e811280332d645aa84ad02e6033c20580490b66006212ec05d0cd1006600c8750800b2d5c5a887a90f6224240e983e303de07640878005020e04445658b59169e121446789b512a210143b18a7501320f545aa83e9095a0d545a382dd169a159447080bb04ba098c50c812706c6039c07580670a7a14dc3874355968a12ec1aa84fd8a46139a27ac2ad0615138e01e830c89bb173448f849883b72d5453188a4839b07340ed89b489b7148c15683e909cd12ee5a985ff07dd12e66f482291bd5096653189b483bb09e40cb825f0176159412c41d383a607744da44b183de304c5a68571014d12165ab88cf136a077425e445d92a230744a74459813e182a166c1f913e61932162c0bf059a24ca05fccd319aa0b1405f8b46814b372c6ef80a483b3072c0ec89b483df07bc3d98b4c888324a47564419927a045a1fbce01109e37fa1f7cb530a8e306c31542cd859a042447c8d0087c72d2c3d48b48878f2d641f485650fbd0f165ac84ad07d21eb21d6c197074712dc3054399889a305c2bd435d9696225c3e34355855e0ab4167435387460eb21a2cb4d0f62174a196c2bf1be63822110c22115810bee3c98652851b26f414642cf91462d4a161c15b083d01961ba806506f50a362ff893e84e3248c22e828d103e09c42c88f24857f248c16142ab92460bea147c9230b1d0a2e49185a4850b248c36c427792460a3a120c9230d4108ce49182be84632d4c56b851284433034565421d969217fc52c4219969a09dc1ff41b58a42085a015cb4d0aca029a014c029005608520d7cad711ea2b120c1c4d1090d05f675788ca82ef23f41f1416f96462424560416d8c8621a442f415f9bee168c2d6885882830944236835c827712c44ff841f02570fbc5ac410b904e2d22069cb59096e065c24c40a7969a239c5c6880c814b37d46df86948147027c25685e4814320240da874e813f12e45a7409b96ae18e4611864080c31e8c5a6888911862fd425d405f912e1c1c40840539f063e1453b8aee80972b4c4ba4017802e2d3a024c6f1169101165a485f70f6e179a00ec05316a5005e00b8b4880331e143c4839a802f0d145a98017003a2d144de801900ba2d443ac8b5909ea140c48680a1014a029c00a8ad7008a0d145a9890d014e140c56b801d168a26f42ff862912c20d6c00c805d16a22d64052800116ae2bfc4ef8a5d169a05cc43a879b0dde115402587270e4a1204024817680972d5c4ef8aff050e244c545835510b501165aa822b095a294c30280cf16ae23543788b530bfe06bc43a85730aa60e4a00ec01d16ad007e59187b1126d007600c805d16a21d645ac8503068a2d4c05280a7003a0414086801f0c0a033c46a8572803f12e425688e4803b00645a88503014202940538061008a00740538503068a2d2457f801900ba2d445ac890d0142029400087a9003e012c2568b5513be011422a80d3009100765a580a70a060d145a4801d003201745a88759002e00441ca80a101460294000805f0c0a0c6c2cc406196b212dc302831b0b31017e22a850316a6142c56b8aff16b212b45aa89df14ba2d340308b5314ba2d345ac84ad16aa140c2858b51121a0f544e58049168e215c13c834d00be2472030c0610a062d4c2858ad716b212b45aa89df0f5e2bfc52e86ef16a2243432a885701fe21741a68405168e2bf45178485025501860fc8afb0bee1eac45b88e1168d017e242832c8097181418d8598803f1d643838aff003201745a88b590a0624341a28b53014a029c11a801f068a2d4c4868aff046a03fc3ac87070032))) (q (q (ReplayFast.packedGroup 6 0x277c4c9468187d21f622d0cb4b16ae1c1c41f81d58b42075434047e5969a07dc06687e683eb15dc0fa81f70fc9264e5a58b5716021c1c2178901107e07560bf81d491332fd42f447e596b20e1c06945eb9b9227f22bdc9c9161222642f542f58f5206ba0eac57b03aa1f940ff42c985ea0b2245bc38b0d7d04d609a8d168b4b169445b82be931f04fc0a28aa68b8b04142e249859e220c7205ec0bd14751de651b87789303295c756495b9e260c722a8c1f30aa11fce4b087f2929f1e8c08a8682929722f44ce4947907e1cbe468872e836306c41c749458e0e075217ec2e301b2036c29380d285a70b4c17e4941969a1ec44348594927f1bf43204937968e2d5c2db89cb056a17143eb87628dff2d1c4e586fe9267345c35e8d1492631854317492f85b628ea495c1090d11248e76185ee92373bcc3524919812e187a08bc317022d23167808f14840f081c4eb42ed81ae14bc5a382711689031e06382ed15e51b6e009801515b50be607680f514350046008800f13d10a1614282f884ef09dc17c4697850a1b6a21bc2770db50bd621b82f485a710dc16945d98bb21a5a42bc5d91dd917be2ec8eea85770aec2f74223844617ba145ce0f051517b66d185ec8ed30d6c3b444dd89ba2d620a6c909029919fe33f8b448f8f1ec43e347558cc61d5225dc4bb169d096612c8b4e83bb07b40ee43ad875a2d62193cb5107aa272c4c28326803f197c00f4473952a2d321ccc10d148d02e647f8856806302e401842b587322d5a030c061169906de02481b6832b012415a41618092058201cc19500710a3e462828e88e311c42398362883b10745aa4123968e048c4d6490d8b7a15fa361c6c31f092416028813305251fde30d87f68a9f2d5c1cc863f161a153a329c653051d23be239847103f91cfe39f8f8291db29b47c24095968e24bc04a482d9be61692187cf011059029618780a491b73bcc77d46c781320f622e2cb47020e1b1a15fc5c5057d0fe61fc8b44913b1d8c31f46ff968e18745ab8b0b113a178c4558763073218fc37f88cf0a69235e000832b8c96193c0fc42b796a20d340fe82b706552356309862e8bbf2d1c29a85df0a751a3e44f86de8997132c34747f1821a1fc2466cae90519232e5a6827903da1f9a462cdbf0ca5230e57d81ae89bf1acc29a86b50dfa137c1cc465b96962c2c30e88970e0e196a311cec10c450c3e45b8df285f7221417d418f91b60b140c78ce8827b345c0998d14826f345c68a830f027900e60688038826b345409a8136916f16b46eb45799f063e14233847908ee15e22c8c03f0b211bce6f48deb04521bca3b8c7710a9108b66f48deb09fe08b411485a6914737a46f5822d04520d3243fc6271ef5108e2ce8636883b108c5e7841c90f73a345a78b511d42170c402487194d6229a0a7c14f0c6d02be53b80ae84db2d34297826c90cb383414548619b4217b2180c3010605217e198894090af17dc42b485b9d7e188a187c20d0d790c06187830090b30a5c3b148578f4e22e239fc73f1f091bb637f8a650dda205431048538996372a41eca131422144a2e4c4cb0d29116e2e4845a90733a5c75448339d7e188c773481b907e206a417ce09057d20a62658dcb1bbd207e5a7803f066e0c1a09bc13716c9207640e8b4e86a72d3c16d8352903b0c2c5bf83088c131824147481b90c2290239fc47708f207f234ccf83118a3e1202ac05501721cfa018c0370061090612082330d3220362e18e8a900b1a7434c4801828e1df23d2c7a50f4e07e23f8c0ff071e184c231458596922ba42c2450b9bd2142c6f5477b97fa1dea3c9cb57119e1e4a3e3cb4d03de1ea454183fe82af055c31a4769969221d43f8876903fd1b365a687bd0d991ece13c80d507fd102e205879a8cff16d4358867e8c0f1c043034543853607fc2de85428f2729d4320478f919e12f23aec7830dd21d423adcb570dfa29dc1cc47598dde280a3a5c7870b6a1d2a31dca750c751d56328864510162d1a378cd850de1053e0a7839c8e6326f431b46f18caa1bc2379c50b03f9012e47a804a8de3173c26546df93a217aa36ccb55020a043437688ea83332d544608198803b1c2c00e46c78a6a24642de85df97d6177a0d6c1ad07391aee43d887316cd096e12d8b4c809f14dc35d40338066013a12dc25b04de0952362c2410d3105260a486348d8729b45398b668d5322f44fc46a394ea07fa350c6a908b51a6e4de88f109c5158628d851f16c9138e32289cb136109c647889cb152d02fe2b084e3017e09c2155c561017e138c15542d589c602fc16a46998ac21a8a148c4e3017e248c14845c5817e138c2e246978ac21bca22fc56108bd090605f84e3048119a605f84e30d2d162e05f84e30b150bfe2b084e3017e248c17f4655817e24c2304c0bf09c61822329c0bf09c624aa17bc0bf09c60bda084c0bf0211132e27184ca8b13138c05f85888adf138c363400b89c6002c6dd8dd285af158427180bf12460b5a21bc56f086d116e2b7845a8c47158476a45ef89c636e22f6c4e31b6d17662b08ed6809f013c30741178636045a2ebcb570dfa06ec1cc45b796ae1bf4532839886a70d4c51f4115902a200201cc0390061025604a8114835b0ef4181415b82b6188a0cdcb570dfa066c22681ad0a89066e0cd81bb089908ce2718561017e3a8411945a9855e) (ReplayFast.packedGroup 6 0x8de031823687fb134416e88d2859f2d4c47e82ce87eb2d5425782c385862d521efc7b110ce161a05ac06501690df656a8377921225d2197c2c1065d0d3e3dd850f03fd034e5ac856501a50c9e5a989e306ed08de5a9806913c608da0afcdc909b637940af403b807601641bb4311969221d43ac4275968a17fc4de839c846f01a4031837683a30ab41be41c98aca2a3a052c2c50d5a36344308dcb0b1202945a441bf875602f20cec58b0b4906466eb8652824b1b0c7c140e582560fa456240b181321a7c0894081969e0e9c4a1407f95fe05ba03cc977169d01de58086111021012e02582dd169d012e0258b4916462d5c47a814c8097012c5a487b080c321ec352404b80960fa45918077164606445a38b4910ce018433080bb0ba50186030804b07d2134438c8b4e80ef2d1419389db169d0186268804b169e12b41f4806100ee13b4302407781ca01840c88b4f0102012c2568599066e0cc43938b4910ce02c413e83e902ea06fc0ce801680c32d24433804b07d22c8c2688b4f095a25b403089b30c0901865a78081009612b42cc8337066213441f4896d044e2d24433819101ca2c8c03b8b4f0102012c256859906660cc426883e912da089c5a4886703222d1c02d80e5016209f403c81a106660cdc1988b4707d20f4c188829d033a06fc0ba851b0a3e09d404b8061169501e6149812506c605d42b0855b0c0901de251855b0aca17a413e807906662d1c02d856103920d3403b81d100fe10720e4c12100c22d2a03ccb4700b6134403c81fd024201845a541bf968e0d8c0fe8091146101e603b842100f201fe03981c880fb01f420f407780fe01dc0e441a587521c120c8c04b07d22c8c32f8b49034a276c5a74171879a14f42e540e58e46012c1f484d101ca1c645a740e5869e15945a48b2311de2d144338ae90dde012c0408191091a05c44ff8a050e9223c42ce859f169e0c0c1dd80e5096906361fa811482e30d3c246819116462d244338565136e23bc5a2887d04fa18c44d986ef01022d3c2cc83310d0606340b88b4b037e067400089d70eda1ca20c6c8f1169e2ba4377886710121d243a7859d0b3e0c0c1dd83df117a23044eb8729031a08dc0ff43df95d228943f984b512ba02821a7cb4f09a2012c1f484ad0c090c9e32884d680972d245aa8b230f62012c5ab4283901205aa0edcb551182076a139c535112108be22f86f4845317d44484227894e0cd42cc4211875e0e5405e41f391561fd20f8c8670dde1d3a0e0cb550dd629942a441b193c2252a0d1c38f0f1e07fa0bbc6e9129d05ae5aa87630c02066422341558f622c8c0bb414d8f62049e56b89c881c72d1c04a89b08103020447a8b5715fe2c8c5a487b114f902de47a88808103020416e8b4e81472b9405140b1834222643b24081969202041f48b5716aa2c8c3d8804a81031c8c0d185650ac62d2443382af09a202c45a782ad17760a8c154812701c605340f787a301022d24593886707f902065a38055016e02043778b4b168e0a0c5a4841b15d205540f380fb037e025c2a28a3104ce0d8c2a8816b09ee0852040cb4b168e0a0c15482a3177602040e0414d8aca2c9c5a48867136621f44db827d029a06c40e081bf0d062854040414d8aca2d240308b4a81c72d240d180b1169e053407187b0824f23c45938867168a17fc4de865111de09c41ce862d085a0d3c31b87a3168e257413e83d5064e16d45a5805b024e1f2205bcb47016e06744ed41c1833a276a0b8ca89150e09ca093c0951621038e15482a3177615945938b4910ce26cc43e89b704fa2d1c02a81b101c60124377808103e2079a071cb4700aa09f415482a30d0606fc0ce8171038102065a381210aaa156c04b81f314620494093836301c605ac040855083831d7c3a741bf968e025c0f98a3106c608a41ef41b180c22d220a6c1a30aca2d240308b4a81cb1a0c3a78809036102c60d1856311e215945938b4910ce0abc5aa8ae9084a2a2454380e516aa0abc0d18b4f084a13445a48a8b093a1ec45a4856516aa1bbc5448a8704e613ac5a38b4b05062a2c5748555164e156c43384d113661cf431886830b0a048413380b10002275c07b8b5516ae0532058c19d012e07cc2a88a3109ee1d0410a821b06c60d340df822f01620842072cb450bfe0a344de8651073a257c216834f03820e6a071cb4b01ca038c3878515044e0f7a108c211127913ae5938867136e1ec2139c8f11692219c3d1827310fa1a0c44687ef10321fb4160839b12a510965a48b550dde2ba42f2851118462d5a0d1c4d103462d3c5dd8604810308541ef84eb010201ec21241f183e205520d1cb49055e13445aa80ad15d21bbc2f2851118462d5a0cec1a3033909d65a3893d16ca09d4518458d9f2616323c6c78d08a217ec44849f196aa1bac53286028b7316e40fc49e98c32253242cca5f14c221621d1c191074527766e489fb105d276634585cf10c1274e1d4899c82432d1c0908b0e815b2a2c30240a9815202b457e490f89a2243c0ce848091db23b47c1419d833a079a4e8c3e90c0927265638c27158526de3188bf30bd126ce1258a5a91df21a43288630826b37cc14541339a2e3454099802111de04d2226c63f180211324d8c13303f9163e591858e89a7134c5ac49ad9d8617624cac0e70b5a2d22334cb490cd216b4073499396ae)) (q (ReplayFast.packedGroup 6 0x16dc17640298052103c3b140298806100406b8b4713962d5c09580230496091c122823f0cc208e4226863f1696159c5838af50a9e00a4293820113e607e44d780cb108e2c740e185e30d661ad406d440f911e1712176c5bf0bbd036e5aa86ef0f01036609580db01b22d5c03f852716b105663f18b46805b2d645a782dd16a1009e2078f088047162409586610046030401680d9004e03345a28b47164624244e58271135e2d4c0ac859b0ab5008e2c4802301b617345ac40238b120bb44848b230b1219844e58a9f135e0bc439c802316b10bb65a380d10b9a2d62011c3eb07da1734176802312862d4a2c4cb4f0e522d4416e8b588ab714b4291855a877b12b426884a2860f0c2c1de8306835b16240d64307860e16742cc86328e830ea42f047298496091c38e8b4e856f17cc4bd4095812a0ada38fc6af12c2235215fcdbf0b9e0afa38eca5116b110a62918281055a299c21444818e4e120225dcb4f096e0b7425d4719928a2d5a303c7fd0c0d1c1615782ad16aa1d8c4ef86488dd701fc5ab45e596aa250c5a784ad006e02342f2418385ba060a361c50b0d851b964ef8b568db72d6417186cd96b212b44e840a388ca028a361c5ad09fe2d2c00184b903f917c61ac83a70be11ade3c386838b761df232bc6190886195a33dc5bd0f0e0daa0b8c27b099e05c2335ca77127d194e5ac82e90901107e30e8b0b083d184648485e0889b11345ab447188e224f22f5c1ed169236fc2f5421784c6085a306c5d5000608f2128c27d111209422d0c3a900fd02465a58b0b0b41021e04380910c3d04065a485f90201056e0f385cd02b5040e2df81028beb0e9c4f344f589ea07fa2f8c0d5147517962e6886e8837106c5aa45e195fe2a046068ac0805f022401783b587760ed22e9ca2112363c4a2e5c12b13be1f7c5aa45a5892a2d522cfc663109a0b7a193c2c1081e0c9a2cac6c9024916461a081be81032d3c17180808b1316741c64585969e0b9c3a2456b8be218342f04567961a2d5a276c9bf055e0c0a1aacb4f05ba0d52197c87910d2093a15dc2bb1b2e088c1248d7317563662023c59d008d0bde1978b52833b06745a4421185b60842071c6b701c50afe05282be835b06b45a241a589da2d32052c2f70149038607081a480f70bdc03d4563921e2d6207ac0f513a50bf65ca82fc891b12345aa422785ba089a1d1c3a316b1158647b87f685db292c176455b9592307c56144918cd62d2a1a3c3470921022e396808a8167245c05943fd87fa2d62058c27d016108f611e8f068aab245c3f44511855e08c201fcb4f007e1442012c4ad00490c7618e8f111e2616ac76f86a4896b21ac25a455196b212b426e454993be2a02212c3810849146e5a486ef15f621d45764515915a07fa288c3370eed143e10685d48a1328bc4a645058f1a2d1227ccaff12ad13de095852715f62b0a11ecf09071608f227ac6eb11d5028625780a089df2d2437787a910f2159c404811487572d4c1d5808906e913b613c884b07fd13ae25b849689af21ac3918912896b1c8c2e044af96aa1bbc56a876e893b1ec424acad51589124e5a6826b01ae203a248c0890aa112363778ad50c01122e5a784ad09e9120e5938b4c88d30b745a843d18dca0f42232ca8b0cf5111e5ac809f093110b63938498883b1004201850904d9103e4b4897116cd0f7e5a783370b210dc643a875c81f7134c1e240b38f8222e2054c1ef03da0ec2047c7a916020ec2031c565169a018c3d88b4880c715ac5a48565169a25ac332873d12122d5c1d4829f15ae2d4c0318b4e81171f0c1b8407b814a20ba039cb4910ce059a035c9d508c901a67898a2080c7018c02484ef02ba1bbc5a44063969e01a4559806309de2d240ae856b06fa2d5a034c4ef00c605744848565169a15ac5a487b10929018e2b28b4d16921ec443380630b2a2d12031c565169a2d2443387b10b2a018c039856b17aa13bc281841d169215945a687b100f6023c03481fd06c602cc03580fb10ce2d3c1dd8979085a099c04583df070e21ba034c48d1376030c5ab837d09ce122c054406389de140c20e807b081e01a40318327169d103e2b28b4909f214142b58b4d10ce1b3450f849c811f15ac2b2844716922d3423486510cc62d140478b51169a1ec42078b4b024209f438f408f8aca2d342348651168a198c2418491092601ec039856b083a02cc28184ef0a0a01ac04781fd0066079c36d80971696103a24ecb4d10ce1ec4366871f04fa086a047c48d011e26ea246c2a7169d11a62b28b4d1692219c3d8856b0ba5111e5a6801f169110b65a4809f095a2a6c5aa82af0b0e099c1ba407b969215945a6801f168d01ce27c80730aca2d24282856b00f62d343d8896488572d541568174881f2c0c5a687bd09a62d5c391870708d2103a212c3890a6510865438746883f272c1ee441d8aca2d3420e87b1169110762b28b4d16a210744338b48883b15ac5ea8565083a2d145a68723085626cc43e827d0d9a2d2c090890909de2d3c1dd82dd083e2bfc5ab441f959a2b4c20f416782ce2d2220fcb55095a21ba20ecb4d10d61652059c0b3000215942b58b5715522d34391837113ae25ac5a4440f969a181c38e8889138502ce4848565169a15ac0598acd15fe2d5a059c7b1169102ae0a7840e815302a44dd80b301562bf220dc6ef1535) (ReplayFast.packedGroup 6 0x194439186670cca0ea44848b2301162d641f4806302b62bfc103822b01ee0004468899d136a265c4c581c7169e067c27c894d080a0acc3c3862507b611fc03987b1106e2aa4158851300f206dc2144073969e0a7c5058175032a01b40f383b516a6249c039422b83f211545a4420796b20fa45a8806309c906561948b4882eb0124194819482372d64031811b09a61b345a7411b81162bfc332866707521c640ad8b5916a205a433383a907d2018c08d817508aa2d220bac66713ae0b34178856313ad05a633382f105d203d4103411b8e0e1c8c3cd88890efe134c5ac80630d9a2d3a045c6650cce0ea44848b23055e2d1c5ac83e916a2018c0ad8aff0cc22d3c25682dd0b320cdc19882b907aa169c14f845702d2285c115817500920d8c0458b47000223444a880990236015c18d81e700da128a045c08b13ad0ae65a88b4f055e2d6416e84ad0b320cc419b87231212199c3328b2302b62bfc15c81690f622d2215ccaff121222b45a786650cce0ea459182af07d213e41ec88d113ae10cc14f8457142e0ae41158175119201240fe857501c2082c15945a78f622d220b4cb4f095a0ea415783e9053e115c4908a1716a60eec5a98b4f02ea00642f2816906e501ae14983d500d5115e296877308ae2d4a0c8c99503210ed65a782ad04b1071e17889d7038e2d3c26986cc82b7056c5a988f516462bfc10286670752258c5a4415b840a199c1d489090cbe2d1c1a38b4b10aa0224006801306ae2d241da8b4e8043008409e85a70b0103ae075815a829b018c593814c8e032bec3d54121968e02ec13c8120898b2d1c05d8122882b23cc26240f581ee105407a45e9808601043a443ad96aa2ba41d645c78bd22fd42e3423184ce02241188b488dff25645ab446b968e02ec1b1846a8d3b198c32883fe8c0f07e437186068c471ea447a80928987188c750869c817b0ebc05e4269878209a426145638002158a378cb5311ea201a121cb471396090a24ecaff0939063e11182bb04921ab46c2818f1ae51b9e2e687d887f32d1432883f88b1f0554613858e8dbf28bc3bc4531915214c236ec87910ce094a360c3cf01aa0d041d046b585a615c416443e58e020f92344c09f095a12dc5aa88751005042e088810a8abb2d2443a855c8d0f212c48c46799d422d4410186e1101a24a2337c88f16422c1c54986de8caf2d34162818f19d219e447443fb87f610c2329c5bd0bb518fe58087188c67065c23646039b0a173c2bf45fb82be21920a2c139028a1d322f5cb5902da2f541fe456b922e15aa287c6f10d29116622c8b58859b2344166423d8a1e08f2013c0271e0d178e6eb8dde84071b747508eac8227080c10481128bbf2d6426886528bbb0b14344459b8542260a2c4cb4d1c0217ac417457f9b1a2182203cf830a02101c5aa4229968a26f432582288acf04241628d010c8a33aa14ec2e10539156e26984808a9f22243cb45178112187a25ac17f030e112a22bcaff11ea2b32226c19701aa1f1c5a444458e622d12207cb450a6a115a137c26f04f62d921e8cae716a90eb65aa89e10d810be626983ac804b00945a742ed8f0e176a163cde31bed0ade443889f16cd092e37d8aa084872d1c44b8242848f149c3e84245969e0304297838705421e7a11fc9bd0bfe1a1a11cc3bb16a61ce447e89ae82db2d6426882dd074504fe16e83ac81b72d1c3b18859121900a615781ac8047008c5ac80290496091c5a782c709a22d42011cb4f1646036c5a2866100461f143d88b4880472d5c0118b5510860df45a440db849600a43308247058e134c06d8023019202ec5a389cb1212223c3918b5516ae277c57f867b02da2d5c57f8b5513be2d1c4e58909153e223c09f8517090a07fa0b6c16d11a2101431f416d9212272c21983d10cae07e2080c8690201052e0ff81150c2a204206dc0290496091c06d82c7169d036e5a880db168a02ec5a3802904962d645e284d30fa21c8c5ab888f0535040e48589e881b72d645a8802900462d541258247169e139404f84b7096900a60148b4881b33c1c1c08f08819717ec38f402980521ec2016c4d1126900a60148b45018a03045ac852700fd00a609580230496091c122823f0cc221a401680d916b201fc201840101ae2d1c15b802910a2032c483852481972d1c15b872d10a22d1c4e589a9028a2d3c42287d716ae2d644348b5503f223440e180cb168e272c3eb8b5709a61bfc5a585c5126e1d8c3b3854f0bb9032e30583ad013e1bbc4f8860314c61d8c2ef85b502961d1a014cb5900fe100c20080d7168e0adc01688690256008c5aa824b048e1984065802316aa2d5c2228029169e2d64201840101ae2d1c15b89cb01b200b4434802316aa092c123866101b6100c20080d7111e2d1a06dc16d130e262406d8b4713961f5c5ab812b09a617142db81ff168e19144e584e305f2040c0fc40db8c160eb404f89390cde1bbc2bf87570e9d032e37380db108e032c269893681972d1c4e587d716ae2d645aa860b013e08e40658b4e847307e45a783ad127216d437787630c0622ec14c81fe81b7223c0b640cb96b2182c2d9893880ff04ac03f8b5680532d64201840101ae2d1c15b8b5701b200a45ab8023088a2d52014cbff16b208ec20184010a5e21a433080d7168e1ee45ab812b00462d540148b4716ae234446781f9111e))))) (q (q (q (ReplayFast.packedGroup 6 0x79435c83b8839f073c2bf405980b20dca08ecefb0aea20ca02cc0591462047413e82c68e8f1c547b847459eca1d1205fc2ff1e2602fa18acf1106291bde37b8f888c4f189c7be471393ca1c4a3a2c9e51ef91cc67808f168e133bfc38446d59dfe3c5a226c44d0da9002e00586d48e2f3ef438b46ab9f7a1aaa350cfbd0d410b3616681f8848f2ecc12340a3895a028a033c0671695064e1f481928aab192c2aa45c78f662d3221ac43516ad0036066800c877f15641df417782ee2d22163c5c7169903ce3db82c681c303cc070472d8e4e1e42340c68116a1020e1a1808281632d2c58580b08e5310e4498471f88be1be232fc4c10cbd19f65a58af70cf91c3621c83d88caf19845ab45958c3625321fccb45137a0fe2295c5950d96195a050c0a10f5d04263668108895720244f543bf895614ac1df821680ef045403b46ed87561732375ce8d10d906665aa8ae903321d8c3b846e7827a1b4611686cd9a2e1b4c68a417790ce041408881768d2b167424b410b9bd6042c6f4449d93be1272170c0ad05c22d3a123cb5903ee091a058c6950162037a364c2af0e191b0637681fe8a3314dc28c46ad95fe06ba351c4c31dcd15be6c6856e8d2b2d2c585879c8723375c1c8468b87d21c72172cb4f05b60cdc172468796aa2ba445e88a48cc31ec4591837c8c63216c289404d8cc2008c3184047809a011a1bacb53077602241ba4681930214c22fdcf0707123c222c1c5cf0b15116e6eb845a86f73a542c1406596a62d3c156837b091600940328a008723214c1c844cb90a6132a2c2cb57030222722c1c4ef0bf5116e6df87fb0b9e162a1facb55169e0ab42c283f487bf116c7c9858286f72d4c156852306f50dd65a982ad0a460dd2084cd01021236fc6e48ddf16922d1c15f882d027a08b2033c1ed00cd0bc640f82f107bd13ae2758b4e8ceb23d456645e3969236fc3d48dc90bc519ae6f587cd1691199e1a083a7125d004e0d48013169a2d5c5a48867068a06a45a68b22868b0d145a646578d92287436881248a63248c46385308723377c2c540138352080439383910cae004c5ab412387aa048a32fc2ad0619195e0d48b4d0f622d221c8c1a9169a219c5a4419382561baa009cb4d164616843328630801f2d64009800f03260f6a039c07313910bc61788739072226aa251ce95094504060808b48833b0fa40ce4129968a04a42fc86348c67173c14745939d2e164a312c1a11699181e1a3891e886b2c0421a42df969a0b7c5d482528aeb2d3c2e18b5085cb0ebc2ba4259855a0b9412c45fb8a623a847544423969e12b424584970e72108a1fac1e70b9a0fd22f7c01f168d05a65a7833102d117b626987ac8bcb16d42084153968a07fc3cd85b502a61b4c2ed424f90f2219c12745d984fa223c1ff45a780921bbc5aa852302b9167e154881c85672d5c32082b30d450b1616288610bda2bc42ee458b9b7e2d24196847f0b5a375c2e4434580e60d1229ec5370a7a23622bac03d0eed15be43081cf021115ae5168a330efd159e3c38801122911761c7845c88af115c26d45638bba1722188cb490bfe2ba41884561803201f449d4109821221842f68af11255153e0ad860282eb15bc0ba41b7889a115c36a84db036d14c676285ee8a273b1442b44f99d8a1762101ca57040513be52b8eae899b24a410144a392523aba145cdf5051511fe6fa882e85770aec6e7400b8576002a111c2231b99115e1118dce889b088c00542d585aa1a52162c2c50d1510ce16286ac821304243454429813e134c30243fd90362d5a051c0a316a902460488b56801b003434343e58f4a181a1edc6e716b10ef62b486c0833b0b741de40a5814a06721dacb2314a90ca639083e4817b0b6c05e42fd8d022d62173c56d089904fe09f8b58858f19642b542b990be2d3a11cc3af0471060e0c18b58856719ac5ab42b183de167a070c7bf01c103d617e8b5881db03b407a403381a20b9c0d48032853f14c45a241039396040a113c227169d06c647981b084ef1e9c2b0410b820a042a12bc08f16ad08ae4ef808e840f36342e7886080ff3a3403f41758daa05d20e3c25f0c6506de432827682eb17ec13b415b82121ab203fc07f1bfe10dc0ba82230d5a04241628d0119d6133203fc15b00fe0924111800b169236fc6e686d50d2e057c4ec81091a02007a0cfcb4b1baa16b416341958c3a2c2c02f41919646063e43387a30a9e11544a48b230f7a2c044eb807313da2b020b4c2a90b31056e03f82490446002c70084370daa36fc6e6407f96a201fc16e8b5880ff056c35682230016063c5a881691ae617ac1fe807f0f622d220c7c6031b9e1b5434b8dbf02bd05d600586d51b7e37320b4c15b0d5a088c0058e01086e1b546df8dcc82b705a45ac815b0212340400f8b4882b7056c15d818f1b0a042467f80bb1ae6097c12b81ef0ada15c42b382c519d634044e582711212195c11c879f16a626bc15686750b0e2d520adce01086e002c0ad86d482d335cc0cb8b5882b736fc6e641498b16064208dcb4916aa12bc27740f7979a0ed42e6408b828e0522039c0730ca22d12039cb2300e62d54045837d1691022e3d88b4880f324540a3836a80e7197c0ad8b5916a2022c0b48aff00e619943338909075201e40fc8455169101e6468899d132e0602039cb5900e612b45a740738236) (q (ReplayFast.packedGroup 6 0xabc54381ad114e077c41281d90a690ade5a28b470c8a2d3c5ac82dd10ea2d5c08281070b6a1e1c17686b10b7a0a7c3448307138226e4157841b114a2a1c53082b70a760dac36f897d12fe19343fe41e5968a21d40f28367149100a62a28b45168e19145a48b59169e12d40c387af005219221c6cb450b6a0e3225acb49168a17e42a2882116ae2d1c32287b9096a273c3d045a3946a3d82005c00b039f073c15d415b82b60aea1c6c6b1071913e6265858a846f3bcc11b44c190621d3c2d584f8846f191c3a78efb0639087e309870c82a30ab426085a30a7d00ee01d8237043d022e04581510ef9054e082808b02a50086674851f1bae2d2c5a287fb065a11fc25c80210a1d145637e862087e3060428a42d9969a07dc06683fe854b0fc416c83570549193e32786948d8f1d8c125412f80a604bc4b086c714611abe4ee886c8d471ac4176830683732d3c1d381b88ca31d6c0e681fe827b052409e86ca867b2d5c57f88f50ade218a0e9cb57169e2d140e9873e867720843d042db8ca21b14436833b067a27dc19641b985b629220d9c1b903661b5a2a6cb4510ea11242a68a9d03f1196622f837b0b9e0e42316cb470d5e1962314c5930d45167e04c83dc84e72d1432282728a8f16ac2a34229968a2d4c4de85ff11fe18a41ad822885372d1443a86e90e862aac0ff4229968a21d42ff87a701561ba440a87ea81572d144de864b015608a201fc03f1146167c37941d78ae62f8414d40cb968a2d4c2ff8b57071e0e4c31680cb15fe075a065cb450bfe14d40ff839d0fb6032a384c053116e1bda240c5d310fe1be425086b507be3e1c37a891b0d7d02b6250854b0d6a3e1c1ef40a196aa181424080ad014112d65a485f9096a151237dc5930d463bea33fc27d111e1f9a2b7cb4510ea19fa27ccedf10650a4608a81ff0df620420f2c7671689078e77984f8814b02940a48e97052107860f081e303c912f607f84bc85db16d417641cf8866073c28f415b8a9e056c2b7443b9f1a10ea2c6cf8d0b191aae7c586aa8df33e2c2c646f59ece3dda277ce9709dd1b467c9871689433e4c25044f989f21c2222fc45f0e111b164d686f48ca313e437a454789f21be2289c8530a8d130e26185128c8f216c774463b82561262120c24116a1189e3d1875e855318ec5ab411982322d1a053c2a9014d15a632886468aab15a431340158f6e1552006c015001907c639189c113722d9c21e8a8703e11aa643d85d28d2b1b145a2462b96a62d144de88f10ca2053c00e415796a62ba447d86a882a305440ab45c190ea26f414c40bf9de602fa14ccb530bfe0a643a5839288cb2d1443a86ef0aa62d3c11e85d5066e17043ae84650d2912563d48494884b2b5c3d4842489db13b431546cb8da2039a176c5bd05d91b162d987d2854f2d3c5a288a30de608b415386b1060d18be5a58dd50b5a1b121c2c5f9102e185421c83850d9618ba2c2c58516ad1dbe0fe808e8edb07640ff44e993be13a238dc4d309a2264a16acce9168a2d1c67f88f905a91b9e67482c51b92377c5a2813505161b9c16a41099a02375c67485dd1b7e17245a58b4502120292176c6b10e360bb238ccaff0f521c1c30e805f0e3220540a5463b875218ea3b3c5ff088904f66808b470b9e04f20ddc1bb0a891d9643a86ef0fc101de5ab870716021c6403b86fe8d3b00141d84647969a191c32287fe8c871914449869c84572b5411544bd821e01de3d4807683af075c0e584bc8a4b1ec4434864308921492248cb4b0c2a205c248475f96161c1c444814a80ef1c1c44b80768eb31d3c52745198a3a146204ecb450be602723abc59d053d174e35385d28e9f236c398474989a616da247cb4d01ae202a003c48f000e0492333c53514e2199a33ac3eb0e39199e43885348c4b0d641d383a089070ba459181830c4a2d62174ca8d090504c65ac84d103420ba2097cf831f0a11bc39f8475025e04c232bc8f51501194e3c38652889b088c22642a9969e12b416e82a906620c2a174c2e9090d07565a5889716ae1c1c20985bd03a918ee31d81f883a70cdc02986af060d07360e981d9039907f632786568233046448281fc8cb3184c225412d96560ea208ccb47025a046232bc64b075118ee468843487fb2cac1d483fc839b2d5c46781cd0c75189e06a8666826304c45b245639b0a158a30ccce90c322d12119cce9168a2d1c67f82328c332d1c67f88f90a1d158e6b985cf0ac516e65158f84827b04f40a4458593be1612119c8f9046516567b386268a3f10cc301450992122c0c5474425960610920d7cb03035d115e15d84da884b23d4563441f95ae1ea4580867484b309645a7417d866e05f21dcc6a10d690a5630c829484332d340f4821887132c0c2ca42178a3e085a14ac65905290e0e14b81fe839f073c16240558d3e33fa015c05516ae01345ac802b0cb5081e1038456870328b4284437f920e107a015cb4d03da00aa1b9cf07084a3c22123c8af0b7101565ac804d169a15945a88b470176203c0fb827f073e0ba45a78055048d0b1e1bf838316c907467838f0907020e24420404d96b201340258b50811b148c0e8405996aa148c437404d803e1ec44848b2310ce2d4c32b8b5516ae14845a88b5916aa064c5aa8b4f05ba12b40b484d1168e016c5a982ad077601f4437896d06c60234026805883cb) (ReplayFast.packedGroup 6 0x2bfc56b89ed151e193c57d408196b22d3c04082dd16a102060408b49011605540b3864f030e2d2c13c8b45043a21d40258b4f055a2d642568ad716ae2bfc4de85ff01a21c9c0d481a716a2053c0cd812b07d6173434e80d7012e054c52484110c6a0dc42be8a3083372d145a485ff137a02045ab808b02aa21d410e864f030e2d2c5ac80d103522d440a78b4f095a2b5c57f88f10bda079432581fd06561d044688999136a066c20241e59692022c5a78b5902aa12b430280810c9e061c5a58b5101a206a45a2887500960ab44de85ff0c6e108c524831306a20da43a9800d0aa1054e1a883690019053e13c8b4f168a041407f810702a6053c1398663065628c400080970aa1061e5ab8aff168a0bd450783a882cf2d645a7819701a20b745a840d196b22d3c38e867501a105565a4808b15ae23c45a289bd0bfe2d5c5aa854913be2c7c58d88750c9e146c34381b113421412045cb59169e055404589c501f5022e5a28b590116065c393804b16922d3c2d388750aa6193c5ab8aff0bfe2b5c022821d02ce0ea42a281f9000a175c46881ff02fe1172045cb5902aa2d3c04582dd16a105565ac8b4f16a20b745a7804b01022d245a28b5516b205540cb872706222d2c2ff887515d2169c2a281a9034e0d5c4de81870912149c1b2800d06de0da452484a514f5061e5aa8b45169217fc43a85530c9e2d5c5ac81870c961dac0f2809f075a146a0f2cb451692193c47885ff0c0a1d241c788cd117a146a0c3cb45169217fc5aa887515d215142a9864f04ea061c3ab415596922d545748081168a26f42ff804b16b22d3c43a864f0b4e0c442a28b4b0eaa055413a81870ead05565a281ed0eaa053c055c87910d21b5a040c8f1168a26f45a485ff00962d645ab8b4f168e19142348081168a2d3c5ac8b4708d219144e58b4916ae02ac0d0872702aa03ec0eb833c82ab2d1c367408195fe2b5c22488750c9e15bc3e988910d9e1d041d488c30b3a1acc25682ad163e2c6c46880810606079434d835106d2070c146838f064e2a440cd40cb96ae137c5a240ab968e2d3c5ac84690d9e022e5ac868b169d012e5a48b5716a6012c57f8ad711ea022c1748a8f0f6e193c3a0408b969e2d442e18b53009623d45a48ad716ae2bfc06585ab168a17fc76e8ce9086636fc11189bd09fa27e41ad808b1e3a193c2e880ab04521d7c4618e8d0cae1ab40aa8b4b1bae2d547b081c309060fdc34d8d850a3e05d41038865099a3a8422089230e3e28e40dd8d730ac6042409e887b0c521a9c462871684e3288c0d541bb96b20f6c5a7408b96922d4c0258ad7168a17fc47a89bd06b613f45ab8b4f16b22d4416e8aff0196035404580d10e4e21d432780ab1186195c14c88d1134e11140a789b50e8606ec1c940d196b22d5c5a780cd86be1f1c356408b96ae2bfc5ac82e705c5012e5a28b5316b22d3c2b2808b0342012c5a58b51033a0c445aa404b8196022c13f8b59034215945a98b4f03da2d4416e804b101e0b6406885270fa1022e5ac8565168a2d245a985ff16ae2d3c0668875137a23c45a882dd01162d445a480cd01962d4c14d82fd15ad022e5a5870706222d5425680fb07d210b4045827115ad0bf65a988f1168a26f45a485ff07261da45a28b4916a617fc43a86e90a8a2d3c5ac8b5105ba0bf45a48b530c9e2d143af42fd96aa03ec2eb8abc853709e45a289bd10ea2d642b285ff020a03fc08385b502a6053c13983f90cc61d541cf8a310e4e06a404b855303ce1b8c46b427196922d1443a8b530bfe13f41ad82990536280a0fbc3e90e3903365ac856501962d145a48b530bfe2d3c0cb8b5105ba00e417e817305f2149c5aa812b03ee033457485b7065e18ac18888cb1695076e2cf81f881972d4c5ac8b45168e032c5a881db05d215b413841db96b213445a782dd16922b5c0d08b450bfe2d5c1af818308b22d540ed81c1043a106c29a88bd0a99032e5a38b4516922d4c2ff8b5701962bfc2248ad711ea26f432284fd06b621d432785e5112202ac46187410dfa234458f8b1b0cce18f2065cb4f16b21dcc5aa84ad16a20b745ab8b49168e2d145a985ff0aca03ec1f489bd11e2191421681d710ea0e3406545e5968a17941c9477396a62d145a4864f0ebd1dc63fe84d88ecf2d4c2ff86ef107a0a1a3afcb530bfe055c28d475d82561eb23adc2f307730fbc38983b88d9f2d143228b49137a193c2b786cf0eaf2d145a485ff16ae2d544ef87630d0e146a1b3cb450c8a2d3c5ac82dd114600fc11684eb0e720d9a33ac67507da035a114cb5315ae2d5c0478229075119d65ac8675169d1c5e511898503551c366748cff0c651b2e0d081828d57293c3104695949e06aa336c5cf0279193e5a289bd0c9d0ee637c86ab077106ae1698f7081572d144de8b4916ae07f434a8b4915ae2d142ff887516ae27b41d48afb035602aa326c835110a240231dc86914f104f66808dbf169233a409e8b4485931284164462186420b4a2d1caf900110b8e5a78b5905c612dc0cb88f50c762b121edc197007205cc1ed83eb019a0692169c87f0e2a1b4416986a10df216342d1854a8a773e1c2d186f6896b248c746844086cf1ac43ab41df8bf219b2069cb4f168a034c216891283b32d5c3b181ff03b21922014cb4716921bbc5a2887516b22d5c5a7854500521d8c3d786490c02))) (q (q (ReplayFast.packedGroup 6 0x169c5a2887503da00341f48b570a462bfc15684ad0102016c13c8b5105ba17b4216855309ca18140d481a7098e0d5c28c845500762d645a7804b1696016c0068b51095a0fa448482dd1ee22d140168b490b4e21d421685530aaa3c745ab85c319d210cc6df82231ae60b140af844d1bae1fec2b1828b050a36142ee8ef315fe020476f850108ca19844ef8e8d1c02133422d86591d421a0443688311066293c77d832114461c4443f86f909421ad41ef8f870dea1afc35288050cda039c24284fe807710ac0ae84e702c205940b1817b08f605e401d834d011624245a78b5905ba2d1443a82ad095a2d5c05a849700ca1ce42ce80470c8a198c195812900a201d2045c651015e2a9455e847d0bce030c4e6407591a201aa032cb4f16b20b745a2820b0bf20d34211405b80962d245a78b59005a169c5a28875001a0fa45ab852315fe12b40408b4716a20b742f6842d0aa6075c32289cb0c5a07fc46783e30e3a06a40d389b506ae2aec4ef8ab7085617d4032402d801a0f1c5a8400d96ae0034585808b02562d645aa8b5100ea03443838a4301ea0684016805b00962d245a785a7168a21d4201840105ba1034080859d0faa124a068cce9086636fc1118b4901a6067c226800d0b5a375407a8d73058a1fec09a828500962d3c5ac85a7168a21d45a880750aaa3c745ab8b0b01163dc409585c316aa14047af80811dbe158c383882d14863a8433c8e8d0d022604436810103c620cc7008a390e9e039c3888a4f10f62b543d4890907e603443dd889b03b2120458f8b1b10261e6c2da8421004d03d65ac8b4f16a20b7407a84d1074503d65ac808b00ea2d3c5a880390a4e2d245a2800d141e2d5c585812b05ba2d5438382f9148618e415a88d107ca1ff40a980f50ec61f9430a8a8482a703fc3cd868281a72d640458401080601d406b8b57001a2c2c0958b5503da1c1c52180d3101e04045ac80d316a213445a782dd074504065a284d701e9034e5ab800d1616022c0958b5916aa2d4403a87071486100420180d7168a2d245078b4f05ba034c5ab8b0b14862d3c17c88cb0b6e18e444489470c4d034e43a80d3022a034207acb4916ae2d1408086c70c4d03465a48ad50f52157203acb49001a022c0958b55168a2d1c32289cb16ae2c2c3838243112e18b449b8a430b7a1d84360400d969e012c0688b4b04f22d640458401080601d45a485a7168a21d40f68b5501a603d40d4891f06ae025c006826716922d1443a812b16ae2bfc56a84fb0b0e151410d8005104d03d65a580d116b2022c200840316922d545ab848f0cc1034e26b89130e4e123a068c0d119d210cc6df822300ea35cc162815f089a375c3fd82d505160a145a28b470c8a23e467f804b16922d3c5ac85a710ea2d2c0458f7116a20b747af8b5501023b7c5ab85cf1d1a13340a981a10e4e12246c28465057e0dec0aa8e8d168a2d1c32289cb0c5a173c5a78b5905ba2d5c5aa804b16920e9c77980d31c021982069cb5716aa14046df8ce9058a1fec219822302be0b54145844d050a13340408edf168a2d1c47c8cff057e0dec38f8f5f10620bcc388804b169218cc3148efb01a603d20aacf1d02aa1c343048e011bd237ac45185410cde208c24b81f10b3a10343a8829f151209720aacb570a022d647b880811dbe1c7c51c87111d1a18a43a78a4f10f612020a9c0d1168a2d1c32289cb0c5a2d240258b4f16b2169c045812b16a22d545ab876316b22bfc56a89eb136a192449a81cb0e9207fa07acb5516ae2d3c56a89eb0e0a1dd2069c0811dbe36fc5a48b59045a08f411989850d4a0fbc18a80ad8df202b2068c075168a2d1c322804b16922d3c5ac85a710ea022c0958b51020a041c2da840f138226e45a38b450d6216d443a8b4f16b20b745aa8b570f0e0bb420685c50d120c1c543889f110e1b2203acb4b16b2022c201840116ae2d545a4819700ea123c330407596a22d3c5a581ed16b204fc045812b16aa1d245a2856916ae2d1c4e5862d01a233a42198dbf04462d445a785eb0a3e057c2268dd70ff618641458285168e272c5ac808b02562d5409f8749168a2d2c0f68569032e12dc7b882dd16ae14047af80811dbe012c5a480030b8a1ac413e888f0cfe112c7468e0104aa03d404c84cd08fe21e478e837b09460a9c07386290b261d3c0f182f3149e1c4427d821b042a21ec03a860d090103463b181ff119e127a045cb4f00962d445a480d116b20b745aa81730b4e022c069414f94ca092a069cb49168a21d45ab8b0b16aa1ea433880d281a32d3c5ac8b5105ba1f447508f7116ae012c5a58aff1bae2d3c5ac8b5105ba170c5aa85011ebe020476f8ce9086636fc226822316922d146c2851f02be1fec0688d730ac621d42d385cf0bba0a2c74682850cf21104491814f0aaa3c740458ad50cc2034c0a987bb1c02043408789cb1572116c2ea858109fe3404336871f04820bfc3148a390d4e174c35f874f0e2226143a2854b0dee1be41ef82c882a72d245a2887516aa2d5c56a890901a617e42a2818b02fe0f620a7cb4f16a203445aa8b49168a012c5ac85a716ae2bfc16e8b4713961914316808b01a72d545ab8763168a21d45a78b5905ba2b544ef80a1114a1d243b640d1969e05cc5a8408b968a21d45ac8b4f0b6a034c3c3868881032d245ac8b57010215942b888fd0bc2) (ReplayFast.packedGroup 6 0xab45ac84ad05ba2d5c5a282050be61edc0f381ad0846148419b8317063601f404a403381023b7c5a78b510b8636fc6eb8ce90a3e1fec219822302be016c2b1828b1ae636142e7801b02122d2c0068b4916ae18445918e01027a13bc491844d050a080c7b88e8d0b2618a40f1874f008e00345a48b570c2200a45918b4b00362d1c13c8455168a21d4484804b169e00841568b59095a2d4416e8aff074e03541e789a31322266c4d3807503720ae41268625013a046410082cd03f2083401940479e3a293c19082d310f6174a019c8d107e100a60408edf169e2d442e18dbf1bae33a428f87fb0866088c0af805b0ac60a2c6b98d850b9e006c0848b4b001a2c8c700813d09de248c74686290e9e113414282030b26078c7b8803316462d2c5a3827900962d3c01082ad16b212b45a882dd16922d1406a83cf134e01d412686250da600a2019cf1d149e0c84169887b0ba500a602b8292803733a42198dbf0446147c0af844d1bae1fec02d856305160a145a48b4510ea2d445a78021001a2d5c7b8804b055a2d6425682dd0b86020476f8645003e380423f8203015600a44ef835f1ec206a40d38e8d0d4617c4750837b0946006c78e80c2805302ac67484331b7e088c28f815f089a375c3fd805b0ac60a2c142800d1692007c700847f04062d14322887516a22d3c0108f7100960ab45ac84ad05ba170c0408edf1d1a1a8c1bd84a300521c9c0d481a70be23c740198b5716923a3400f8e011ee22d3c5ac82dd0b862bfc56a84650d3a3a8438f84ff10da039c419887b0e9e011a019cf61003602bc01d4029968a2d445a78b5905ba0084256804b055a016c5a488750c8a1a8c055801f1c02375c6df8ce90ac62d2c38e802907d60fb407380d7045a00cc0d240c390da00ea057cea110d9006e5a78b59095a0b745ab85790036074a055cce9086636fc111851f02be11346eb87fb00b6158c1458285001a2d2400f8e0108fe080c5a28645139623e443a8d731b0a2d445a7802116ae3dc402582ad16b212b416e85c301023b7c316870d09de248c055812b13be033c2f68f6103ae3a34351887b0baa18a423386a70e3e1d3c04540ab81023b7c5a78b510b8636fc6eb8ce90a3e1fec219822302be016c2b1828b001a2d2400f8e0108fe36146b98b4511f21c3427789230c8a272c316844d050a080c2248b5708aa21d40108f7100960ab45ac84ad05ba2bfc3088e8d0b2618a40f1874f0d4600a439380ab16ae2d144d181b90a1a0dc43b682cc81573c7452783210d520b4a045c9850eb500a60408edf169e2d442e18dbf1bae33a428f87fb0866088c0af805b0ac60a2c0068b49003e380423f84ef12463a34314874f089a0a14101859303c63dc4014802116b22d3c5a882dd001a2d5c5a484a90c222c6c58f8b450c8a242402582ad095a2bfc03a8485019500a678e8a4f10f600a202dcdbf1bae33a428f87fb0866088c0af8b51004200345ab8b491696172c3088b231c0206ec0ba88650c3211fc101805b1ec22d445a5800d16ae2d2401085cb0c222c8c0dd8b471c022d647b880811dbe012c74684bb06f6128c1b380e70b2618a40f1874f05e6022c02581e30e9e0bcc5a28b470c8a00345a48b51169e00841568b59095a020476f86b100ea3c7452781ab10f6174a045c23d0af20ee44c28ef31df501d65ac8b4f074e26441aa829e80b72d145a88b4b001a2d5c5a480210b96184459181bb168e272c322862d1c022d645a782dd112a0fac17c800f032e3dc40258aff01023b7c56a85b701521a740ff80030b8a0d9c74685d901ce0dec25185930c52292c0f1874f10f63c74023ca4f0053174c310402196962d3c5ac8b5105ba2d5c0068aff16922d145aa8ad513be00a40548611163e2c6c01081a109a205b432184590156123425786ef08a201d427a85b5081900860258b51169600a45ab8b49001a2d545ac866113be2b5457f80a900b63c7402385011ebe375c5a785c301023b7c67484331b7e088c28f815f0ff605d443280210ac611fc746820306f6128c7b8803b1d4221b203acb4916ae2d142fc839d0676151202dcb4f16b20b7406a83cf0b8e09340d4862480432d540238ce9086636fc111851f02be21940ba8b49001a2d5c56a8b5900962d4401484e90f6a277c3088b4b15fe02a433085011ebe2d3c16e85c301023b7c5a28197027e0b9c17c856901561d247b8869d1e3a3a8433c81b300422d645a784b716362c7c5ab8b5513be0b745a280cb09d60bb40ff85f90f7206b42a68989055e03b2010cd0100421a044c0803b1d1a21b201dc1e3007500a65aa8b5713be2d2456a8b4b169e2d645a882dd15fe2d145a389cb0cc202a43228029034213440b688e708b221e425786ef00b500a60068b5716aa277c5a4861116362c7c5a28b470c8a2b5427489cb15fe00b45a78b5916a20b74316869d0dde0adc3cd8763005207fc3e7851480b72d545ab8b450c5a10342da84f4808f00345a48b571c02242424e403b947220cc3ac83b8805b1edc4888ac4801b012c5a48b5916ae2d3c5a2800d095a0fa457f802d16a20b742f68173085a1ea45078b4516922d3c5ac85a710ea154c5ab870701c20aa42d987510076233c08a81df0f3500ee5ac8b57169e18e43208aa507c60d3a016cb59001a2d3c01681a1033a2d42016c04b16922d3c5ac8b4b005a)) (q (ReplayFast.packedGroup 6 0x3dc47b08f1d0f2a16bc27c886d007623b4295829f13720b2c35d883505f5005608a801510da00ec476806508ce14ac4398be30e5100566df85cf09f100365ab898f153d001e0038d011696003413c8dd716ae2d6400185650ae22d242b6861113be2d545a78b511ee2170c67484331b7e088c28f815f1b0a04ac5a281fd0d0a12b43d684d31ec227b44848f1d01023b7c025844d1d1a1a5c00a8ce9086636fc111851f02be113474686971bae1fec5a58b5716b2000c2b28571169215b430889df16aa2d3c5a88f7102562d140fe8685095a1eb426385c300960ab47b089091e3a15642af80811dbe0bc400d8135099a008411e85791d421104491871f14720ee45278ef3106100566b988750b9e1b9c08484cd06f6128c0198b59000615945ab8b490ae218440958b4f168a07f434289df16aa12b43d6804b055a24242f987b7002a108c0d6852101320cc418b831b00fa00a2019c7410ffa3a84436803b1f063e140328a2b14ea054a014c0e314fd00867468ce9086636fc111851f02be113434b8dd70ff62d3c5a4804b16b2000c2af855916ae15942b8856d0c22277c5aa8b450d0a2d4409584ad0f5a131c5a5801b026a133448480071a023dc42e184d31ec227b478e80811dbe041c3668021000e2d145ac80030aca24245a78b570ae22d2430889df16aa12b40fe8b5100960ab40068039169609e409586850f5a1edc29082c310ea011a010c50f0e8220b4750886d06f6128c3fe803b0b72054a00dc03f076627da003cdbf19d2147c6eb87fb16962d5c5ac80030aca15c45a4856d0c22277c5aa8b4f16a23dc42e184330446057c0958b4503fa1a1425687ad09a63d844f6890915fe3c742ac855f01023b7c025844d1396149434788e90bea3a342458e011d4227044dc86970666228c432832d08821b84003400d9b7e33a428f8dd70ff62d2c5ab8b59000615942b88b490ada18444ef8b55169e2d447b885c30866088c0af812b168a07f434284ad0f5a134c7b089ed12122bfc78e85590abe020476f804b089a2d1c30c89cb0a4a1a3c14588e90bea3a342458e01050a133475089c113720ccc451832d0882001e00386810185000e5a48b5916ae2d3c0068b510036000c0d0818304562d52001cb57001a006c5a28b49141e000c1d48ea119d210cc6df82230a3e057c5a885cb076a380443285cf1b0a35cc2ee84cb0b1626040408edf0d0205d41018b4f00962d6416e8021168e0d7c0d481a70be23c7443a822b16aa12b40678707025617b435b81fd1ee23d842e18e8d00ca030a001c00300362d5c3838b51169e00345a4822b1d42170c674851f086636fc11187a915fe05bc70081750dc2057c4328611163e023c5688f711ec236140408edf16b22d147468441124600cc78e805b00663c740408edf169e2d442e18ce9086636fc111851f02be00345a4801b0f522d5c57f816f1c0221941158b551d423a34220892300062d6416e84ad00960ab404783c30c222c7c0148b4702ea1b847b88f610b5a12ec0dd85791baa012202dcd7310ea173c2ee84cb0b1621b401d8f831f0a23b423381cd14ee0e14442814a80931abc01d4033969200345a78b5916a20b7400d8b5704562d54256804b055a023c3d483c30c222c7c0148b47168a283c1d380d514760d0c19f891f09ba12a410083290551000e5a4800d169e2d645a882dd00362d5c1158b55095a012c156808f0f520f0c3088b1f005234045a38ea10b8633a428f84331b7e088c57f816f1c0205d4370815f10ca3dc47b08d850b5a020476f8b4500061b343ca86550996162c3408981006620e40f188330e9e0bcc02489a71e3a00ec527873f05a60e2c5118ef31df50126025801b16ae2d445a7800d169208ac5aa8ea10b8633a428f84331b7e088c3d48aff02de38040ba86e101023b7c0af886516b20b7425682ad011e0f0c3088b1f005234046c28b450d9a19543ca84cb0b161a044c085ad168e00cc41c81e31ec220cc3a782f30092012c00d8b5716a22d3c0068b4904562d5475085c319d2147c2198dbf04461ea457f816f1c0205d437080811dbe057c4328b5905ba12b4156808f0786184458f80291a0236145a286cd0caa1e54265858b0d022604746886d03c63d84419874f05e62d1c568852d1ee20e9c06a807509163bcc51d852b0da63bec1a1833f07720fd4038831d1ae6045c317404990f63c742e9869480671e545a286cd1c02361467480e70292143c6b981bb1ba900a656887a916ae2d143228897032a1f6c3ee81ad0d62229c548871880432d645ab8b4f0256277c1af83a916aa1c9c25685ed1655006e5a88b59169e00843658b4f00962d445ac82dd00362d1c5ab800d00660d7c0d481a70be23c744ef8f6100422d140fe8ce9086636fc111851f02be11346eb87fb00b6158c14582851ae636142e7810904062d2443a8f710b86020476f8e8d06f6128c04a805b1ae636142e7801b021236fc6eb8ce90a3e1fec219822302be158c1458e8d0946020476f837b169e012c5a88b5905ba2d1c5ab800d00660d7c0d481a70be23c744ef8f61004212b409585ed019e113414282031a022d245a288751ee2242415685c315fe1b34014874b0aa6012409d85210f621edc1d2866b1c021adc0528a2b1f0a00ea04ac06500763a84436406596ae3e0c7c2846708f20192023c909169e) (ReplayFast.packedGroup 6 0x3bcc1178e8d06f620c4527832101262d5c4ef80b30e0e159c37f40939bae0074675828f02aa3bec511813d0d7e21ec352401d96a626f42a9801c80a700f45a988fd16961ea40298b4b160600343d48b5311fa2b5c5ac81c91c023614680815b033e21942d68dd5007a2d3c5a88b47017601fc78e80e301a2080c5ab8b4b16062d4c47e8ad716b21ea40e482dd13be0ddc3838b1b163e024c25680e5078a03ec2168adf015603d2049cb4b16a614046c28d7312562d640ad819f10ca16b46ea85cf0b56170c76e8f5f1d1a0dec38f8a391ee21c44750886d1066231452783ef0df2128435a83df1f0e152c51186a710f6039c6df85c880a7024c5ab403d801a173c5a985ab169e2d645a882dd1b0a34040ad854f168e23f456b8edd1c0201fc5aa8f61095a04bc5ab8f711ae624ac2898865029604846df84f90406048c01e8ef3045e3c746c2892b0b9e153c27c815b0a2621945a985ab1dba013452788311d421a0201ecb53007a014a091cb4f00fe380400685cf1a02153c6c2815b16a62d1c5a88b55025e35cc495851310ca2d640a58dbf09f2080c13c81211ee22d5c2568f610b560b742e180bb116623f476e8f1d0aca04d41e28473099e3bcc1178a3902ba048c5a3415d8e22019467589bd0de203bc078830080cb361449585cf0a9e13e40ad851310ca2d4c2d58edd16b23c740a4815509de3bec49187311446293c03241559b0a173c0a4892b0a9e13e476e88331d4220e20a5cf611e3a2d4c2d58b4f00fe380400685cf1a02153c6c2815b168e2d445aa812f1ae624ac28988650cf23b745a585ad1baa017c1968ea1130214c438f8a391ee2170c7798831149e0fbc38a8b5715fe2d2c3d484911d4216b46ea892b1ee2173c76e8b591b7e1724073883910663bec061887b0d4905061158b56825f02ec56b8b5916ae04bc17481c700562d2a09ecb590b2a1bd438a858d09421ad429d83de82772d642b280e396b2065c20e80e2825f02ec5ac812f16b22d3c3d4841f006604ac071412f9696077413c803303de237202bc0570021048e39f8123025d00f639f85fd12c200f4276407983fe1e6c03c4135878212fc2ab8216826727142f64091969622245ab870716162d4416e817305f204ac04d872f012104c66eb8d851ae6017c495858282531594303848e824f0b740f683bb0aca02ec1a3827911c21f2c40586dd04c614f4393891f05420c2c18480431271047613e86dc823338040738dbf0b9104566df8562821b2d4c47885c082172d4c574800d1ae609243018b4b0b9e36141c8832d125617746f48deb021633fc675882b017609e42ff870b10ea1d940ff8849122503b66eb80ec8213089425c850b076e029a080c333108103d65308a0d14be0bda076cdbf0ff5038e2b281f481c33b741bd886d1dba047436a40d996961ea44e3864d0735035e57d895481ab0ba40f7884f0aed03462a78e0101a1034e3c386b70b761dea065c111021a041444b8290801738040058437039e136c43284cd1bae17741c884a306f6032c0738dbf0b91032e2c9862903c6032a068c32d0b1215dc02f40ad9066293c77d83ef144602b2065c7590099030e7b08b5500d2152c2c6843b0d6a0f7c3848f8681671ea456b8882815f19ec0ff40ab910a10fa015c3c700561f7a052c8150286050204ecb471396150c309846307ba259c0c4896f087a112c3bf8703115d02562ee892b19d633fc05d81a508da0bbc02b80ef0c1d022e06c85fb04dd020612f81970fbe003c23683eb0a5d01465a380bb02423e0c7c2846f0e7e11dc23a847900a2131423583cb07a6082442082de800f1c1c3d48897032a272c20985bd000d01d63d48897032a272c33d800680e31ea413e8279168e0dfc0ca861d139622bc455800680cb0fbc056405f8a9e36146b985cf125620a202dca4f009b2d6451c83b880973bec024cb590daa022a01cc6a704e100ae0958256801b2d5c006802b00722d52023cb4f03d2212c1c3859a80572d445a78b59095a00ac26882dd09061d74308400d801a196c5a3403980562b544848b59004212c42a4403391fa049a014c315035500360068b5080432b54274400d96b20084015890916ae2bfc0d0800d0c2204ac4ef8b5513b62d3a006c27f16b206840268571001a07ac48e400d81762d640d0802b009a15c42588219001a04c409585a480432d445ab802b169608ac5aa8b5903420084308812b13b62d3a010cb5700562d2c1158b5509062d3a00dc57116021ea421881c90166185c3ee805e802b2c0c24a400d817609fc5ac81a1123a08640f585de800f2c0c3fc818c80072d645ab8b4f1692000c2b285710c2204ac4ef8b550d0a12b43d6800709a22d42003cb59000615945ab8b490ada15c4308812b169e2d140fe868513be2d5425687ad09a63d844f789ed15fe3c742ac855f01023b7c0258ce9086636fc1118d850a3e057c5a885c3098e3dc400387a90af6283c31d83fb0e0e14247008ad1084e3a84746817510ca1e4c2668441124600345a38d010266195400a8b5716b2000c2b28571169215b430889df16aa157c2ac812b169e2d140fe8685095a1eb45a884c7000e1ea4284842709a6283c4f783fb001a2d1c0998ce91b0a340432a80811dbe170c2198dbf0446147c0af89ed0c76380443289091d423a34220892302ea13345678ad10af6)))) (q (q (ReplayFast.packedGroup 6 0x36145a98ad700aa277c029808f08ae21940768dd7169e3dc425684550dde170c03f8ea10dc20b7401c88fd1dba3c74746816908821b0c09b8923065a21b42a3883300ca3a345ac803d16a202046b98b4f1ee212b402a8ea105ba170c00685cf1dba380478e8d850e4e1c94216848707da0fac204852f0b320c6c0088dbf0ebe06946758cff05fe0b5c03487310d550196032887b01ce045467582cf02ae26f43b38a130f36238c07981f880cb3b745a986a70e62293c24d8ab105a5014e0068b59007a2d440408d730492180c5a78f71095a01544ef85c300fe3a8437082dd0b9e00e45a98edd1c023c746c281ed07d20f1407d84e5085a075c03280ad020e230403b84f1059e3a340848dd708ae03b46758ef3065a21942ee822f0d02014c4368a4f1066126c77d8a23027a1afc352887b01ce36fc2e440ad834e00345a782dd01f6075c1f489df08aa150c3cd81ff04fa048c48f852f040a094c36e826501fa282450981f9093e0714166405596a62b5c5ab8055015a033c57f869c819f38040068b59007a2d445aa80811ae609243018d8516a62b5c5a78b5700aa02b4047845710ca03b47b884ad1ec2170c03f8ea10dc20b7401c88fd1e3a05547c18f8508f202e4067820b014e0d3406140cf9f063e1453988ed16b212b416e8b5311fa119c33d889f110e0e5c4e586571636049414b82c105ee035410740c38e721664157818481733e147c1847508de2d5c5ac84ad05ba1c9c216848707da0fac20384cf0a5e1664080846c815b01540068b59007a2d445aa80811ae609243018b4f16ae3dc42568f611d420b742e1803916a60fa41e280fb085a075c03280b9020e13c450e8e8d02123bcc31f8f1d1dba2d3c03f86e1045e28e43888b591c0200346c2845701da2194196837b10da014c05640b996b200e401e8b5116aa2d3c5ab82dd078a12b41f484e5034e019400680fb085a07b40408d730492180c7b88f610b8601fc75086e10b9e3b745a98e011e3a36142a1827d112e375c22b80ed10ca3bcc2d5822f1d1a048c0848a390a5e0cb4129886d01c202ac4198a4f19d63bec1f785dd0e2a030c08c806080cb2d4c47e87f080ab00345ac803d16a22d540408d730492180c5a78b571ee212b47b085c300fe3a8437082dd00722d4c09580cf0eba04cc0eb80b9007200345a78b5916aa12b45a88b57025604cc06781d7184e2d4c47e87f10346041c01c800d169e2d645aa84ad16a22d5c0958133019e150c3cd84d9145629147c28e01001a2d6401e8b5116aa02046b982490c06361401c889708ae2194076827d169e12b45ab812b02660b7406781d7126607b41af81a70eba3dc47b085c300fe3a843708edd16a63c74746816908821b0c491832d10da151c51c8711024614bc1298ef31b7e02ac4e58ceb07ae015403240b981720024083810f09e22874746810902190026700800d1ae609243018d8516a600e45a78b5116ae2d64256812b026602e422b886501da309c0048f710b8601fc37082dd11fa3c7409680ff0bfa03cc1d481550b7e3e0c7c288ed0af2222c5398337072e14442cc412d807200345a78b59095a2d445ab812b026635cc12486031ee2170c03f86e105ba380478e8d850a861e6c44b84d908ae03b451588651f0a055205cc0b90259043676e8e011e3a00346c2845701da2194196837b0219042626784c709c204220aacedd16a63a340b484410d86248c196814b90da01362a38833009a16ac1874123895a0b74151809306261662086c71f00a6016a07ac3390bb503c637d804881c7229434382af115e07e446f83551169035619c85a881a31c040fc4093802e0a8c14e405396a6044408384f10aea3b7446286eb106500f601c8b5315ae2d645a7800d16961ea401e8b5100a6018c28440539696014c3118b5680a72b5c5a587a901721bbc029889701262d5c3778b4b112e2b5c4ef87070cf60d8455f409396b20b7438d83c480a72d6416e87250ffa1cec45e8b4b16ae2c04051872d03a900f601c800d1696225c5a980b90f5223f456b8b59169e2d542568b5105ba2d5c5808707097a0724072842d02660ff201ccb5701a23d7c0498e01001a3614680815b0a9e2d1c5ac80531b7e057c4328279007a173c5a985ab169e2d4416e85c3017622cc56b8edd00fe3c7411584e9016e07bc750867905d2035474688e1109235cc098837b10da02ac38f883319d628e44628149149e21ec01c40d1812638040068d851a02056c2a78b4716b2014c6df815f10ca09e401e85cf16a616ac5a78b5105ba170c05d88b315ae3b7403f8f1d095a04bc5ab8f711ae608ac27489df15fe02dc4958dd708b607bc0028ea10cf20ba4470868110921c7c7468169015621b43618ceb10660bfc16b88c512b601a4310409396ae024c7af8b4f00fe38040068d851a02056c2a78b4716b2014c6df815f10ca173c05d856501c635cc49584f90406202c3938473007a2d4c2d58b5105ba170c4598edd1e3a1404746837b0e3e28e47798831149e02ac3898ceb00ca3dc2055cb5315ae26f4378810d01de03c404f830281272d3c03f8e01001a3614680815b0a9e2d1c5ac80531b7e057c43285cf017615940718d73125613e4101827903da1b744058727007a1bbc5a985ab16a20b742e188b311fa2b5c76e8f1d095a0fa41e28b571ee204cc4ef8aff0e92) (q (ReplayFast.packedGroup 6 0x178c1d8403f969e0eec122402f96b2065c5a784b7008200241dd8b5516a20b74272813f0056003c32f83eb04da0c6c017872a80732d3c01c8b51003a00fc17480b716ad00fe5a78b51007200740a08b4b16b2065c25b82dd0dca23f456b804104be00241dd84e5027e02040e384d3099e2d5c05d80c10cc603145a385a3016e2c6c2758983048a011c19982af06da01bc12a825b04d206f413e870f1396106c4cf80db04262a1c0f083970fe500f65ac8b4f0276071c1158b4a80732d3c020800907762d540a88b5080572d640158081169500765ac856500d100265ab8b5316b2007403182e9016e2d645a78b5105ba2d4c47e8ad716aa12b45ab800901fe082c087803916a600242fe88fd16b22d3c5a88b55095a0b7456b804112c213b201cc0551f063e142bc8479066e030c053400996a623f45ac801d00c600345a78b5116aa2d5c1748e8d00661ea47b88f61007a2b5c700807f1b0a0024088810709e2119c0298b4f16a22d545ab8009020e119c5a98b59003a018c00682e900723a3401987a91ee23d8416e85c3007a380403f8f1d1b0a04bc67f854f08ae219426680650cba3a84220804d10da272c11c803f0bc60cb2032c8fd16ae00cc3db874080a735cc124860308ae219426680531d420432029cdeb0972142c3e780a70e720d6a004cb5311fa2d6400e8063001a2d545ab82e900723d843cd805300122d4c5ac801d00c60ba45ab803311fa1edc3928740801301547c28ea1001208845168a3309b101567008b5316b2007403182e9169e2d445aa8b5700661ea40068d851ae60924301845710ca3a3416e84ad01da01fc2668f711ec2170c78e8ea102a9014e006879b16a62d6400e806305d22d3c5a88b5516ae00cc0f78039095a2ea416e8e0104be01040978cff0a9e014c5a988fd16ae00cc3db87250e81014e02a8b5316ae00cc3d4800d1b0a115c43285e300a501560ff85bd0cf609f416f82b1018203142e6813309b208ec075800105462b7457d8599047216c419c86910bb5014e5a78b5516ae3a3403f84cd1ee22d642568f6105ba170c78e810508ce3a840aa401d96ae01545a78b510b8601fc75086e116a623f456b8b591c023c74006850113be014c7af8e8d003a023c03284b71ae6092430180ed00ee3dc2032cb5315ae01544ef801d011e014c7468f5f0a022d3c5a885c300fe3a84370800d11fa380478e807b00ca2d4c56b805513be007402986ef06c22d3c5a88b5905ba003401c88fd0082065c17c80af04fa150c2fe896109d902be48e81ef0d5901ee6b982490c0603b47b88077801a36146b982490c06115c4328441009a042c436404d9dba248c0268b5280cb2d645a7872500ee12dc0328f7080ef1c94029845500aa1bbc5a78b5916a20b7401e803916a610b47b880650e6a01dc07988be80ef2d3c16e872d0b46300c39289df0dde23f456b81c70e6a1ccc06080c5075a0f44300816b09ee0abc2de8b1b0b32216407a406596a62b5c02a89df003a023c0298e8d1ebe14045a78b510b8601fc75086e1001a173c76e8e011e3a36146b982490c06115c43284411246052c1c885dd0ebe33aa00ecb5300a63a3402a89df15ae1bbc1b08f5f0a02003422a8b4f16a2170c03f8ea10dc2173c01c8edd16b2380478e8d8500ca01a46b982490c06007404f81c100ee03fc05980f309fe13c46eb845701da22fc196886511c61a044368ceb0e3e20cc2ee8a39118a0464527887b0e261a9c51187450df2128435a83df1f0e152c7b84077875a2b5c1b084550f3605ac3a685b1117e2bec2fb897a803b00345a78b5100d235cc124860300ca2d4c0298e8d00aa277c56b86ef06c23d7c28085c300fe3a843708b59007a00e447e8edd1c023c746c28f71012a24cc03b80ff016613fc2788dd708ae03b419688650d0221b403d871f106628e44628711149e0fbc37c84a10d6a0f7c7c3854b14461a9c43d801d019d01de02a89df16a62b5c377805306c200e401e8b5100ca02544998b4f16b23dc400680691ae6092430181ed1d1a3d7c28085c300fe3a843708edd1c023c746c2807708ae2194220892303fe19ec13e891d0352069c03d86ef08aa035400080ae81ab003433d8887113e09f4377845503ce14bc10286dd095603f45438a8903f20b0426440cf81ce33ac08a407b9d423a34700800d1ae609243018d8508ae21942208dd716a621e403d84730e2233fc51c813110da151a03dce8d001a173c76e8b5316b238046c2887910ea11cc6758cff00f60a3c314887b0d4e1cc452783ef0df2128435a8ab507bd02be56b80fd03f22bec2fb87e0812b07b45a78b5905ba0034106839903ae0abc26985ed0b32182c20084030a0e0d3448f852f010901de44b814f015d01a65ac8197083a05ca032cb5300a6015422a86ef16b200e43928065013e0eb445f8afb0bee25ea032c00d1b0a00f40f68727123a09e467f815b0a9e2d3c5ac8b5105ba3dc43928b5300a63a3402a89df15ae1bbc1b08f5f0a02170c03f8ea10dc2173c01c8edd1c023c74216841d0802100c6b9852f012a093c2898dbf008a1d7c43284f90ffa33ac22084b510da22f42a38833073228e44998711029221ec3538731149e0fbc37c84a10d6a0f7c7c3854b0b56288a029c05513be2d4c56b805300ca2bfc34e40659c0200345ac803d16a202046b982490c06) (ReplayFast.packedGroup 6 0xd1c13c8129127a0a9415e832300d500165a78b5116ae00141158b551ee200245ac82dd095a0ab40be800d0f5216b400e84550b8636146b982490b9e15fc15d83bb1c0201fc78e802111663a843708025169e2d442e1807f001a2d5c002822b16aa3a84370801d08aa00847b88f6116b20b746c28d730492173c2bf82bb1c023c7413c8dbf02be219400d8d0100a224ac27c8e8d004d00966ea819f06ba2194680802500be0cb47508ef304563d845aa8b591d1a0d5443680270c621cfc0f184c1071628e452783ef0e8e1b4435a86a10b1a152c5118efb0c8e20cc43d8edf0cd22b5c2128ceb0ede2c6c58f88750a5608fa013c44110da00ba00dc90904562d5403a80070e4e1c9400d84a8804b16b402f832d1d422602010c90916021ea45a3889713961874065837f115e07ca002cb4f16a200145aa8f7100122d6416e84ad055a05f47b08e01001a361400e8d730492173c2bf845710ca2d2c2e1807f1e3a0094680812102621cfc1018039169e00245a88b4b000a2d54700801d16ae3d840108025001a36146b985cf1a0204c45ac82dd095a0ab40be8dbf1bae24ac2e4827901760efc1dd80270eba131c267802b01ce3a8441c40279b0a184417480271d4220e201cc02f1d422602015c3bb09c2089445186f313ee24f416383e0804f34044598e0101ce0a3c6f488a319d60c3407780e911c207ec51840259c02002400e8b5116ae00145aa8f6100422d3c0068d851ae609242e7857f08ae2194076807f1e3a272c57f89091ee22d6416e84ad055a05f45a585c307763804746848b06aa133419c88a3065a128c750886d005e3e142bc87870b7a176c349868d0dbe2532010cb4f00fe00346c28d730492173c2bf845710ca33fc0988203168e2bfc7b88b5905ba12b4156817d0b860eec78e8e8d09160d542518339004204ac4f681331d4221b40178f850af228ac514878702061dc2010c00d1b0a35cc12485cf0afe115c4328cff0262128c5a7807f04062d1c7b88f1d0c222c6c58f800b005e3e0c7c288ed0af229cc14b8652801733fc0988ea110d900165a580251b7e2d5c4ef801d1bae2d4400685cf1ae600247008d85004218440f782e911c2009c5ab89df0c220ba45a58025004207bc47082790176212400e86dd163e2c6c57f8b590a021bbc56a8e01001a36146b982490b9e15fc22b886501da2d3c5a882dd00120eec78e89cb1d1a3dc4002802b095a027c05187af1ebe00e413284ab0bd220241578a5f14c233ac3c2830909fe10f435c800b08720ce4107892d1dbd00ae5a7807f00423a3426689cb04f202ec4ef861105d221240f786dd163e2c6c57f89090a021bbc56a8b5905ba170c1dd8f1d057200ec19684a3007a2d641568355000a00ac48a8785043e1e6a01ecf5f005e3a8443640279a0224ac2e48b4f00fe00346c28d730492173c2bf845710ca34040988203169609e401080bb13be1844174884903de1b7428086ef0b862d6478e8e8d0946009c256809f1ebe202425784ff01ce164c7b8802e804f3a345a58279169e2d6402b80bb05ba170c1dd8f1d057200ec07385931ee200bc7af82ad09160b4408b8a310c0a025c2e640259ee22d3c03f8e01001a361400e8d730492173c2bf845710ca33fc098820316ae14045a885c316b23c7474684a3004a12b47af8041005d0096700800d1b0a00746b982490b9e15fc22b886519fe04c45ab8b4700421edc74684a313be184458f8b1b15aa2bfc00281ef1212009c7b8800916a200f45a7807f040614043778b5905ba170c1dd8f1d057204dc020802f1ebe0ab407b804716b206a400687271de636146b982490b9e15fc22b886519fe04c45a380211d1a128c0f789cb15fe242401e8b4f00fe080c16e85c307763c7415685cd004a0d540608ea110da18c40f184c1149e126c169803f0f0e19ec08e8914808f0d54060860b0952093c2ec840d013a28243fe88d1093d010674681311d4221b201fce8d19fe04c4750886d1de62d1c6eb85cf1ae6361411e8a231df6191c419887b1dbe0a3c431837119d5009e7b88009003a2d445ab8e01001a36146b982490b9e15fc22b886519fe04c401e8b4f00fe080c4ef85010dde2b542e18b591e3a008457f8611000a2c6c58f8e8d0946009c2568f5f005e3a8443640279c0236146b982490b9e15fc22b88651d1a128c57f89091ee233fc5a389df0a022d640768dd716960b742e18f1d0f5a10b40998749013a24cc443804116b20b742e183bb055a0efc5ac84cf1de6173c6b98f1d1b0a3a342458355094600ac750802705b621b431884c1149e126c1698a231df6191c419887b1dbe0a3c3f8803f034501067af802f1d4221b201fc2ed19d500f64ef82e90c2100ee25c850b0b2e1bca01cc90916aa1bbc56a887508920a1c20686730cee138c4718b550e761cdc0e1851a805f3bcc31884c103c6016a015ca870f121d3200ec00916b20074174806316a200ac372861116ad00ae5a782dd00820eec29f8b54803b00e45ac8197169e12dc0048e01005e2b545a8801d09ca04fc0158b571ee200f401d827d123a07bc010403b969e01fc115800d1b0a02ec67f854f08ae21945ac8197096e0b7437286791d422d2c2808f5f0b862b5476f804104be0eec78e803f00de06f43c58e8d09d60c0422088a3055e248c452841b00761cd4436856b065a))) (q (q (ReplayFast.packedGroup 6 0x11540138b5713be242457f8b47001a2d2c5a8800101922d641d78485034e06a4393856d15aa02a43e589cb05d611541ac862507920f34008885d0f36008c01b80390a4e0a2404c83d707b20f7449280d1133e16fc1c08a370ef900460008b5101922d640d3856d05d606a431283cd07920d645ab89df12122bfc5a3800d16960ebc242872715aa02a43e589cb08aa3b7c00880370072149c279820501120a241bc83ab01320abc1ec83dd129a0e6445281f9145e28dc0a984d4802300346c28b4b00022d642b680c9038e35cc12485cf0afe2d441d78ef31d1a38040db845710ca33fc09882031256196425185c31246069c17581a90c4a0f347af8b5713be242457f8b470e4e3dc456a80a90a0211540168549134600940008ad516ae277c57f800d1b0a2d2c5ac856d0192071c6b982490b9e15fc5a88ef31c0206dc22b886519fe04c4101892b0cb2128c2e18923034e0bac0d48625079a3d7c7b880a90f9614041b980491df601040084025808220cc0128efb066a0cdc02481d1047a0b7c13e867a804f2d4c42e879b00460e541d08027013e00f42938205005600042b680c9001a16fc1b5827d0dba245407e81390ec6038a015c1f903620f7445e898d013208c430f4027804e23941d680dd0055011e4ef8ad513962d641758aff1212115429c802d134606c412380d110c622d43a4835508121eb201fcb59095a069c0d483af05d615b40648b53077e0ab424583590c4a089c1998317079a2d943d685290dd900f6006879b00020ebc5ac82eb0ada03243028133062e150c182827d00861b7448a403996b2181428c84c7108206d45b240378912146429940258b320c141578043116a0b32011c9cb000214e401689a30362091c0cc8763013e038a010c359037d007611686990033039c07840178e4a1c8445f40118aea20ca000cb5700022c8c0c78b570002005c5a78b5916a2000400f8b470f62004456b8b57164623f4039879904fa2d2c019814d05ba008c25683e9026a0f1427284c7099e05a4091891f012e28c41b1893d0a6e019a00bc66116a900465a5800116ae00445a78b59095a000459187b116ae2d441be8b53055a064c484852100fa0eec00f8121014d00463308b5480130b0420a40058d720e0a000c01d169e00245ac80050b4e15945a882dd001a24245ab845515fe00445a5865b0f521c1c5a3849100322d544ef814f06fa2c6c58f8021000210041508017057a290c21a863d03fe1e6c548855b0852298406c874d071216c441d402180222d2c3d48b57001a2d3c004801d16a2001422a865b168e2bfc248801916aa0df458d814f13be2b545ac805701761c1c48485a70aca0b74135801b040a0a2404c842f0cfa2a1444282d905be1b743938a3d02362a1c1cd844307ba03f441d401b84d615940068527123e111c48e824f15c210344f5827d028e104a00ccb5900ae02ec3838aff0aca0b7415683bf095a0fa41e280fb02fa1c7421684c7099e069c1ab801b01260af4191831f0136006423882b308c220fa00dcb590aca0fa438e81a706ae12b42168523055a02ec1dd826b09ba081404480870552023406989730ac100465ab8aff121200745a7800916b200142d3856516a20b741dd800d03da006c5aa8ad513be004405d8057068e202c23982790f96149c39381a7123e21e4131835705421d4c15e8519136a0f8c5328021139625340c0869f00f1008601b80a105c206042f483d50612049c13088d88023006c5aa8ad5000a07b45ab8aff003a11544848b4f00122d642d3856516a20b745a389cb0022027c05186d9004a006c00e8b5716aa277c5ac800916a200145a38011013e12bc5a78ad50f5e272c0f68aff001a115448485a7040a0304144809907ba118c4a68381115e1ff40fc8a37089600842df877d0312102a012c02f004a247c038891c804b006c00e8b5716aa2d640048b51000a2d1c008809f169e169c25384b31ebe07b422a85650b86380448f891d011600e410080271dbe3a34012403980122d3c5ac801d16a200145ab801b168e004425984a70aca07b448f891d011609f416e8b5513be027c25785a71ebe003422a85c31c02149c5708e8d00421c940138edf004900de26384cf06460c7c20c402f855e00042008017057a040c1f887fd03f21e1c015c145048d009e14a88be804b3dc42808f1d1de62d3c03f800d0b9e36146b982490afe0aec67f892b0a262194098820309461b1451c871116b20dec4188a4f07de1be425086b507be3e1c2a58a231df601044194021968e168c4e589df15aa2bfc22a89090cf602742a1858510ee2c6c30988d1081a047c06b4011969e2d6416e83bb00222d544ef890915fe2d1c5a78b590aca12144e58ad503da11541dd820501820224144809907ba118c45781f90ffa112c04a81890a6a1af40ff80f910f203f2008c01108020a8400b87530f5a0c4c2cc401196b2247c5ac8565169e0b7430584990a4e00dc008831b0609006e00281ed16ae2bfc4848b590aca2d3c5a882dd00120ab41df83e9078a1c7426384cf0352069c1ab804f003600140048b590aca2d3c5a882dd07d21c740d481a706ae0f1425681ed077600840608375010a01645a78b5112122d5c57f89df090a00745ac80050aca12b416e83e9085a1c741e287f1015900861f48b4f0246247a00dcb470176) (ReplayFast.packedGroup 6 0x42b682eb003200143d48b5700121ab41af8b4e801300045ac856d16a2001c00c82eb16a606fc0088343001100760108b528037032413c81a5018e11b200cc00716a200045ac856d0352069c5a7821116ae00045ac856d16a20bac00381a7035200845a980050f521ab44f68425002224245858ad701ca00343938455095a266c4d385ed046a09dc06981f8802300045ac856d01922d44484800516ae1c1c1758b5513be1bbc00a8591169e02f402b834b06921984008801a800f0064002800d16ae2d1c32d800116b215b45a8890905d6001c002800d16ae196c484872700e9001e254800680332d1c0028b57097a24245858b5513be12140ff800d00022d642b680c9121200145aa8b5713be005432d88970cf61154391872700e2105a00bcb030f521874065401181662d4a002cb4f00022d645a882eb000a2d5c008856d075e2bfc00b82eb077a17ba00bcb53002e0d7c52e4017800206a40d38395000215b405e85ee80232d5c00287b10b1e2d2c0088b5100022d5c0028b5905d615b45a981bf0106198419f8b55123e0022008c005003e2d1a005c1f716b100265a78b5901ee1c72002cb4f16a2000400283cf16b22d2c064824d05d62d5c2b680bd00ae18941ca8b53019a1c9c5a88001000a0f3c0648b59169609342b682eb00ae18945a985ab017a3bcc76e8395075e36fc700800d1b0a071c6b982490b9e15fc22b886501da06dc6eb8e8d099a08bc00484ad1ee205a401d832d06f620c40088b591d1a00242568b51000200141e780c9169609342b682eb00ae18945a98b5715fe242400684551396002c09589ed026603440eb88630cf61adc34f8a4507ad002e5a88001000a0f3c0648b59169609342b682eb00ae18945a985ab017a3bcc7468edd1c0200346c281c71ae609242e7857f08ae219407683af001212b40b4803b065a0dec41881b7099a08bc5ab8395008e3d841798ad71b7e2bfc6eb80a911c202ac675856301ce21ec31486a700150046680892b0b92039c3148efb130a0c8416980610629002e352898500510026000800516b22d4402b8b4b019209342b680bd1de60f3c17586251dba2d4c2d58e01001a36140e38d730492173c2bf845710ca06dc266822f072a170c5ab890901da2d547af850102160dec750886d10663bec7b88048800b2d3c7008b4b00022d642b680c9038e35cc124800d1b0a173c2bf81b708ae219467f8131040624ac5a88b571bae00145aa8f61003a00145aa8b511696000400c8e01001a36145a5800116b215b406481c71ae609242e7857f08ae219467f81311d1a128c5a885c316ae11545a3800516aa004456b80171dba248c77981b7040616ac36287271ee212b47b089cb15fe2424004812b13da04cc06881d710c63a8435b886d145620cc7c2804a801338040068d85169600045ac856d0192071c6b982490b9e15fc22b886519fe04c474684a316a2170c5ab8455168e00145aa801115ae005c76e89231de606dc10185ab0d8a0b943938f711ec22bfc484802d0bc2268c58d8b1f001620cc77d804911da15e433d8247110e002200ecdbf0b9224240008b590ada0bac1af871d07d2178458d83ed001a2d1c25485a3090e2bfc0648e011d1a042425180e70b26130c00e84ad075e0bac2458259062e189200ecb531dba2b5c2d585470c5202a434e85d91ee23bcc04e8efb0172012200ccb59034e06a41d782eb0ada03240f683e902e204d41e283950f96131c1d0804f08a5005e00080c916b20ebc0d381a90e4e12b44e582eb15fe24242b682ad09160d643128355062e1d7436d87ad005a178405480f71346145c45a81da80232d640d381a9095a0ebc175856d01922d4c01f848b0c4a1f2c18b81eb01ee1eb2002cb4b16ae2bfc4ef8ad5015200040648b590ada00441ff827b08da098c0e3824f168e17645a887cb0dde0ebc1758909002e12b4254871d090e168c2db83e90812131c2a4869d06aa0c2c1a989a71636103418d831704262a1c5048325000a113c0ac401796962d5c57f89df15aa02a400080c916b215b400881c7049e00345a385d90dde272c5a882eb121200641b0804510ba005c544845909a6168c2a187fd03621a1c4d280da80333d7c700800d1b0a2d2c0008b590ada03240e38d730492173c2bf845710ca33fc0988e8d0946375c4958b5715fe277c56a80a9002236fc2e483ff04f611b45a88f710f961bbc2e183af036e080c5a389cb05d624245a98edf12463bcc242845f00320d04458801d000215b40648b5305d60d0445883c9049e0ebc22a809f014614cc20686d9055e00bc28c851d0086100c1d580231141007630582b9098e0c5c01d813703a20c1475080e7106203bc43688050c520bcc67582370d4e0aac05f813c803300045ac8ef31d1a2bfc4ef8ad5015203242b683ff04f62d1c2ec846d1ee21f2c28083af13960bac4848e010a92269c58d8b1f003200045ac8ef31d1a1bbc1d782eb1c02028c3d78373055e036c48180ff0039006630582b9098e00ec0e88018802f005c141402386321caa008cb5713be242457f8b4716962d4400080c916b20ebc24281a703521c9c2b68ad501521f2c4e582eb038e0044256803f10ba011c1f48395007a0e82008cb5713be242457f8b4716962d4400080c916b20ebc24281a703521c9c56a80a90ada071c37789cb05d6)) (q (ReplayFast.packedGroup 4 0x4001894116890006000800516ae2d343d88b230e7a1684332896a800b00040028b4d003d00160028503000a2d3c5a88b4700022d345ac800d00122d541f484ad10ce0b740058b57001e2d4c003400f850201b41ab400d80022d343308b568013004c0184005800a2d5c0008b4d10ce001e5a68b23169a1ec41a28032800b2d640008b4d169e2d4c1dd8b5105ba2d5c5a98b4f0f622c8c330890916aa0ab425681930a4202d2000c009168e00045ac8b510ada003c0d481a7000a08445a74005800a1ea45a8800100122d1c1e78007001a092c5ab8b5905d615b406487270352069c0108b5315ae1ab40a18a2713ea15cc13e888900ba0b7c08980b0801f00345ab8455000a1ea45a8800100122d1c1e78007029e2d543c18b0b0e0e2d64175856d019212a400780050f5200240038b5716161c1c0008b590ada03240088b4716ae00045ac8b5105d600142b681bf03220cfc00d401196a62b5c0bb80a4801f037c058861b00ba0aa4392877c8013001c0028016800f2d5c0008b5916a20bac002856d0f52001c00480350b9600441e3800f035e0072008c00516b2065c00680010ada032412f825116a22d5c2e589090f521c1c5aa801503ba0f9c5a78b59012201a2004cb510002001c5ac856d05d6004400c800900162d3a004cb5916a2) (ReplayFast.packedGroup 0 0x1692))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80400088050000000a0000000000000000040004000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80400088050000000a0000000000000000040004000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80400088050000000a0000000000000000040004000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 102, 173, 175, 204, 206, 215, 219, 234, 243] 0x80400088050000000a0000000000000000040004000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

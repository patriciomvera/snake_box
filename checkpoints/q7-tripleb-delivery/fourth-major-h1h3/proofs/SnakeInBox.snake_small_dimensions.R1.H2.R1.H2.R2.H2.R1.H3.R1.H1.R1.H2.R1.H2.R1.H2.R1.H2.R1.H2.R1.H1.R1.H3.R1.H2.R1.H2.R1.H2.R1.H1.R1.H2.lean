import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a432849) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c698c7)) (.fork (leaf 0x10ea1b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1762dc59833) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b452825) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1be35c4f85f)) (.fork (leaf 0x10e195) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10d1ef)) (.fork (leaf 0x1c22844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f636c6589b)) (.fork (leaf 0x10d18f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2f45682d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1be36c6b8d3)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc39867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x117197) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc31833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45b899) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021f43685d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc78881)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xb5d64234)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x16e27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762cc5583b) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3346588d)) (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822c4568a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4d893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a232462889)) (.fork (leaf 0x10a16d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e891) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x15a2744680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde13c1780f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622b4558a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1be35c678c7)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61dc39833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xf61cc35863)) (.fork (leaf 0x1722d44c839) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x20220438841) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x1762d459893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xb9d6c236)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b43584b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x103133) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4b88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x15226444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda19416825)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc728e3)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b22644b889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61dc39833) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10115f) (leaf 0x20238440861)) (.fork (leaf 0x1822e45a839) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e460881)) (.fork (leaf 0x16e2d459893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2844e895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xb7d68236)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13e25c4781f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1d439863) (leaf 0x123816))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1121a1) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45b8a9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c456831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x138840))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11a804)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19e27c4888f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc53837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43b859) (leaf 0x128820))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x112a23)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba36c668cb)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2744a815) (leaf 0x133836))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2ec5589b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x5602c)) (.fork (leaf 0x1e62d459893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xbcd722e2)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1b435863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x72064)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023846e8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1181ef)) (.fork (leaf 0x1822844f821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x11718f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1422741081d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b62744d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc33837) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422644b889) (leaf 0x13583a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021fc3d877) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f478881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d895) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xb6d66234)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c64869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13623c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc32855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1131a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a23346288d)) (.fork (leaf 0x1021c434831) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16228448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x109145) (leaf 0x10ea1b)) (.fork (leaf 0x1622b454831) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3746d89b)) (.fork (leaf 0x19a2b44680d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba15422815) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622b45582d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x2023e440879)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x12622c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x4e01c)) (.fork (leaf 0x1762d459833) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744681d) (leaf 0x13a844))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xbbd702de)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa33462845)) (.fork (leaf 0xf61b43584b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23a473869)) (.fork (leaf 0x17e2844f88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe619431843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021c437869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1762744d81b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0x120810))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1722644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1da394668c5)) (.fork (leaf 0x1822f45d8ad) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1cc29833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10aa13) (leaf 0xde1ac33863)) (.fork (leaf 0x1722d454839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12b826))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5)) (.fork (leaf 0x16e2d459833) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xb8d6a236)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a472869)) (.fork (leaf 0x17e27c4781f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x1962ac45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14620c11803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d432855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c71863)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15629451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746689d)) (.fork (leaf 0x12e25449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x20230440841)) (.fork (leaf 0x1822e45b839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10c17b) (leaf 0x12a824))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b448831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xb4d62234)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e27c4780f) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469893)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2b45582d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1b235c6a8d3)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c6785f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be3646b897)) (.fork (leaf 0x18624c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10714b) (leaf 0x5a034)) (.fork (leaf 0x1762dc59893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xbdd742e6)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13224444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6a054)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1fe37c6789f)) (.fork (leaf 0x111195) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3582f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x114a27)) (.fork (leaf 0x14227c48821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x11218f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21b43582d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d2394718c5)) (.fork (leaf 0x13225c4a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1cc29833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1c629c51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fa3746689d)) (.fork (leaf 0x13625c49883) (leaf 0x132834))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45b839) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b235462855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc60881)) (.fork (leaf 0x10e1b1) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xb6565234)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a473869)) (.fork (leaf 0x17e2844f81f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d439855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1111a7) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1021c434851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc5a899) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x102145) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b232462889)) (.fork (leaf 0x10c16d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844f89d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1181d9)) (.fork (leaf 0x19a2744680d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc59897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c678c7)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16a2744c895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a839) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x20220430841) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xba56d236)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e2844f897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1b633c6588b)) (.fork (leaf 0x108a0f) (leaf 0x122894))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x15a29416825)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1ee3cc738e3)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea39471865)) (.fork (leaf 0x1422644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x124898))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10615f) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c53867)) (.fork (leaf 0x1422744a81d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xb8569236)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21d432855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374668c5)) (.fork (leaf 0xf61d439853) (leaf 0x123896))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45b899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea35469855)) (.fork (leaf 0x104a07) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c456891) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c718a7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb4561234)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63746d89b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15a2ac4682d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be36c678cb)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19e31c4784f)) (.fork (leaf 0xe618c29833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235c69897)) (.fork (leaf 0x14624c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x5702e)) (.fork (leaf 0x1762dc598a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xbd5732e4)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c63897)) (.fork (leaf 0x19224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x73066)) (.fork (leaf 0x1e62dc59833) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x10613d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023846c8d1)) (.fork (leaf 0x16e2644b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd619431843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x12223c46889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1d239c728e3)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae33c63847)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215429845) (leaf 0x19222424809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22c454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da39471865)) (.fork (leaf 0x1722644b889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61dc39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021fc3d85f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e478881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17a2744d895) (leaf 0x139842))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11b806)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2d452895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ea1d439865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15229c52889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619430))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc3a873) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x102159) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722dc5a839) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea354698c5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c456891) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4e821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43b869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11562326a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61ec39853) (leaf 0x12581a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14622c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xbc5712e0)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca33462845)) (.fork (leaf 0xde1ac3184b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2e45a895) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439865) (leaf 0x12689c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134838))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c436869) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde19c17827)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e635c69853)) (.fork (leaf 0xf61cc3583b) (leaf 0x129822))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62744d81b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb155b2b4)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d232463889)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233448851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b22644a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1ea3946a8c5)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61dc39853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45a899) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x1762d4598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422744681d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xb956b236)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce38c51863)) (.fork (leaf 0x114197) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x16625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021f43d83d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xb5563234)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1822844f891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f636c6989b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635469853)) (.fork (leaf 0x1021e434839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b44682d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1ba36c6a8d3)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c63897)) (.fork (leaf 0x18628c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x5b036)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11d80a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12de2268c70896b113463744b1889a31b2252c3f718a1107620e8c40891b107461f4431886230ca228c43118610f9e611845107ce305223fc451182111e6579859c88ef2bbc2bf447595de15f2239caf30a7d0606578818082c72bb40b1416195da0582051caf10145028657880a0813f2bc404f409395da024a023caed008d11c65838aa5104a27ca237c63f08db190458b446b960a201c50289bc88cf201c502883c88cb047457b44639bce00046f4445f99ba1a0466f445b8e9e1d443a9875506e622ac4568b1688ab074457d444f95e205f40c04437811a0222206caf90d962dec36444059892312c1f6c57915f90f26667837919a105fe6768cef02fb2bec0be817f15fe1a3458343c399ba2d2c66f43c199f60e8467e40d58b9a03545804107997632e46468b45191d03e665180f91949002e0058cb5194632941df800b0892113465a810718c631cc642800b089a0fdc65a8107196e326c64e8c8d191e3204638845518c10efe63b8b4318f1041e6528ca318b22ce462d400b88b6041c2268c750892319c21b8c57083a311c1e183c107920fb420283bf00163eac7d48bd68017002c5f243bf877e2fca202c40517f90fb61f68c0a87930f2460d43c1878230aa1e1c40d1871041e226844907ee10742188c89191631dc63c8c7318c6319462c8c5b18a63104619810707ce0f0c6098c15181e300c0cd8c00820f308c60e8c1f020e113a22dc44d08920fdc64f8ca1191a323c2298c8518e6319422acc5118922cd46254453991e323463b8b3f18f111462288bff06ea3002228c3c31805113e30a8af6889b31a41c18c6a88930fdc21b8c5487ef112422683f707ce0f0c6128c27183e304c60a8c0f18060664600444d886230d2224c41d188510de21b8431081a30da21bc41d188910c66168003185d107661d8377187910361e083f718510f061e483c118310f261f683c918110fb620283ed17f51016202840d1f523e9c5ea440d80162f8a202c3bf17e10fde1e083e7182d0f061e483c1180d0f261f683c917f10fb61f683f71f4e3e945e943f780162f821f6c3bf17dd0f9e1e083c318090f061e483c117ed0f261e483e71f4a3e8c5e843e780162f7a1e4c3bf17d90f0e1e08bf507860f247d08f9f17990f260058bda87870efc5f443c187820f0c7d18fa1179d0f0e0058bdc87832fac1dfcaf117cd002e5768bd8801300245bc800a876300245bb800a875b00245ba800a875700245b9800a874b00245b4800a800f00245ae800a800b001459380068743001459280068707001459180068007001459080068003000458f800286f3000458e800286ef000458d800286eb000458c800286e72bcc5778b1286e32bc45768b1086df2bbc5798b0e86732bb45788b0c866f002c5758008866b002c57480088663002c5718008865b2b74005432b957a002a194ca4d00150c9e525800a863f29240054319930a002a183c83b000d0c1641c800685fb20dc00342fb906a001a178c833000d0bbe418800685db20bc00342eb9056001a174c829000d0b9e3fb800285cb1fcc00142e38fda000a170c7eb00050b7e3f2800a85ab1f8c00542d38fc2002a168c6a9000d0b3e353800685871a9400342c18d46001a15fc6a1000d0af634f800685771a6c00342b98d32001a15bc697000d0ad633380028567199400142b18cc6000a145c66100050a2632f8002850f197400142858cb6000a141c5b5000d0a062d9800684b716c400342538b5e001a128c5ad000d093e2d58006849716a400342438b4e001a120c5a5000d08fe2d180068477159400142398ac2000a112c55f000508862ac8006842f155c00342138aaa001a108c553000d07de2a8800683eb153c00341cf8a9a001a0e6c54b000d072e2a480068373151c00341b78a3a000a0dac5190005069e28b800283431454001419d8a26000a0cdc511000506662878002832f001c2868004832b001c28580048327001c28480048323001c2838004831f001c2828004831b001c28180048317000c27c800082df000c27b800082d7000c27a800082d30024279800a82cb13ac004415b89d200220acc4e700110556270800882a71304004414f897e00220a6c4bd0011052e228800882930de4004414186ea002209fc373001104e61b8800882670dbc004412585e20012086c2ef00090416176800482070bac002410185d2001207fc2e7000903f6172800481f70b0400040f7857e0002070c2bd0001037615d800081b30ae400040cf8566002205fc19b000902f60cc80048177065c00240b98326001205bc191000902d60c680048167062c00240b1829e0002057c14b000102b605f8004815702f4002408781760012042c0b90009020e05b8004810302cc002407f8162001203ec0af000901ee056800480f30214000407581060002039c081000101c603f800080df01f4000406d80f60002035c079000101a603a800480cf01cc002404f80e20012025c06f000901260368004808701ac0024035806a0002019c033000100c60188000805f00bc000402d805a0002015c02b000100a60028029000d009e0028027000d00960028025000d008e0028023000d00860028021000d007e002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8400f800f001a076c289826302fa2d3c1028afd089e15cc0c3801d015216fc42080a30bfa1504309874a8b472d9c244455f8e962bfa2abc38509051506431888f0ace155a225cb07103e0b8c173436b956620944864365960e2acc41289f5121a043c28c426795f2027c1338af7053215645804363821e141417342ad96022bec14981db043a098a050caf50c0618d43198b070b9a0282155c5af0b62157c2a0810f06e505a658085cb159a1e8a0b2c5cb159a21044a341598bfe182417341138b563e02053c5ab1efd02862d185d080371714581401980320594027802b003e112c58581130b32003405080a700360ab41b58b0915f605644c08113099e2c041b183650b7211040b487d503ae089c15545a589a216922d3ca0314022c5a14ec7d5053a2c02225cb090032059401d8af900722bd4027802b06ea169c225460b892a122a173c9f9160d0a2617382888c130bec182885e8c072bd43db85bd0bf917fe17482eb10bd16a657f82050bfe2bf2166c2cd0b5117fe3a8874a8bd32c1c2d78af90f6e1f54282810f057a164435685b10bc627e42f3c87710de218a2f1c2e306de15b457e45d1960e2bd43db85bd0b9a17f412786330c6a0dcc58b88191526283c4fe45cd95922a7c3e98ade8b4717345838b170b4628444fd45cd960e15044f98a11153e2c5a2d4c80f16090af657c86c7057a1b12087c10f15f115062a08b068abf2c1c40c82fb0a8327d45e589f882cb0594584451984a6157a280c2c3057e1b0a0b2c02f00762be401c8af50032044c006801f0b320284053801b06d62314585856f12b2260457d803d0a02150414e85910a320064089859913021404006801f0142029c00d836b02ca0d8a2afc55f06e515064c081130b322c042de87d50c4214640b283628a3321e443988628a0b16a457c45018056013c00c8113001a007c2cc80a1014e006c1b589810a2616e40ad836288eb2bfc2bf87030a31112e2d98b010f6e16f43ea85a10d5a15fa04fc09f15e9043e16782c10d85027e4ac85790ac5006622585cd15ee043c04e8019007600e4027803d005e00ac016800315f6076c2898b4f013e08745848afb03b6144c5a78b0702fa2c2c57a83750b72110c4be88250a9211cc2a085010b0211d426784d11602256442085cb128d11d65838b0b15f22bd41ba800f0ade25640c085af0f6e21042e588630bfa223c11c82e111b22324127837306de2c0c28284750d5a19b42e8455f8abe0bf442f45d18dde19aa225caf70b9a2c2c087809d009e00ac57d81db0a262d3c04f8b0900762be401e8039005a160c2ac8180813f008400f800f001a027c22780a90896061a2e6cb0915ee043c027802b06ea16ca2e2c33f16be0d022afc2530abd16e657d84410a2516de79283e31e4d16d67b5849f1ed916ce57d81db0a26110c0be843b08e223322d8c86b10ea218a2d7c861176e217a2d6c929162d16ae7bd83ad1ef9099e1338af48b23164457b45a9856e0ae436145a789aa16964ac88410af9168e54989d10aca2c5c51586d3149d15fe466857e8b431e845d487a68033006457b803915ea0fb401d8af9007a25642b187bd15f916764498a2b10c5166e15d83728b2318845c686228ac7158c57a458995ea1edc2de85fa8033006458445878b8a17ea2c2c2850e95160e26785591601152e412888a83032c040fc8262814b0dbc04ac6ad01270a1436240198302027401c8af507da007c006809f014a024c00c8094830300ac027818102fa2cdc0ed426792b2099c3db854a8aff232c1b741db83b62bea2bec5bf0af725dc4a345798f7a2bf22b7ca2f146e2c141c284148acf096c15f83728acb22444498b1684cf2c0457a826708ca1f142b1c5fb171a17e22b0c7bd15f90a26144836e87730a04284837305e2217a1dbc3b716be0ee22a3ca370a8e2db420a455f85e20dca2aec17b087607722a4c883176e22020c0c03915ea0fb401d8af9009e00f4010801f005600b4007800d15f61564580818116022bec15081db043a098c267855c83030a640ed8513087606040c3801d015215222aec8c51615156657a87b70a95151e5178a370a8e2c122abcaf90d86218c16185088aab099c580450b90022182238cb070a1611c2131c2631601154e468836e89870eb4261409d813a166c57f4551870a0e2c2388b0a8a9f1214585454d907e1ffc430454b95ea25642e585fa8a932bfc2cd809e8a8f0df420c454386e6142440b88888a7f02442bd8b028a632c141d983bb01760f7c1b8451d95f605ec28dc43b08a9146657f8aa90e81145e0bd83cc84d709ac5ac82668a2314443f34515947a144e0ea8afa8a231d9c287c7650a1114364428bb31111142e4cc899b06dd142644a888f06e5141e58084cf0402098a282c2e706de267c4cd898f16162c1424a84828a0714b444a886489ff17fc57a44fd89561202257c4af156e2bfa27dc60315e913e625584ad0e8d13de093812906e1126624c871a89eb0c8c190833889e73e747d6446388c637ca278c4631be113be2318dee89d7118c6f644e988c637aa1e0c3c11a0d139e1e08d0489cb0f0468144e18782340226fc3c119fd05fe0bf8cf889bb05fc67b44d782fe33d2266c17f19e5132e0bf8cf087930f2466d44c787923362260c3c919ad12fe1e48cd4897b0f2466944bb8016332a25cc44d18e5)) (q (ReplayFast.packedGroup 6 0xe7419c42f3884610ac58a4153915222bc1b9414f800a054c0a782f288872bdc31282410c4110a64dc8b0487a319343278b1686cb281c5018a01140a0dcc32383638c922c5a17ccf2514123c9a172c42916110b8e0ae83b685670be420c42259612106c5b18414840b2c0414c826a830f0f5c5a783d0807725a44ba8b168073048c1b9800509ed00be36d86d7162d00b636c86df162d00ae4698552803300e401788c500322c2c1028b0880332bdc4628b0b005e00ec57c803915ea012c015802d06ea2bec00c829d02d202840918aff16021f443db8b09160213444ac85cb12e61e8c0c38946840b2bd426889590b7e25dc4208946830f1bf437d8165908a0dba090cf6b1eda16d45408b02814b24b44938372813f2bec28a844301272d340eb403d8ec22c5a017c02f118a2c2c57d83b9160e2bec016802f007200f401d8af90056012c00c809301422314585809f15ea15e40c38959009e000c1ba897b0242141417180a5147a14540eb8b4d06c9029657c8b0b030e2bd42bc809f024214144ac82e312f62bec1b28af91616061c57a8579013e04844ac819305120292090caf512b20b9208bcd431ab102a62c587468143048457b4093805a00e401d8093005e0064025804f007a000c01583750142045c57c8b0b030e2bd42bc82bd05c6141457f8afb12b225f42d780a9013e165c1b284750fb21d2c3a182b3044a12b41b7854d10022c0c582837f092a12243808205160102a657c857915ee05a409182a916022c240b28af9057a1ab4087850515fe2c1c559882506c627dc37e80a88a332c241c884390555112e1bf860a87730594584436595fe165c5838365156614543ec874282cb0e4421d82aa822f2bd457c857912b2059404f8aff15f22c2c0c3898115f62bd41dc847508961f6408b85bf0549059657d8af512b22bdc0b4812305522be45808aff15f62c2c0c3816515ea2c043db83b885cb2bd442085bf10c617f4317850885c30b84172886082cb2bd457c87b715fe16bc22581650b1e0b8428c8aff15f21ab437d85850d8914661b785c30ad217ea1dccb07156625f42d7882505c20994486858f0b2a0dcc1b78609100e1a2c4fa8b05147a0ab2132caf50a320ee42fc416595ea096c12885f882b325640b2409584ca2c02049cafb00762be40498b09005e28dc20b8443082a28bc582815901422bfc1ba80948a030ffc58a4095960e1544345857e81270284027803b009600b40158039007a006457d8375012a2c04049816888eb2bec0ed8b4f0a2511c64fb8bb313f5112e2d78373100e2c14156841388762c22049caf915ea024c3de8afc85c7140457c409395fe165c57c82e30fb211d42bf828b012505a657b8299024502560508aff0dfe00e457a803b15f21edc01e8375155205a43e685970e8202542bf416981422bfc37f803915ea00ec57c87b715f60064025802b005a2bdc09182a9053205a21b1caff15f214142808748862719d433542ad9612104c5b584168557104c58442a5847e093c313415b9eaa0eac7ab41598a8e2c22050c019007600e4025804f007a00bc015802d06ea0d8c57d829d15f22bd4001815915ea2bec1568b0708962bd457c8afb053a158400180a105260a9457c8af50b7a1684356857e81432bd457c8afb053a15841568b071302076c289851502fa056c18989590c06093c05082ab104a1522225cb010526076c28a817d15fa15b423841599616061c4ac815902f6075c21d8b0882b32bd457c8afb0ac22c1c0ac8b4d0526075c5808a3d0c06093c0524159960e2c2c57a8af90ac2076c0c0851502fa180c127815886c700b401c8af500762be42b0802b0096006401e8afb053a2bd44ac856285132c04149818084730e1424540a58b5e2be40ac850506e608e43fd80a482b32c1c2d78af9104a056415e83630d5a178a0acc5af15f20dcc11c81590ff60a241b786ad0d890dae7928f27142a285c1b940a1960e28ac51a8a371612105421a899d01410b8e2d98b08855b2bec0bd81d708762c2214ecaf704cf0a84091422782462bda08ecaf7166e04720c3c56f1611027604e859915ed044673d8e9081530b8c1b740a79dd20e9477540a39eee029a00cc0191611007657b8299023900664628b0b00722bd400c84d1099e2c044ac85cb108225b44a34019805600bc00c8afb118a2c2c01d8af900722bd4025804f007a00b400183750ade099c0548599003a2be4585856f15ea25643db8603049e21044318509057a028c3c3857c81472be4585856f0f6e0af43568505021e210443189770b3216bc05181110b2221bc0c381110b322bec11381d7087617a20c3c96d15f21edc57f8b0b0ade2bec0c3817d0a0a075c28c843b06d62c1a0c3caf90f6e2bfc585856f06ca10ec1c8841281472bec0ed8513169e110c225836f047100761568579003a044414e897b014618bc2df862681472bd44ac8af90ade25ec2c885e70146141457c856f15ea2564051810f057a2bfc57c856f0b5e2bd42df88410bfa15043a5822505660dbc225843b0722104a054caf512b216bc57c8af7023a027414c82a9166e2c0457f87b70b9621042fe8863049e223c1b982bd0a0a1ab42a0874b044a0dbc17040a38a122104431401d805a00ac02782ad15fe00e457a803b15f22314585857916021664001803d0096006457d826712b2) (ReplayFast.packedGroup 6 0x1eac288415186f205d40a8408986ee030c04d808884732c2c24a823886270de418942e3960a0f8417143659402280c1e883648b9b0de40bb8150801300242e645a983f216a2233c00508cd048e57b80670086048a245cafd0e462e14390419f87420f840b981df02ba067a242cb0b09162d64242411d823a0282152c2a515ed0ede1db8b0481830e0c060448189022c2a371c48b16150f361e68b068dc31d2457f46db8e8a2bfa36bc71f15f91b3638e8afc8d971c8c57e46c98e8e2bfa363c74315fd1b1600387e68d871b3457c433b86762c0a1d5c3ab149d1b064dd8b048d7b27d458346b993fa2c1a35bc9f7160d1ace1d68ac08d63001441e46ab93e62c1a271c9fb160d0ec61d884e281df03bc57a45fb8bf62bd22fcc5f915e917f62fe8af48d531e8c58046a78f3e2c0223cc09d08f11a460be8af30d210b1600082c48ab7000c2ad46a5874a26221d9c3b316091a8e1bc8150867b0cf4581433f867e2c0a1a1c34316050dee1d2837a86830d0458146a187421aaa34fc377011103a60748af481e703cc57a40eb81d62bd2076c0ed15e903c60788af4806f0dd401b41d783ae2bea1ddc3bb16090ed61da8b04879f0f3c58343d787ae2c1a1eac3d5160d0f4e1e98b0683a7074c57d41c983922be20e1c1c315f11a760018076838b071457c41c7838e2be220dc41b1611105620a8b08883310645844417882e2c22335c3790cd508de11b8afe847b08f457f469b937a2c1234cc9bf16091a5e3648af88d271b0c57c468f8d962be2346c6c515f119ee4e08b048ceb0ec456c466994de2c2a333c00915bd19963d28b008cc71c6c57e4659936e2c1208dc11b15ed046608c8af68907120c585426984d22c02135c26b1601189e3138af68c5718ac57b46218c422bda314c62915ed188e3118af68c4b1e9c58045358c4a2bda276c7a1160113063ce8b00886300242764045808a14d457c43bf89820efc6618cc5197632e40838659077e330c0838cb91976331431b8af7194a32a4649843118ee035463c465995ea04bc57b8ca31952324c21884b598ee177463c43bf8cb212d46528ca3077e12d465186650cb2198c2188c9518f612c42ff8405091a114430d847f181a2cac6074665896a328c32c8af5191e324c3318430877f323464983bf0861198e63b80c918f1198675480a51d5507060e08af88cbf0bd417b83388cbb2bec0ba84548abb2bec0b881df03b50e264bb8841111101a61c48338809301a4024855c823f047c57b461b8c36308225ac4b5195904860908f708cb704847b74659896a32ba202c405189917fe2ff8c5c8caf079c57d465595fa1d4c38f46539b1e1d5c6c846519612109c21e837d0835193e57e87510cf21c8a325cea9123a3aaa320c97115ed18fe00283708c3f373414b8dca8c0f36746cf8d8f1b22360c5ad8d7a8bcb395c44b8e588b6b1d0457f453d95ea03ac59d80e88a3f17643ce443d947a10f458344fd82f60f52032c0650a7a2bda25dc5090b6a0dca0ecc1d915f512de14b87cd15f62bdc223806308a912960bb8afa88a729e453b8b16883f13f458542a98882107a14fc52910c10a5e14b829f05522bea14fc7d515ed0a5e5808297053e2bfc3ec8af6889b2c0413980948893080c100833887ef165c31043c9869a247458143c386ea147a1e0cafd0e462e6438f417f8cee1c6a07ccaff0d121d443a240f5917a22e41b740d7928e2efa005c3c30c3e0f040bf841d19d60f2425b84a500160fdc224844d199632e46668c7708a603d463c8c77197632e46248c4b01ae179457a40f598a2319407c8c7918ee32ec65c8c5918b603d43038af681f331cc6308c71190e326c07c8cb0894b129464084bb020e325a25bc4bb020e12dc64d8cb30016333230fcd091a250f0e6938d250c3e34541e18d168c3f107467384dd09ce131e6848d10883b131c30f84b51966107425b8c9c8c3f332425a8cad194632946638cbb168e32e225ac41d1932325c229843187ce31f220ec3e7094a320a1f3c4b50c3e18fc20e84310c360f9a31fc405189d187e2ff8c5e8c37186c57b8c1d0a7a307a30dcc1d00ca307a30bcdd9000e376a30ace13000a3852309ce21109a388a308cedf12e63b72307c60f160a3d0c5188f408c1f3d041728f42824304847b685511ed5048658281211eda125c7b5412182422c2a306cf8d07623e3a25ccf9500123e5a25bc4a5190e12e42ff844918c5129625b860d080a1292306c5ff18c110166248afd1896101429f8af48c1738144138e06846b08d457f46098cfe1c6a301c17303be0762300cafb03c6015c28945ff98b2027462d45e9997232ec328864b06e507567288e651cce395c72c8e4b16ca390a0e8c84712b2149c43040b595f6074405a81d48bc714bc4ac85ae8ba30e0c1b845c592b214bc422886085db2c2c53e86eb14dd0ba658282ed05d226da2dac80510d116ce24b8a51091516c63a987510a11161644c85848b5715cc39245a18e422bf22ccc67f0e410fe679283f91e4d161644f83728aff3c941f48f268af32c144de8baf137d15be2b187670ac915a64758b028ac71dac3b785088ac3363c6c8877315f9125e24b85511609121e2438b0a8aa71b1c57c4551951e2bf22a6caf70c4a110c2a3c63106e515063008af480cb019457d44d187be0f841b844ad8196033419c4489873e))) (q (q (ReplayFast.packedGroup 6 0x1a7a44cceb71d9121e6580829904c521de0fa81b90c4521d614a818090e314241b9886b902e222a42fc80710c9217634681f70d1d216e78588519e3a3cb21e4c3c906e1213e387861102261c4426380a309cd08161028b0087b70f6c58a420584e6081241ec75306e520ee36e86929073218c5d58864906f2c2421d82aa906b124437148338ea61b22418c7530b1e1b22417caf50a56218c408821717061502291c523078508464058861042221a2416c52b0c621502415cb09084e0892414caf70c5e16343134823884e0aa240ac815161120862978a2f10c1207e57a895f0a5e2bd42bb87bd0bf5205622082aa90270dcc18282ef0cb1127e548849f1605204610b82110bf9203e33182510b41201657a862f0ae613fa401cb050fa21f7a3ecc7d915fd1ffe10d821f08a91fee3d787eb0f511fe621e844111011fde10986928ebf19f451286588eb31a2437041c995f2070c5a481c8828f14243af8758828b051c0a28b148feb13045ce86a88fe7162c317862c8fe3149c1e147ef8f921f4c2d347ed888614d410b87d088e311c458347eb8d5e1ab41b747e98a520f0a3f3c1770d451f962ec8af50f6218bc2b9895909fd1f8e121825b0c4d0c4e35683128fc30dcc284881911151f7e582867b0d32201c33e837285f71a6417d84288fbb25444ab85a688ef19f436640919606024423b47db931a263c1b747d98b161d4c3eac55f17361b22027c04f00ce03c23e8ca05140e0dca048c09107db0fb457a4387852e0a4c354409395f6024c2894069870e01a2147c28f05462c52225c44b16151f160ff81fd06711efe3e487ab0d511eee139827f0d511ee60ba86a287330e6c1cc83388f5b077c0f183708aa30a4c139826c830f061c583449f8aa2127c582435d86ba258458147a7932626541b747598aca1d6428447a595ea03cc59980ec8f47023c07747199e0a3c6a385cf051e2d13ae77c8ed509d51c267578ec08e0f160474f47059d0a3a7a381ce851d311c0672e8e72891b123472346ff9c66391a30bce331c99184e30b86128df336546d546f79b2a36c2375c3031afd1a566b48d7e8d0735a46c2407780ee356225ec4bd1a69187e68d8d348c2b12f4697460f9a3634ba306c60b0e163ac2305c5810e123a6a2c0c5810e0e3a1a2c0c4e90e0a39d2274c4cd0c3e397a266c48d0c2a3922246c581091a13342748dfc8b03182c71a448d8a8a12343818dc28a8b137c3808dac89bf136c37f8d9689b70c0c37c8d8086070c0c37b8d6a860701dc3758d5a80ef13643418d4480b30084011800315ee13dc02c80a1060601da26cc4bd09be34c221bc377002613d421b44bd82b612f468e436792fa0d9a265c7db0a890db65218694855f2b542c0416d855e05b2026c36d0099061626d818486af13641ab416789b2059a1f3c3e70e3111461f38ca908a2183c660415b87ce132c3068caa8243056c090471382b61c4a387c70f0e251e867918f328f3f3c84799479d9e463cc23b9cf211e611dae77f8f108ecb3bfc78747639d9a13c23b0cea71d791d767528ebc8e973a9c75d47499d4a3aea3a3ce7b1d251d1673e8e908e87394c73447419caa39a2398ce531cd51cbe72a8e6a8e57139471f44639b6e118a393cdb908c51c8e6c68da08e43362c6d0471f9b1a368a38ecd611ae9002e0058d508e37002c6a747199952132a1f3c71907ce31fa38ccc7b192912e67c284b889cf3e0c25c44dd9f0a3e22263cf831f110efe1df8d3888ff0efc69b400b877e002c69d441d88fe347a1dfc719098e139c26e83bf083a33a238cc47f1a451c5e23f8d2089733e1c25c41139ef2044a090cf6902411c4e7b381208cb73d9432d47119ec6196a0adcf3f02b51c3e79e815a8c373cec30d46119e72186a2ffcf370bfd13c676d84f089df3b6427740a79dae029c3088ee2814f029c777470b9d2e1c2674187079ce21c1672d861f9c8a18563058e3089cb380c27244e19c02138226bcdff09ad184e6fd84cc8c1713a430986151bf2182c70446158c2a385a309c6131c49118e6e48462897f371c25f44b19b8a12c230bcdc1091913a638184e90c2e36fc30f8dce8c2f185c6ee47039b521c066c986ff9afa1be66b386f79aae1bae6a086839a5a137e25e8d18899732fc22844bd8c1e1a0c26f84cb19c232f425e46839a12342a307cca70c1b31ec6484405981e1012279cc0d080912e627984b90c1a3e4a25cc4b91f3513ce279860f0c1a3e42307c4b91f31056e0ad8f530c1e3d220adc15b1eb9186e30d8f510c1e3d1a30dc15b1eb517fe2ff8f4f0c1e3d122ffc15b1eb113c627886111dcd13c60538ef289df13bc3088ee489df029c77844eb89d6184477044eb814e3bb2272c4e509d6182c70844eb8c2a387a272c6131c59138627084e50c16383a272c6151c3913863098e2a89af135c270860b1c19138630a8e1a89af184c71444cd899a135c3058e0a89af185470c44cd8c26389a231c463099a187c6eb44cd8c2e379225fc4f1097e187c6ea44bf8c2e378a258c4ef0962187c6e944b18c2e3782246c4eb091a187c6e8448d8c2e377a23fc47f09ca0efc67284d688ff3424687445188a2138426684bf19c511466848d0c880b12c42ff8405091a114423f861a872f1a0c57e438b872e2c1c1c58991160914467a5843d1e9900e62cb8af7013a163c01c43d1800e) (ReplayFast.packedGroup 6 0x2602521caf5191e258a51ec61110b7203442d4a379e5a1842301c60315f50f561e6810107a912de46188c706dd129625284b691db109447646079b3e181c6bc8d82946b09a459e826294632bd43de8a249457034c01b4a2987de2c52512caf512b214bc2fe45019e4a3c9c1fc85009437363c3b68d908d0327443d2415f82be1a0457c49d18186031419c43e387c610045838371142a274250cceb714233cb47648f1d09de283e4068f0a9417110422a46758f6628b433a49fd960e10ec1e649fb960e10ec1ea43f187e2282458349f98bc2177c1b749f796060b2c4f7411b82322cec08d49f592b6254c19f49f3960217844e949ef96060d0c599833c93db0e9458b49d3831605ac4e98b0093cf1f342da49d582ee2bea29fc67906e50fb629f83ec93a71ebc3f586a6938b271457d49d180060dca4e5cafb03ae2cb40ec49c9852e18024e3c95b12a60cea358ca190d61271602b89c1854211523dac5d915ed156657a852f0ab103b657a87af0f6a2be402080ec937f1ebc3da81c2872f119403e811882bf057c1cb8b0491bb237429f833e819303242ee8af68ddb179473041fb8dda07ec57f45478c5e151a4dec84112b2251a4ddc12b025a2c522abcb0b092a155a4b1c10702b624cc65145d58baa1abc29d87e891d32bec0b981df03ad22ce3328b950c49213e4ae8963162d13ce42784f311d1213e58284f31e3e1e844c2884e883b117c6958afb15f2345c46a841d1a66351a455c4f311651d8e279884e8a2322ac3b144eb8a2222ac27545ff89e617fa053c8ab014d1c5e22f87168c270f7430944d787ba135a26fc45f080a137c6d844e187ba1382395c3dd0e5511fe22f847e9373117c20e44bd880a117c25e43bf88be0efa2c0c40507ba117c2c08e98899b117c1ee840509991236202845f07ba1232375c45f080a1baa26dc45f080a136a305c40507ba117c30544e9880a117c1ee84e91ce51856202845f0c29151622f84050a8926de202845f09be36aa03bc45f080a01da26cc45f080a13620adc45f080a056a083c45f080a041a181c45f080a0c0c6c2471d80161c72383c45f07ba1014383470f89e61c3a090c4f302411c4e27987128c3713cc30d461189e618423b5c5110ed51d96288876489df22ac27744f191563b3c27849a18a223bea406c5111df9170e2e185c706dd0b3640682cd160505e60bc86a2933f05ec11e499d8c0e358c6b6476d8ee21db41b9499b95fa1b944ccc7530781070657c82730381265e51e82aa81df03c459480ee932b10ec0bb845493272c2422082aa8a7f14fc57e4637997618dc65c49918fa2262c238498993161f4434c498796020a4c13449859e5a3cbc17c8f151e31149657c852513031ef434649739e4a250c793496f880a117c695807692d32bec149896782f607624b2ce4b12c338bc71b49559a7a235436c8af8929f13cc78f88e70f421c4c308894d8226252e38880a3129125163638b9f0b69237e5838471104a169c51d86aa907f20fc421836e8ddb1bb457e471b94120fcc583400b88be1c6c46f8d29115e251400548df88fe002a457c8d51a2914465848ef507163bda22fccdd0a22337466f88af08be2bf2457c15f15f11446582839719bd13ce2888b08880b101446f8af50a6613ca1eec3dd115e2c0a455ced31da222ac4b28af492933e2c25c4945883a0efa45bcb01018e0a6445b405580aa006401b4943944a288c1b9493b95fa2bfc3a9893b07cd250657e8aff0ea6195449dc23f0d9124d61ac835b1629081658080c704091d7e3af8b04926732ec0978cb89263174c2eb836e85d70bf4175890c906320c457f405f80be2472493caa9156e1b8a48ec03f006d246e0e682130c452466339868c8337066c0cc8620922f189c0e58620860b2c141b987df100e0c14434482d95ea18c4295882d122b2e0c2fe483395fe162c41949138c6618d458b482d905a2bd223bc909170611da488caf706e614e42a6490f95ee18bc2c5862680a70064029803692172c1457e818f032619f43ef82d10b4111de57e875108ed242657e87510cfa1682483ca3105ca2c1247fc2c911ed0bbe43182ef10c123f633182bf0dad23de16e82c4831304941a98370809b01340c446398c7618e458b48f59612109c20a485f8a12217c1b948f3884e2c12478c50906e6201c43445758aea12ea450c8a110d123be2cb874c91db108458a48eb96020a4c13148e99e3e1e8442788e79e5a3cbc2db8f131e31239669e81f11a7d238e0be86e091c334ac307449b8936130a24ec49d0761114674e8eb287cf2bf43668b970dad02a657f85090b6202a2083c3e7020e114246fc4f3008a101246ccd3d0daa34fa46bcf25144a3c9a025c0ef009603aa46acd3d03ce34fa0e4caf906e21eb402081c891a31a9458b48cf95f219e436a868e919b35946b6455585321552465c6c9057616d2460c8851762221a45ec539110922de58082730aa922d67408e8883a7015c0e948b3960e3c542db87731e3a3cb442748af9bea0b346fb48ad85920ce2455ced106ba3b4a1eecdf5101a37da1edc3dd07b522a66c7876d1b2109c613b8271162919b6336866a91371d3c44d48a196fe219a44fc67d140e19623accaff0ea21d6213cc27315f209e42cc8afc828732ec65c813d02860dc2160c2c10b41226e3aa8b168d3f3a8475b408b8116)) (q (ReplayFast.packedGroup 6 0x39b446446079b12181a59ecafd111e225428485678ae6159c168459b852e095c35444fb831e065c15b8afd0f62198c2d085730b350b4627f8b7d09f50b0616882c096771d5c1238afe8acf198c2b386d69673055c3dc4b379aa607ec6aa499d95fe35ec6c3899c8bdb14d42f683c2966b3c64541ceb31505212e5078f1c90932124425836e96672c14502867a8df31be43094b2f8b9225644238946965b1c0c3844b2b909a1fc2593cd8f048a3642563c29504e6031c267826c89b3032457b8ca512661362521cbc1121912d6483841682b703240ad8a42819331dc63c84b501922bda37acd6f1b062b1a0fdc1fb0dea2c02592c7c11c9d15a6581895f0aee15a2591c495070a155c5ab86e2964323242ab4b1f94ee28f258ecda70f2a369258dc6ef0de20dba0adc15b020e18dc6524b198a4e211c4ac886696272c241c284cf10552c464dd81450a6917361cc85cc961f0b9c5da84e2961b2bd40948ae295e717243f84af1896236646d740bd817a0dc2541ca631e0d12fe0ab83b2810b0cec04283428963190c25844638c861c7c6c484631b3a1cac6d98743097e04443e087491c9e29a473287731cf22a0c3b146138c86184a577c643097d1c9e321872695db190c23144cd8c861332246c643091913a632184e895d719f42a34ae99e262c1c2728f1d09e61e8478387631e060be47964ae78922124c5454ae590f22bea1d8c4930761261e58084cf130d2b8e57a80410f492b86584839108312b7e36082fb05a20dca56ecb0906fa08be2138418845308bc114845480e301c403a823487b305ec1ec4adb80ca115242dc907084e0bbc2978af88e8b38dc72881d50e5e39e43a28e8d0e923a845348eb70ee629dc42d876295b32c2c46248cd8b7a1ec43d448399b3a181c32988cc8977142425d852d10712b5e1f8871b06e10e2e1c58b0895ab12bc25586bc95a31db457e49879602261c59e88ea959f34f436e8d3e959322a457e48a39cae228c72c4ac79b36358c34a4ac39e023c1a530c85d14c21a3a560cb070d562f1c35e4abf9e523cac17c8f030e150f8e7928f27142e0f8a55ec6c316fe1a3a0afc15f15f92aee00283729573203430740bb81760eea2c9c5930c412ade583817b13f92abe04c8a4482a7395c0a98e5895472a8c5834aab82fa1a2c57d8b07088e0f32551c4470a2d2a86323864d06d52a7e57f8a9b152f1d5436d46439b7a09fc6dd43bf877e34ac69943e39e4a0f8c79344298cb22f1c214421384260dca31ec63d0c860dca54ac17d14952a4e2cb891681fb03f407f8340952304940828340951f254c4ad89f502060cea16cc2d90589145e58384ab0a2d10de4e884368d832c143608bad0d311bd637a8afc951707940f08b14950f2ef44864a839d1a3cb47508f1d1d6e29dc5074a739a2e187c57c8d471a922354694860e94cf2abc333487590ea2c02490c29705261b222d6c9210b5928ce400882093432c0404a8b4104d11c8e54286b28e3f1c8c38f8d8f1b22361c6bd8b5b1af124662fe824f0bf5204e2ed86a6901b2bdc65184b5020d1fbe10b81cf0c511fb648e8af906ea00dc1b7804512311dae57b87ef0fd91d9658285a7162e2a1436042e585ca2c12288c5110ed513c6278876a89af13c43b244b18962135a23fc47f1a950efe1df8d4c8ed720343b544e5901a3c32053c0a71d5e3b1a270c4e107ba139472047c389c238f23e0c4e11c75029e05389a089df3b2c27745c18192170457b44b3956e12cc57f45dd8192177457b427f8f822bf43e1827f15e91f0657c87c115f9176e06485db15ed088657e8b0515f219fc519880f0d1e168411082c3102528d600a8a7293232644583498993122c12337c66f15f922ce4598b0081db1ec4076405f818a017a23bc47715f90e061c088fe8c6716f43e486330a691efe3df8b0089fb2c1c25584fc886f003421b48f785ea23da514c05d14cd15fe7928f270afe28a21f1c40307c51f9e51a8b00872b0e543f347f58fea2c0252ac6ef0ce61ab4335449789a6125c52a848692ab255469f461f8e2e187a540c2970f9a09aa3d1c7a315e9047e57b8099023d251614b82950867251457f416d82da10ca1c9c393072a0ce253fcb0b0912120a53dc52b10cd29e624482c491ef0e4c47b4a779d9213ba53ac061006d29ce1cc88f694e30bbc1b94a6f8cee19aa536cb07140a206c35b466f8cde1d4436542e5876a0eec0af82e50d190e361c6838f0671035606880d30671032606480d515e929ae57b811f165a0282534c5110ec9299e062891c930b26143258b02948b2bdc08f8b2f044d132e2658a4494cb3acc531c9a11d8a029a50eca1d1e4d00b669e802d1a7d1bf637e86fb06dd29861678372930b3aa41a98eaa8263009c0128cbb1972050c0988af50c6e2bda4a4cb051e023c1c78f87a10e1e044c4a480a30e2226143084a5d80021faa52dc4ed174a1a9a44ccea1113213ba52bc5b706d62c1a529ce57112e3962528c1cf06e5293e72b8b651cb11c2638484ea92973c2478f894f0f423c04387871902263cbc308894a82cb211c0b24a4d80c62bea525ca0b15f521ae4b6886a89a7134c5698b0092c72bdc4bb8620893f127c57e45cf92c6173c63c8107194a328c31b80c7191a056a4b1caf5191e032463c896281df03bc57a4a4995fe35e43298a479b0636624c0caf90a5e) (q (ReplayFast.packedGroup 6 0x138639384e095db2bb4270472b8e4e1caa26ecaed0e55044e08984dc898f044c263474796be1d1a5b0cb5f1d1d2cf65af8e8c88ff11fc5b243bf877e2d92577cdb515dd2cae6a48b6096472cf457a42e596920b922b1cbf916150f9e1f385628b931724595451f8a3e2c0255fcabf15e921d62ee8874958f07e45634a3596462c2a008c0111469081e0fd820689172f84580438f871e122a561c98f15850b461688af495e7211c579459b8bb6166a587cb0f160d175642185d4932b265457d46338c662bda37dc6fb131e1a2c189416382be058a0b0c15f02c12fb6020812903c6015c34e461397da184a1fec3fb07fa13da605c17d0d79302634589e696ef32ec65c8b7702852ba65748f2693cf2bfc2cb89e6980f163c3734285960a301458383730fa211ac1428b0e980b2c1c5038687161d0b5e16b82c4980713dc232417f82fe2bf25fecbfd14c526de4db8612973f2e7c7924a0d941a3c9a600cda517611ea637287a89543366437b43639e4a3c9c5098f2706d62a84506836297b72f6c37a4bff9d2a118a5feceb317f73a5474e4bb989ca0f7226fce95177112c626f84b0979b3a845e64bf9892a13d45aa46e795fe1a2c37386da871b0e342414bcb9d6e2f2a5fbcaf70b2e2c1c559890f0c4e245c3e88b0f0d721a2440d854696e72bfc21986210d161da60d3836e8a9b2bdc2a38b730a9915866c78d910ac21da25fac7491d4229a475b8bf394ee2fc67898b07160a3c0417c8ba290a31dcc4284117822e1a0a5f7cb01052a07e41314bed9ac626da051c61101452ca641e86da838f27944ef8432838b071c59481c4883b10745b0494b929622aa539ca7316c12d9e7318b6697c316f43e68be096d3283c5b44bdb880636625d4cafb1a56235426648b794c613c4202480d901a056c45b8c8c8cb732ec65c8bdb0285028e09085ff0226196c26e80a309712d2658283bb16920ed209bc29904d904d665c8135026d17463ec875906e5100e3298d7a88033c94793836b080610042e84b77800a18f2122cd8f1b2209145bb494f960e281440c86b8848f363c6c88a1b048e091431f40eb9e3a253c3d08f071e060be45d4406f80de03aa28fc7cd0a3d070e0f081c296f3139478e447380ca11ca561c6e71585195e72b8e591146195a2fdcb790bf52fae406815b040a32325ebcd1715f22bec69588d517ad2fa658084ad08991bb63768b6697cf392c5ee4bd5822e2f525f2ceb71d1229dc74e84f114ca10125f1cdb315dd2b5e7928ad71e4d2f8637287b10d5113ae7b084ea97bf351c5b04bdd9cc22d9a5edc3a10c792f6623787d097af183c08b4bd59ade118a5cfcb9f1e4d2f4e3448a0717a319f43a886a0979f1d845e6ceb714d22f2e53b8ba2979339943a48b5f14d23a345dcc7731d422ee25e2c1171add2efe08b86948c57162c3154bbb8cb6028a5dcca190ec52ede00285e89757283c7b08baa976b3c1c74e8a64976336bc2584baf991a2bd457b8ca30c6e1baa5d5cf1d17533cb45d3c611129904de09b8b148a8b15143094ba38ee6283c428c8510ec52e7e200840306e12e5e295886296733c945a78f26838709ec0e14ac38d1629ba2b1c6d70d9a09fc561448b83fa2ce2161c6790f5e0af4347852905862c6c245450f8ac6143a5c9cb070d12285c35e4b8f8cf2122a5c2ca990d712e0e3d78afc8e031bfc38046e98dce1ba41b7463b8c761a9208dc11b15ed182657e8a8d0c112cee6c78b3b1b21220e29c881111051da63b48b1696ff0a5c3f34b7b83f607e435348758b9616fc43a8af696f307d427f417f951a05fa5bbcb3b06e125fe0ba83388ccf25fc3334b7590520dca599c90f122120265828809166518ae0ca81930a8e18ac5c0890e96e72e243154b6d960e1f4435c847110322d063448372967f1a242384b3787060dca146c28d1601014600c8050891b12343804ae9941a284c58b4ac382be071a55fc5c90a4e17ea4a5c759015122ae4438b8111151d165468476851b09bc14682688e2314ec3f84657913a0dca321c8250c85123e585848f09421b8a321c97b0b2e2acc543460d960e3c4c78c8abe89e71c4405143ab8cae0eaa275cb3f16821d1222fcb4115d110165a084e509e622ac56143dd9682252a064cb3f01922cdc32184eb07ba101422f860d1d81118e59f8b4108c525265a0894896d72d04279494f9682253a4b7cb37019225ba5b4cb4111551d8e5a087628e032cfc38044df81922cdc26f4747967e1d1a088cb3f022112f606484bc8b032cfc0648b370c861602246c0c9166e1232375c0c9166e1baa26dc0c9166e136a305cb3f166e0324321860a8c2b032430a454581922cdc2a249b781922cdc4db407781922cdc03b41078192041a08bcb37022d0c0e59b80c906051c7659b871c80172cdc0058d611aed1c1e59f8b370192190c38341139682044a051cb4101452d9e59f8e7696cb2cdc6af4b61966e35725afcb3f1cf12d764bd8b5b8a7622022b7c8250d71143e2b7850f0ac90146028803696ab2c2c3718b57090520f63a8883c96a3055c35144e995ee16f44bd88291221133659b8b3f019213343808a4f09d125365a0871312992d3e56b838312852d2e0038b14968f2cdc0648615022e22bc03b4b458d2a1bde37b84b09687019422a4a4f949e390a5a0cb41160e3dcc55a8f7496833dcc2598f74967f) (ReplayFast.packedGroup 6 0x2e862ec897701ad13b62768ba1098113fe3d885fd09fe14ac2b987d099e7279c084810b19e305f422a4cef96162312676c621025e18b2675cb0b118929e653c83388113023404449798f9a28ec4bc4ce985b62a8a673caff11361b943ea4ce59d461d8453487730e1e044c279861119c73cb478e8a0f19c329dc66fcbfb1d7115c62b88afc99bb241c20a4cdb893e29f45aa4cd98cbe1462091c0b50a26048c1b84c6f924624ac58b4bbb895e2aa4240458195ea256441640c98b021c24064864b1d011c665ed8bb08bff2eec051871918de17fa50ecb0706e2134450e4cd79d6a298a66ac2a1155d334e57d87ad06e205cc4e54cd180ca2202667caf503be1eb427b8ccd811e03ba304c65f0c11332e0ef817103b1022e04b808a897f12fc582427b95ea031401f8b15137609ea664c853128d331e220822e998b241c20c4cc396021eac3e386a89983075c0be8093197f2bfc3e684328c1b2bec2208c9a81473c4c7848f190c1a3cbc05142c1901e0b041b9495f92be2c2a65ecacd1616134c5668b54992b2bec220806318fd10b61ad842c8977210425d445b992a229422d413b95ea023c1ac813b01d1050657a808f13e9030619f8141018132166428afa98cb1c5c57d8d2b1a66319265ccd6d133a362441c4cb780f6020419e4cb586de24c43f440cf80ca033a5edc15b0e2e34cc5ef8d6f06062f6c57e41c383862be2659cf2d129b18444a64cb18a5e28bc3674caf95f607641ea87ac94072bdc3e88a030a7214d2656c89514f5100e26d8402995735ec4db4ae995d23c920e2c1c515f132a616587ac994f2bdc65289330c291d6e3ad814699432c241be843b0835327e7178c3a929b1c4c4a684f315a6131a4fec39113f9239669e8d3f15f623946384c9d83e2154a64dc1e300b6024a5a1c82512f6220224ecb43110110b6216849c99332bf453e86cc8e233c543888b06992f093c12886c4992b226c453845a8f5317643d4495f8956153a2fccaf512be14bc2fc4c2d8dca2bfc26484a918590fd61fa83fb137502de57b84f706e2025c52240b3816e0ed405c80b303b902ee05d83b2992731ac3f640b7817e02dc0ee4c91919e144a067c0cf08a931563db8c5498d30a5c63447a18e061e82645c0c5006d1ea63e687a8991325f406b4c7d98fa1152643c99513a1199e5568666990b2a2c0ec4c838f5a0772304c05f067115c62b886089903236456783728c83018c3204c7f85421972322ccbb0c8a32e263ec17d1581084e177821285870b0c57e4c7b81020dc237ecaff0dfa279a63cc59715fd31de3458a548a4b14941b74c7582ee2654067c0cf03ad2e4629a84431405188e3148b910c4531ce4af852f0b5d27ee583817b13f531c60f5837087d30fbc1f48b1483d307a458a429f908e0a7a637c5b71e5131b6150851c98d7241c20c4c6982fa1152633c7af116531964708bd9915e2f7a5d2c7c70cc928760b989fa8d8f1b1c36d8ba515fd0c5e18b8841112e21a248dca1d1e4921de43b891b0d2d280e5008a0317b1318e03280630c41318657f84ab02f608d262fc4ab07b1267e57f84ab133d31763d78b1b0d4d316e6b68a471761238630f88e116550fde3e683f698072bdc05a8c02955f2bdc0938aae8cdb1a1c3364a0d941a3c9260bcd631ada305c57e411f95ee049c08f4c598d4e2e44332481384c2204a62bc7b118ab172c3534c539b322bba628c1290d392e6e083815b194a122c64742e78d722e6c1734c0995fe2acc6044c0f8f82303a60ac18f0cfa30523eac7d515fd313e3e386e089c72c1c4c7868b09c530a64208aff0dca30a221ec43d1611136657a8c8f09b12ef60108c4e8ad32ef42b44c4f803e008c0e44c4d9cca1d1a5f0ce8b1d423a745f04baf975e312e37c865315f9311e57e86eb188d3126083815b194a15f46474c478ca61be2622c9071887202c4304c41870a20aa617c27f04e630bc55f486d908221b44344c3f9602080c0688262987b127c23b4c3b9c8617943804c39800a20f261bcbb10b1735b452444b98b16157a089c113097130d603287f89867112409b4c318ee63a243b18ea3143130be2bb8af4979b1d245e64c2d83f61bcc24048fd91fa2bf2275c7c109d504d609a8cba88071bdc20184b0985707ec23b4c2992ee1f343ec8c278a121f8429c850c984b3acc2774137818e04da611ca27140219ea610ca990e45307e3e18e4e94cf3ad4277408983fe022247ec5770f6223f21d8c27d076125e6565897914cd2e2e5c5855e983b241c0e84bf394d22fca60dcacb162d2fd60888b3d17e9306633b86c0982f1a0c5ed4c158dca20f4392466b8ce219aa273cb07154a15ba263c4c709cd2f8675b8eb314ee2f8213dc27b0f49304e5248bb08c7b32ec31e8cb897cb2f9437b8e3696df2dbc241413784e604da608c1070c1d303e7278c0d9cca2cf25fcce950e052f967278e650e8e1d245f241459976051465c48a397ba2d9c45186ff14361be25f2ce4b167a2f747508be497c3298c202470b9e123c6479786110242044c25c8bbb0bfe3ca479585b71e021c2a5dcce2f16692e9e38483dc96cb2c1c559882515812d7e7518eb6966b185c2f28bdc8f431c240538bb88e4f2cd4794471189ca252478e85b71e5a1e845d3462b8cfa1a822e6c62b15ed004e10080130b9910de0098015086d16ee42185bb0e21))))) (q (q (q (ReplayFast.packedGroup 6 0xadc15d4d8d975a218a15dc2bb0b41362e4ab889a9b1319fc66642778532031c13b826c9b0b056c6248959191d36065278bdc913b392c5ee889d1cb135fe6b18afd1b061a0c6bd8d7d97362f5a03dc07b0f5932ce78e879d19652e765ce86929aef220418f88889aeb2bec02e8c6c9ad7133c2698b010bb21fd26b4c9311acf05944a34d618fba30626afc0271305357657b897b07ed2e3637082430b69110e57b85d912ee110a2fccaf5103e1ef42bb8b8d0bf1356e0b581650fd12dfe65f8b7f08653566584865f1029355e02e8afa9aab2bfc61487cd0eb1354e584865f05551af65838ab3104a1af26a6c4f51a992cc657d81d91662076a6a6c6431605319e3728c66846f2c040fd8b8318b1021e57b859712e21f342ec862680fb01f40438236966f236459b88e485cf0b9c58343fd87fa26ea6a5c1f90b172bf46b1858a943f07ec379841e925f2a343aa892f143e1aca0b9c66100060f2205ec0bd02e60dc2677c907087a106a276c4ed16152f0e4188508968b241c1124aa989662aa42d14b0d92a22c5a4a0c69d15f5236e57f8d790ca62d123cbcb0b0892155a276c7a714fa13b23bec83110e11a763cb8b070d3a109c3be8ca085c70b8c689479389662f0c11c477d899e2c2c462469d8d3a22c4581469d960a354c5828d4d0d3a35e457f8797160e10ec3c9877d0bb61e2c25988db0bb2172c46288b119de2bdc6528af5191e3afc7b08e811a960a64499810704e6390c57e8d631212250458686530cae38bc6328d6d14923cd45f24d539a9a1a746bc8aff0f2e2c1c3c9877d0bb617642f085cb118a23244588af7194a12dc57a8c8f1d7e2c2c7b08e81053224cc08382730722352c57e8d63161a12143298677093e203c7178c651212195c6b68a491c862c1c21d8f3517c9296624f8a590dc5354642683b891b7354446d8e811a9a1a746bc8aff0f2e2c1c21d85db04e63afc2ec85cb118a33bc57b8ca5191e3d846a5829912662c340838e4315fa358c71785e50ca631946b68a491e6a2f926a8c5cb15e9353e585844916dd353626788c51615352e2e58af50bb22bdc09b820304021e5c583865f0a312f960838717077e35c46328cb915de1f0438e872109c21d0c74a8b071a56180c5a383c90d2a2f923cdcbad10cd1a763cb87930f361a7412f81f90bc2177c57e8b0b1a962c1c2138ca09a972c143d38a7d09d935262138ca08d3b352458588c48093078c02b81290082012434e4d498bb6133c2a8887515e91e5e2ed8ad9099e1e5c0fc855110ea2bd26a2c435087e2c524cdcafd0ae6266a3cbcd4515fe1e5c57e8b051586178425b4d4595b22bfc55987930f162bf43ac8831104a3512154c65f0551351e44a850c9a8b0e1421384cf082a2c4c20d884d087a14244b6888a9a87127c3604d419e6a332c5f84d3b9e26273c78a48bd912a22f2621c953188534e6585849506fe257a5f9cf011d461d8466f8bf299c73a243b1cea30ec229a43b98ce30ec531e657b8297052631e4310489d97ba228c44e8e569a6f05f45254d3594c62fe65fc8eb48fd31abc3f44b6f96162dbc2434d31960a0dfc689cb0506e213446894cd582fa05ec2da49758b962b2c4ba89bc999b2be43f5868c93272c2417b899299972c2421d83910835002651d8008998f01944744cb58542018c0ee4c75960a109c171498395ea13dc66683708013260c004496795f610ec4b34b7d96fa21a255acaf902ba077c0e2484383fa07fc32f44b389662ad458347f190861fc23dbc195032624cc31e8af68c0b14bc3db860496a71424286424b8502092c311453385061f4223fc47f1a7a0efc4dc8d171a2a2d4c69f442f920e10ba023caf50a66011a5edcaf70a1e14244c187e28963059465a440388062bf2161c2c315f101de258807717b51c6603b8718985f31d457d4c1592a630ba3adc19718290cc6198875a98db31b457d4c9b99362bea63fccd515ed27f64fe8b0698af331c5844c5599962bea56ec43b15b908be1178b08984731fc57d4a3f98aa2c021fbc3f715ed227e62b8b0087630d6c1d8470b98462c12334c89f1609028e38580a2873710f451f4179873607f40bc45a39616168c24044ed961619a45e1442d89da2c02044c3230111022e061808a84fb09f42164b8b95fe2e2c37046238c462bda52dca5b1601204e569881298b33164580405f85ee017a009c00f00250f261e48ea89a5f008c00f88e4879b13b411ac2970f9a08d207dc0e101f60f32696c6f918752da65828f0316d11ed615087b5070d32663f182a51931349e2b2803b0a1919c633886c08b672c144c58a7d100512be25785b298bb31745804d2587421982691c91706e502f60ec8043017934865808d1f8fd63172480c5471201347602b8c829a3702e41b8476985161da268cc8250ff1020e36e855280f7020c03d8236815b02b404082369a270b2c5a44d11859a0cea687c60b0e110f2675589850791240648089050c51343657e8a7d08ed33de67b8afc9a17019422a4d0980b6144a683cafb05321802682caf90ce62602681c7351219171e2e387f10a4e179a2e1c379132a0dbc2e180650fe13406582837d07b60eda3d1c1270f4533fe416837299fb0b1c16c4b7d96fa219267dc1e103de103267cc58f121933de2b98654993b078c64e4cf585920ed2674cce9160d010e0ec804308a9) (ReplayFast.packedGroup 6 0x21c6828b05140a168c1188aa904ae176c57b897107ee138a4c8c849111526264cb833d109a150a49ec84d1111138e29d84b7067a138a043c25d04c201b43678b07155207542ed808704ba098403686cf160e168c1188aa903aa341458282570bb6031c0688af5127a23bc57d493d92da209449e8997067a21344448509137a1dfc4cd493d960e2094560868b096e364c29b8afd12020dca043caf7010e1f342cb8971122e0dcc1408825148524063d8899a8e9b0dcc41e858f0e9923be5848c951ab1232e043897104b6348a37ac6e515f907560ea8aff0dea1b9457e46f584ba075457f826100da22c45818aa90bb623bc12e81d515fe098403688b116062aa46828b050f1a2b34465859715ee031c57a88c90de923be4418af7018e2bd44b689bc91072bfc3e6859711951bd661e84828adf2bec03184e795f605dc201c44708a90ade0d28af883ab23140ea806d1a0a2c14130825d080607540368d0504c209745858b0519de22c458186cf0b462c1c2598a07104a1adc15b8699093e120c1924403880622c458144038d9e168c58384b3140e15ba0eacb0b00da2c240ea8827104a2c1c2558ab715f5075644184e715ea031c647806d1a0a098412e85db1e6a2c247b08b0b02b61c5c1df800b15ee25c46518ebf15922c1471785e5116221045818e810d9e168c2488493160e12a46b1898f131a2bec6958c65118e35c41b78cb90e3e14ec3f4872b1aba1fe457c8d1717ae35ec20d88d508461bd40a28aef080615143e08e37166a1d040ea8b611d1204445f9488380da098412e84831191201621e843b08822c1c37ec98f0df9139e273849f0f2213ea37ec825118e1f6c4248b5c89f701b4130825d1192120a273c6fd00da341413084e709f51bf63c886fc8fcb2be429786928f2325b40ac46fd80da098412e86cf160622c2273cb05160e281c0c9818f154a262c4c884e7056e33bc4c444fb92da231c5838d05160a281c036826104ba176c37e868709f61e5409f46fd961625b45838825160a1bf442688b11606168c2598ad50d6e33bc4c787db027e149c4ac87990bce0f0a37ecb0b104a265c56a85a311622c0a36ac7cd11dd1b3e58584ab0b450b5e16382d68cd71a1c335469b83ce1b5457c406d80da2bf22fecea906923aaa2f6c17d0679164668a81b11a2d15e640383728a432acc37e440d9ec23392036c06d16110cf6032843d08a9055633d8b990d3503564a38bc080db01b43798b0b0de21bbc3c887830f2a176c1cf839d01aa12b457b8af512e2055442484b70a7617b218fc67f0d9d05564248946827f25646b3406d80da2bd406680cb161201e6244807080db176c5848071073e0e7406a8af712e201b43cc89bc80db2c24038839f073a035457b84ad072216441c58d05160a09842ed807912b201b203cca6f00f22bdc4b8878d10522b2c5628b070f622c1449b84b7127a04fc583843d14062c3a09fc417120e20bc29387d10fca17f44318b0f150a0c7c4894079960a29bc4b88b2f096d01c658588c480db2c241cf839d01aa2bdc4638971095a0e44583817d0b221ec41c58d0504c2095c2ed880500da2c241cf839d095a1ec42ed80d515ee20144b88391160e05f42c8838b1a0a2c14130825d04ae302456186770d0e232445888c515d601e457b880516120e44583838b00ca00c424480710966240435c85810fa101e6525882511061f4435c84b3090e127c360406d8a4210f44e6841708aa019401883f709122bfc03c806d00e2116425484a3027e1e340b28946827f241c21e8af7160a233429a8ac5159618c42bc87e517322a1434d8913059a0c9c19e833b081a055409f8c848a432c241cf839d095a1ec42ed80d515ee20144b88391160e05f41c58d05160a095c67d806500620fdc24480710966148441286b899f70e7c1ce84ad0f62176c06a8af7100a25c41c88b071a0a2c1412b8cfb104a2c1a67dccfb0fa2292c4414cfb87220e2c12b82e70d7212cc038848906ea12da290caf7140e28143e885470bfa148425b490195ee206c4804aeb960a2c241c88b0715f619dc561817d071610f44e6841719e20764483814b006233ec34c869b0912127c166806d00e20cf419d84a9094604fc0aa8b1490132bec59880ad0f591f9648388028af32c14546880915d615e22c8cb090b220e4458588c48b232c2401a859101a2122456c45919612103c01a838b1a0a095c2ed8ad90912032c2a6caf712e22c1c4268b0512b21f942c089470fa21e643c68ac5159615340328cf10b7612da2a6caf712e22c1457985350b2212dc47d890514de19dc34386c10a9a2a1423388a7122533c66788a6e97eb39945fa4da198de3aaa2c4c52f0b112c9e5938b768c7f2c9c31f8a1a85a315cc1684d9f887a106a4c0caf90fd628bc33f89809b33216442b868c9a13232406b8557160534164628b0904c209744648557160622c2590c8b116062c825dbc13111b22edc4724a2583da2c5209ec13d011e03a2470cafb03c63422170caf90d5a3412109c95915f214bc3d78a250ab224642b682e112b22be429787af199a1fac33c86730aa60594109457b908215ea37bc52f0d1901de4b78d630d2a056c4708c1715fa1bdc03b8b3b143600144724aad904a2ab451d86b88ae32bf43d785709b2f29dc5318d9589e21c426c9c16b02de21244b688808577)) (q (ReplayFast.packedGroup 6 0x41c652837503f62c241c88b0709fe10743c18bd7020e056c6468ca3040e2c2457d80c500ba0a8405844ff981212da205cb05100e28140aa436595fe35ec0fc8d631b4a316a104ccad112a14ac6c6420796120e7420e816683830d9427f41839602369c6a58bb082cf112460087c50b15058e6998bde81632be401f800d1ac602c468b89b907220e1448e840f08162bec69580b508aa23546998bdf1ada06140fc81c1089e058c0b38182830b11546d28bb1100a02d422a87ff089e081c0c28208900b2bfc6bd820d1009228e5f18aef1a963692402cd8f148d05560aa8b048f732924600478395fa358c60b8bb111b607e46d2477f9ec211f47af4777820e056c65285bf191d1bde3e7889a8987009c0148023160a125469843e9962a130c50483e9160d10a62148b048c4f185c31346f59616168c52c8c2a8d6f361c6ce46919c8617945f346279b02228a2f6cb0b03f21b3a2e7cd0719a5172624488148b3f2b3c59b44799c5e1f0423c454d83a21f6a28dc54705a111e67808e430bca393c3a18bf485db2a9c17643c5871610f41e286b8878f0e2c0be83c70d6d0b9e3e882e686db2e4457b42618b462c0a12ec17103be2cc212bc5a309022c0c45f4241867a2d4a0eac69b03b1021e5028086817b05d43dc81a503b1021e5038b3280db01b40438aff15f602f40638af506da25b4130806d010e2bfc57d80bd01a2031c57a88ef161207546828b0504820adc21d8b0704ba0984036808715f602f46828b05018e2bd457f80d111de09043c88b0903aa10f446488c7090212cc56088410ff2222c0e78373129e0bac402898f04ae11e21b6cb09104e20945838ab709561e4458542b78556106c426890712b2142447888890372218a12bc69106da167a120c25d04c201b405e80c70bb6231412b82810482243446484b30901095e57a82d115f904fe29c8d46817b095c12e826100da021c57f8afb017a2c240ea8d05160a176c42088c511622c0c2d184b30a3604fc5b18814827f176c12b82611a0a2c1403681d504ba021c57f8af7017a2104462897111622c0c2d184b30a362c1c155813f161201b4130841b0bb6095c6828b0503aa2bec12e808715fe02f442088c511622c0c2d184b30a36032c6a9837902ea1ee452581d9096e019415b413f95ea256406a88c70f2a1e3457e854d1052263c09f87da856f1fa415b451b960e2bdc4b88825118e146c2c685c3121a1e0c3bb82830b91146e583882512e2309c284851b0bda0e2228dcb07104a14241c485390a76146a2e4c2530781170e57b858d0c4e0a04486451b86e607763ed8a6c817b231445886cf1605016e02d81e303b901fe57f817b0086267c630807f017913ee032851d16110b463d882d088273aa47558349169631ba043c08711622c0a201c17d0462279a109c40315f5021e2e48af50b8613ec37a81d500da098412e85db118a23242418afd093e1ec467b877f03aa170c2e48af504c201b446288c915fa1ec437a825d0906127c67b86570ca62c2c2498d6309f6168c25384a111623a047b085cf1c86021c6bc825700ca146c10980650a3613ec043825d04c201b455486f515f6104c6794213994a084c584843b15f5084e632847508aa35b41e58a4904c2095c2ed8afb191a2bd475f8f351996241c0a58e2f0dee084a3bfcb090efe10ec57d477f95ea25b4155841b109a241c4ac882f0a851bde09a81e317c9146e27d808704ba09840368aa90dea095c57b89e715f605f428d8b088b9313ec043825d04c201b455486f504ae176c0638af71aba279c0328afb02fa115421d8b088b8713ec043825d04c201b455486f504ae176c2e189e702fa2c2421c8cf30ded170e5848af701a213ec130806d0872170c2528d528b8713ec21c8af7018e2bd4068808704ba09840368aa90dea341458282570bb6089415585c90b2a10e41558d53109a0de44ac80d50f32170c25b45c9920e2134364895901aa2b145658afd105e172441e46f792e22b6c1fb45c988b6201c5be45c78dee2be22e1c84d0316170a27dc08704ba09840368aa90dea095c2ed8b0909f62bdc3e6859713ce2bec2e38d3712e2318a2e3c93d160e1bd4043825d04c201b455484fb15ee279c4ed8d050dfa2c1227dcd05160a2c1c49e8b0904c201b44c586f504ae176c0638af50b8e276c4c489e112da2bd40ea85db108226f427d888b0efe127c59145c7960e263c4b68b65132e33bc4268959137a1e642e384b6827f089448382ab03a2213409f8527100e1e644318373039e17224c4ca4d1a6d24f64c48af7018e2c1c12e826100da34142ed893d087a2bd458282ab19de21344ac80d50efe2b34464848315fa266c24f882f100524f612e826100da2aa449e8b07104a1ae24c4cb07127a0974130806d1552095c37a808712e2262441286b89313279c0be85db087a0cf467983f6927b2c1c043825d04c201b455486f503aa341458285db140a24f46828b05160e176c0638af512b2210406a8af512b22b14565836509fe2bf249ecaf70f9a165c36488cb95ee165c3e688ca89c7073c4454087918a0974130806d0d9e2c1c043881b032a06442d18231155207546828b0504ae138c068893d11de2bea49ec96d127a263c4c48ac10e7e0bac4638990927b2c1c40d8a0514da1ae439f8997067a0bac49e44e384ba098403686cf160e) (q (ReplayFast.packedGroup 6 0x136e26d8aea9667390c72586ec91333c0c3a58a6911322da2593c9590b96035255ecabd15f12c8e2b28b171472222a575cc4b195512fe57c8b0502ae12fc65481c48bff2c147818f0711ce184409085ff02252b7e55a84f695b714243cd85f095a30a4415388ec954f219443182cd138d2a9667a8b048487090c3e84aa395ee031c14a8aae83a72bec0f881d28f072bec14981f90f0529ce695847f001610746b9871f191e056c5eb8d6f0c0e2f8c27087430e8e399472787c3182e2ec20e9cafb0542074a340caf5004e009427b86808e831d045854a4d8cca2e543124a4b920e21a24dbc6f9136e2b245934a499d021c145fc44e389c62202523c881111601942d8845514070a5c5c549fd95ea14bc48c49c195fe1b943e687d887e33c947938a2307e2167c57c86ff91aa2bea331cafd0d9a198c3d9850e888b2f745b38a4f0dfd10c61b084450861265e57d8063088e162a4c8cb0705ba2a8a4a7cf151d421d8475c8a6914ee10145078a6310a23acc46b8660922b28bc42f40b981720eda0c4c0a500060622361caf902be2e0c36148f3973a1a5a3f0c5090a1a14dc0cc87e119de217a442ca7d16dd00f657f803d189e1592338ca070ce120367808f0712922b4c5b5480586960d1454547f3877e11fc4dc87171a52203468a47b995f6076c61a81d88ab32bd42b985588053018c2dc402180520094010843b19a5150648a854083172be40c5816b145e14a4666478395f62bfc583843b02011dde2598aa50b45135626384d50225065e0cb8ad08ee32bec0318a4a8b332bf43de85988eb710ec584474187221b3a333ca3b0fa62b2c333472f941e32ca33dc4ad0672197c01f8a748c5b069465a461999722f8a307cd6319710b9e1738b068b4b0a842d245e795f6144c04985a585321ee22a7c48716e2153a18ac065062a152220fc7c5083d10560be8454857f2c1456f82bf0af219ea12ec25d15f50ade69283c882032bec58384fd0a2e040403f42419b423aa20c2c72f0e82293c72740b18162328c0838a7317ae1e0a058c0b1194a041c5398bd70f0505666b18cb881ef16c457e40b18162323c0ad8a7317ae1e0a058c5a5083a1e0c5eb815b191a179c0c18afb030a03dc58380b115f207ec20a884d0b4a25dc0c2841d03061f343c18bd701ee2c1c0588af903f62bf430c8b0902b22324120818f032e0adc2598b570ba10ade52c847711fa2c1411c8b028483232457e87b112ee1f340fd82b716ae086c10f8a5919ee090461344159452353457e861915fa1ec42de89770c5a2c2466e84151082109c4ac8b05133617c44848cdb095e355215bcb0912ee1f64614843d1766367c15b88f28b4b2bec20e80b1161216942fac5e7132619bc00a8166830b2bf420e836516762bfc07b841d0bea07e40ff81fd15f6358c6b682a100c606142208b088beb25dc07b8b0715fe07e457e8afb083a0d9458085bd01621d6c03280570c7e17d442688950a1917d630785f48eb72be407b8aff03f207fc0fe8afd15f636945d88d63083a35b44028365054206140ed81e30c7e14e4307466f961211046a9462d887a17d2307c43d01ee2c1c4208b428663056c30740f781ee2bf212fc59712f618b207bc0f70662056c647825f15fe07e45808107194a16f40588977161217d421d8afa8ca305ec10940f78662097c57f80f70162041c652815b191e07e458087b10ca225dc42684ab03f625645848159189225d45698ac511922964337850f0dae16842b985770a122c0c33e8a35160919be442806518d919464218b088c33134c5ac8b9a84bf0cc40588af9020e329457d8beb0f9a1ddc0ad8c8f0f62051c4bb81fb108225645848ccb119210ec4838427160a194403286190ffe097c2dd85f10d9219f425785a08ca3041c65287cd02b6323c3d88c8d0fe617c432885eb0b2e18b2328c75b19b612bc441433194e62f5c3c1414783f6134c5ac86a8807b224c4488331007a051a2f3c00f002e059a2ddc7510b62179a143c3a30752071207bc5bb01ee2bfc0fc8b0115fa12ac21e80b115f2041c0ad8ca5191e2bec20e858b02f60a8419e836500c6363c6c88ac916761dc4657897b050e236a2ddca7317ae1e0a2d4c0330f890a1e4268b5281ef16a414380b115f210743c18bd701ee2c222d4c41d0305097e57e8cf7095e20ca07bc107194a056c6478167002e005457d843d03f603dc0838ca502b6323c57d8c8d002e005421e825f1ab20aac328884d160a36143cc85bb12ee2bf43d8899b04be0aac42685bd0f9a07ec2cb84b70b52019431686310bd619bc2a140f79b4a2ec457e8d6317361ec46b68ad31492354c1558651095631b410f884d01ee0384582806513fa25dc66d899b0a1a11dc284493d9606023c1a383590681100e2598402850f0a1c02e8afa91df25dc2ec8af50b2e22c467687a51605236e15584d30bef172c4b689bc8beb0aac26989bc850f02c457c841d0f062f5c083815b194a323c1438c8c8be314242f3cb9711e10a1e0c185bd0f9a10f43ff837503f6165c584805f118a22c44ac857b12f62c0c46484b715a619446778b050bce16a4312828b050e279c2598903095e1bd440782b68b532bec0fd8255133611540be8cd50b52240c15b45e78be217dc2fa85e70c59162e57d817b1381081e3e087431c9e04445e440b1840e10740c1878317ae) (ReplayFast.packedGroup 6 0x2be468b841d1a5623546088b83178a1c7c30384dd17c61f0408885970df90f361c5898d131e262c585807515ee188400a84d316120eac4988b0102d62e2442380d71c5e3a045978c8f15ea0dd46d28ca316d225bc75f8f351ec20f343578b3715f2345c20e8d2b1e0223546088b83178a1c7c30384dd17c61f04088862915fe35ec6c18d63177e2e644db8a531c6e2cd45ce8e890f861bda1e6c09d0f2a2c0425587c502f60f3457e47958b2e2bfa320c9770c811db658588431a7100465808931013a165c57f84ab02f62bf42168297002208d237ecf011d0236945808aff1af6326c6c18afd1ac609145df8af10df238dc59a8617173a3a245b086f79d461d8466f8a6914ee283c4068a6308a323ec74a8eab08a118a62cb8af6802b2bdc00a838b131601d400b86f6802b2bdc03a898b071618a400a86f786ea2c2c2cb88b115fe2c0c3e286ce8c8305ac4248b5a8c5327744f18b0907560dd41c583391612211c5ae82f50555188603a898b07162c2458584cf0b2e2bfc2f688b1160516d657f8b871295162e57c8a2f0ded12761668428875710ec57d43198f1a1e542da42698c82318a11ecb09099e0aac11282f705ea06f4224826900da09b20e3cb831339050658584cf0bd9004657d817b02d62c2442183750f8a059400882cd19fa07e458089f909561fa457c82ab132e2024269845d15ee10640ec89711ad230740a087ac82331acc494892506e501ee31081a7085901d6584898b1616278c4f289df131e27744c68bc7071601d457b81c7099e134c580897712622bec52188c702321bf425b88c9109214ec4a38621111a0fdc125895b052e0bac3f78aff06e612ac0bd807b061a147203dcafd0cfa08f45818aff15fa2bec0bd84ab06ea134c26781fb0f8a274c67e8b3115f2202403d423d847a1db4350869b166101ee34d8aff02f612ac1ba8b0309a619f43508197133e07ec22e87c513a60cfc67e807b15f1071e03a8af713c6277c08c81c71605085e53b8a491765071e4c6898f00ea2bdc498897717622c244c58b0b13c6277c4ee838b1486231c37e84b7109214ec3148621111a085c14082fd06e60c6414b89e513162f1c1c585ed15fe2bf441e867d05562bec350830d038d0c6658083f715fe1d0442182aa838f1a6c23a411992f62a1a03ac98b16162c2403a8b01099e278c4f289df131e27741c588c712da22c425b884915fa2c0c2f68aff038e07ec101820101f21b6c3a983190a6e2bec41e8d5902310c664b685091119071e03a8b0113162c2c58484cf0716277c4f28afd128a263c4638849119225b44f18bb113ba12041e5877109390466175886a81ef0cc45df407595f6263c46388b110922c0c03a82970542071c57e407593162c2c58489dd131e277c4f1807502322ec44b6898d13f227945e3838b096e03dc03281a70b16115436383cb0b46133c2698afd085a1b941d540f79b2622344cb80f70d8d046657f8c6d132e01946c984b680eb2bf44f281fb13be2f0436d89e314860a0c4b6898f118e21243ed85b515fe26344fc8b0913162c2c4ee8bc701f201d426784d313a6035457c8319023101d614b87cd15f62ec458489e313ba0e2c44382ab0fc2197c185806300e91bde2948b4a8757133c26989f315f225b44a3895102330a5c2d8895711161bdc0148a27075501d6039807502312f5e66589070b622f26405895310d1221e14b8b09132a129403285b1110d2f0657d82a102f62ec44f189dd118e1f6c22a899700ca364a3f4cd0b0fd12ece5078a6310192ec6584843b15f52dc6297895910c51c766c18c5280df01d40374107820e2cac6958c108ad315a458146ff8c3e2f1437f8d148ad3202c54685688c331c7430c48ef92de2e0c38f8b6316e11dbe4b78b830e3e26745b847678f9a23ba352c98f19e100ee3b3825b05061dbc58b803b0d4916ee3a985ba897b2da425e4b3d9cce2cf25b0ce6716c11d1e73387468f8739945b041858f8606125cec7c31ca11f063e0818497371f047284aef9b362bba5cccd9b176111fe23f8d70972311fc6b9400b88fe002a1dfc3bf1ae12e0e1df8d7292df0efc005468392de1a0a34ac96f0d29187e4b78d6e82b7056c30f471782b61c5a083c1070c3d02f605e8afa8203040457f407f80fe2bea20fc41f16152d9e6338b008f0733645844069891201a2361c78315fd05760ae86c28ce3263c3384a0b94162bea014c02915f52d1e6208b0885a30b4457a47a38f462bd233aca890ce914d614c8c78846f07e411b416f82de356a18ac43d062904560328297022a14d2010c02115f515062a08af48a9f153c585466b931e19aa556caad160d2b7656e8b08832f063c0cb48399b4a056c38b83bf18ca20e45768be3168e2d9a5a5caf90f5e36225a3cd2b15f62bdc6528933168d0e4e6d28d2b08fe2bfc6bc8b4b17362bb4632839296d734ac23f841d107236945768be316d635f45b346198e3e18623f9c7f31b4e20e46b98aed17c6358c65c4b7197c62bb230cc61915d90e4e1c98be296d735cc4ce4b69820e1c5a5b3cd731ade181a5b1caff1af2194c35b463f967634bc567863e9073002c6b9871e872735cc6c3883885db2bdc6528933097901a6585838b072601a458382ed16092d2e6bc8aff00161c8438f86531aca35c2479c8f315f12cde3f5822f15f12bae56989930ac5)))) (q (q (ReplayFast.packedGroup 6 0x3cd47408e891d461d8466f8a6914ee283c4068a631492236c61d8af5191e24cc623410d93ba278c3ed801500222c246c9806518d9035e58480d715fe213400a801113c627744b6888100ca31b206bc84d002a01d4584898b1616278c4ef898f13ba26345e380d7099e134c58089f915fa1b94661896d0b2a0354440888b0fb6255c2d888fb034e1c8c21687cf0ac9035e08683cb13162c2c25580750b2a1f6c4f1801513ba21344b6888100ca163c5848afb087600444f28bc707162bf406b8b010dca291a086c0750b2a1f6c1ba801512da2c2457d843b11622c0c426898b1616278c4f289dd0716168c0fd8afd021a13d40bb81fd148d04361c58bc713ca004400a884d15f62c2421d896d00ea163c2ca87db13c627744408065131622c45818afd01ae2c042d181fb0342222c58589df08961b8c24f8ccb120e1f846368759121219a43ba8cc881af0a6428987e10d362f4200ac015160622c2025c5950fb50056458810d15fa035c57f823b16021b944c6807513162c2c2ca87db131e27e40b2804b13ca277c1c58b45002a07444d481b6802b26340868afd00ea035c57f898b1616027400885950fb608ec580858b1612012c1c58439083610ac2d184a1094e108c09a8519002a32945b48d63077e35e432986b71b4a2f8c1e58af5191e10dc32f86a30376069468b8d3d020e136434a861f022e1be45508e39173a054a11dc98b00960e2c2d183cb00222c240b5cafb05321dc2086cafd021a08ec06b8015194a2da46b183bf16c601d457f898b161600442ca898f02ca38bc08681fb0fb60dd40258b0913ca277c4c6851905ea11245808da513f22f8c0b58d17016238dc5ce81b715ea323c4998152847701d406b8aff13162c2c2ca87db06ea2c244c6838b15f2162c33f8a2f1602112417a82dd06420e0424e82c4836f2c0457f8959164e149c5658ac5036e1e1c57d86e11996116c4838862836f2c043d8862515f61ca466585a1135a30720a9ce8101ae35e400a8ca516d225bc57f86530e4238bc1df8b630e5636945f187c102222c044c58b0b00963afc79a8b091ec21a540a986f9166a185c7448b3d14921c147518a631d721d8453b84f109ca20342138ccb15f505ae580867f0f5e1fac31287290b41054e6d28aff0ca635e45d4410d9d0201d406b8aff13162c2c00885950fb60dd46bc804b002a32945b48ebf1e6a2c247b089a9134a26ac7808153134a26a40fd807501ae2bfc4c58b0b0b2a1f6c1ba8b09131e26340b5884d05ea112414f8afd160214a44a88957150a27cc3d789f90fd621945658625021a0c7a0b5c38b009620dc57d415395f2345c0588519020e38bc0e882f5170638dc57a8c8f08922bf46b18b6312662c046d2865311de2f8c34a87c1173a1be40888b350c2e3a2459e8ea319be1d8453b84d7141e20345318ba91491043619482d3162d035e1c5804b13162c2c584851905ee0bd420f88c88097012c4cb80108097035c3ed898d131e262c5858b09099e2c044fc84d3002201d404e8aff021a22c4581816b009607ec21b823515e9012e19184d31612133c3fa86a909822be413f81b7004203544ad895915ea030c04684370096054c4c1423582ca2c9a0b5c3231612133c58089f909a6027414b873315f605ac4f98afc82d72be40148165164e035457a895b0186023421b8ccf02a71174547410d81ae263c4248153021a0a5c57f898d131e262c5858b09099e2c044fc84d3002a329400880751ec20e2c0b586e515f905ae06a8d7915fe36945808b6912de2c2421c8ebf1e6a1fd457d8d2b083a2be468b88d5045e30445c18f01178a1c7c717860709ba2c9c4a98be315ea323c74087c11266044438c8c471c6e2cd430b8b9d1d122cf47518cdf0ec229dc26b8a0f101a298c2284153821a0a5c6bc8aff01ae1f6c4c6898f13162c2c58484cf160227e46d284d3002a32945b4896f0872004475f8f351ec227944ef884d0cbe38bc4588e8102a62bfc58086e515f9054e3fa84c1171a275457d8d2b083a272c57c8d17033a23546088b8303be078c5e2871f07922bf46b1860709ba2c9c32987590b4a2efc5f18af5191e054c0c28e370df224cc0888b9d166a13346068e8914921d2c7518cdf09de298c27884e5101a26bc4d3850910c904365848011021a15bc32f410d81ae1f6c1ba898d131e262c5858b09099e2c044fc84d300220e2c57d8063132a0ce40b2823515f60b740318b09087200844708419005233140d681a902d60c8467e8371164e035457a895b021905ae0b58b02846b162c57e416b9016254c6448316821b023c29e40d780ea08ea00ac0750022265c2cb8afe8023004446387da80232bdc4f1898f13ba190457b862116022bec584898b1616005426484d3098a0eac0b58da519462da44b7898d131e24c475f80751e6a3d841c58b89108e2cbc6b480d711922bd44ad8b031d0238bc00886af034e2be468b841d1a5623546088b83178a1c7c30384dd17c61f0408883cd021a1db43148afe821b34ac6088b01013a1bdc16d859715fe12ac421817b18be318411a812507ca04341f58b11051e0c2c1bd46f791aa165c37e43cd871626344c7898b161601d457b862116120eac00a84d316022bec498816b1712211c46480d71606004475f83cd166e33f47178e811b4a2c046518b6912de2bdc79a8f610d5e) (ReplayFast.packedGroup 6 0x1e1c7b08065104a1bd421e843b087e10d444584e31122143c3ca882512da21044458893160a3a045818d2b16d234cc08682970aba1cf40e3876f17c611e47548eab048205cc1a88349000e0b54335841305e60ec42e3479595fe1f1c5598b651012159237ac61d16d234ac699810d17223a5475f879112ea25b442088b116063a042e58b0b119226f4562878d1b4a0734302894d1e022c147218b0911aa3cd43c38f610bca002c38f82970f62019422a80b50a261a940f181e7096e0f243f781990a6e345c6088bc50c0e2f8c270874302221d2453486f51d022c2479a851d08f11bd657f8c13183e30347508eb714ee2fc46a083910796241c37a885e88c72c1c78a8ccb08761e5430184751c5e241c0d88d9103c6345c1e48c11178a118c46b8b39031a17c24cdca850231217e4cd885e929b390c5848f351ec22c2c2f28385084e28d42ab87930836332c57f8b6311de228c21e8b071e261f1c3a188250222222c27188911126143c2b28ae904821d243888c0d1d423adc53b84f110a2283c7818ac11013169c54288088e2338bc592460592da2c240e685cb137a2b143c38791161621043d8806510e611045a38c69160a16ac25b877114de19dc583838b0f2a2d145be89a90b4116ae4ac81991b1a2c620e6c5cb12da26f43c68da51e6a2c2456288c711861e4458588b1160625644648e811ec221044ba8ebf0bca3a54695861d16d234cc0868b9115f226042978b05146a155c57f8b6311de228c3e389ad1c861d0c088894d181a27542e588c3118e26047818ebf0bca22c4740861d1a562da4699810d0f222c2c58188c912da26f43c68da515f22c145848a3517222d8c2ab88a315fe26b4721894d181a23bc3a181111d2a3a843b08a690f8e3cd45628f61108225d441281cd087a10ec44584e31e26224c30285aa839b25b458488b116061e4458585cb1192230c4638981160a28d457f87c7070a2be44de8ac50f0e25d40328c690836241c38881cd0b1e2a7a4eac8990b3a09024a6cc1f129a304a4e9c5ad148526b65848385108221cc5b889070449269e4e880b6934b1ab411a41cd92b22be429787b1039a0b8415e816514e1267e2ed806d0d4d263604282e2815702ac00d49779ac632e24b2ce9506f63a242f28bdc91b7396446d494d9ac635b24a5c63f0c3e360a4a4cd7b1b06221457746d38da619823a3cc1f0e8d18fe578863f062d22ee71b88ba928b2f145db861e924b0f2c22a41cd839a06e42a947339a56002c5c8871f09ba1d0c088874914d22bfc0e3851d17c62c1c7898b2505f21cca480cea91d560adc1a8834914491cbe5e2872e8b5709045e5403b807616aa222c6170889149657c87eb0a4922fe1c785628da71b4c12042c59b0622fa121c24305890b9e31082e691c707340dc86928c3b329430e8ca2917f2efc45f471b9d421c6a46dce4317cd0d8e52b836305a122fe74083171c6e22ec44e884891772e741f2484f8cf22af2302cf251e4e28343028a13109d22a60578454910f35ec6c18aff18a62bbc31f88859ac62efa435c3170c7e2bc2424ce8119c51816574836b0ae61924302438187022be2404c68902311cf639e873915810e0633f83808e671dcc60687328fdf19fc65847e9973a1b1a3f0ca2f16e11e5614b851d15fe1f3c1284771931e29ba189c98f0625026657b8099024e089a0d0c1a11e0d1d1e4b28b3c8e673a8450c894c8e5f360c18b47299d421d2c38dceb714d229dc3974711920e21042b28b708e03232469c46fd894e128458a46f79d723acc05384ef1b291b866d28afb15f2235420e8bc51afe0c5a363ce2f0c2e2cd459e8ce280e30e1403846b995f2109c55a464196c6359465c462996121104155462192022bf22e3c9590a82149c25b45b58e02292453184e51d021c0c2da8d2f07922e9a2dace810e0229243818a6309ca0f7438480c9115205ca2d2c9071941054600787c502a1146e28d8af48b171be431f86128adf22fc45d84808aab05dc27a8cea8a672bdc4b885d90f9a2a4a24ec84d128d121e58080c70aa9117624f888487b310ec1ec44518d9231a436d4439926612f40868be318a6228c6d28d83026e345430f44379e4a2884793441f989a0f3c3a343eb95f618040f1829711c6272a1f2cc0d167a0f3e5278e4a84cf1a5437c409b95ee026c03184f70186099a04ac27f0f5e02521e6cb7115f10eae3648c690d8d0e0657c8a2f0b8d09463a987511082332c483895908b6218c434852b0af108fe11f82510d8d056e0ad8b2b1a560cc21bdcf011d421d845348b051e2a3a7466f8ce514ee3c9479388d70e221c6c0d043179ac62bf45788b990ca635ec5df40fd952203f41e742dd893e29f424342c589660a3c299890c8487090c147c4b309561ae2041c52d010508ee37c88e5177d06de2788a6301d5068653181731d65054e57d8063053202d209acaf7194618dc30a410d97be22bc08340eb89ca03ac4a440d7977e22bc34a40758f5a0dc40f58abc802b2bf4008c8c715f6035c1c588371a562c2421d810d15fe194c6bc87db131e005442480d71c86004475f807513163d8458589e313be27744c6838b099e134c5808da5072627e437289d315f2345c20e822f11aa26e45c18e2f16c617942da8be30e8632945928c11189a2f146c18af11c6e392c5ee87c311623c047178d7915fe)) (q (ReplayFast.packedGroup 6 0xac425b4525991e2bd44998d7900ed120603287cd0b2e100c29c8883019e331c4198cc106e61bf40f181ad0352001409d83708827250c3ef42e18b1e114215fc59709022aa436784f91066243441e8307057d0b0636082fb05810aee032843d08a90ad6003803b0b961534372895916120ee44268ccb120e104c21d87b100ca231c15a88b11606232446182bb120e109c42d879315f20b8429288310a7d0aee58285bb171605f43b484550c4a0a6412a85cd08ba0aec2f8454d95fe0ad62a68007007623144b684ab16120e4421d85cb0f6201942d185ed03f618940d382ab199612dc636884d12b224444648907056a20a45828a59121617c22a6c8b1160513a637c8626836b22c40da449198da13a20dac03b000e124457b8971036a00ec42f8b05002a12ac24880070b962bdc4b8882912b22c241c888411996153448388c914b2200a0dacaff0dca2acc46385330b2e32fc2e882eb09fe230c4f88769036a066452188cd05e2219e49b8866892300ec003849100760194150851d1611124657f86e51566231c1e6883112b22c2421d83910556106c42689070922104c42d837290bf2444581403b916200ea136c29304e601b40fc826c901301940be81d68d533d84424431795722f1208bc117062d16ae032817d141515362098bad0a99146e699810c882b2da425e8bdf170625bc74a8d2b0aba18540b98bd4879b2bfc559875885cf065428d428f80ca05f40ed4087960e2acc04384b6837310f4220888a8077001c3d885cb161200ec5698b27036a211458d86a9099e2c2c462403b918e25645838007079a2c140dc86e51566210401d88310eb2142410485ab0fa21f6c25b80878d1611c201dcb0511862604420800716121b945838ab312b22c0c0328087051e00ea043c209010e0b9c1c5840f13ca2f4c20a888f14da16ac34584b6882b1b94274874d05422022173c95910820824464896d0dca1ec466d89090c4216642f8408792b22c144208209082a0e2c5828b07104a021c21e82e6810f2c142e588c3130223244b680070f621b9403287ff0126105c0d4895d149a021c3b482a110be115220ac8c910821b944ac8cdd082616ec20a480982fa11522ccccef10e115360e78a7a89232c144ac841306e6201c2a6840a8827073c5cb43c594da1d320dccb07079a2c144628f6105f23c0479a8ebf1d2a3a0478987b100ca2bfc0dc86ef046a05943c78b1d0702235471785e5096e202429d85371a56390c57b8ca505422da43ca8d3317be081a0dccd7b15fe2c1c1e68b05118a3d845858f3516123afc7408b030bca17dc4ba8825108225b44648ac511862604695800b03720a3c1e2843d086a10fc207888b197a336c44888930a1e124424985610b32104c390894c878b34ac0058aff160a23147b08b0b1e6a256475f806513ca024c50681e303be345c20e83c9136106e61e68aff160e2c144618d2b001626042fb8ac5118a2c2c464896d108220944ba85e5000e35ec7b08f011e6a256475f8e810076390c0dc843d09c6222c44888930a1e15843908415071628044a68eab0cc223e450383c4936326e45c1871f12990a3e5828b07118a2c2c4648841104a17dc5848959000e21fc4398809108612dc3ed83790cee301432f8a0505ba0a3c4d889b310d128163608a05143202242744a019122210458288c5161619fc500898112b2172c3d88a0d0fd60b7c52689d5146128062d38565150a1b024a6ce431c5e34ac46a8aff160e2c1417c8f011d2a3c4c68b841d1372071c103872b1b4a11e40fc806d0aa2253441f49d583f201b42a844158f62336c66e85a1078219f42b988f0837338bc57f8b07118a3d8458582f91e6a256475f8e951e2601944f28093082e28340d481e303be345c20e83c913722754103403b960a17dc562884112ea001c3d88b09160e2564032887f10e6110440484b5096e1f6c205886310d219dc60281b911e213a41508415161e28044d9803a94332b1456589590b960702316c1750c5a1a8a506c7b114661fac3f749e580ca079c04949e3811218224efc18f0326200a4eacda503f225721e6cb0916062c1c003891115fe1b94559807110621d644ea8825108225b4284888b1b3e33bc21383cc93ab2c244ac8441044a20ac156890715f221345b8885b14a1244658488c5121f232451a471b8e9222ec38d472f9af61cba443c61f115e2f123fecb69038e20fc46a8af91a2a187c4434207838e1dbc5f18206810f2c1c5828087034e1f6c4878ab317ee11c421e86890ed212d43fe8910910b221437c48db90de21fc46d49ad939a05524aec29300da09b245fc385117d25366468330924b20fc3298c528ffb1ff40aa485f960e2acc1188a6d05ba11dc3a641b794ee06da41fcbc51291202643985aa800f001c37886ef107e1e045934795960e209475582b70cc223e40f18a0703b6145460546f59b0618fa302c6611d65001e0038ad30bed171e6238bb888c704945a442d592ba224443141cd88762492003c5e51d2a34ac30e8b691a6604345c8800b052e019475f8791116225d42e5896d12b221045858f6116063a044de88c90f1a2b145848f351b4a073446a86051c8625345828f0108c618745b48d2b1a6604345c88e951d7e1e444ba896d108222c45818e810b962c2c46489bd158a1e346d281cd0c0a25345828f351612) (q (ReplayFast.packedGroup 6 0x19dc5ef8b830e3e0a1421e81b9180a090c28488c90b1a336c48682530d990a161bc84a91e6a2c1c41285e500ca106c0498277120e109c2158423036224044a6887f0cde0a1456080890c59081e57b82ed01120a8409b8bdf1b4a2e0c38f8207087a11040dc8ac11c860a3c695855d03c6079c65383c9178a181c5f18aed0e8604443a483d10e5e307c6068ea11d6e29dc2788bf10aae2322103c2a11e6a2c1c17c8f13083638bc2138f010bda390c13b82070c020ada1e8c8911126223c58388251582230c4b686e517a61cf4345873f06e627e4463890d0ed20a044948a4d09820f443d98c1a8c5b31a42e145ed883618b46a945378f5e28bc33f82c083972bfc00e8b0703962be43d7867f0df6062c25b41cb91aa072c22088410bca390c21e8aff0dca3afc581801d160e0be47898c8f0e2e2bd44b688c5104a2acc5b28f6103723554695817d0d161a2457b8ca505da329c2848933026e2f7c5e28831096e36945c1860718260a5c1ba81a7033223bc5f18c1f051e061462681e7063e345c3138f0100e214da18fc7af145e0c7a29bc55716a213d20e5caff003a2c1c3628aff0ca635e4740801d191e1c5c57a88d50bda072c29b8539197634ac57b8ca505da329c09b8bdf178a36945c18607182623bc21c818502222bfc75f8b0705f23c4c64788c51ec21b241c28f010c4e345c37d84b68d933cd446a8d7915fe3a0458382f91e26106c71784271c6e22ec7808b9d10921b1c46d8c4716ca345c0d888088bdb00742f68d17160e2bfc51787af0dca01944628ab30af21f44364838b070a102c5a084708d932bfc583867f145e106c213842909062322362caf90f5e19fc37d818b096d189e79a88d51af22bfc7408c471c722e7436345ed95fe3afc740801d160e0be47898065118a20945598f610af234ac3e88f350c4e0e2c1c28b6d08e22ab4780886f147231a434483730816119c516891f19ce165c2f64627803a2bfc5838f351a5623147b086e51d7e3a0417c8f130836109c78085ed0a76302425b45ed991e1c5c0ad8b8316c625bc57f86531af21c8446a8331178a360c62984e11c5e1f040888af515ee329449981370a4a1bac6d28e370b9b1be43f4457995fe1b942c78753075510a624f84291212203c2bc45958f5e28bc3f5831e8adf35e45df8d2b0c2915566b18c3687a730641b743958fba19d42d342bf9336159213bc22b046211520ddca3919cd0076584801d15fe12ac1c881bb15fe1d0446241bb960615ba00ec8b1003906463d587c70e9e1b1200ecb03118a2c243a08af51606064457c8a2f0cfe1ebc471818b037624cc79a83911552323c38b8d1502b62e0c5b18d79108217944b7871f1a563a0475f8065072a38bc395801d07a636945f187c1022215346528525117638dc13b8557119109de780827718ee12da00ecc8f0e2e25bc0c88d1502b62e0c38f8b6315ea2c0c3728af90f5e28bc33f88e30316179442081bb072a38bc3958391155235e46958e810ca6019446384810a7e329421c85250f82044415f801d1b490afe7408e2f11762c0c71b8af512663cd475f8c8f057e155c464454d8dca1f34441883111e224da29fcc77096d120637287cd0bb2230c3fd439587222c0c5548c8f0e2e34540ad8b8316c635e44b7871f15f219fc3d78d2b11c63a043298ebf15ea019429f8ca508721494270818502220e541e98da5002a2c0c57a89331e6a3a046478e2f117638dc13b8f010aae23221cacca5002a2bd44998b0307222aa46958e810dca3afc00e8da5072a390c60f8c0d002a2c0c57a89331e6a3afc6478e2f1c6e0afc2ab88c884ef3a5475087611e2a3d847408a69129e09dc74e43d388762be43d786e50f1a031c14c879908aa02d4648803919a90e56647839113263cd421d8e8116060ee46658e2f061222ec71b82bf0aae0e9c2aa83d2857f3a5475087611e2a3d847408f0106f629a413bce891772311c69783f1056e137a00ec3911606168c25384a11ec23cd421d896d1d023afc15580c704ee0a64665847508aa38bc0a588bb1c6e26ec0b4801d013a0c2c66a8e430f16392c684896483770e44554896d0dca2bdc3e688c50b2e176444186c9119614fc464881708ba155c15f41919612235474086531d7e323c38b8af500ca10ec17083951e0206ec0c781910a6604dc6d28481170614e469588e918da329465381731af223bc5b18439178a304c0c281111e6a38bc45d8e370e9629a44628f611d2a3a8475b8a77141e20345318eb31d3a3a242748d63177d137e7b084de891b358c24644818e2e2f7c6958d32872b109c65042e1920e332a0ddcb0303761d0446241bb9e022c0c1c88aa908761b943298ebf191e1c5c57a8d7905c2231400a8d7916060e44554843b0dca194c75f8c8f0e2e2bd403285a30942129c6658423085612040a28af7194a0bb409b89bb021a36945c18b630872153468b87af036206f40df81bb139611d41ca82970f4a335452689d10b2a2972170c8c50b4612842538ccb084610ac240814515ee32941768137021a2e0c5b1843905c2117446442e19b4a332c7808b0307222aa421d865300ca0b842a68d170cfe06c417d880908ea20f450142e18816200c41e82e08a9b3a0438b88ef1c5e1f040888f351d2a3d846bc861f182622ec71b894f1d3a3a245dc86f91ac61a5229fc6e513ce) (ReplayFast.packedGroup 6 0x1d8453b84f1080a298c52484cd1a5e0adc2fa460595f21ebc33f818b160e1f7457f43f19a5e0fc415b8bca8beb3acc74a8e9c8adf2c242fa839d02cd142e7178bb90c2e2d82037c5e716122d1c7808af515ee017c46a8c8f0e2e3294176810d17062d8c4b7871f003a228c2708e2f0f82110457f86531af224cc79a81fb072214641708ccb1d7e21042fa82f51c6e11246b18b9d083e36942b786f91772185c5b086051d023a247518cdf0ec229dc26b8a0f118a3d844068a6314922ea468b87af037e06c40de802913960a5c0bb8a4d0cbe1aec1bb806f0fd6256c28546059082254c405887310d1172658482030b91179e57f87770f5e19fc2f38b070fbe32946478af50e2e0bb40868af71266179c6958ca7110e23144588e811c8600745c18b63114638bc59285e5181a25bc38f84e10f823134420896d0f6638dc7258bdd1d123afc30247df83161f72302cea30ec2337c5848f61160e209457f8f3517e629dc1c2842709e2117c6cf8e9514c62d942718e9d0d1218123d9c8d51af2360c57f86531542358c5df45e7916200743bb8a2f0cfe1ebc3d988b11d02390c00e8ca5191e2bd438b82ed021a2e0c5b188a31c5e2c942f28c0d0eee019466581b11d2a3a844628f611d7e358c7408e43194a323c57a871705da04345c18b6311462c94606896f0e3e13843e08c4d0ec22c2466584271e0229a46b688d508762bfc3298d7915ee34ac2f38475194e38dc12a8bbf1c9636945ee86f91d12338436647b39a2a062c47188c51d7e3d847408e43194a323c57a871705da04345c18b63114638bc59285e5181a25bc38f84e10f82313457b8d2b0a4a38dc7258bdd1d123a8c3b08cdf15fe194c6bc89331e6a29dc2788e951d3a1ecc53184050fbb1bec25b47b39d66292415b8c9f1a5e18b23bec2b7120231423bbce43003a32946478af50e2e0bb40868b8316c6228c0588c1f0bca22c47408c0d12de1c7c2708185189a2be446a8d1715fe194c6bc8af712663cd475f88c51ec234ac3168e391c962f747448ea319be1d8453b84f10d9a117c5318c9f14911bde75f8a628d9b2c2479a8ccb193e109c5248f0117651b2664f8b2c80eb2aec03a46c5852e293210ecb0315162b9c3d6808f069e0cfa10cc219043a115233ac9570ce918b66b185448bdb3a747508cdf0ec2365c1bd8eb3177a0f2225ccb8302b2228a24ccbbf14921be464f4415967225cc0f188090509103e08888bb0e9629a461843c591061df216ecf610ded0a163a984b884a729dc7b08ba2827b04f457a41cf93221f120e5cbc51a56185201bcc8f06622bd45df89b6803b2c244588b03118a00742ab88c8803b073c57a825315ee24cc65281cb05422c0c0448af90cfe1ebc0c5801d11862c6c51788e31d020a141c5839d073e12244e882dd1d2a2c1c4628f611186209457c8f350f5e28bc33f88e30316323c57a806509660a0c1e2840f006e231c0228ccc878b1c5c4b78d1502b62e0c38f861f0c0e38bc3958d2b06623afc0498455040e08c433087fd08f10b7612188c8850b2be433f87af03162c1c4618b1b145e232466d82c10fb6231a141c065088221fc63e4253839e2be433f87af003a2c0c0e58a2f11c6231412985571191094e5838b0315f219fc3d7818b1186209414288c9145e0e2c2058b1b0cfe1ebc12184b3118e12dc3f5866d06e61634521825305061b2a142cb1b118a19fc51787af0eee231c3ed84b70fd6102c33683730b1a290c464825309322d52136c3730dbe274a121c2dd0581081e57c87af119e1ab425b4009959a262c00487bf0af6358401541cf91aa072c75f8e81160600745838c8f0e2e25bc57a8065118a3d842f2884112da209479a82851b4a081c00181cf0a7206e4695809315ee0bb465381df0112308c5ef8bc507922e0c303871f17c62bb41218385073a278c74a84788487024c79a8f610b46106c6a98277084e06c44a6420795ea072c1428da5003a2c1c79a85e5118a3d8446a8ebf1d022c0c17c8f13191e1c5c4b78065040e0e141ce839f1e02105400e8207071614ec1e2843d15ea090c3308c05096d090e13681cb050a369479a88c51ec2323c38b88d51a5634cc5ef853b0486071c5f1876f070a3afc7408e9508f1105657b8ca505da24cc04489d113c62f7c2448e431706247438f840f1c5e279426e8743022217b457b82a115ea24cc6528f6111aa2c1c17c8f13191e194c5e984148bdb071c5f18b25181a21245ee8e4b1c6e1cbc6958614878b09b446a8c8f0e2e34ac6998bdf003a14ec103838b15ea072c1428da5118a3d8475f806513ca024c0ef81e3079217b458388c316362acc5e987cd0c5a0a8422a817d078918b63e685d9160e2acc412896d0b8615422f6c1c70ede2f8c74a8e81070a3cd423c45518fa2021a136c1cb0c1a091c15b8c8f0e2e25bc46a8d2b1a662f7c5c1871f003a14ec10383851e023cd44628f6103963afc7408af510fe09b46d28e2f09ba090c0e38be30f8204442a88d7b191e1c5c6998bdf15e2360c6b18d6c8aa322ec3a58a6917e229dc75b8e951d410a16036855084872c1c5b2868b096d081e00e8b071e6a20944b688410bca23147b088d503963afc7408b03191e1c5c4b78af500ca1ddc2d18e95040e2c1c461882512da21044628f6111aa323c38b896f15ea14ec2ec88c7163634ac3ed836f1a66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x210c1dc8b070882019403782f9050a286c75f81ff03fa19bc1ce81fb055a12d41c5848911623a041ba8f010efe3c4c20b8c8f0e2e358c1df81f91b4a3cd4439887d1a561ffc0498d331af6095435b88a30c320d940c2811100563a0464787171ac60efc0fc8da51a5634cc12a8619030a044458481fd03fe3cd457a88d50c1206c47178ca31a2e22ec71b8037088a0432015caf91a2a14dc1988a89150a38bc45d8e37109213a43338207177e0dcc69f8955005a1b7c2d689510c75002600e806f00f214e429d8d2b005622c464787171ac60efc0fc8da51a66095430c8cb9114600d479a85e51d02390c7178b25181a3c043a18111160e0be478981f903f63afc0048f6110922f747258e3701622c1c74a87dd08f20d9456486608013176453e8008806b2c244588b03118a28d4464402b961210ec03c817b191e1c5c00e8d63077e07e46d2806f1a5634cc12a86191972228c5c0853b0a72390c79a81fb15ea01941dc8ccb0a3a31b40eb80cf0ffe1c447178ebf052e082c1518ca31af61cc42f285d91b1e31341b28e371c962f745b0802b11623a047448ea319be1d8453b84f1006a2c0c2ec8391092a109c57c87f5197a232201ac0350fc60a941e087af15f2345c46a80370d9a23147b04035802a241c20588b11d023a2475f83730b661a6c7b08d3f040e1b340d882ea805717640a58ebf120e213421d839102f62d5c0fd8f1513f603ec1d387c51e0200d41338b0300ce176453e88d30f4e00ac20986771931019e7b088491e4e25cc59c83ef0fc60a94033893501da0f02175cd17006d099e54680f51742254c5e4880b0ebe19dc56585750cc509565ec815a80f301bc29c801d00f22c1c0fd806f16122bfc032826708822acc2cb8cbf02fa115412a87cd181225c42ec85d1100e0a1442684b705d6069c0cc886709810a1615584b5055a0e2c205407980de099c647801d03f614ec03c8c09096d01e65848aff0f9a0e444c9851905ea21cc29c884d1996241c5e488c51ec211247408d2b0a7607ec78a80790f5e293435684b680f338bc38b896f1af22bfc329872116120e444c9851905ea11246d284dd1ac60efc5b18be30f82044475f84411e6a07ec57c8d17016223545a38079066238dc7808bbf0b99099e037853b04ce2be41428b0715fe1bec25b42c395762392142caff0ca6323c38b82671a2a056c5c1801d02b225bc6bc8721097213840378d2b06622be433f87af170214e47218b090f9a3cd40fd83b91996213438887310bca313414283b9109a07ec5468bd70b410a167408c0d118a0a144e08ab3079a21c44f589e6850b213478a8f611d0217944838e2f0722390c75f828516062be457f84951192249c2a688c709010a167808e951d42253c3b08e9d14d23a245ee8e4b1c6e0fc413ecaff0ca635e45e28d831542358c5df426780de14ec00e81fb04fa01bc29c8b0915fe1f3400e81fb1996241c2138267002a102c55985d084cf00740fd806f15fe1f345848539087601e464787171a5634cc46a8bdf0ca612e4721871111623a042f28c0d170605644b78d790e42138439881111996109c7808e2f10823cd478a8267016238dc7258bdd021909f658384fe84cf14e457f87cd03f601943d781b108ea202412a8285171629343a886bb1229043675f88c50d5101e620a8afe80df00746528c8f15ea1c5c176810d170601bc6b18cb9114607e46d286191ada07fc57b89331e6a2c24032828304fa1104421807915f234543d7867f11621a0c740886b030a3afc0888e2f145e38dc4718b9d07722c1c78982f9118a3d84161838b070a102c7808a1b0ffe1b1c6bd826685872c2422082aa80f32c2402f80790c5109f600e806f03f20a0c6528c8f15ea1c5c176810d1706358c65c88a31b4a18646b68af712663cd4721827d15f234543d7867f0d0621ac0c283d1160e0b0c7408111118a3d8471785e5031638dc45d8e4b1a562f747448ea319be1d843ee8d7b0d2a162c64f8a4909de13c437b845e858700740fd827d15f219fc3d78a8d0ae222e440787eb12a628bc16184ba87a301bc5848af70542019428e427d9c86007403781f9050632946478af50e2e0bb40868b831ac632e44518da50c3207f457b8b0900ca235471788410bca1f045928c4d11622c0c7408c0d12da09f40378af716120194636427d918a09f4583882512da210457b82a103f2019410f8ab30ffe0aec0ed81b909c6079c1e8427d9af61cbc5df8e37113a3a2475f8ea30ec2337c7b08b07104a2c2479a8bf314ee0e14213827d0ac613c422f841b1b3e00fc5318435087e06e42718e95112e3a743be8eb28507323c57a8d2b194d01be00e85e70c0a323c38b8ca515ea0bb40868b8316c625bc38f801d1146138471787c10bce2bdc4998b0900be01bc4588e81022215bc75f8065161211045838aff156623147b08e2f1c6e2e7474082f91e262d1c78088d50ca635e479a81fb0d8e34ac3168d170f5e1bec43f887b16ca230c1418c69101227e412a81b10c4a106c3b4837700f1181657c87af0cfe28bc47186051a562be43d7867f03162bfc46287dd15ea2bfc58488b11d7e0e444c98d1515ee32942928c8f0e2e0bb40868b8316c6228c7178e371d0222ec4b7871f09c21f0408886531af224cc79a85191ec23a0471782f50892358c6d286950df22ee47448ea319be) (ReplayFast.packedGroup 6 0x2be43d78a2f0cfe21740c58acd161222c458181cf11862c6c5858aeb0eae13d432f8cdb06ee1f6c16046f795f21ebc33f818b0dee1ab425b46f795f22c2412688b116062b34585872915fe022464a865f00c628bc33f87af0d1a011437b875795a62c2422082aa839f2c2c5848b0707221d044c981ce8e532be43d7867f03161ca437d84b68e530b3c3e68b0915f22b3458586cd0dca09344588b0315a62e543d7867f03162c1c1c883b913260bd439486250d5a12da394cb0b02d6112420185a2859f2be446182cf0fd6231a167caf90f5e19fc5848acd161609344588b0315ee0b3c57f8089192a197c0318a2f0d1a011437b8b0908822b4c6a94399960e35d41cc42cf859e2be43d7867f03161f7238ecaf90a5a20ea37bcc8b09110b3e57b8b09049a22c45818acd16162b4c583839113260b3c1cccc9501120e62167caf90f5e19fc0c582cf0d5a12da2d6cb09132a084c08d8d5302fa02740398aa908650b3e58386e5049a2bdc0318b0908822b345858ad3172a2be4517867f0f5e21742d68af9161209344588b0315ee2b345858b0707222b4c4c987af070200ac3e38063052e265437b84f51a2a26e4652810717062d8c3298d79191e10e46958a2f0cfe217429286e5157a38bc71b8b9d1d0225bc38f84e1030a044478a844115960ec449b82cf0ea6163c127890307550b3e49b8d7910821b943298af9161222c47408b031a562b347b08ad315963cd45178d1507623afc478897311b21d4434282cf0a8a29543638f010f2626bc36d88a111f61c8c2b246f795f21ebc33f818b096d16b6312851900da05ac14c830b02fa300c61c8b8a849f21044b687530b1e093c44985650b5a2a74521424f911a0c9c2d686cb0b42093c54288d0864b1b9433f87af11362c5c54285a0849b2c2457c871d064a2be43d7867f0316093437d84b6849b1c745848af9159a2c2c36688b116061ebc33f818b160e1bdc1c8824d0d5a12da126c7cd0dca22c4581884112da2b4c5ca8af9145e19fc3d783810d1a2174312802b008a01b43b3824d0e510c9657f875711860c943f588c68eaf2bfc4588b03159a2c2c5698b0915f21ebc33f818b160e10ec1c887410d86145c0fd88270eae1ab425b4757908225b45698acb172a2be433f87af07620e04312802b0f920e244448565150a1682398caf90a5a1fda394caa91066220c2a1471d91622c0c5668b0915f21ebc33f818b15ee1c7457c87af0cfe062c39486fb096d1ca657b88b1160634ac5668b0b15a62c24583843b07221ca43a08d7502f612ac3e280fb05551ca64588acd15a62be43d7867f03163afc71785f50d5a12da38ecaff0dee0c9435684b68ac72c2c1c889cf00221d046ba815503fa158a192caf90f5e19fc0c588c3163620944588b03108225b45668b0b15a628bc1c0868d005622244408855064a28d446384b70fb626b43b846f796162b4c5848b0708760e443a08d7502f612ac3e280fb055517d674085e51c8634544dc896f194a041c5c1871f16c61cac3a181111af2194c57b8f6116163cd457c8a2f0cfe0e0442e8c8f0a4a10e40cb8e370d223a247518cdf0ec229dc288840514c6292461d85451a5e0adc2fa454595ee24cc6528d630a890e66583839913220ce237acaf712e20fda328ce891d2a0dea03fcaff0ca201fc03087c48d9b2bdc4b883f709d20ad615a80088d6f133c619458595661b943e685971382220c2c28ce68d533acc74a8e9c8b6b14442da4675918e1764331c8c31a410fde57b85d907ed16f658285bd161518ee2fb88b115a6243c58145bd92e216f41c28427137a210456984c1083613e6583803b1a31067e7408f151ec23a244248ea319be3c043b08a77116e2bfc3e685970dca2c2c2258e95096613e474e88830eae3acc0cf817281fb2bfc6bc86530e3901ae57f84ab02f61f14630810100fe0e6403580fc8c5b17947218b25189a3c5458285b71e063d8471b869105d621243258e9511311816483841a8bcf041c5e28d2b182110d6210843508350fd658282cb07ea0eea2e6cca51a563042133cca51b4a20e430a8267054916ce1508b3b1a3a09122c5c819111e119a2bac00b0e3e358c23f4151873e05422b8c95b0af515be7178e430bca303a294c36f0fd614a464e8c710aa515363f58a4c8713143c1c4453995ee24cc6528ca701ad099e1338af089d31b9427445379c6e1a42274c7cd1ad513065698cca897732946958c1089032c14008876b0889117e032851c888b214c42b8154882b225c44a8bed169d104e5858391002e05440fe815f1a86257a1d8cac50ce90c1621583b084231b944a98b0510162a344838c45179219a4108830506e61f6c45388a5033a29343d58b17153624ba1f8c6e50f9a1eea0dac1b500550fbe0ab865e84ab1c5c69982550c2a221c37a43d18e46349a1e7c40b06e50e9e03084888587236456782c2862f25ac4a8894685cf2bd42de819305cd0bb657c88d51a2e228c6298137062e360a175c7c3079e2d82152c185032e04443944267822e22bc341420780ae11d20cbce43183e00b20a5cc8f02b60cc45e28c1315fe194c6bc801d166503b671c8e4b0dd9033e3d58ba480f320f4228406f9b22065c6c7406795fe35e4329862c806b05cc0c78794805b1794606402b80122c2c462401d910a38e2004c06f0a722c2403c801d0012)) (q (ReplayFast.packedGroup 6 0x2bfc36689cb02fa2b2c5ca83b1052e0b4c23a806502de12dc52a8aff126e218c2d785b10aca268c4d48a9d03b623ec35942378c4a2e2c14c82510e9e116c11e802b1182218c19382dc819f32c418f8c8f005614b411b8aff0ca634ac0058d790e421c5c6998bdf17062d8c3958f3516122b347b08ad31d7e0a5c3c687cd005218046d28ca71c860f2459c8be3178a1794458874318263a0406742378c4a2e2c14c87530ea208f44b68542831703ec2d440cf9c6e1a44207407784da2be4584807711622c0c220824b0f5e19fc0c58a2f0762033c46288c3163608fc57f87b5046e2be43d7867f0316093c35684b6849f2be45848077047e2bfc12587af0cfe062c06788c316361ed412784b6846f2bdc4b885d9096e232446386ad0ee219ac4c786a50ff6348455e885d046e05f403287d3099e07642ab86df0582102c54283730c721634311426d96162312127c06308821a9211fcaf90f5e19fc0c580cf0df612da110c1d70a2605f414b8432819f2be4584807711622c0c12587af0cfe062c5838391019e0e6457b86cd096e1b0c3568220819f2be43d7867f0316033c35684b684431bbc62c41db95fe2a7454b40cf961201dc57c8aff0f5e28bc33f8381049621743728abd031621040ed800910f621cc2678b6714b6033c25b893915fe1f3c14b8a2f076221a4403883d09da1a1439b873504da0a3a0edc24b118e2c2403b8af915fe1b343d78a2f0cfe1a3402284fb0dca217455e8063160e22c40c58221099e2d9c52d80cf052e08fc40b881d107a0dbc49c88271606265427a84c915fe0e44436890512060b3436d88f702fa2aac19c81db08ae128404681f303de14fa11fc24f12722be43d78a2f0cfe217455e82cf15fe1f3c57c87af145e19fc34683b1111e21542d88565150a2a7411f82b10e6a270c1958a42847f2be433f8aff0dca1ebc5428725153a1b6c11f88fb14c21c8a167caff0f9e21044b68a2f076222341938869100e20f427686850e6e1cd44e98372849f2be43d7867f031612da110c24b15f21ebc517867f10ba01dc5848aff0d9a018c3728b07072222c45818325052e1f3c1108817107a2a54239422195f21ebc33f818b096e01dc5848b070722264c42088c715fe23144b68af90f5e28bc33f86e510ba2af41c086cd00c622c4581837909ea093c14c88371ab216e466582f504061b64167879708ba0884446424f95f222c41258841118e2bfc4b687af145e19fc34686e510ba2af41c083b1019e0b3c446888f10b216c42b2824f153a298447887230d0a23ec36d453f926a0cea27dc06305ee322a276caff0dca19fc3d78a5513521682239c90512061b6a192caff0f52018c3728b090882199414c8837061616b2167c6e50f5e0ec419382cf14820abc16e8841145e19fc12788f10122193a16ec951064901de1258af90f5e19fc0c588c7049a092c46385f716122be43d7867f031628bc03b88c30fb62c6c3f5836f199a14fc3b88aff03a6133c62c8af90f5e19fc1258841118e01dc46187eb03162c6c5848a2f0bee1f6c666836f0ee214fc57f81d3099e36943da896d104a11ac33586611a2a323c0ad89b9170626746bd88c51ec234ac198896f0e3e22c474085e51c863cd475f8af7194a24cc3fe84e10e86044416e882513d613ec44042dd9e2609540cb874b1c5e38dc3488e891d46337c53b851117fa03aa126cb0b0de613b20e9c825118a22c4581884112da00ac444888110aa2734487815480ef22c4581824b16122be43d7867f03162c1c1c8824d00ee23140a0867480ef2be43d7867f031601dc35684b680ef09345838b0915ee22c41508933194a2be43d7867f145e25b442083910876145c413846b02f612ac1ea8d15049617dc6478d2b0662056c74085e51c863cd455e81d3048a0adc03b8af90f5e28bc33f8abd12da21042358b0711622c0c584818b07621b944628141019e29343e7872d08e6159454285a080ef35ec36187fd1b4a20e46b180770e8614e40cb81110df21d2c71c8b331d123a8c2c985e51a2a2be4447859f1c5e2314383860b05b9164e27d8888849b092c4638af915fe1b9412685d90995093657c87af0cfe062c12686ad096d132e3e688c30ff511ce444888b08e6132c167446b912a238c444424d91623a0472185e51a2a26e412585f7191e056c5c18b6312de1c7c57c8b0915fe1b344998ca50c3e03f42708743022223147b086e51a563cd43d7867f145e0ec475f8abd10ba14940cb824d099e2d9c06787cf0da61d2c7408e2f1c6e1a447448ea319be365c7598e951d390b3e193839a849b22c457c8aff0f5e231475f8e2f0be9092e5668b0b15a62e5457c824d11622c0c16789710e522bfc0e788c30dee092c3c387eb036a164a125c6f715f21ebc33f818b159a2b4c1268b0911622c0c3948aff039e230c58d82cf08822c2c5ca8a2f0d1a01143ab838b073e0e143af8acd15a62be458488b116062bfc0e78a2f0cfe11ac3d78381005621740c588c3163625c4585884305ee13d412184b7096619ac1b9858d04962094521475f8ebe29d403080cd0c4a0a5c35284b68ebf2c245668b0b070a2be4517867f071611ac1cf839d15a61ebc1c0802b10ba062c4618b1b15fe25c458187c509ea090c25b84b30cd60dcc2c6824b104a290a3abcaf90f5e19fc0c5875706f212da3abcad31326) (q (ReplayFast.packedGroup 6 0x235c59c853d0a1207d41ae8862821322c47408077159a2c2c5848ad3160e033c68b89b9083a2e0c5b1824315fe2e546ae819f0f3236945f1856f1a56002c38f8e2f0e56179472187430222008411e81f70dca194c6a48f01199610ac21183b908763c5479a8f61159623541d88ebf02120a4416e8335066e1d3c0c88b8b025e05f44e581e3035206b41e4814b122619346528b39059d052e5818f15160e1e944e8814b01f60b04424410991623a0403b8acd16162c245698b07019e345c4dc841d17062d8c1218aff172a35740cf87991b4a2f8c2b78e2f1c862c94695800b0e3e1cac2f287430222008411e81f70dca194c6bc8d491e02332c215842310820b8421d8f151e6a3d8456588d507623afc300823f079207840d481ad036a0cd419b874f03222e2c097817d08aa0424489864d194a2ce4167410993722e0c5b18be312662c0c5848b071a923c04665842b08460ee421d8f1511aa323c3d28331021227445e28ca501f6304c160862685bb22c47408077159a2c2c5848ad3160e033c68b89b9083a2e0c5b1824315fe2e546ae819f0f3236945f1856f1c5e390c5928d2b00161c7c39585e50e86044401086e50ca608f46bc8d491e02332c215842310820b8421d8f35159623541d882dd12da194c03b8b0b160e210417088d507621d4c3a8854302e6000c0da42dd971605f44e581e3079206d2167c5e717fd0b0637e813b15ad06d675f874b14d222c45818e2f16162c1c1c88f151a2e3d840da8e370162168c26f86fd123610dc4f641b591623c5475f8691036a212412f891b086e11b459c4243959a2c2c56982b4833f2c2403b8b07004210ec75f88d51a562b2c5698acd1ec23cd40678d17083a3c545858ccb08563524780823d1162067c00589b917061c7c7178b630e56179472187431d02044457f86e507620a6415382911b4a29345f187ab0f6215bc6478331178a304c71b869104da21220cfc60107922bfc3728b95033e003c00b86b7149a1eac121419f961201dc5838021047a07dc4588b0315fe1b945698d491e022b345858ccb0876033c20e8f3515962e546958601079208fc0d481ad033e1eac3a781910c4a04bc036824a833f345c5858f61048623240058d1713722e0c38f8e2f16c61cac2f28e430e8622c4740811116062bfc3298d7900ee2c2c583884105c23d8446a83b11d7e01b409b82ed01621c442b78e370d2206d40cf825f0ece18c459c426d923610dc127c9ed0afd092e3d285eb0781090e00589b917061c7c7178b630e561794721874311623a040888aff0dca194c6bc8077160e21041708f1511aa0ec475f8da5149a2f8c3d88b25191e0cc45e28c131c6e1a440da840f04be246c21b846f167108fe5848077160e008421d8601079234ac00580cf1a2e26e420e8b830e3e2b345858ad31c5e2d8c39585e51c861d0c4588e8102222c0c4b6823d15fe1b943298d791a923c0442082e107723c5479a8f6115962e5446a83b11d7e272c23a817d00662e2c27a875304a21d3c3aa87510a86323c1988bc501fa2c942b7824311622c0c57f86531af238bc03b8b0b160e21041708d171ec223541d88ebf026e02c471b8691036a08fc0cf42439b4a304c71b8691036a103c11fc25f123611ba0fbcaff0dca2c2421d8b9503ce08fc4b68ad3159a2c2c42082e115960ec43a982510e9e1d543a8845b0056150c46081f7064e2c34431423f971605f440489cb1ab908f6695800b019e345c4dc841d17061c7c03b8acd16162c245698b071c5e2d8c3958aff0ca635e46a48f0110820b841dc843b1e2a3cd47b08acb11aa0ec414b878d0f9a1f1c3018da515ee32945f1860118221f041e48bc5182638dc5ce841f036a129417a878313a202dc0138ad703a5076e2a28bb883a73d8475f8d63177e1be43638e81116106d678a8ebf1c861a444588e4b16c23a04424874b1d12235c48d8437167229a47518cdf162e063453b89510be210146478a630a8a052664f8a48819f033c0ed823d03b6033c4618b9500ee2c245668b0b15a606d40b78b1b145e19fc3d782970f0e074c22088b1168e2c0c182823f03ce07940f081b1035606bc658831f0836105c296838b073e197c421808d0646090c25184a908b22a2c49a833f029203a211fcb0908820764289802902fa05d40308af70ee212c41bb84891aa5074e3c388c3172a2c245668b0b15a606d40b78b1b145e19fc3d78acb076225b4420850d046e32c418f88c7096e1f6c0e98770847b230c5ca8077159a2c2c56981b502de2c6c3d789d5149a1ab425b42378a1e0b4c2b28a850b41076e0678b95159a2c2c56981b502de2bfc37d84b6831725b44208b52819f28bc03b8b09159a2c2c5698b07072210ec66583b9108206c40678b070dca2bfc50f88c8819f033c35d86af0d5a1e1c6218b0303b605ec255809303161b3a0edcad3159a2c2c66581b11612210421d8a2f15960ec457f86cd139605f45c5845b10ca20041b788c6819f01dc5698acd16162c1c66581b1161210ec3d780cf12d21b144b340cf80ee2c245698b071a923c045668b0b199606c47178391108210ec78a867f0f5e2e5446a8aff0d9a00844e5817d019e2c2421d807715a62b345858ccb03622bfc36689cb02fa0e444208a2f0f5e2b2c5ca83b10d7e08dc5178b0915a601dc5668b0b10821afc21d8ccb0362) (ReplayFast.packedGroup 6 0x5f45e9874c833f25b41218b09108220943fc88b116062b4c566819f17a61a6c4e5821f0462168a0cfcb0915a625b41218841104a1fe420d8427110233bc1d88acb0a1a005c287888f1122225455986e5172a062c3a6817d0d16276c4e689cb096e05540f3885511920f0c66d877b0caa046464b8b22805b2b4c56688b104c1005e2878891112a2acc37287750f8e15942d38a85023219f411b8bd2800b090c57f86f500ee2b345858b0915a634ac5ca8acb1ec2033c20e8243021201c45a38f0108822bfc55986e505f2018c02f8579033e3c4c0028017073e1adc5a28da5036a34ac00580cf1a2e26e420e8b830e3e2d8c5668b0b00ee2e545658ad31ec2090c08480711c5e1cac584805f000a005c35b8da517c61f040cf8f1308822bfc55980630af22d1c78082f91e6a235414b87cd0c0200a405a8ca50792079c6088bd3178a195c0a58e37173a313401641b5879a002c68b89b917061c7c5b18e2f0e562f8c3e0807710822bfc3298d791e6a235475f88b11d0204440ce8c8f06622f140a58e37173a1b1c37c8d63177d06764ac85f0805b3d8475f88b11d0200b474a8bcc800b2104695800b019e345c4dc841d17061c7c5b18acd161601dc5ca8acb15a63d84121810900e238bc3958b0900be06d41ce86b71b4a2f8c3e08aff0dca122400283cd0716067c78984411566018c2bc8b471e02194c6bc82f91e6a235475f88b11d0204440e686e50f62256456d8625041206742a841cd991e0cc45e2814b1c6e2e7436386f91ac62efa0dac19f1e2601dc5848d2b172a2b2c5698acd16163d84067841d04860424038844115fe2acc031857900be002c68b89b917061c7c5b18e2f0e562d1c78086e50ca635e417c8f3511aa0ec4314841b1aa60bd41bb86b71b4a2f8c3e08005079a084474081111ac635b40a58e37173a074c6088331194a323c12f85f30bde2b6a002c0c306ee01dc5848d2b172a2b2c5698acd16163d84067841d04860424038844115fe2acc031857911860a5c3c387cd0c0200a405a8ac303ce02dc1b78bd3000a06d20cfc077161234ac5ca8acb15a62b345858f61019e1074121810900e2110457f8ab300c615e45a386e507620044170840b1082067c1bc84a5079a0dcc1e68aff12da2094284888d147227ac5c5889b12a212dc431819d0a45067e5698acd161601dc6958b9515963d84067841d0486042403888b116060ec4584805f161613d43c18ccb0856108c1c888410772110457f8ab300c615e4372896d104a0c2c0cf8b0b07220a5c3e6811b039a01cc12b419f879a14244468a3913d62e2c4f3889b0b5a0e941538291033d06d62918372833f1bf441a82f280e32bfc68b89b917062d8c005871f00ee2c2479a88d507623afc72185e512da22c442088251aba14344408d771d021fe42c28ca518222f1407e84e10e86044403883b10a1e2bfc55986e5139e27ac36d803d11f61c8a038ce2f0ade052c71b86911d122fcc0388191884e106a0a5cc13016204dc6d24109848634ac00580cf1a2e26e420e8b830e3e01dc5848f35159a2c2c5698b071e2a0e4421d8d49077221047178f01021227540bd84ab0a2e369407d882709ba052c0e78b031161052e7178d17137210747b08b0b1d7e390c2f2896d11621d0c12b88891d0202c43e28895022238dc0198691012612e474481e30ade2ce43b1410984862bfc37a8b0900ee2b4c5668b0b160e0ee408482f50722264c695800b019e345c4dc841d17061c7c7178b630e562bfc3728653047a35e46a48f01199610ec79a8f6111aa3afc499802100c61adc6d28be30f82052c3d5874f171605f44e5821303ce078c0d481a5035a3a540c883c9025e067c3518d63078202c41f685eb1c6e323c0798b9d083e042c3a48ca50a8a29a45d48bb90a162f820cfc12f05ea1b944e888b104962c0a0a5cd2b0016033c68b89b9083a2e0c38f8077159a2c2c5848ad3160e38bc5b1872b0772042417a839113261adc6d28be30f82018c0108d491e02332c215843b1e2a3cd47b08acb07623afc0a5817709ce30bc74a8d6313960a9c1368d6d03c6304c1e48e37173a107c3a48a6910a2283c53b8eb71d4222ec74088b0829734ac00580cf1a2e26e420e8b830e3e01dc5668b0b16122b4c5838e2f16c61cac1dc810905ea0e444c986b71b4a2f8c3e0802115fe1b9411e8d491e02332c215843b1e2a3cd47b08acb07623afc0cf82a70522052c00589b917061c7c5858b09160e38bc5b1872b17c61f0457f86531af235247808ccb085621041708f151e6a2354128875508b6323c5e483311d022f140888c131c6e2e740e9891b049d052e5c5817d13963a5413688b11d02052c0888ea1179e078c1e4419f9a56002c4dc8b830e3e2c2c5848b071c5e2d8c3958be30f82018c1dc82f515fe194c6bc8d491e0221041708ccb08763c5479a88d50c021154014817d035206b45c5825108b6323c5e4833116063a045e286810222304c56b8e37173a074a0a5ce810aaa22ea084cd2b0016033c68b89b9083a2e0c38f8077159a2c2c5848ad3160e38bc5b1872b15fe1b9411e8d491e0221041708ccb08763c541218f351ec22e5475f8e4303ee17944588d5d0e863a040cf81110ef61e646d28be30ade04240bb8d63139635b40f081e3035206b460982dd1c6e1d3c0c88691078221241f68c970bd6)))) (q (q (ReplayFast.packedGroup 6 0x23541e4802b1d122ee437c8d63177d00b668b8331178a304c45d801d005a17641f88e950bda3a245dc86f91ac62efa016cd171c5e3d8474089330ca6235475f8ca50a8a2ee47448ea319be1d846cb8a491ac61332015c74b1d7e3a8c66f8d971d663a5474e4017800a17dc647871700ee23546958d3317be2e0c5b18da517c62bfc675800900c621044588b03160e111c1c8802b002e345c1988bc50296194c6bc801d1d0238bc45d83930f8204440108f15118a3d8437283b11d7e3cd46658d4907723c041808bed079200b42ec83170ae21f343df825f07e204242cb891b086e2b5c58b813d156206b46604109979e3a54750402d8a8a2ee4328401788361ebc4208aff0dca06fc0de81b10052272c14b859b02fa29343d28b8b0d6a1aec09787530ea216c42ad891480132bfc3728ceb000a17dc4b68841118e002400285f7191e1c5c03b88d51a5634cc5ef8b8316c622c47408aff118a210446385e51c861b9467586531af20ec475f8017005a2c244618ab3099e36941c98be30e86044405e8d1706622f146098197003a1a447448ea319be1d8453b8511019e32942ec83170b2e1f344bc81bb1aa900b60168b0880132bdc1fb85d9062e0194004853b118613fc583810902fa1da43ad851f04b21152084caff15ee1f342cb85d90dca0ec44f3855f1562240c47c875111962f6c44d88070d61033e647871711aa34ac6998bdf17062d8c5f18e811a2e0cc45e28c13032e2bfc3298d79003a1a447448ea319be29dc79a8ab312663d842f28e430dca01c45248a6309ca03ac1ee880d1e261ae421d8e2f02120fac3a88d63019d04261e487091d2a1c0a067c1731a1d02f637286fb13e61fac4fc8c5c80e3323c721848c805b22c47408e430bca001457f8ceb002e133c1c98743022217dc647871700ee23546958d3317be2e0c5b18da517c62c1c01088c51ec2194c6bc8ebf1e6a00b479a88b11d02390c2f2800515fe33ac00b84cf07261d0c08885f7191e1c5c03b88d51a5634cc5ef8b8316c636945f18933118a3d843298d791d7e13a46528ca70396304c0cb801d0d223a247518cdf0ec2365c5248c9f0df2358c5df402d9a2e0cc45e28c13032e00743488e891d46337c3b08d971492327c2a285d907e23a542f6401780ee235469580050bee323c38b8d3317be2bfc4628f611082231c4b686e519d600ac00b88c3104a14342a485b1147600b437d89f902de0dba016c07113f22b0c34587851715005e5848b0700ee008421d8aff19d63c5400285f7191e1c5c46a8d2b1a662f7c5c18b63118a3d844588e81160621042f28e430ca6002c6bc87211d7e3cd46a48f011c5e1cac3a18111002e3694139894100da04dc68380d511460f244ad856f0f462b5c5e78e951d41005e4588e811c86179457f86531a56002c6bc8721000a17dc647871700ee23546998bdf17062d8c6758b071c5e1cac3a181111a923cd44628f611d7e2f8c2b7802d1c8617dc64787171a5634cc5ef8b8316c622c474085e515fe194c0058d790e421cac3a18111118a231c3728ebf002e329c2ec84ca805b345c1988bc5029638dc3488e891d2a0dea00bcf611d022f146098e370d223a2474a837a800b22c45668b0b161201dc69580cf1a2e090c08482f9000a005c56989d51b4a2bdc4b883f7083a23546518c110e5e26e40e38bc512921dbc0c280bd0c1a38bc71b8b9d083e00b41c88f13168e3c0479a8f611d7e3a0445d81911ec2063c15b8bcf1d2a3a820c8c82510822c242208af712e201dc79a88d503221edc31e8b770a120a140ef888d061a027a0c8c2f91d2a0642016cacd16162c245698b471e0211044ea8da51e6a3d8446a86290836210c211842b005a12ac25184a91e26051474a88b1032338bc71b8b9d15ee25c41fb8d7b19463afc74086c71176184c7508c8f179e3aac15b88fb0c62188a05ec24315ee25c41fb8d7b16123cd45668b0b15a62b2c46a83b11d7e390c2f288b11082209460f8e810ff20e246268c0d1b2238bc71b86911d1202f41c28190817b3a8c3b08cdf14ee14447b08f01141e20346b18a63177e34b4524401780ee2b4c5668b0b000a2c2400b8c95033e0e744f18b031161005e03b8ad3159a2c2c00289d51b4a033c68b89b9083a005c0e38be30ede0a84084824316123cd47b08ebf12da22c442088250a1a3a043fc88950c020adc05e8391070a3a5423c40bd85422c244b68841104a1fe4300850d112a0adc4478a1b1d02345c4dc841d0ede1794721874302222c0c44081c717c635ec17c8f35159a3d845858ad311aa0aac20d8cef1c5e109c78081b50066073419084f50f8a02f20e6ccdb1ac635b46c18af11c6e1a442078f131a7600444f48967143e079c4ef8ad319b60ec4565884112da14342878895104a35dc4408e431186062c0e687750f0e1e041d88acb0a1e2c0c42082f91e6a2c245668f6115a62e546958cdb1ac61b5c2d08d6d0ae615ac33b8c8f06de0cc41e182c510aa158c78941cd8232349c3d58c97078106d67408d17137210742f28e431ec23a54399419f961211046a9808911622c0a00bc00500ee2b345858b09002e11040318c9504ee1ffc016839d13c62c0c458401782122acc37280050542090c03b8b09159a2c2c56583b112da22c442088250a1a2c0c3fc8895111e022400b819f09120174049845503ce) (ReplayFast.packedGroup 6 0x2f421e83150372138c2ae8035111e286c08c801d026d02f603b8009004223145858ac71b4a00142fb8c8f0e2e23546958d3317be01ac0e38be311623a044618841118e04bc397819701aa254404480871e26390c2f2876f0e8604446bd8f35104a25b47b082a107623afc62a8601017a0f2403281190a9235dc7448a3b0ac2007434840bd801201dc1508c550c020f24420800501aa254401088c51616022403580871e2622c47408e430bca2b1c6d285f7191e1c5c46a8d2b1a662f7c3b787430222071c5f18d7b1186231c79a882512da3d8449983b11d7e024c22a81e702fa02f40848b1b0a7606646528ca70b2a1cbc68b81970c261d2c08041099e263a0472185e51b4a1c5c46a8d3317be1dbc3a18111038e2f8c6bd88c31e6a2094420896d118a3d841d880d91a2e0cc439781970e9604043098ca50cce1efc29d8b23072a1f6c08440bd9d02390c2f28c8f0e2e34cc5ef876f0e8604440e38be31af63cd428685491aee216451d85610ade1d2c2ca8d1706621cbc00e86911d1202f209bc6911d1104be1988ca71a2e04b63f585d518b904663a580bc82132a6423841019d0238e43488e891d46337c53b851101d6052453140d993e6347a05ecea319be29dc2888bfd01d5021e41288c3108222c44b688c516160a841d8801102f635d421d896718da0e444e281e700ca14342a48d77112228ec4e789eb0a1e01b42f089f9163619dc3b886a10ef21e140c585a10d962a1464b8b1680db210406a88c912b611141c78add092a0ce407080dd18be0214268406b8042209442088c712da231458588c300ee002415083b10dca2acc035806d0bb2176c2f089f90fb62b0c34580870d5629b43c28a07087a1d340c6818b00ca0ad415d80990a2a09dc11484c9098a08543d681e503c20a74402812d15ce0fa2036c3b100ee0024010896d108201ac4628b0b158e369400285f7191e1c5c46a8d2b1a662f7c5c188c7118602f468b8331178a181c5f18f3511623a0441282a11d7e23240368841000a03544ad895100ee002401088c516162b1c3728cc3119225b455988250762019428685491aee22542d8885310ae28ec1ca8b17150a1c8c08c8c6f17a619a40f38427092a23741f3406d8aba00d4036843d0ff21cf45b28769085901b67898b6b118a3d8458582f904ee1ffc2a786e1092a3c0474a82a480d72acc37288250542259c63681e700ca2f4c2868549112a223c2d88a3b139e27ac3a687c7057d008603b88d51a5600140048b07132e17dc64787171a662f7c4588e811082231c4b68021087605ec4e283c918da01946ba8f15054224cc75f8f3500d601dc0048b07132e21044b680050bee31b403282a112ce079c21d817b004235d467586e5011212ac1c8851713f60f54657882709ee0e0c0478889118616c428484150cfa1a8439c868513f203543dd895b01d206b40d18ae102f203ec19c406b802e176434e85e1194a329c12687fd178a12ac1c8851702020f5441387c51ac616cc44480e1118a225474a8add1ec22ce47808266802f2104583843b02f6231406a8b0b1192256c25583910a2e01ac65780d9011e02b41a04009800a01dc57f8ceb0012005c57b8971118a22c41fb8f611d020ad45848ca316d2230c57f86e515ee176446387cd0ff610745c18b630ca634ac0058d790e42235468b8c11178a03f4270859704d225c41fb83f11d7e11042678da500f6304c79a84ff030a2c1c08888e91d2a38bc68b8d7915fe3694245851f1826323c3b48e3711762e2c2f687511d122ddc2e3402d8dca231c4d28a3e802f002467580771612017c036810900ee0024584805f19d60e440168017161201dc0108aff0dca0024559800511862104463844119d60e44097801115fe000c5f683eb060220f456e8cc5081504be1e486531a56002c6bc87210bee323c38b88d51a662f7c5c18b631c5e1cac41288c51ec222c4740896d00c60ec475f8da5017a2f8c68b87c1066204445e28c13117638dc3a5812f0b2e147c4f3897908a21da44f5845b111904be7408d2b11aa32942a28bb91d123a8c66f8a770a22008471789331a5623541e4812f1ac61332097cf351d02292453184e507ba1c2474a870282133c4c57f86531a56002c6bc8721000a17dc647871700ee23546998bdf17062d8c6758009002e230c42088c71c5e1cac5848441104a2acc17c88b11d0223144b680630dca0ec475f8da5017a2f8c68b87c1066204445e28c13117638dc08485d9062e165c3e6851f13ce25e4228876908b6339c51c888c8213345c79a8f611d0223542a28bb91d123a8c66f8ce50ec229dc780851101d60e1462b86b914c60c045f683c91d663a5474e406d899e1adc09b82f50b9100b626786b705ea20da00bc017161100ae25382a70861005e58388b11606210400285f7001233ac03b839100be005c4a0806d05321adc46480d500520bd416b895b199d005e00285f7191e1c5c03b88d51a5634cc5ef8b8316c636945f18393160e008457f88c51ec222c474086531af23afc79a8e2f0f82044401688b11d0200141c985f7191e1c5c03b88d51a5634cc5ef8b8316c636945f18aff19d6002471787c10222005c5838021088e23147b08b0312661b943298d790f5e13a46528ca70396304c45d801d005604a44708bed0b360c0457181bd15c100ae79a88b11d02)) (q (ReplayFast.packedGroup 6 0x2da446a8d2b1a662f7c5c18d1718222f143038be308822bdc2ec897103be1ae40498f0100ca09a41fb88fb0e5e3a54755871a80fb2bdc2ec89710dca2acc29985970f9a2f4c03d81dd0e9901b61e48da515ee17644b88ca307ee01b468b8c1100d501b60b78d20808701dc00480310c1a110462a83c9002e008457b88c51616021c6d280051162231c4618f610bb225c46518d2b11aa3afc2fb8c8f1e6a04bc036800500422bdc00b88b1160617642b88031088201dc46488c5161625c400480110722259c28e845f00c20c3418883f7198a2b745708c5f034a28240bc8155059a23dc53c804300fd01b6789812d1a2e01ac1fb887f0b562d92035ce8100162da46998bdf17061c7c71784dd178a181c5f187c1022235ec39788bb1c6e04647448bb91ac600da021c08d1521005e03b8009004200c40028af7118a2c2c583839119d212ac55b84410c1a22c458188c90bb217dc2b8801706120c4415188e901260dc41558ae1098a06b40d4813b043900c6584802115ee17640028841062e231c46188c5161625c40048077076200c44128667010e010c21e843b16ba2c6c3ed87bf16460e545c24043800a008457b88b11d02390c2f28ca316d201dc46a8d2b1a662f7c5c188c3118e17642fb8c8f001223145858087025e2f14303800b0e3e36945f184e10e8604440188f3510820c5c7b089711d7e010c14b842d0fd6345c036806b0012010c5a68077000a0084018807d052e2bdc3338825108217644b883b100ca04546bb8b4307120db44b180bd13d223ec16f83d080fb075c0f1800500422bdc4588e811c8617946518b6900ee23546958d3317be2e0c46188c70bb217dc6478009118a2c2c043812f178a181c005871f1b4a2f8c27087430222010c14b842d0fd6232458186e1032e00c403683c90e96358c0088d1705463cd4333882510820c5c7b0897107623afc0f381e5017a0ad429d84c516360dbc3df867716460e541d68a85028a1b0426d8d391c722ee464f821b1d2a38bc7448a491af63a8466f84ef0b6901ae789806b0046078c0a180930e3201940cb83f712c635ec47d8e950c263aac75087491c722ee464f8eb71d1229240db406b9e263a0472185e519462da46998bdf17062bdc2ec812f178a181c005871f1b4a2f8c270874302223cd403e876900d502f64208af712e204fc33388250bb20ec45a1838906da110c4f5862b0a8501b61d081df01260194221818a808700140108af711623a0472185e519462da403b88d51a5634cc5ef8b831186231c2ec85f7191e00244628b0b010e04bc5e2860700161c7c6d28be309c21d0c08880311e6a199c4128841062e3d844b883b11d7e315405e8af70bb2210418b857b11622c0c46488c5161625c41d8801102f60e4422f851d008614343b5848115ba34e401981ff00d902f678980bd03c6024c03283f71aee35ec3978561032e38bc71b86911d123a8c66f876114ee14440758a631ac6126205ecf131d02390c2f28ca316d234ac6998bdf17062bdc2ec812f178a181c005871f1b4a2f8c270874302223cd403e806b02fa019422a4087899e275203ecf131e6a2bdc333882510821794721800b19462da46998bdf17061c7c74085d912e20ec46d2812f178a181c5f184e10e860444035853b16361f6c3df88df15322c8a035cca316d22e0c5e2860717c60f2457b8e8112e20fdc39781971c5e046401ace37026d00c62fb8c8f15ee22c458185d90bca390c6518b6911aa34ac6998bdf17063a0446388c3118a3d8458589711d7e2c1c0bd843b09560e4455b83d50282358c4138da5025e32e46b68619022e2f8c3a181970222005c14b842d0fd63cd468b803110820e84663888908861422018c14309b638e43488e891d46337c3b08d97193e292200bcaf7118a2c2c5838391095610ec0bd88b1160617642b885f712e2117c28e8caf07ee023c03e8017006203ba010cb09021201dc00482a1000a231458580890042183412e844100be3254014865f0c12122427a82d706e213dc04785f7108210640d681a901d203cc1ae80bc804301dc0048021118a2c2c5638da501123d8446182f90542001469588d51d7e390c2f285f712da22c44208825191e3a0479a87171a662f7c0358d7b038e1dbc5f187430222021c78980350bb2176c4fc8ca706f21cbc0cb80dd087a1fe418a81b909c60ad42ae8099112e223c50d841117da007451483710d2213d419c82c71d1229e467280ff1e0212544f740dd80ee002401088c516162b1c6d2806b11aa34ac00285f7191e1c5c6998bdf006a1764653872f118627e41bc8841118e17843ed8b1b194a176c04480871e2622c4740882512da3d8415089331d7e315430083c9027a345c51787eb0cda0c4c352817d00ca355c4e5850d0a92062c244833903ce07940d881af0356225c4e683830b2a106420d87a50f5a215406e80e1099213144dd8155100a128c1fd814f093504f672185e50e2e23546958d3317be1dbc3a18111038e2f8c0cb874b1af63cd43098e390d223a247518cdf14ee144407586a914c504264588b02820317642ed8aae817b177406a403580ee00140048021118a2c2c044806b010e3c4c4588e811c8617945638da50bee323c38b88d51a5634cc5ef876f0e8604440e38be31af6230c42088c71e6a20944b68f6105423afc097872f032e) (q (ReplayFast.packedGroup 6 0x3745c1897715a6133c395802d0e86323c6958111194e1bfc74a823e8057329457f86e5000a2c145838af716162c2458187af049e3454017802b05920b2c4728129011a00145828b69020e2e0c58389771af22bfc329819916122c0c5858e2f0e563cd42db8f15070a3a047818ad30aae264c3cb88a302ce36943e08e371a5604445ce8c1103a502367408005160a32945b48b030f5e2c2c5848af7160e2bfc372824f1a2a041c5c189771af2194c0cc8e2f0e5600ac16588e50b9a2f1407e87c102223cd42db8f151d7e3c0c6d2802d1826323c6958e371176151459a8e89011904a65858385099e264c3cb408d9d2a01560d18e9d14d206ac121402b800a2c146528b6916061ebc5858b0915ee2c1c57f86e5049e34540838b8312ee35e43298199092a00bc717872b1e6a16dc78a89331d7e3a0478189ef00aa023419d8e9506b200ac56984cf1b4a00b45f18c8f1a561f040828111182638dc45d81a314d21dcc0bc811302de1844796884b14ee1a7c0cf8eab1d3a0d3474488e503b5015647b86e5161600145828385092a06fc2678813023e129432f833909f60154022822080572bdc061800d11ee2c2c5828385092a155c247802b0f2e01cc08f8297148a04ac09488ed0a6106fe58583850aae1e0c4c98449094a047a017c5e51c8600145828ca516d22c0c3d78b0b16122bdc5838aff0dca093c68a8107170625dc79a8d790ca6066421d85b71e2a24cc75f8e811e0638bc3958743022206fc5838b031d022b145658ad3005e03720dfc5f70b9a323c37f8e95047d00be0df8003005d093e21d8b05070a12546a48c751a62133c4e4811e849b041c03b8d15191e109c2608b2681bb3a5406e424b8ce61a3a122c7af0e5a230c365867313f101de08388af00ed05a657b80631606023c093801b010205a452242438ee629dc5d5423f9c5e34ac7408b0315fe35e407e86531b0615bc0d18a690ee605e4089816f0c223cb44258a770d3e067c7548eab130a3a741a68e8911ca1a4471b8c131542369437585cf1a2908f65c18191160a2c1c4bb85e51c862c2c1bf8b6f16aa228c74a84e103be03743168ea91d56261413e892d058508de4f7833b07da193c0528a43013a163c11380650a85077621d82991a9e01742bc8c9103ba11d2117cf07024105a60b48229852e047a110c4d105c9087e3a4869f14d2094a10dc179042f3cb4109c213098d07a60f4861083ef05e42638e9503ed085651b816e842718440b74211947a05ba0ffca83024107de34f8b1f02dd00e601c831883eb1a7c3488a771d122ed4090cf03160a06bc473861102de131c090879f036a16dc78941e99e5a3c1c0d741df9c8617943a141dd81060dca0e7c84b1a7a34bc53b869f039b3aa475583c906a20d240f440359c5e00d20dfcaf90cc201ac42740a79d66029a0ddc4e50f3906de2728f1e836b283c3ce41af941e3c7a0d5cea31d71068e750875c833f3a8475c419992de1c82005c00b0e4106464b7871e82f33d8438741779ec21c4a0b7cf6109e5057624a8428829f2634581414b959a2baa079caaf01e505260498220828b2d642e4406d80da2bea0a1c107128904f61c28ad882771ef43f7408381062be209bc105060504be2628304823f2934580411985ee015208ac1050d0504263388b04820b056c30f402f95f20adc2968af9160a0df47548eab130a0adc1e4892309a2063c017855302ba241c1db40ff8e5e00d2079c11f013225f466840eb994a34540838af9191e13644a540e995fe05cc1e4875107d503767b08aff0ca635e44b7872117062d8c3958743022222646068b2501fa358c6b640bd88c627da03fc8bd078901f6717862c805f3aa47558661125600ba03bc4bd17bd01b60bb89ca80d7198436886d2809338bc29b40439a56304201bc50d067a222a018c573078100861508048802f2bfc55983cd17850046220838f0cbe08ba004c74b14d23c5426f400596122104002802115ee22c474080770012231458580871186231c2ec8043052e10b43f58b6b006238bc6d28ca316d223546958d3317be2e0c68b8c11178a181c5f187c102223cd400b82f9088218347b08ebf164e01ac0108af70bb2001406a895b002e00c422088b11606231c46488c3118a2c2c0048011072200dc16d8c5f14120f7c5488105024a104c04688f706860ce424f837507a500de03b800900422bdc4628b0b010e36946518b6911aa34ac6998bdf1706001446188c70bb2010c14b842d0fd6345c6088bc50c0e2f8c46488b116061b840188e2f1c6e3a0445d8d63002e004406a895b164e323c18b8b6b0f82044479a82a3088218347b083b11d7e09140368077001200c4306824500422bdc4628b0b010e00142ec8043052e10b471788c3118e1fac6518d2b1a2e304445886e11c6e36945b488d51a662f7c5c18bc50c0e2f8c74088bb1ac62c9c64780d5062e2dac3e081111e6a005c2208f6112e20ec475f86b911d23c04032826907ee120447d89051af63a547558467006e1d24750865b177229a475b8ba91d12085a036c3c902860dc43a584db011e2ee47448ea319be29dc288806d00ca0ad40d38093098a2c6c1b7821d0f7e19dc49e8347059a27d400d849f0e16199c3b2406d9d022bdc4b88ca307ee35ec74a8ba914921e82035cf1300fe0f24036806b13ca1da403e407f9946) (ReplayFast.packedGroup 6 0x32945b48af712663afc58184950f5e3a045628acb1e6a00f42138d15020e12e42b7802d05321e3401c83cd106201940c5402d960a109c68a81071d2a179457f865316d235e40cc8ab312da20947218e8116063c0c6d284dd1a561d0c0888c11034629a40908e890d2238dc0e9827d069a33e4161400f8bee323c03b8b830972056427081df0ade04440d18a691ac635b479a8083024100360028b0b161200ac5828b03070a38bc2f28aff0ca632945b48d79033203847898e4315ee24cc75f87af1d023c0c00682990f2e358c1ba805d077e2d8c3958743022200e42fb8c8f1e6a01dc21c8d6d0ade020c0ee400d800a2c2c584802b160a2c0c2ab8e2f0bca2bfc3298ca516d235e40cc86e501c23c4c7218af712663afc7408f031b4a13746958f350e8604440168e81194a2da40028b091c5e369469580e11d7e00340078d63077e2d8c5f1856f1d2a0502006cb09000a34ac6d28e2f01c232945b48ebf1d02019c0068d63077e2d8c5f1856f1d2a0502033caf713a234ac0028b0b16122c145818557194a2da4740833900ea019c165856f11ca058c25c406795ee3a0472185e515fe194c6528b691af206640028b0900562c1458188411c5e369426e874302223cd469580e11e2624cc75f8f031d2a068c5348075059a0b2c4728189084e241c1d18d150a06178c7928525191e1dcc71b806702f21a4464f84c71d121c0c382816f19ae06ac3088f0714ee06bc796418995962b1479a8b0b070a210457f86e51e2625b44128d9f1116005c44888930f8e2ba4120877303ed00b64f9802d191e01dc65386ff0972304c2b78e370d223a240ee41219e062c1474e81ab14ee04844258f070f3e29940bc8eab098e24b40b783e3146d00f657f86e5104a367c1078aff156620946cf83bb017600f45c981891a05083e00b888a81073a243488e37005e34ac6534039800a2c14682884115fe2acc372896d104a1e643c683cd002e06e44458037083602d42898cef02fa109c041803883ff177433141dd95fe2acc74a805507c6163c3a981bf8dce12da0a0ce811c86179457f8653194a2da46bc81991b4a13743a181111e6a2c14585838510822c0c2ab896d037e345446a842702c6106c0a084f9050506fe7408e430bca2da40cc84dd0e8604440838c11028101d657b805d06ea00145828b0b16120e14581802b01c2125403a86ad096d01d61ba8acb158a2bfc0028b0510822acc372896d104a1ebc08f8297118e230c25b86730d1600f42138907157a11ac3f684090a2615e464881f100e900f657f8ab3104a367c1dd888b0d7a284c01e416994ee07fa0a0cf03034629a40b440e191922c2c0df84ab15ee2c0c0448b09000a2c141c281410056125469c81fb03fa32f44f9817b054225b44128841118e00dc6ba8c6d01c20ce403283830002152428487eb06de277433640e182f60a8421d8b05138a35d44b384d106720f6455280e105920b6468d41bf837e23220edc16f022506fe57f86531af22c240028b051c8632945b48af712662c2c75f8e811e6a21042f2824d170625dc0ed8ad3099e00b46d28393191e2f8c6958743194e1bfc088802f032e38bc71b86911d123a540df41db800a2c146528b6916162c2457b893315fe2c0c0158841049a2e0c4bb85e51e6a194c6bc819915661b9421d896d104a390c1c28ebf092a1ebc7408f030aae08e46a4848f199610d42d288a30796129c74a8e2f0ade10944dd871109c2077c62681a314d2076c6828299006e225400b888f0f1a1e243c580d503ba256c164823683b72bdc5818e811e0636944e580dd0d3e29dc0908f0714ca3a7474486911c6e304c6b18d6c83a736946098d2b020a3044647827d12b2216c2cf41bf994e2c142db8af7126632947408f0303463a7453481ab14ee06d40bc811302de184479681af1e0e335c3818c3b0df2358c06b416996163a045818f0302ce358c71b86911d123a740d58a7702423c1c5328cd71d523aac381834d047630ea015c02b0d5a1abc25b412b9d12015206ec90100060732056c179042502460b784c6811b0bd447f402b95ee2c2c5848b0300560e644648b0b000a2c146528b6900562c1c6b183bf15ee24cc5848b03070a050469c81fb092a32f444f8c8f00ee25dc45187af16aa204c21d8517095605ec1508e9516f6177c459896d104e3afc74088411e6a02341c1809901e6019402e832d1aee1f141cd82c9148227bc15780ad01220912046c83903be04446528af7126601dc6b68005160a2c1c21d8b0b070a13f41f0817b09560f5427b8da5054216dc78a8f03143a239401080571a2a089c25d8223041e045c6bd8d8f032e1a540d186f914d238e43b9869102f23a240898e9d02de06ac58f402b8056232203ecf3500fa2c1a017cd791b062bfc3298af7126632945508d6301ad00ae57f86e516122c1c21d8af71616001458283850f5e2c0c015801f004a009c0178063011a256c06e82cd059204a408f8297132a274405b81bf0cbe0ce45698c6b09f61a9c02285df10c221143f640dd95ee018c09386e5161200145828b03161612543d78cb711ee04a408f8297190e2912046caf716062c2c24a8169010a030c40982c9037d00be0028b05161600ac71789851e6a35e46528b6915fe194c0cc8b09160e10ec2db8f1515ee24cc75f8e811e06390c42085e5049a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc46388c3096e1fac1bc899f016e0ce432f8c9280572bdc0318441161600145828385055a00e417a802a809f2bfc3728af70f5e013c14b8299023e1ab435784b6809f2c2c0028b0516120e140068ad308820ab417a802315ee018c581802b119200e622088a90aad00ae0138025003e2bdc4d3866e8047232457f86e515ee1ebc01182970532047c35686af096d008e57f86e5001a2c245858005160a0e1401c802b099e27cc0278af7005207c422088e10046018c3d788c703fe300c18588c3096e31ac3f5824a809f2c24585802b098a132457b800d00c611040028b05070a2c0c24a87af016a00a41b882cb13ee04941a58345100a0eec1da88ed120e057c0f788c711861fac347403d82263c4c108402b801a2c0c5848005160a155c57b806308822c2c1c2802a807300345818b09000a2c14569855715ee018c2208b0b070a00ae156830b023601cc22a80af0cdd003600688c880332bdc15081fd0f8a274402e8098801b2bdc00c8005160a2c0c585849516120e140068cbd118e2d5426782a1011200ac3d78039059202e40ff809900ba0ce41bc84b680733a545818019011e0e0c00f8e2f1d02390c2f28b09161600340028b05092a0e145aa84cf197a18ec64788390e8604446528af7126601dc42088c71b4a0a840708f1312da00ac4128ebf0f5e3c0c4f789c706a6251c46185e10bba27e43f58b1b01e6026479a88b300ca34ac286818b194e225446c866d080201d44ec8be3121a15bc39d80ff00a900667178e811c8617945848b0b001a00145828b03092a0e145aa84cf197a18ec64788390e8604446528b6915ee24cc03b8b831b4a131426480e11e2600ac75f8f031d2a3cd400c8421080e109c4838d1509b204143038be30ade00e47928b9f07fa015c05f88c70f5e04940a6803d0dde230c29480928073068c5348da51d022c0c02a87731d1205e434881131c6e05bc31f86111a563cb40e78136803300145818b09005603840068af7160a2c2c24a8385197a2d5479a8e951c5e3a0472185e5099e18ec64788390e860444652893300ee36947898ebf1e06006416489ef077602ec092814d06e213dc472800300ae01d401e8be30dca15bc6bd81a31a5629a412a8e371ac61a4429c8e891d3a01540d58f2714ee285c50a884b02e6286c3cf8a650df21b242ff4019800a2c0c584802b01c2003457b82a1160a2c2c24a8385197a231c0448b5509923cd474a8e2f1d02390c2f284cf0c76323c41c87430222329449980771b4a13147898ebf0f5e3c0c05c81ff00722bdc0028b0516062c2c24a8b09070a003465e8b55099e231c3d7802b01120a8407080b91e6a18ec7898e8100ce0b2c197833300321bbc25b401990820a844b68825000a27cc0ff808306e213dc02780f10f7200644bf4067961600145828385197a2bdc15087af077602ec1d98125029a057c1b884f700ae00f43778067096d00e675489ef13ee1d244728a6900ea2f8c2b7869f14ee212c3cf8179022605bc3088f2d11ce3c9479383f9173e3c1c1d483ff07fa015c5328151053a119474e833900723a246bd86911c6e03ac5f6813904f502fe1d189ee81730dd4033833902be0542041c1710f7202fc05c407596d22e0c0e5860680cf21044b6882506ea1784357833901aa05d41c78d99006d00f64728e951c5e390c2f28b0b000a2c141c28b55099e32f431d8c8f10721d0c0888ca516d22bdc49980771706231c6d284c905423afc78189f31a56329c37f860717c615bc0ff829d08ca04cc01c83670e5e0da471b83570d220d54744892d07c6015201cc2230466153a006c00d1191003e5f1856e801b00345698b091616133c1c98d2b01c23c4c7218ca516d22bdc4998ebf000a2c147408f030bca17dc3a18c8f1e6a044403b8ca717061bfc0178b6301fa065c00789850e9629a47178e370d223a245af8a7710961e7c0bc811302de18444738f0714ca3a5474e400f9d0232945b48af71266003456985f7191e01dc5c18b6315fe2c2458584cf1a56329c37f80fd005e065c72183930bca1d0c088802b0dca3cd44f98da50ca635e40708f13000a2c1475f8f031ac614e437c80ed1d120772006c005160a2c2c584838510822c0c2ab8aff0ca632945b48d7903320384789896d0056209457b89331d7e12547408f03001a007c4c2808f001e100403a802b000a2c14006801f16062c2c24a8b09070a20944b68841011e003c20089850bca155c57f86e501c23c4c6528af71d7e1ebc7408f03158a2b2c79a8083059227bc49e834f007a3a54568806700721e3403280170a19020e5848b0b000a2c141c28f350056003400f8b03092a20944b68841011e003c20089850bca155c0708f13194a2bdc75f87af1d023c0c0418b0b000a2c141c282990f2e017401c40839d2a019a03ac5f7191e01dc5c184b902b213840ef856f02221d2c53487731e6a05e4089816f0c223cb44258a771d2a1a7a033ce2f15fe194c5b48d790332390c5858da509ba34ac3a181110e9229a43b98179098e05bc3088f2d109629dc34f856f0a3612e2016c8af02c5003e296889509c633bc553400d800a2c145858b091606155c57f8653194a2da46bc819901c23c4c0158af712663afc24a8e811e0638bc00682c913de3a540078e2f000a2c145858b09070a210457f802b15661b940708f1312da) (ReplayFast.packedGroup 6 0x125465e88c8804b00340108aff13821b943e683cd09fe14ec0c54021918a000468b89b9194a041c5c18af7126600145828b0315f221045848f35001a20944b68e4311aa3a047818b0b004204bc04382a11d7e369474a85e50c76358c64784d91ada32e408b861917c6065c60f8185189a068c534802515a61324011850d111606e401b80651a56027c300817b09b607940e68f131c72327c34f88db0e0629dc744870910963a743cf8a65014500965858b05161204bc2138f35104a3c0c21a8d9f083622fc71784e3111610fc18a803f1c6e225c3be81f4804300945858ebf001a2bfc32980011a2e26e4652810717062d8c6bc8005160a064457b893315f22c242138f35104a25b472188d51d022b145658ad30982210420d84f90372323c26c8105087200bc27081df032e34ac08885451c72392c3768e8915a62bfc32986e51af23c0c2f2801711261e343e38da5048201c43a58b5f004100965858ebf001a2bfc55986e50002345c4dc8ca5020e2e0c5b18b0915f200145828af712661ae42138f35104a25b472188d51d023c0c0128ebf001a2bfc55986e50002345c4dc8ca5020e2e0c5b18b0915f22c2c57b8005160a1ae446a8e811e06352421d84cf01d2369425d88ef17c62f140ef8c130222065c3a58a69164e033a012cf13004a2c9c74080011a2e26e4652810717062d8c0c88af71266323c08280fd09c2077c08884d9005e065c75f8aff0ca635e457c800d11aa00147818b05112e22545f68d2b0802151471c86911d123a5402a40259cb2143444581b9007634ac6cf80e9191e136409b84cf020a00bc4928da5032e29cc3a58a69019d008e79a8897112a2fb420082b70d3e29dc0da8179022605bc3088f2d035e3c1c53280351d3900863828a6902d100360028b05160e00341be8b08801b00342ec8005160a2c1c0008af9160600842238b09084e31d415984191a92231456988c9161603543b68495098604bc264895b15fe1b943e6859707e209a45de81c9029e023c00d8347043a075c14384030612061a010c0211189007600e8b02804300340008af9000a00842de8b0880432c2c00685d9160e000457c8b03000a2c14010804103c62c2421d8427177a13044df83f115fe05ec4648d3903f60e1c0ec40218002345c4dc8c8f02b62e0c0c88af9000a2c0c5838b0b09862c1424a800d0bb216dc78a8e811e062c2421d8427025e1304171808f1e6a10646a48ebf109a133c26488c901aa36944bb895b17c638bc2b7814f003613840ef8e95068e044402a821d1d120a1c34884fd0aaa38da00ec08f015603ba006cb07000a2c14006837d1611003600688c480332bdc0938027160a109c0318983072e29ac1ad835905220a9c04b83ef1a0100460128d5e801b2bdc583800115f22c0c0028b051616125400684471612109c097805f0022007c5f6804103c612fc18d831d038613d437e808d0472153c4e88609099201cc1ed805907ad00465818b07000a2c140008af915ee2c2c0068b09084e1254171808f0982111c1598b2709862b7c0978c75119202340088b0715ee109c26084470566232404688c3025e0d644ad80d50bba27e41bc8609016e025c0458291054e29ac1ed830b061e0f5c23488228023260c00d8b4713a20d3c1a384c9151601b2006cb0b160e000457c8b09000a2c1421384c1160610ec72184c31a2e32940838af7126616dc78a88d51d023c0c2f28f350832352475f85f7099e323c26c8da5020a20e403a8be30e860444006817b0956008407d8a1d00321c02006caff1af2304c329801d032e1a44744840c8003231400085d916122c2c0068ad3099e231c461812c801b00345848005160a2c0c51a88c8801b2c24006844100022c2c0028b05070a2c0c3d78aff0dca1f342748993055a0bd446488c711861e5c2a6400d800217545858005160a2c241c28b03092a00344648b0b16aa32f42678674801b2c2c5828ebf1606125474088c915fe3cd458584e90f9a1b9442085d512e22c141c28927110601fc054843d19de34ac20d8e2f16e2109c6478d150e2e0cc40ad823d09fd000657b800d00c62c242208b0b000a2c14581849500460224150802b0002023c63f8aa30202031446488c711861fac62e884701aa197445689c68003232400886f10dde07ec0028b0516061ebc5858b0915ee00340118089070a12545aa8c2d0a9e13142518af70542018c2208b030cba02d401484550cbe08b4635811b06be2a2c01c800105ae14a201cc9d100722bdc150829d07ea048a008c8c9000a2c145818b0b092a2c24006844115ee018c01182a1070a2d5426780110ffe1154118854e8023369426284c9011200ac74a8ca516d23afc7408f031a5631b432e80b5005215d4789865f18d63cd400884191a2a38bc21081070976137406e81c717c61f04088874914d200e400082d709ee23941b8872f03da22ec34f8a7710961e7c0bc811302de1844796850106be04742ee88c701b100e632f8b03160a274419c84fb00a601141b882cb13ee04941a58345076a23b40af81ef11e500ae1c28c950295008e57f86e515ee1ebc0278023052e0a6408f89f30d5a12da011c8c915fe008c0278b0b161200343728af7024e009c012801f00c611040028b05070a2c0c24a802b099e00e400082c9196e29142ee80d9118d00e657f86e513e6)) (q (ReplayFast.packedGroup 6 0x36c072833b067e29140a9810318f5000e652800115ee081468a810716122c0406384cf10f2060c7408b691706183c45181970fe606140888e95034600ac412829912da0014582838510823c0c0fd81811e6a38bc71b86911d123a740d584d7000633bc2718ebf004a00d2001c0051e0632940008af7040a34540838b091602031c267887903063a045b48b830c1e228c0cb87f3030a044474a81a305322c140158e2f1c6e1a447448e9d0356135c1c284351e6a2c0c4208495030207ec1358af9005e3aa47558985003e0094496834d087e063c001850303160dc41668065016500d653b8a65001900be612800d1d7e2992012caff15663aac33088fb01f10016015882500022c0457b8299018e2c24135827f040a2be451784cf10f225b433f884108d600942f28f35194a345408381831d022da45c1860f1146065c3f9818502223a540d1818115fe0be43298d7903f6358c4998da71c5e3afc71b86911d123a740d5800514ee13c40dd817909aa05bc3088f2d036e3c1c7848f011a5600bc6478959104216ec4da8278805f38bc74a8e430d2a032437c8d2f193e0adc596402b994a000457b82051a2a041c5b48b8316022c24267860f018e21e445187f30306061410182990a0e2c1c79a87831c5e3afc3168e8100022c0458484cf15ee031c43c82030532141c5838783194a081468a8107030638bc71b86911d122da45c1860f1146065c75f8f350fe60614088818115fe194c6bc8d63004a009e78a8b071b4e2c0474a81a31d3a06ac0028a7716f213c43cf801102f23c0426a85b70429009668a8ca50085008e74e87030045004674a8f151d3a06ac53b884b0f3e004405640239e2a2c1c533884b0f3e05e4263816f0c223cb47978f251e4e235c78c83f31e0e05cc05340218e3a2ca200fcea91d560d241a88270803b039c0718d110bc5006e3b9821a80332de410b40119e2a2c1c7968f2f1e4a3c9c46b8f1907e60682006cf03045d00167408b0314ca335c7548eab130a1c0c1a6823b193d00064588005160a0004584813c8003000468b89b915f23a0458180051e062c14010800d002217645848427088200941598019092a0e3c043812f1192006c6d28ebf118a2c9c06a8a3500462614098808f1676323c4ad84c9138e27d46b1815b003a3a5471782c9068e0efc30c8cb913a208745f18ca3050e1f0408a8f2502222bc43a488bb14d21a7c53b81b51e6a315c0bc876d0079006e584800115f200845818005160a1ae400684951192008c3068370803323145854011801a000457c8b03000a2c140108af71612109c220805f004a0acc00c88c516160e3c00840198032009c58588c4803300840008af91612001458286b9001a026c57b84410542018c64181750cbe315a008c49515ee0a840478c7f020203144e880d509ea0b244e3400d80022be40028b050042003457f86e5156600442ec89710f9a165c60489e704d205f45848a0b004a00640008af915fe00443e685d90042165c1348b09001a2acc220814903c6001458280250dca279c0be8a0b0d72109c4b88b0300be05ac085848b18ae1274462895b1616009c4c140199056096403d84b680232314000802115ee2be40028b0516162c24213805f08820acc01280271e6a315c41584c9005600442ee8b0300022be457b801f161600145828b270d72260c1ac8ebf1e06003457f8ab30dca11040748e811a2e26e4652810717062d8c4998c8f020a03f46bc86530332138426c802f030a044471788bb0e9629a471b812f00c62354695854517723a245af8a7700362c0c00f8005160a000457c8b270d720c2c00c401b9e26212c3cf8179022605bc3088f2d0a020a440f085b88023007c0008af7161600145828af916062c9c097849501aa256c00880c31192006a015cb0900420014582800115f22c2c2138af700be009c62b82f50d7213dc2208b03092a018c0068aff15660dc43d684bf17da274417f80a1013a0522013cb051606125457c8027004612fc27a401b9606023c57c842715ee018c042801b059202041a783470c12055c0e28a8b06c20a9c08d402595a620aa011cb03160a0b2c05e4021918a3a040028b051606000457c8841001a00845848b0b004a021c0158b6b1b4a345c4dc841d17062354695849512da17644648b550b7a323c1988bc50c0e2f8c0ef8111099203544618ebf025e199c35c8f35104a3c0c18b8957006e17640028b051606000457c8841161203544ab800d12da04fc18b8e811616021c5b58da51a2e26e420e8b8311aa34ac2de8c8f06622f143038be303be04444648ebf092a199c79a88251e06224c717856f0046000457c8b0b010e369468b89b9000a2c145818841001a10745c188d5178a181c5f18e810bb203542b78e2f1126255c5b581df0222232475f86671e0616dc69c86e103f638dc3df869104823a243a58b5f14d229dc0da8179022605bc3088f2d035e3c1c5328e951d39008e7898035112e3afc57c8e8117da0adc370874b1d2a29a40114035994600d43e487ab0c8a051c38c854f1c6e12cc74a85c30d220dac09540378a1a22ac0dc80650a7628e40498b1b03c61efc2b78b23006a0eb47898a8b1a72117c68983470432082c04780c0806b0904574874b14d21dcc0bc811302de1844796884b14ee3a5434f402b961600945818005160a) (q (ReplayFast.packedGroup 6 0x85200dcb071e26006a01ac80b145e31ca016c1b50f3e0be478a402b97222672010c1e30532081a00fce8914ee3a740cf401d8e9629945348f070f3e3c6479780ac801318b45834003805a056a000c0011602000c0fc89871611000e004801d0006190c57f400991920084001801d001200045808b09003e2bfc4618ab30b2e1104267897104e600f401a844d0fce2dfc06680cb0a6a05f42448809044a354c0d286a280432be4001801d001200045808b09003e2bfc4618ab30b2e133c01f8b05145e19fc01085d30bae00f449887db04fe0de434586e708162dfc41e820304921c746ac83a70b71008601f8b05005624fc57c867f145e000c00e800116022c2400f8aff11862acc2cb84cf12e200843f38b7f052e0a64344868b122e231c49b84b716e60a7c0cd868d100e17441b9870d0b86275c4f0869880572be433f8a2f00060074004800116022c0c584801f15fe230c55985970882133c4b880210fce2dfc14b82990a6a05f43458809118e231425b8b7306ea066c3468697012a07ac0f980cb00d229fc1128d53092600ac35140359612133c10082031ab20e7433d402195f219fc517801d00022c2400f8aff1566000c2cb800908822c0426781fb0402080c6ac865f07160e742448285095a01840a4803515f219fc5178aff00022c0414c84871312008201ac035150231a4010c27f004100fe0008b090012110458084cf16060ab417a8129118900d657f859712e200d201ecaff0bba24c4540868b086500e624a838c806b245c5828aff1566165c3ec85d10fa2206c0aa82f1148500760008b01003a133c58440278f961f5c58b401d916200740008035004e232201acaff130e2c22015c42f02da0582013c0030b2e2c0c00e897100122c1c223800116021f9c1498b090772332c1c882f515522dfc0be8027089a2fa42ee86a30a6a06944044027803a000c0008b010fce0a4c2cb8b03160e2c241c88aa916fe0a646658907004e2c1422e829712e22be433f8035118600ac37484b712420a2c43b883c806f186c0174035960a201c1748659060e290a013c01d16062c1c1bf84950906231200ec009160e0004580820104061e0a005cb39056e1c9a004c00300022c0458484cf003e2bfc0048597156600e400180011612007c57f8009118a2acc4bd8597104a24343218b0311922c0426781fb01f200d40008b09003e2bfc00480030c863a046958b011ac611fc5b186531af2002c6d38be309c2077c0888597156607ec07c88c512f6209448688c9099e390c74a82f9003a23541028ca316d2058c0c1874703460124420813f1d1219840528e9d16be309427880371d7e299200ec0011612007c57f800905f2000c3218e811a562c046b1847f16c6194c6bc800b1b4e2f8c27081df0222165c55981fb01f223144bd8825121a23242678e951a2a15bc420813f03461984052869f007a0004584801f15fe002400186431d02369c6958b011ac611fc5b18be30ade3a542cb8ab303f603e4420897b027e198434f8825121a02943298d79001613840ef811103462be4517867f1a2a0be44628b031192133c13f815d003a27bc647815b030601247448e9d184a13c40138ebf14c900f62438ca3020e060c0248e891d3a309427880371d7e299201acb05070a210424a813f014a27bc16682c90f2e0dd401a84b7037222ac373841b147628e441e8a4b123e362a01cc7e716fe00ac34584b6806f2c0c79a81bb004e05e44f784c7092a05bc78081e8804f3cd40dd8179098e05bc3088f2d16f206dc7898f0719960ebc780401f960207e44c340098006165c329800116022c242678b070bca38bc1c8843b19963cd44bd8e431b4e35e475f801f11aa08146a484230856328c5828f0116d2066426e87430012390c0008b011612133c58385e51c5e369c3298d79003e08146518b69033213743a18d491e022c1475f8f351d2a358c1df8b6317c62c9462688b1118a3a042b781a314d200447448049004e060a004c44d0fce17744588297053614d448b8b031d0234ac0328aa90222058c0a48b8303c603744628b631672003c0044027800208146518b6911aa34ac0b1401f9d7e35e4329800116022c242678b070bca38bc66589071c86369c57c8d151372066426e8743116223144648b031ac60efc5b18be3007222c4581800116022c242678b070722232446188c515f2000c2cb8ccb120e25ec33f8037116200045808b09099e2c1c6d38d1513720e446b183bf16c62f8c6bc88c9118a3afc00185971996241c1dc884d03f6009c647801e806f1f9c22e8bbb0aae0a5c14c802b16fe12dc37482b105161a1449d82fb006d00e6582807d0aae12540c1810702b6328c647801d090d00de43b8372804f2be433f87bd16e214bc2d886cb0b4215cc257819d0a0a1b6a00fc15b0306390c5808b09099e38bc5928049003e3a0474485e51b4e194c4dc819909ba1d0c6268d631e6a009c6958330806b2bfc2cb8ab30b6206fa011c4d7004500be0bb80908033390c0248f15160e3a543a3869f14ee13c47448e9d003100ae4bd85d70a7614d200dc84b05f2006a001c003116100963a88b8e803f17943e14019802229947808b790b6e006a002c17914ca0062001c8c51612000458084cf00062bdc063887904060a64283865f088209ac40a814508c211ec27d811901be) (ReplayFast.packedGroup 6 0x2322009caf50032004c57c8afd010e134c581881f0b8223ac57d401b95fa2bd44ac801315f214bc3de80191b4e38bc64687171a2a056c5c1819109ba2c24580808709a62c147808a2f0cfe2bec69582890d263cd4149833110ea207c51889fd16063a04398874112e62c1c78987d11d2a006c06980d11d7e122402985a3100e32041b98bc50a0a1a6c303802917c615bc3e0882502222b5410f851500ae0ada00dcb051a2a323457a8d2b06622be42978f35145e3c046d38e2f0e2e056c5c1819109ba134c57b8ca30c6e050c3038be30f820444029880719023afc38c8e371ac62e7426d801e80332c2400c808709a62c8200ccda71c5e323438b80131a2a056c5c1819109ba2bf45b18be30f822bd457c852f0f7a2c24580808709a62c147808a2f0cfe2bec695869306623cd400c8959004621e414c8ebf0b82034c068881f13fa28c42448e810e62210408882ef06e6320434d8bc50052304c2b780491192019c744848314d201a424f807314ee200c00a801a80472bf457a895900262be429787bd00ea2c245828019010e3cd468a8c8d1a560cc457d8a2f1e02369c717871702b62e0c0c884dd16c62f8c3e08d7915fe134c57b8ca30b7e17e42cb814313fa3a0460981111c6e22ec03380230722210455482ef1466009c6408baf17723a240348ebf1192135c039402380262be45828da71c5e323438b8d1502b62e0c0c884dd15fa2d8c5f187c115ee17e4740811115ea34ac1988ca30286304c45d80671c6e16fc2c089590f7a27f457f852f010e3cd45178f011af2134c5838ebf14d2006c53b80691d122cd45d788d9190209942c5401995ea00d458140138026008c04384d3003200e457d4019960622c2009cafb0026021c2698b0100462fbc0698b0901a2122457a8afd160a01642d189a10946294c3a08b0705f23a547898f3510ea3c0413f8959108201ec5808bef01a603442448ebf052a369c7178c8d0e2e358c02084dd077e09bc13a8d2b0032000c7218cb911621d0c5f18e81022215bc10f85fd056e35146834059960622c200cc029192a0162009cafb1b4e323458480231ac62bf4580808709a6268458288790532034c0688ebf0912004c4588e811c5e1c5c02084dd077e2d8c5f187c102223cd47808b051a56000c6b68c131176019c534801b14ee01a4744804901060892009c08709a62bd457e8b011612008c4d08aff010a21e406980d10912168c75f82991e6a369c7178c8d0e2e358c02084dd077e2d8c5f187c104de10ec66584a1094e3a5417981bd035206cc52985fd1a2e004c0ad8d591ada390c60988b1164a3a04626874900320f2c0ec405983520aa2011cb09010e134c5908afb1612021c2698b0515ea2bf42b480230e823c0457b86371946369c7178c8d0e2e235403b8b830322358c26e805919722f8c3e08f3500b62bf40438b0915ee008c2698b0515ea15a43a08f351b4e38bc6468717194618dc03b8b83032213746b18cb917c61f0446a8e951e0216fc2c08ebf00b22c1c17c8f1315ea2bdc31b8ca31c5e3234695860d007a0adc08b8e37173a107c00f821f09b6022c45d405b9c8617945928d2b189a00f408b8e3700920bac0338ebf116229a4740807e80473a5457b8f01160a2bd431b8ca31b4e021c2698afd1c5e323438b8aff1af2194c46385970332137401188c315662bec69588d500ee00f40478b83178a2d8c6098be31c6e1f045ce841f004e3cd475f801e80472bec74a8af515fa2bdc31b8da7010e134c79a8023160a2bd457e856916122c1c04384d30722168c25084a7051a332c17985fd1e6a369c7178aff0ca6323438b8d79033213746518af70c6e01dc5c18b6317c61f0421d8f151d2a25c478085bf0b02256475f88b11d02358c08880590e92304c53488bb09be3c9479388d71672288c1de807d052e016a011cd63004622c4740402795fe2c1457a85bf0b02256400a82e11082102c41e86e706de149c2a088630c5e18d42a3880317a60ae45428a890652009c219408180ce0202047c03d0ca62bd457b86371946369c64686f91ac6035a01ccb010532098c61f80d3119200e2045c08b1d0102365838ab3100e29b40e8868b096d022e2fc8d16810f2bd42fb808680ab3c0402a8b0481133a5410f404b95fe2acc07c804b00bd021e5808087099e2c22043c84115ea25642be8af701aa1704572408584fe2c0c2bb8c15117203d4374817e8047390c2f28e2f15fe194c64687171af2066426e874302220efc5b18be30ade019c7808b0500b22bec6958c13009e012437c8e89193e01a4011407b80f62bd2041c1a900510206534807f9d12006c0348a7680fb2bd44168b7480872bd457c89810ada010a03dc52b105e20443cd407595ea15b42c34073960e2dbc24a8f01002101c63828d3480db0f2c4e5406997f606aa033ce950345015634f8c2500a9017e5838a07167d017657f88c30a41016657a8af70c6e328c6468d6d00ee2bea002c70514ee1d2c27887730009007e58382f91e2638bc30b86ed0a16068c10f8a690c96007c00d405589ae006a00fce81003d014e4ac884110c1013e6468ca3007a035a022cb9b07c9010e2c48af480830efc0c8403f9e263c0c17581a3043e29a47898b071d52261432588b5024100f6646813515e900b64b0841e803b3c1c0db802d003a05e478a84c705f2)))) (q (q (ReplayFast.packedGroup 6 0x2c04039802709a617da013c047160201cc57e800f15ea2d1c5828027109a210c593802b008e3cd40398afb168e2c147808027109a003c4218d631c5e0bd464687171a56000c17b81671c6e2bd458085cb15fa1ec44ac807b15fe18844b98da51706064426e864117c61f045ce802d009a3afc740804500ce29a44638653164e2b346bc88d503f6332c17080511602345c2c880130fd608a4014405186622efc37c8bb91d1201a453b81b500b23cb44258f15002a016c1e7404d9c5e3a046d28afb191a1c5c6958003170619045f1804515fa2bd457f88c70ca635e458087b1001e07ec57b804f12e21f3437c83f7023e230c5dc8769034e043402e8f1480572c1c02d8022804f01cc57d8b471e022c140238da51c5e323438b8d2b00062e0c0c884dd11aa110479a8e81001e1464155841708fa009c031802b15f6009c0318afd088201cc28c8b07050a003c25a804716022d1c5828af50b96256455987ff00ae016c1b98841105d00ae57f8d7b00560a840498be31ac611542c881b10f82083419880b10222363c5df8e3711763afc37c8bb90095009e0398afb168e2c1428c8b0715fa110414282ab073a003c23e8af5008e2c0401d84171b4a38bc64687171a56000c5c1819109ba172c4ac8f351d022bdc65186370b0225c40138a1b07ee016c25c8d7b06ca18343e287c11c6e22ec6b182b700c20444033804f01261be42c88bb917523a243828e9500a9011e039800f16b2080c100865f00ee011c5828385102a2bea023cafd15ea2be43de800f0402080c32f81f915fe2d640fd8a2f0cfe2bec3f284410a320514583806115660a140238af70b2e052407c86dd06e620f4018404795f60184220816b02a628ac0698051089e0134023407780e62c4c57a800f00e607e457f8b050402080c32f8b5915f6110425a807907160e442448b07011a0184559807715ee0a645158029035a105a03cc073001e2bec5ac82010406197c314407795fe2bf400781fb15ea16fc2c0859700f101ce58588c480b305e4308802f15a6076a027cd2b15f62bd457b8637009d014e46a80f680973a04040403d86c62bd2009ca2f10021712007c00f16162312007c08709a6004c0078acd161222c458188c90aad007e37287510d121b52007c08700262b2c5628acd15ea2c1457e8569003e19f43d884d315f6003c2d184b3007a2c1c01d80430096232457d8afd003e2c1457a80130f62021c584800f007a2c1c2b484d3159a168c259804308820aac4268b4500762b2c56289590cfa336c08484b70a4e2bcc431878f0a1e1682025c84112da23242868cdb0a1e04242d084b70f1e2bca021cafb00762c1c57f86e50eb2012c3c38af2807b15a42698acd0f622c243a08aff0dca232422e8908801f323438b8afb1a56000c5c1819115fa2bd45828013010e2c245658ac5159a007c33e88d71e02063c2698e2f07160e445838f130076281c45886c11d022a1475f800f1d7e2bf400f8b050cfa0e2c009808716120e445838a070d8222c47408afb1e6a2b3478084d30882016c74a8073160e281c57d84b300ee38bc57d8b0700a612cc4618a071e262bd44ac88d700de063c31b804319360adc01e8063054211540be8470807b323438b8afb1a56000c5c18191038e1cac6bd8ca3007a01643fe84ea80ef2bdc03182a108aa05f423840739192125a007ce430bca21044b688c9104a143424b87f90aca12cc319847100be0f1c3438aff038e271474a84b70e560adc57987430222003a02dcafb15fe1b945598bd30eb2220c34d829700522bda02ccafb191a1c5c6958003007a2bd457b863719461bfc6c18aa11ac6013a029cafb046208ac0ea8bd2803f004c04384d3159a2c2400f80531192155a029cb03116100e657a89590f6215cc55f84b6803f2bf40098af512b22c140438b9515962b1401c8b07003e2bec01d805315fa2bd458280130f62021c5848afb09a600e45838b9512b2110402c8afd010e004c58288c315ea2e544ac87b10ae60b4412d8abf16360f0202cc0591082004c0438b0915f6323438b8d2b00062e0c0c88af515fa00e458287b109a63afc0118959172a2c1c17c8f131e023cd45668e2f00f6198445883731d02201c4108af91a2e183446a8331048e2f14303872b00b62c1c40d880707162bd45598a6d0e7e1a2c25b8b1905fa290a02dcd7b107e360c3e081111ac62efc55088bb1d2a087a02ccb450556213403d8373100e102c0e8898f096d014e0c5884112da2094168828104b619243238c211645008e5838aff15662bd44ac8b05172a2b2c562801f15f600ec02c8af5160a1ec458388c7172a2564011838b0fb621045a285270031008e5838aff15662bec584844100ae014c57f8afb15ea2c145838ab3161225641b9802314da213434584b70a4e2b6a02cc18b108225b441282d105021d4c32486470e462c8a00cc2ef0031015e57f86e505ce1d4c2c78af700c60eaa029caf515fe231c3728959160a2e545658ac5003e1ec403d85fb02ca19dc561868b0d821e1c38a8b8a80732bf40098087159a2c242698b0515ea15a43a08aff15f625641dc884d05c218842f8403595ea06340ca8566804f0b9c67f402388820a12007c7991e6a3694007821e803f070457a4013810e004c52f401b9a1a2bfa00cc919105e0dca009c08709a62c2400d80130aae) (ReplayFast.packedGroup 6 0x4c4128afd0f6207ec0088239160a001c01d8975108225b41d8818b1112143c018400795ea001400b8b0b1192003c0048b57002208e45828afb00262bf400a82e10816006403280070921006657a801d000a005c585801115fa0024464800f16ae08e4582839119b6004c3d881fb0b9600d40c5401795ea1e440024013802622c4581401395f62bd4002801311922c245838391002200240078b5715fa1ec40fd843b002e2bd43c88004802f1b8c225849f160a18142e580350051004e57a80050f222c2a004c00911622c0a004cb09000a2bd4004801195a617da004c021003a17947178afd15fe194c64687171af2066457d8d2b00062e0c320872b001e006c25c87c11c862c94626800503f62bd400488250022004c789803b1d7e22c42fb89750b9621044b68f351d022b142868d770ade225400b803d0f8e1e1c12087f1096e2b0c781808880272bd4002801b00222bec2fb89590b9621046a480191995004657f800915660044582800515fa2bd42fb8043004500460028b050026006c57d8af515fa00143d88b051aa20b8421d839115fe002455980211192003c0fd801115f60b84559818f0cfa007c5e9815d15ee079c03686e2802325640ce85bb180e00e2004c021003a17947178afd15fe194c64687171af2066457d8d2b00062e0c320872b001e006c25c87c11c862c94626800515ea2c1c78a80110b6e3a540128af91a2a0cc40138f031e6a3afc45885f712ea00247408ac504fa15bc69f8acf00d6087a013c02500260012012cb070022352457d401195ea00142e5801b15f600745838af515fa00143d88b051aa23c0401085e51c5e2bfc3298c8d0e2e35e40cc8d2b00062e0c320872b001e12e43e08e43164a313479a8ebf116225d44ac88c71d02230c03d856f00ce29a4582800515fa0ec47808f15003a003c57a8e9500223a2402480b10fd604ec2ac806b12e6087a010caf50f22001200dc00516161e4457a400d951a23f2005c0150722336c36040059e6a2bf40078b01005607e457f80050ea2064c0c7801d0bca390c6d38e2f191a1c5c6b1804109ba1d0c1df8b6317c62c9462686531af208045ac81fb15ea2bec6958003030638dc02482eb001a38bc00e8e431b4e2bf40078b01005607e464687171ac60efc5b18be3164a2bec69580030306012471b82eb16123cd40028193031e179402084dd0e8631345ac81fb15ea002c1b58ebf00420f3457f8ab30d12209457d801b0e8a11dc5038bd315122a140f3802505a6210414b801508ea27fc0328327065a349a012c05f009626ac7804021960a35244628e95007d002e5808b0915f60014007802b03f22d640fd8af5160e35245828f011d7e006c005400d95f2345429787bd11b219e401283310b422c0c7408bbf00ce3a2437c8069193e008441283cd06d63afc4ac884112da29dc038859d09e206ec0068297093e2be433c87bd0a5e2c2457d8391077210ec66589070fca0b5434d82d303b211d41e580650066152427a832d08a61212006cf130019008657c852f1e6a2c1c78a8ccb120e3afc0878a7700e23c9c27881bb001b2de47968611005e2312005cf15000a235c717801d1c86369c57e800f160200ac0fc8c8d0e2e358c1df8b6317c62c9457d8d2b0006060c0248e3705d62bd40fd8aff0e8a3a0474480690bca010426e8743189a019c53b84f10ee62c1c0c786531af22d644258f2d006e3ca478c8f0700e2327c74a86f91d3a013c010800a800b00742f28e431b4e38bc64687171602003c0158d63008213743a18afd03f20efc5b18be316b22bd40068b091e6a0e140028509118a3afc420896d005a2be468a8b71004e056c0c1800919de152a016c96d108214245848427083610f44458afb104a352458340059602003c0158afd03f22bfc0fd8af50ae61d4c0028af90f7a1b2c3398959157e12da002c8b115ea003c57e801d00562c040fc800d118a06542f4818d0cc22bfc2c78753070617947218da71c5e323438b8d63008213743a183bf16c62f8c5928c4d0ca63a042b78b0112da2c241c28b59084e106c75f88f5109a3cd40fc8d7915fe358c6d381fb0e2e2bec6958d4900062c1c7898183104a2acc3ea80490ff21b6c4908e890c3a0a3c034861501ae078c37c8b9f193e0012006c8b110823a0400688c5003a369c57e800f160200ac0fc8c8d0e2e358c1df8b6317c615bc79a8b0915ea2c1478085e51c8638bc02084dd0e862c94626850916b21f8402380b10722012475f804a801b231400e85e51c86369c7178c8d0e2e2c04007802b1ac6010426e874315fa07e41df8b6317c62c946268af5160a15bc7808aff0ca635e45ac81fb031a011433087bd15f2345c05880491d12003464f802d0df1003679a8ebf001900b6646802c801b01a453b806709ae1c14038800c808f25644b6819d04121662022c573133100b657d8d2b00a500ae58588c4805321040ce402790821f8200ec8b1004e2c22006c01d0019009e57e800f03f62bd403980471602009c57c852f0052134c2c1889f0ada1ab411a402980e6011c013802915ea2c042e58959070a003c57d8441055a21344218b270836006657f8af515f214bc57e87b1001e07ec483885b003220bc41e8505057a1e1c5c54029804e011c5808b0500272bd457c852f15fa1ec44ac801300ea2602013caf5008e)) (q (ReplayFast.packedGroup 3 0x1bc57d8d2b000612e45928c4d15ea2bf400280130f2207ec5828f010cfa281c00688c91d02002c2b78017071600541b280491d7e012a00bcb050cfa281c464800b03f60034780879100de336c23b836500923afc02540159566017a009c01d0bca390c0078009002207e46d28e2f191a1c5c6b1804109ba1d0c003800515fa2bd457d8d2b000612e45928c4d00262bd43c8800480272c2431d8b0707223c5403781fb160a3c0446b800d11923a0466d856f08ee019c1b280491d1201a426b87731e6a016475f8a1080232bd400287911615001e00388b11605001e5848af5003a001400b8b0b1192003c0048b5715f6) (q (ReplayFast.packedGroup 1 0x2c2c462400395ea00140018ad30bed000e5848af5000a00243c8863b1e6a00742f28e43001e002400881f91b4a38bc64687171ac6010426e8743000e) (ReplayFast.packedGroup 0 0x2bf40018afb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000888a000000040000000000000000000044010000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000888a000000040000000000000000000044010000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000888a000000040000000000000000000044010000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 76, 86, 90, 174, 205, 207, 211, 215, 219, 234] 0x4000888a000000040000000000000000000044010000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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

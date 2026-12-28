import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63dc798d3)) (.fork (leaf 0x20220438841) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2dc53827) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1348b8)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023fc78881)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xf7de825a)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13b846)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x12223c46889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe7dc838e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13783e)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x131832)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcf597242)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13666527e)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13623c45883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe35bf24e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da394568a5)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x114621440)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x6a054)) (.fork (leaf 0x17626c4581b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x12f65727a)) (leaf 0x1ce31c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12b8a6)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11b806)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x12163b272)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10a60d264)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xd65a5348)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13b66f280)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 32 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e638c69873)) (.fork (leaf 0x15224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe05b924c)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x111e1c268)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x87)) (.fork (leaf 0x1422644a889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc3d802fe)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13c8c8)) (leaf 0x1ce38c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a22c448889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x12a824)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb355f2bc)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1388c0)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10760740c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1386694d0)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe5dc4250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11762726c)) (leaf 0x10f1dd)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x640a813024043084)) (.fork (leaf 0x13e26c4781f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1025fd260)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcb58f240)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13365f4bc)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023f47a8dd)) (.fork (leaf 0x13e2644b893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf3de0258)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xbc5712e0)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x125643274)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ce12422)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12581a)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x102a03) (leaf 0x13de744e6)) (leaf 0x2023c4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 40 4 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdedb624c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xee1cc33863)) (.fork (leaf 0x1171a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x110e1a268)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023e460881)) (.fork (leaf 0x13225c4a889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12e82c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12964b276)) (leaf 0x1de39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe9dcc252)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb155b2b4)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11b62f26e)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xba1540e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x105e04406)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xd159b244)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1376674cc)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2444688b) (leaf 0x148689288))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe45c124e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1722dc5a8b3)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x115623444)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x79072)) (.fork (leaf 0x14227c4d88f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x120890)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x13165b27a)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x10f1fb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf1ddc256)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb956b236)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12363f272)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x133836)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x141852)) (leaf 0x1101ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 40 0 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12789e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722c454889) (leaf 0x2b3))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11361f26a)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x5702e)) (.fork (leaf 0x1b22e44c889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12f8ae)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x12d653278)) (leaf 0x1de39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1a625449883) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xeddd4254)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xb5563234)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11f637270)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844f821) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10960b264)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd4da2246)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13a66d280)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 39 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x1458da))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe6dc638a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de39c678c7)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11862926c)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1035ff260)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xcd593242)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1346614c0)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf5de4258)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x11d80a)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x126645274)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10de14426)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdbdb035e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x142854)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x107151) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xda1ac32863)) (.fork (leaf 0x10d1a7) (leaf 0x185703604))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x110619268)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023fc60881)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xf8dea25a)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc157b2f4)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x128649276)) (leaf 0x1d239c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1298a2)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11a62d26e)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f86e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x105603262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x122894)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x136e664ca)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15626c45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe3dc024e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762b45582b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x114e22442)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x73066)) (.fork (leaf 0x10f19b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xffdf825e)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc8589310)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x13065927a)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1aa2644a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf0dda256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12263d272)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ae0e264)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x124898)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13be70280)) (leaf 0x3dc3f8780ef1d43985706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 36 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 32 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 7 (by decide))⟩,(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e634c59873)) (.fork (leaf 0x15226444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe0dba24c)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x13583a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x4f01e)) (.fork (leaf 0x1b22644a889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfc5f13e0)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xc4d82302)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12c651278)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x12e25449883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xecdd2254)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb4561234)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11e635270)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba16c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1328b4)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x123896)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1408d0)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 17 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe65c5388)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394668c5)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x117e2826c)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x102dfe260)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x121812)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x133e604be)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16e27c4c897) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf4de2258)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbd5732e4)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125e44274)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xbe16c2784b)) (.fork (leaf 0x16a2b452825) (leaf 0x154878))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x10d613424)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x13ee76282)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 40 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdf5b736c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11161b268)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x85)) (.fork (leaf 0x1722644b889) (leaf 0x14b866))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xfb5ef25c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12a64d276)) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16228448889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xeadce252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb255d2b8)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11c63126e)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x106e06262)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xd1d9c336)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x137e684ce)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x128820)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17e2ec5b8b3)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1368bc)) (leaf 0x3b83f0700dd1b43504e05c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2844f897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1308b0)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xca58d240)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x132e5e27c)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12c828)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xba56d236)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13a8c4)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10c611266)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13d673282)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 37 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 40 3 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13623445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe2dbe24e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d22e454889) (leaf 0x2b7))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x113e2043e)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x5b036)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfedf625e)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x13d84a)) (leaf 0x1ee39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a625c49883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xeedd63aa)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xb6565234)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x139842)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x15629c51883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619431823) (leaf 0x109e0c264)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xd5da4246)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x13ae6e280)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ea3545a875)) (.fork (leaf 0x11018f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe75c738c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x118e2a26c)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x18620c21803)) (.fork (leaf 0x17e27c4781f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x103e00260)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xce595242)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134e624c2)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d8aa)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbf57723a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x126e46274)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15587a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10e615428)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdc5b1360)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x140e7a284)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 41 3 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63dc79873)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x20238440861)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10fe18268)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023fc70881)) (.fork (leaf 0x16e27c4b817) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x108159) (leaf 0xf85e925a)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13b8c6)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16224447889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x129822)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1378be)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x122814)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x136e6627e)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15623c45883) (leaf 0x144858))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe35bf37c)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762b45588b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x114e2226a)) (leaf 0x3b03e0700d91ac3504c058)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x72064)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x12fe5827a)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x16a2644a893) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf05d9256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb7d68236)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x121e3c272)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10a60d418)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x124818)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13b66f4dc)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 28 6 (by decide))⟩,(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 32 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 39 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e638c59873)) (.fork (leaf 0x19224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe05b9370)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3345688d)) (.fork (leaf 0x1622a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xda19422825) (leaf 0x111e1c436)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x4e01c)) (.fork (leaf 0x1722644a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfbdf03de)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0xc4581300)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x12be50278)) (leaf 0x1ee3bc738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x12a8a4)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11a804)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11de34270)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x132834)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x123816)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x140850)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 13 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19e2444788b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba354668c5)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11762744c)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be27c4d81f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1025fd3f8)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcbd9031e)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x133e6027c)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2644b893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf45e1258)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbcd722e2)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643484)) (leaf 0x1d239c71867)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x104a07) (leaf 0x13e675282)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 33 4 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 40 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc718d3)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023c440871)) (.fork (leaf 0x15229c52889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x110e1a432)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x5)) (.fork (leaf 0x1422644b889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc2d7e23c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x129e4c276)) (leaf 0x1ee39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a224446889) (leaf 0x14685c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xea5cd252)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb1d5c2b6)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11be3026e)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x106605262)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd1d9c244)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x137e6827e)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2444688b) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe45c1380)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13683c)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4b88f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x130830)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc9d8c240)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x13e84c)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf25dd256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb9d6c236)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13a844)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1338b6)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xd8daa248)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1418d2)) (leaf 0x1181ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 18 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 40 1 (by decide))⟩,(bitC h 54 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe25bd24e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x113e2026a)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x5a034)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfe5f525e)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12de54278)) (leaf 0x1ee39c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16625c49883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee5d53a8)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xb5d64234)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11fe38270)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14227c1081f)) (.fork (leaf 0x14e29451883) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10960b414)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xd55a3246)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13a66d4d8)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ea3945a875)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe75c7250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233c668cb)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x118629450)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1035ff3fc)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xcdd94242)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x134e6227c)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023fc778df)) (.fork (leaf 0x16e27c4b893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12d82a)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11d88a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x126645488)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10e615266)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1428d4)) (leaf 0x1ea3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 29 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 33 6 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee3cc69873)) (.fork (leaf 0x18622c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12689c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xea1cc32863)) (.fork (leaf 0x1101a7) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x110619430)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023f478881)) (.fork (leaf 0x110197) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x128e4a276)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14224446889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe95cb252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb0d5a2b2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11ae2e26e)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x105e04262)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd0d9a244)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13766727e)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622b4558a5) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x11562326a)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x7506a)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x120810)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x130e5a27a)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf15db256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb8d6a236)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x122e3e272)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10ae0e41a)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x13be704de)) (leaf 0x10d1ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 54 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12781e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d22a452889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1358ba)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x5602c)) (.fork (leaf 0x1722844c889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfcdf225c)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11f80e)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x12ce52278)) (leaf 0x1de39c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13625449883) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xed5d3254)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11ee36270)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c48821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x108e0a264)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xd45a1246)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x139e6c280)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 3 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc6250)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be35c678c7)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x117e2844e)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11620c05803)) (.fork (leaf 0x13e25c4781f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x102dfe3fa)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x121892)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13466127c)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf55e3258)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbdd742e6)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x125e44486)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d452825) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10de14266)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x13f677282)) (leaf 0x1f63d4798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 29 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 33 5 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 40 7 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63cc69873)) (.fork (leaf 0x13224444809) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdfdb824c)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x11161b434)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7)) (.fork (leaf 0x1b22644b889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfb5ef3dc)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc357f2fc)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13c848)) (leaf 0x1ce38c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xeb5cf252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb2d5e2ba)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x138840)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844f899) (leaf 0x150870))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x107607262)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xd259d338)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x13866927e)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 13 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1288a0)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc5b8b3)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x116e2626c)) (leaf 0x10e1dd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2402803004003004)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x101dfc260)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcad8e240)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13365f27c)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023f47d8dd)) (.fork (leaf 0x10e195) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12c8a8)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xbbd702de)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x124e42274)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13de74282)) (leaf 0x2023c4778b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 40 4 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15623445883) (leaf 0x146685286))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe2dbe37a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11462126a)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x5d03a)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfedf63ea)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x13d8ca)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1a626c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12b826)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb6d66234)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1398c2)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xde19c17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x109e0c416)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4346)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x13ae6e4da)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 39 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x11518f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x118e2a452)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x103e003fe)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xced96242)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13f84e)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf75e725a)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xbfd782ee)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x126e4648a)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x134838)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14167b284)) (leaf 0x1f63dc798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 29 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 33 7 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x137a310c1050661187e27f842082af11040a58157113a13fc26f461d84e209b4211461b8262226230cc89b0d5a1abc2c1858b1052209445a85b90b6f16dc30246178d4624e43534615905e20cc11a46138eaa1d5c21046058d621aac21245ff913e054c09181808bdb10bc358868c8bbf0b4c1de45d785ca174e1ed83b28b8b1c242e245d1854a0a442e4c2270452107a2e2c70d0849016602c85828b77035406b84228b2f22741ee806d02c5164e1ee83b28b231b043628420844b0894111841e8af30b7c3a988a28aab084c107841e892707a424942178432085c20f45539a2e349a22dc45b16d114de22d8b668a6b116c5b2451d88b62d8a28dc45b16c103160628a788a33031453b4517818a29d228ac0c514e5144e0628a70821304245354511821229a2287c10914cd14360848a648a170424531445188a2293a284c4511499141e2288a4a8a071144524450188a2291a27bc48b13d9138e24589ea89bb122c4f444db8916279a26ac45d139511ce23989ba89a711cc4dc4485890a26b2247c485135511664ce848f08b2263a25dc48f1315126e448865489332244281446d911a11b221dc891087500f6447803c8053222c01444978d9a125615d828e89270a7c1484491843e107a246c4d309aa22d2243c8a30c6a1ed43b344838c6a1ed4335446b8196225222fcb810ca62e0a22dcb5d00022d7a22bca5109ea294a22ac12d113100e644a80c700720332039c48300e62272228ca4308822912084ca5f14c2041e44c81070212227428088a4889f29ec53e81e3823a2262062ca6d088a29ba060ca1701822862005c00b1452285c50c81e3001612242458a29018a27744f689ff001628ac5038a1083c727c446c89f2818b286450b89d3119a2752005c491018a122c4f7848913c2121c4e884731382078c228845508ae116c227800b1a4a348c4a8400b8016257a227c44f12d9116e22f897688af116c4c2445588ae2652228c4511349078e23589b2818b122c244845d08e612145018a0513e227cc4f689dd13be274c4ea89cd137626b4062845908aa26344c7898912fa078c4bd40c5933a265c4cc80c5091912465038a14891f123c4bc842912f5123e22a897c891b12bc44a448b93c6110c4f2448988ba121c4e7445d8912122c22e845908aa267c4d08999131a263c4c4897d03c225ea245c485135d122623989bc890f121c242846b1361121e23989be890b269c00189a888e726d421589b688d7114422e89a288a3115c228899288af116c22b898288b7117c22d897488bf117c2358d231a42253a235c00b12b9117e227896a88bb114422c899088a3115c228898088af116c22b897288b7116c22e8d211a3e253222ec00b12b5116e227896888b3114422a897e88a3115c228897088af115c22c8d1f1a3a252a22cc00b12b1115e227896688ab11444b7845508ae346c68c894688af002c4aa4455889e258a228c45108aa347468d894888ab002c4ab445192ca113e44789608017222c4a9400980122444005444d8012243c005444b8012243400544498012242c00544478012240c0054007801223ac0054005800a23140034445800a230c0034443800a23040034003800a22fc0034001800222f40014441800222ec001442b800222e40014429800222dc0014425912222344584423911e222c4574421911a2244456441f9116223c455441d90f6002a20dc87500151066438800a882f21bc005441590b6002a209c859001510463f8800a881f1fb4005440d8e86002a205c669000d10263338006880f199400344058cc6001a201c65f000d100632e800687fb196c00343f98c4a000a1fbc62300050fd6310800287db187c00143eb8c3a000a1e8c61500150ea628e80068737146c00343998a32001a1cbc517000d0e5628a8006871f1444003437d8a1e001a1a8c50d000d0d3e285800686971374001434989b6000a197c497000d0c2e24a8006860b124c00342fb8922001a17ac48d000d0bb62458006859f122400342cd88ba000a165c45b00050b1e22c8002858b115c00142b588aa000a143c451000d0a0e227800685031134003425d8896001a12dc449000d093622280068497110c00342498882001a102c4250005080e21180028403108400141e3883a000a0f0c41b0005077e00384190009077600384170009076e0038415000906fe0038413000906f60038411000906ee003840f000906e6001840d000106de001840b0001067e0018409000105be00184070001059e00184050001058600184030001056e1fc800882570fd400441298732002208ac2cf0011044e16680088223078c002410f83c20012086c1df0009042e0ee800481df076c00240ed837e0002075c1bd0011037e0dd800881a706e400440af836e0022056c11300090206088800480ff043c002407d821a001203dc10b000901e6077800080ef03b4000407581d60002031c07f0009018603e800480bf01ec002405380ee0012027c07500090136027800080970134000404980960002023c0490001011602380048087011400240418086001201cc041000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x27ca046c4dd142e22fc4498a07141612144f8808d13e51c56611871518492356132861d04de09ac09f81431165117645283e5114a041422e48cd8142027420f48cb9132046407f8454806b22540d48035018d198e33188a2918b0b7420f40cd819a2252461c36f114d2246448899a89bb137451046cd8d9a33aa460c6cd19d122fe26e8a228a4b14944e341318262275a45ec89d00de06a40b148bb913611a445cc89b0b52161a45bcaff0b5a2c02458c89b0b4e13b42c545af95fe16bc58048af800a108a456cb4303422d02455cb0d161e2bfc5808af311d22baa359cbd30d662f522ccc5991139228614788d5052d21962f985e287131f8c1c488a48e17041419c44398b920ef201dc03b08722252383c38706cd189630b833911de0cda306c2150529182630288810849174e051818a826b04d444c44e39052209445a44d5840e0a52253c29511e20a3a1b3c36f11e60d9a245c70b0e0e22d20d8c5d31151069e44e84810c4906860d081a7036222620d3c6091129068644f81a1034e22743068894891305540a9841e857f0af415f889508d7120425f445d87222192213c429084d114630085a50b3d042644d858b1246161a062c89d09fa169c2ce40c1912a11ac46580d0817f09bc13588b28017228445580c5021211cc52e845109c61354005845d0912122c51f8a2d148227c450380bf13e228b44e180ab112502fe4e589df018227cc4f88a2f145a274c4ea80bf094e2252060c9ed13b627ac5008a110182289226ac4d513f6281c50744e3940e138c5088a2700162902455c44f150d22865448a968a13113c54244738a12228426e8a2708e6138c50948a1947a13745108a17143228ec51788db145913762398a07141d121622c89f688e7116426a89fc88b3137445088ab08e612144488458915714944e448a182622762448c891112a265c21c89989123265c01d8998800f2d3c0038b50911f2e3c0028b90911b2e743388b9e9117222c44a8c590592315a445cc570e7a3162444c889114632f43eb8cba911332ec1bd8cbc8d9b1b34673883b19c91b3645186cc910f341c2268d0889ef343c0048d1089c7135450084f7026212244ee44d589c6221c29284d4910f04c44ed45259386271402e8892889f225c53d844f113e149453e445f9706117c45281d91701058e0b1889c910b226c41681ef89e6160a098c9d300e22752096cbcd17c22f8c5e98bd5178e23dc5df407d913204b403e813083a307440f781c09107228c20183fd0ec12206319869090ff1ca439388b4878b0f143fa83ba90fb16a42d3860490f7102421248798d521a8c2018435084921de44d84f3113620b42fe858890eb162444d487389e616221accc9f06b23282438c89d112a11d4260832f0b3d170664f834d194116e62de85b90cd116062c0889a8b7b16f42e0860490df11d42124491843612420b5c16b11390f161e2883b11450ede1db88a890db097c085826490cb075c198453d8a7a225a0f1c1e30a4a227a41dc83b113521760458894807700ec44c485b86860d142114093811e024c20f485985e60bc420f46bf8e7a225235ec6bd0d7e1092176c89509860bb425f484787860b641de47638ec6228a422cc9f0f723282390c71d0e42109241fc3cb03961d7c18d437b86f6229a41ec8a5039e0d0c19ac33b11be0cd22bcc57906d105de57f8177160120de3718bfa906b15342a488b49067152c2a888b4906333b41f48cee904f33b41f38cee9047227c30185710bcd1c5638a871308491a4e34983eb0d191efe46e81328f771eec3df88b490272ac45634025804a224a3ffc4750b3d1fce45284ff0fd9132648a84c8819f033c44a470185a61c023f8c8a705ca0e1c3ed41838306227a1adc35b11651fbe44c813711be186a3f6c8a5109a184c3d5c7a712721eaa376c37f116519fe376889686970d2c33f47eb912a068c06847e98a421f9e27484de8fcb229c1b3890506d51f6e1b388a68893333c2248cd08f5323940c14685913e067434247a585b20eea3cdcc2304e630923c9cc9f19421f0c3e284248f1b21243344781903624c44104673852623ec14740738ce6229a038c07100e622523b9cbf718151d4e631844718c91c7e678871e819722540d180ca8e870874147474185ca0eca39bc8fd0771168e2d1889c8e670b641da46c78d8e33ea38fc6c719f11c663d987b111691c3e423883f11691c061e183ba8df71ea445246f183961bc237cc5a70b451bce34d86970d15181e43088470c0e21f2378c63f11451bae37588968ddf22943d289450f511bb61cc83950a711bae1cd83970a711ba611c88ed04751b6e21286050cda18a434646d5993e0d1c65046cd99ca0f2c67346958d2a1a6434546878d1224ec34346c799ea112c67b46798da219e235dc4ff114917962f289310bd51ae647f82908d0b227c0a581808cff0d2429d46798d9e108209bc137113119ce3ea87dd11460b641b446698d5a1abc45a46538ca6229218ec31d11da0c7a205c40b084905c657f81711601199e350893b0d3d19563ea87dd0caa228a332c8970a721a2c1cc86048cc718ec41587628cc3061444f41818302227a32fc33711de0ce232ec3f908410fbe22583ee8cb719b431686888cab0b441b64649884a181432286a68c732264082838708a9189644e884f0b31188e220856909ce) (ReplayFast.packedGroup 6 0x2bba3f4cad915e9144e2898ac68ee32a34551444f889e2a723b7ca8d15391d363a688f118791d363a688ed18551d3628188eb1829140e28188e51801140e25d88e117e112ee22f88df17b5117e00388dd1789001e22f84bb0a06001c5b9445f88be2ec225dc74d09762224599474d8e7e221c58e473f8e5e2204583472f8e4a21ec57847258e4a21e456d47258a261dc456445138a16144c559450b889e142c54f444f8a02113c54746558236227c0908865112d023e32a88a680a310ac047805702920142366c19f02ce1fca32cc4410ea215d43f4443f8e7e10fa237c86b0e4911664358658887b21ac21e43f390ce11ba1f8c8670e5d06d61f981b4832b0fc40ca402b87e200aa175c459143a0bac3b78a348a031164280874d143d112622486cc91f7112447d488b911623ea4aecc9d1959256e64d8cac92b332746554957993632aa4aacc791915254e63c8c8892a3311c292494f984230da4a6cc1f186d252e6108c349293307c61a494797ee3032498cbcf17c924be5e88be492372f3c5f3491797a22f9a488c5151775236e46d8bba88b72c9c22d490f9652116a456cb291159243657e8b1092172bec588490595fa2c4a481cacf15c923fe5688ae68017002c55f445991fe11644fc48ff93ea283227bccff09ed146667e84f68a2333fc681450999fa340a046c08d154d123e0468aa4801702340058aa888e7123c548408d91fe142428c8511011a11cc52d48ff891e2a5247ec48f152513de68084f68d8f33cc36346cd99c61b3247dcce10d99230666f88c091e73374460444999721122445ccb7089114de65985368a6b32c429a452598aa149228ecc530a391d4e6288753111631723a9c75318d123c661388ed982223ae5fe88e597da23865eb88df9782237622f8bac8a2b2df428a48db96fe1452287cb7b0a1d223e5bc850e8a1b2dd4286488d96e2140a22fc007111a223c5b7845f1709223e4478b92911b22345d0445b967a116a456cb3f08b5136e59d84da91232ce426d44d3966a134a28dcb310975001e444851b000e2cbc4568b44800f001c5a948899632221e581888195da21ee56b8879958a1dc655785139536142e2278a8a8a0328cc175444f8ede113c289850b14aa28c4280444f889e29fa3b7ca1b0e9b27d45044131931204c22a9c987026113de2a984f7110e343227bc4f71a29154e2a9874d110e342a3a6c4f71a2511262248ccd1112330a224c44919ad14de29b8ccb1112330229bc44919a914d629a8cc9111232fa29ac44919a51496292888b18c114963a98c6c8a3b14744458c5e8a3b1d4c63545178a2e222c62d45178ea6319a28ac5150a2e117c5c64517911e2e6a28ac88d1751143e287851508be2e2a28ac88f1731143e4468ba68a1b1434287845f1711143e4478b968a1b22345d245038a06143422f8b868a1b223c5ca4503911a2e8a22dc45b0a0622b45a64503800e2d6a26dc53709b622b45a544db800e2d62269c53509a622b45a444d3800e2d5a25dc51d097622b45a344bb800e2d52247c48f0a2e023452c850e891f113c54142eb85d61454286850314ad0bae2278a808263136c098852509a6123c25d889085bf0bac45282df0e9a228a39eccc50712331a35fc75109d615a426f42c98e7a0b2444a44a18b4a16a42d585a7084a21fc44044958ede1dc443c869f049a21ea232c4290942127c20f889503ee1252078c441023203fc07844618856119423044a784420aec25342c3852a0b0c35f41d18002074246cc42b010a01a402847a591520f0c3d243bb9152082c1e183ba8fcf11043f34693885601b4028460f8856015c10680508c0f110408b810101e10fde1fb86928013002430345d78342183a0d9c1a10365120e00284828b17175c454436786ce229a068c26511de099a022c895008a01040684187913e060c47081868b13226c2c589170b110d2e1a58896863b0c7445145e58bca227a041c44301050ee61dc88a887670ecc45447ad877622a2198c331114916862d0889c8b3b167444e45878b0e226a2c2c58511351e9e2c5889a8b3f167c44e459b8b3622722a1c543112d189e00086268ecb1d9445147a38f5a22923a2c7a7114919ae002866a889b1e8c45243fb889a0fea05cc0b91125179e2f3889e8bc7178c44f4499820e12620e0c0010381114e0018452888f111c3a243198632228a45fc44101e1147e222851e904310ac02840b38166224a05ec0bd112502d605a8892816f02dc44940bb8176224a011c429004504ce099889886430c84451431b8636228a18fc31f11450cce19988a486770cec45243398672229219bc337114904be097889886df0dbc453436986d2229a1b6c36d114d0dae1b588a689bf110426f416582ca22720b4c16911390dc61b888a68ecf1d9c45147698ed2228a29fc53f112d14e629c88968a83150444b453b8a76225a3b5c76b1145206e40d88a8903f207c4544817902e22a22f4c5e9113d160e2c1889a8ec31d84451481d904222a240cc81d115117ae40c88a88193032444a40c7818e22521dac3b5115106260c4889e830b061444f44c5898a2252283c42b08c112fe25f8894898f131c44a44c18982225226ec5eb113d130e2618894890b178444f43ff80120ffa218c431112d0236283808d146e28e45178a2d140e224c06e8a17143a282c24289f10132))) (q (ReplayFast.packedGroup 6 0x25c651c88b912e21ba2521c2fb059e1302520caab028a2ab251fc8a501fa0d1432f45b195fe16c45804a3d867e24da51dca990edd28e644d85a908d2247a51bc89b0bf216942c44937866a0ce41208077126e1ba251ac1d9067e0cd2519cc03182e30b248fc89b0b0a247c2c347ff913a181443e87fe946311ec2cc42eb940e0baa515c4310169289654c848f15762a84544847293fb226c00184250b5228942c2455393fa226a098c553086204c2021c89b13f2169c27680430b0a017405c4a2997662f1a2a3caab0a8e2ab24eec8a5104e302460d89dc93f3226c2d384ed13f21612513cc9f0f9e3282512c05d0172010c05a4a2380b609c4374427b984609ec6124a219902324a50fc5090a31287656a8adc9437119c47645b395fe16cc580472198461c8461249dd929e237c4a889dc9433167c1be8598942b226c27685f910e9284e0ea83308e2318b43134451913a07cc44f8097109e229c151829505220b2415d825704a607dc0fc88950912069c37684811136041c2cf85a9084a275c32283890e0a0cc438887e10fbe1e1c40d8825113a20a422888b493bb254c6218a0b13ba3212508c1470292107a49bc049083d185645383890c2a230a41fc6a3126e1a9230ac3890d62000c41783cb105a228c4da82a306f60b2444b85ed0de2185411e804900b623c403b8075107e044442d8423114a02b430b803b0265283e21a86a2941b10bc3ee89c08ca310d40d386a7020e194419846ef86fa0ea437749f79136169c4fb4a0b914a323c36a8957192e329c4e54a0996d61bc45b642af98960abc626463d96d618f45b6433f86820cfa502c63b0ed926f60c7818d1165138627084de8ddb213c24081a706fa167a0f9c89f012e22a44de86ed1152227c04b8a05056e07ca502c89f115205540a989bd037606f430288a711e222844ff88a5137e2262376c3b30dda0adc14781f1114d1bb61ec88a507ae0f3c44f80970dda0a9414881e9114d1bb60dd81bd113e025c30289ff052a0a7415382af112e10bc34587dd1132229c44f818702360634376836e93ff0b2415d8617086a22524e8c94f11be254462189530a3a27424f2c5a513c927be4f788a4937b227c04b89bd056e0a3c0f888a6937b226c45489ff07660f7444e83d9114a21541eb83cf076a227c04b83cb132e229c44b82a3052a0b2415d82b1112a25dc2128987071222640c3811b031e063446188b306ea1f7445186350f6a26f2501c4250c1218cc500c9130d1d27fe44f88a902aa054c04b88a711e20a441514997913a169c4cb49fd89e6225a439c897032221cc44d49fb80ba02d24fcc05d016927de44d819110ea13b444b40e1945e28b407080e5084527d626f842093df075419a4397872e21d24f3c9e7112927b621285c513d7191438249e983c6225a4f3c1a3018d27962d588b493c7306c61849e19862310a4d4c8a703e226a24efc773111e25245db89511796254c5f0895717ea272c6038ca71836325c6188c851886277628e8c7693b7227c0d189d9823606024ebc605084a191435449d585460a424e9c6350d19096e29d825b0a8127464ab8c771396273e64289cd992e329a4e5c88b0a6e1b1c47985090e3e146219fc33f116527262d4842487030e0445249c7834a22ca0f9c28f03e607b424448f5852a23d414849c595ba2bca4e1c54f0a7125be4b788a693831a2c499868c937f229c1c389ac937b13cc3b049bb8b52167a4dcc34f0b110e0619f8381067126de2d484790b3d26d604b82a3052926ce3b183970ed526c61d4838f0b410976344825d0d2126a64d488a6935f11f428349ad914e046c3ed49ab913e06340cb81849353046c1c687da860b160c1828874934f228c4ba8984934b228c44b84f30fb21da21c9c617072525de4bb889c93470ecc1ee889c9343024404a841e933f0e241c6869e933b0a0429c499b82a2053c4784999913a21344bb887d0c0a265e27e85a081d30724136823c81cf03a407388b2890b121449385e68c5718ac3208626932b0aec04582988f571eac45249938fe222624c8c5230a4210824c7c42d084d263608088be8727229408283e508ba1a9c35181d907260cc24c5c8a3107218ec3b249898a421f9a37cc89d09fa1be24c3c4250c0a191c354498591461dac3b4863509e21092202c769080a1d8a4c1c87d0c0a2606278858488db25c4236497f8e921d2c210497d8c5e189a4bdc11b112e17cc0f184dc92f30de44b7497788ea16a409fc5a3124a167a09cc139027e18724bac7b50f6e1092230c47108c125ce16f82d105ca228c41685ea92e3017444948cf834206742f3416b913a05a4467816a8f7f22643df861a804f07a404a802692df0da44718370918b0b6c462496d833206ac459496b838a07024b4c1d503811c0638088a892cf05440a7841e92cb071c0e0496381fe22fa4b0c2e310770f0c1de4335866a22921e5c83b0796228a2bcc7470af20de44514027804e047c011495f893a141a478c1f703f2107a476c74f0ea21082475c55d113523963a788e18c96189a46fcc310f352376452834107a60cea05ec893017a232405b488d98fe324228bcc73189e145a444cc291875221e5ff8c1891032ffc609487b97b22fba003c007178521e65d78bc290d72ebc5e4451b8a362232433cb05163521965828b208e4b1c9457747f395b2) (q (ReplayFast.packedGroup 6 0x226445381e902f227dc0c888bb0c0a106c46187dd138210b417a82b105720dd44de83d3082e063c0c6833f057622541648097146a037c19a833904a20404478860e88b3297c14282b9056227dc45388c30fba0fbc44c819103d2228c2a98305084a274c31a8405085a1d843a388ed0f9a10ac4788101066e093c19c4451912a22940d9884d12ee206c4c3838911861f744d38375137a112e1e7841687df226c0c6818f067e0dd44de80bf07a60f1c37483ef00ba16b448f441b870e226220bc3bf07790bd644d81911146154c4428a1b0cc506d644f809705220a8a03dc4cf099a22d2016c8a7113e025c0168147029223c414882a2805b229c0bc8bbf0e7a32bc09881f3113e025c4f88c6f158630e45f58b17113a2ba4413802d00f6229464681b503ee07e40f484891756336444d8ad3055e1acc417882d116e2fec63e879b136a282415d8895142e25dc4cc89ff08a21e4c54c8c0f112e2a2422b847305d628942478aa10ede2b340058ab711fe2b84565890b15ee2b745868af316462c244568b1f1222136c49889de836b227c04b8291054501ee01688a702f207cc44f82f5000606d40f4889b0d6220bc41683cb114626d41518a2305920aec074885b112a108c21a86a307121854312836100f60c7a17ac1f3005a229c44f8beb08a2303c17a811b11310bd644b88a7113e0bd444d882f105a0f2c4518c7d082e0e1c44c441795d2227444f88a703ee07e444d88b715a62b0c22b8131012e27c44da82bb142e0bac47e808d0016240c485889505720ac416481e914120a8c3cd8bfb0d660abc2448cd917562efc39e8caf18de30e458b88c306ee0dd4544877115762b345708af7161a2c8c456891112621dcc4a4895112a6105c0c8818d137a0cfc05f83d30dd20fbc024805d0b5a23c44588077067221344bb85a10f32261a20bca090f361acc5df889d104e227c59586611122223c5db8bcb17c22fd46038c1b1862310c28e8c77190a282c4268a4f12ee261c3cc88990b42065c2d6833f017e01fc45942f5937e22620dac09705460a420bcc1f1016f0adc450407f87a60fba016c8a7113e29440f8802d0d6202dc44f89b5112e229c528802d03e21ac40f9889f05920aec4ff8895086a1a8c35383890ca205e40ec88a7071207a421786b1000606fc44f81f903ee12243ee868b07ee126c03f845907ce21a440c841b082e218a0bcc8c30236226205bc8a513fe26d2021c4351132068c44a402d913e229c52881f703f2226c24481f1113a07cc0da88a7113e00b408d8898805b229c52f889f005a0644596889d13ee06340c781f3114e29440f881e903f207dc24488970546025c14a8a890576225415c82b105921144607889b0e7a32bc4f88b1706de1f740218375137a02dc4bb89710482237205bc3d305720ac419f82bb142e225444d8457113a22dc5698bab187218142128005016e31f45038899067e0b241578cd90d662efc574889d15862fac51a80df02620bac47e808d0ee22aec5668ae115ee2c34005890312162c8c456889111b624c46378937147e18f4070888f0a162edc55b8bcb15962f8456e8bf515e6251c4ee8b0917e62c7c5ee84d3178e14345d9404393ee05e444d81e903e2228c43b855310fa16a421289d31106101421686a711da00ec2158042836b2294426881b136a06ce4528a4f113a213416482bb112a25dc52c8987092a10dc3c38a310fd9037e4268a5c816f226c43b83110b5a0fbc120827911ba191c241404388aa01dc478402d913e07cc4538a5103e207a40fc81f70912225c1518097052a0aec15c82b108a2303c66c8bbf18722fac58b8661016e1acc5d5889d113622dc5748ad31586115c09889f1142e0bac47e808d15121dc455d8acd15c22bdc586800b1206242c59188ad1656224446d8931055e209c453873d195e31bc2a384ed0b4e293c02189f9156a285448f8875191e10c40148acb00ba17ec0168add017206d457980df161206cc58f838709a60dbc28787dd176e2f2c5f08bf5128e0bd41bb837511660cfc22583d3067224dc08389c10f1a168217ac8a318f6289c4e88bf317ba2f1c5d9850d16d618fc5b640b794be0aec44a82b905620b2445381f703f2226c44e809706de1f742d1837706ea02dc51c85a908ea25dc17a859f01a622641f38a3c816f07a40fc81f7091207c404b8605084a18dc2188a2b016e012406f88f111660cfc03b83d30672213452e89868c6f270434686371132065c52d88b28b47225444d889d114613cc530844303ba16a423a897705ea27f42cf85a307ce041c5014a61914607a430284250c6a10143b0868d0e8e1f34515804911e201dc32f4a5f870e226252ec7891035296e05f83c70479274e30289d30849280e1988339039e02b421142f5912a226c44e82f50b5211d401d85a3020e04ca131c605140501fe198833b00ee01fc478861d04c5194616482570ca129664cc861694af2fcc4e8cc0918362742131c04b04c5295630284250c6a1a42527ca4f11392946528889e94a71d1c40d482799de209c42688a494a3025c14882a2949f21344cb4a0194021a42506c6b1141929361ed83bc85eb290c17a891e94970dd445949d9913e06744ec42f585ea0cbc2604a498486090419a4a47993225744e58a45994e32a436a8c8d192528d630286a30d5210d44c38a351149) (ReplayFast.packedGroup 6 0x20ce555883315591a8e1cd8424899f228c63d8c811932257444586c7099e1c7c47986a30a6d278660d892993c21472480c6d50f26229247bcbd311ee2f52444c8890a2d0ee645483b512020ee22c0c9290b01294e44e8ae9116e29465798b0891df22941c3833711de23424e7c0a511e114064498a070a0105de29b8383139d05c60bb817111650ce6198810d067116d645184ef0ec516be57f8b010b5e16d445a4a4b914620b43804a4786ee292a455cb0f11562ba45794a4584160f7442341898312234c0c0414d8296053440b45b385ce25a22d8c5b10b6610921adc35311650d6664f8ca106b20d6a51ecaff0b7e2c0227ac4f5112d021e0358820810b0214043841e93bf0d1c1ae88a508461f0c4ef4a359862329c6218c970a3a28ce1c18c84946322941c3833091a322941c3833886ab0d543dc88a48393072446440c9818e2344064498d8232263207ac89b01ea225c512c5f30b05232611e88c9046d286e3018598924324844514a1580de099202ec05d1125282e1678003084527f62f989910bc524863b289210ed509de0018277084527e6417858293bf000c21249dd913204cc463813493a30c14167436d83c60db220bc8a3084223b420b49cb83421682436c89b0aca221201cc9bb007221b421144078546085447a425d8d22097420384248abf157c0a6889c9377225406a80650199106e454814b0b25036e1038097056e106a06cc0d901b622ca4dbc20903aa25aa4ccc06d0c1d1cce45483c30e651406175850101ba285a4c7c55513a9260624f8523086e263a4b8c23311f208d2075c0eb015e186a4aac8ed12f9142e37886250c4d136e28584db148d142e45184db1932257435189ca855f136c157850b17c62fd45ee8a5692a7136c505495189b6272a49bc2af12a1145e28582af0a2d14d626d85348ea70abc3a948fd88ae23f228dca090a351436504850c911f2824447491194122442239c45708e5023622b808c8a0704c450484570a06304a22fc457141204c422f40078262115c50480068e4b115c09887248e5f115c098872e897704c422b8a0909762fba227c13108ae113a39fc13108ae1cfc58d451388ae04c4289450188ae04c428042eb88ae04c417549038016240a445c4db1115112626d844891f7136c47d453789b614da47fc50b12a9236e28589528a3b0abc28e4525855e312429243e18a1631d21c1c50b18ed06b61f08383058206b41ff4103820622fa0b4c1d504bd049608281688247048c092841e8b8722ac5698adc8b7f170c2df84248fc7229421289750c8e1bea329c7e30fb507660ec8652915b193438848838d921b2c2104871870e040422a4869909a218e4158a5290af225404580cc826f225c2a189210a7904be09788e3026d209e103861d0dd11f76453838d023e1f6a3ebc8a90ae2213c40b44d5854613523e7c2a30dd11e365fd879b14651cf64ba87470f55178644f8571113e208c30189270bc11c063a389750ed11ae644f811b033a0622351cca7195221146478c928d3b327c1678ca08caf04c422b8a990a25194608281348a972aac2a588968c87136c64c8a4512ba23ec29b863f8d8e23cc38f84ce8c7b166c494859885870b241618297012223c231bc6030ade28c2312c66d0cde10822afc55f1135187e2d484750b390d5e3dc8357114918560f485a3854a143e35c8292899b17cc44d400b88ae2a24266800a8a17229c63782df18e1115e44b84571135136e39e88a6855f0abc44944cf9a0a13da266c4730119126e0c885530b05125604b89d4891f22a41ec8700859f1f3c3e68424828b226c44e85a9059e247a019c14500661fba167c2cf0b3d11b644a889d08ea21c42cc84370c3d03a651180e90845116631484518c86189a06eca2f01ba28b220dc2a30531105e317876287ef26dc44e43f3909e215c3d643ef84960a04260439589ce14ea017c89d08ea26ea012c025005e008a0f9c2b7059218144ff898683a7226c2d389808397226c2d384f110e906ee3eb837b1145037e0e380de836b160c1ca858681bf074c0e0402d913e025c453802d01be276444c41b38c9a108206fc8a7113e00b40f981b501be06cc0dd812311e20fbc4da41bb882e06ec45241b3914e227c0d9811b113106ce0f9889d005a06d406f83f3114a21344538179113e025c0c1818f031a226c417882d0796293c45189b505460b2415d82b9036622544bb8a59130e10dc34e838906de0dd405f86e9047a015c0e5831311e2189c22088bf0842041c51843f3914e227c0dd812311e226d41f7c097050a226c41783cb0c1e015c12282388377227c04b8183031e063444d882f105a0f2c45189b50572226415188a7070e0dbc1ba80bf0dd208f402b83130c0e23c206fc1b5005a07cc06f8451114e227c0bc89b5114e07a4358889d113e225c16482bb05620ae414289ff0836225432884350d461a9c0dd88a703d2106c506836f023622620ddc1bb023622620ddc1d9112a10d4453889f012e225c21781bf0376060c461819107de1f7445183f70aa6221424d85390cae0a041f984c108f611b2228c8a5082d037e453889f01be046c44c4417914e227c0bc86b113fe26d217ac85b0cbd037e453889d113e025c016889702f207cc0c189f7113626d416482bb05620ae4228889f005a025c0c1889d114e225c0da81f308b2)))) (q (q (ReplayFast.packedGroup 6 0x27c45608a810a05001e4f88ac1000d1c964f88ac10e491cbe4f88ac10e5d113e4f8844e8e7f27c4560873e85d727c417548139582204a481cac11205002e560800b159e2b9a363c8310d8d1c7e418871e95e329fc5f94acd95822b32565cac115952bbe53f8bf48993191c4c389150d49131626484c495db1ce421b869e8b7322a41df83cf0f5916de2dc85b70cd12b9645487ad11ce0ed246bc29111ae0a5a4e4c5a7139103e607c88be89770aec3a1445f958229fc4f8845f10f622ac25d463f906223ec31f4adb86ae110c1674ad987ca2a1a56bc4eb0ea5144e56089f11512144a568c3df1079219643284d294d322a44168a6895870f2c188863b0ed523de1888315046922ae47b8bbe906320c445588a519da2154677483190622272455cced07ce33ba1e8caf9115504ee1e8897b113104e609c813b017d0e5e1d4839682eb16b40ba889c95832b042af8ac28b8722745758af70b852b2645483c304220ed2563c097054a0a42483c8a9043a0f744834ac59152084439949079152241c1d94867918a0da2106ca33192d01b6433851a80a301b41068050957f2bfc0b98b00957b0af40458292952b06ec1b549f3914e0b644bc45018a0227c64f8809913e5298656f8af31529157e2af8a61113d2aee28e8bca95730f0c16c873311ce1eb255ac2a31567022c14a4907920e0eda2b1c5610ac61082558c4810e092abe08c811f0b912aa6138806501a12a9e2698b09163d02060408422920b295c640426184be23e413045bf8b7e205a45cc78d14ad224645c890480bf08d402f823c89a72a042694131950204c222dca8111b62be422d8b0d12222c8c49888910ee614744a48bcb126e2f844ab8bf512aa254228dca810a3524ae5408890921f2a04487481d9502116a22fca8108bd001e540800689772a0425d45bf925620722b5c05d0a0e15ac44d416b954e16fc2d3816a954f10942df85a902d507360e681c0954b32344528457192e136c4ae8c8112a231f44228ca69547227c0ce81809543041419e4a9f89fe041c5188898953b276444e4a9b8c2e010c4c34a97915220bc361881a943b07c41c687e493972c3445588b71439234e44d887d0b111aee1ee83d90d762272424c6610f52272a372c8a90ae22184424881886171814304842f1381097618586e50dc209721abc35506ae108a16fc2df114d1ae644f86b911a627622a7caab0a9e2ab235bcbd30d6e2f5254acb0b15a61fca549cc7b1901282e1ab8a0a8d47096c351854095232a0464688a50fd22c2458f84d317662f1c5ee8bf31806305c6168a5708ae325c4ae87f310ce146c43c887b110222246418c93195214dc22486c7143e1c7c4608535151f328c652884518fa22324efcc9f19421f144ef49138a86244c2a044f589ea226a2fbc89b08ce15ac2c145f18be217dc45a4a0b86aa282a546c47d097d2a2e0838658950f22940828a30823b227c08e86848ad315a42b584208d7b2f4c35e8bd4950b13fc26f4a839132067408d863895032cb42fe8b2a811b023454c8aa094ff2fac1108be893bf327c4ef8ca094fb226c416858293eb23b44fa4a7b8422275253cc8a309e618ec4a0c76112821d8a26bc3cb105608e2268c4d109ae1092085c299054e0a7445940ef81de042c11d41118222043c11d45678aae15942b3889d11520f6c10887408c4322941ed86208ecb228c3b289350ed129862b3889a9413127424f8420940719c414849838236062a170c48905c222fa4aacc07194e306c64b890d9862297c51948e9840e0adc47447a9913e1ea433048e983ca23a2482c1b5084923fe0d0819d0b3d23a614f82968287025c30a413b8276050c30e48db921a241457f8b0115ee2bac4748ae8911f21641d94753914620b43b1474d913620b41824525812e02642f14395912e10a4011842108620e52171c2e31145145e4c1889a870714941c1450d8a4a236a269c4d30a1902360468aba87070e0c47f44578706321a1f0c3e118523102098c517141204c422b874c8a2b223c504851517791cf64478bb88a3b223c5db43e18ea60f82053cc450a39029605280a68bfb225c2fe889a81af280c45240859126035c04280ba8e0306dc4aa420f8e7a22920f6c7011145037e0f6820f01bd22b61ba8a608c3f187c44e48718cda22b22a9c11910e106460c885530a75218e43188a890d321a445446ed8dda22724ffc2b713fd264e0f18992934b0de44d249a38aca22a42b385571345239636788e494ef158c233895e936f0b540ea896492f3229c0f489788e1722941ed870a8b83079c17389b686b7327c65085c106b5277e1af89de83a30b6c10481c703a106260c4889e931b0ba44c6412f825e226231bc63711391216242889e94eb1584273852109bd29ce2b1847108c6257a2a5c54b15591dc647e87708c7b18f444e4a7181460a52537c82f103129b6427881894d70b9c174841e94d315942f54a6790b20702532c4e70b05298e45486c31096218a530c8a3112e13cc3ec866294bf310c28e4a5d806e008a053c0a7083d231e27584de8b0313cc44d437b83421982171c31b064213d41bd853a85c30b84171841e819f226c2c08582813f226c2fe84f30b02126a04dc09b013e107a04cc0991125033644a80cd118e033a49bc93711b5296e42288a494b330b452bc3e1187e1d4a3e4c7c91941) (q (ReplayFast.packedGroup 6 0x17a22d8cbbf1262246c5e98bd50d6e2f2c35a851d0b62249658488548df71e8c49286fa97031ac45474b53913a214c5a94b258a3a2c925bdcbcb16f5139627c84e513e92dfe0de84f111c12df644a81a30d812dee6078b72827f04fc44e4b79853a0ac414a44d395ba134a1c4c389114d2dde5f08946911301b445b889a8a07140c4444b7591361c9445b806c8cd318043344b7397561acc5d98be1128e0aba269cbbf15d222745d584d296e318ec344487b977e1acc43d4929977e1acc4988bcb17c2251c4a48937125126560f4899496df23c457d4b6d90fa1672529cadd14a5243663e88a3129630744864b6b857613525b4c5711035243649b890c96cf081c1518ad98576022c14a48678c2a07a4048809510cd2a065748ad9113917d603580d08a23217c2fa85e889ef144427b490d921a2a025b2c2d914f6266c41d4b638ce20da2494c92b1251285610e8a1496c311ec25f4a1585762852043c1f7010e23c25afc605130e10d430b4685913e02943424b5d8e7a2f2a46cc15111b12d6e1cc842496b3108427a84de963b1dcc4958b1c942b0f7450a4b35913a0f740a78b3496af155c4e48588965f2c6459748c18fd223025aac14f0b1523862ab89c90b1914661cc85c48a13142428c47e3914a23843f14b4f94a62c9a5a4ca2f09a228b2484c90907692ca6175876e964b2f2c590cbe112550a7e108829f11ad1c26384870495df0874577488d9906324c65485370892142444685188ba712242e940e7945e039c5164aef87b20eca56cc89b15a622dc594488d965614d46518ca50daa31ec4464acd983a30c2565c03110b5243e0ec8334888f21fc2234743856e1d0a170c01700260b8228ac90f0a29207640e85149223243c48846c7903a2442288c6c70a2114263638508928f2bbc4a34ab795de3022495caef180d02360468acc90ab2c9449543e9956e2b2a1f3c3e7114a21541f4889c95872d3c454488f911e22a2360cb21112918c6360863095732b644524a1d957222a23a5c1bb15851c0650e88a68a1706dc0dc850a8ab305bc38041938bfa064a16ac74b0ab1037e16a80de8cbf197c45249818cde26022a9c553113115b62b6874b09fe26224dbc209136d00f601d803c8a372d2428d45ef8bde19a242bc2111569036644a80d910ad2d4e27f8a1a960328bc5168b0101c123d610882a311e926e61be89b8943722742408a1a96873234452897516851cfe39f851a8f6f1edc64f47bd8f7a32825a8cb15164d298610e8ab290cb2c2443248c1918229824aac95717c225445778954969f0f0c10b8ae4969b0f0c1dc4b1d9292306c49b8c3114be323445288a318f6211458e49cd92ae27325a5c8130fd12d26569873e965f297c5974a1f8a6e14d450f471f9466320464b8c93194e328c29b871e95e32f7c57840cd8b76033259fca331501230659f8b08888b28bc516844501c11c7e22485350d8e2304288871f09ed2d1e15888b2968b11ec53b4b438f2631f458e4b418c661aac347491992ee265c21240c592320312269c6b309a5212642485fd0b0d2cfe45b8aea96030014268405980b21a4a573caff160205ce0b98ae6967b22943da86470f45031e0d480c6819301bc0d480c88fc7077c0df81dd0fc518fe64b864312ba320463e88450c7d02d602480b495670aec5594b1388ae325a21dc03b087515662ac8b1296772f1c2d14b3785762cda13cc81d1222134a13acc23184a09d413c88b2954b081c05f80d0855f2efc35982ae84d3081c05f8268881310245524b23919a12ea1abcb231255089664f8357194105a61ec841f044a05a22d1cbdd15e107960f285a2888b11142684b39891a25d259bc06b04bd2cd607f88bc8f6f2c6c650451f89fa1edc27885a70a3d021e4668086946b2f844a48aef126e301c4ab8c1b14692cce2de88949663204c56f4b2f8706295c4184b2d90261fca595c8c10e3d2ca63f9806c963f305c4f8cbdd15e2300a494cc1b125227c2269cc0f15ee272c591892b0a3a2bcc584892f17962c7c5f084d315de2ecc4a382af978e0aba51aca3512a12c9e58f84d28c7f329c29b863e806b01bc01a4b21813a01ac0634b1d92ae28cc4e6c9cd12a12c6e1ae835f084516ce04586148447088c2d94b19980a305c3cd8c2c962713fc463406580ca03322deca09084210dc21345b78b7a16da588c5f311352c3e2108b0788fa29da43dc87910f52c1610e802c8ab715642ad8420960722a41088ab883df226c41c81ee95fb2bfc0ba8b00815f06040578182932b0874152899495f7028c25d4af5913e028c4ed4593843a164a560c1a10311033e44d883909e6033a470c925158118c631888e095cf05d421147198e761cd438c4a1f8892230450f4ac1837e077454d42779846309413d82770e412a962018a8e953722944ba87a30f56191c27e84248887110c2124a93840e124a264c4c90849001e003887a9523181454d4a8f8d4a2454354488991121e6a50fc6c70e3e287a53fc8a5191a324c54748f391e61c7a1dfc3bf078222ca4a9c21d02f120c64188aa489b720c422b84db12a62a4a4f8c83114fe2a42098ca7f13e22b04098445b94fe20c422d44cf9062133a567c83109b5190e4188642855f29fc41882ae8caf2b044f88656950320c44a949519062254243dca7f10f5251e53f89468ee729fc3b9450394fe) (ReplayFast.packedGroup 6 0x30744a7893712ae2fac4a841ed83da10925eecbdd11451ebe302897509fa1eba5d1ca5717371e6c6164b8b913e284435c4b7f8dd2228a484c8a912120eda5a4c107020a1662528c3e707b21aec3d547dd912e264429d41f5914e07d43ee477b914e0e1c172836e8e77229c17487da8ca32abc3f840098fc21cec004450791320e1c328447185720ffa1e7c3cf14a1076e23184710a0d03760ee81db01ba2d2444a47758ef61dd43334b578c0a185a5aac2d905ca229444b8b8f113507f616481fd0ccd2a160468a8908e51c8e13987228a93224c151872c89470264251431f8a420c7a140c5490501219e43388a6846315cc118416782ce2a125a3cb8b112d07960f28898888f111c44b471f8e3e229a583c1df16fd2bbe5ab889a876722a410883b2948319c4147486d899a21b22dac5b5114515d62ba8b9a917b22f445249ff8e9229021c8c2211745075e1c881d6927f27fc44f408f811e226207bc00f01ed11ae235889491b32d54454478195de22a2288c511113d0bbe177814f02051cde454873707651b16454881f127e17aa35bc7811151086610c88d8898f131c44a45e38bc6227a14fc6c90d6d09a63628b0680432d1c134401d83d20a7a00cc01d00320d4a00fc021003e0d4a5d4c8a517521c2a60ac0bf0479304e036887a806b00d444a4b3f914631f459f4c11913e28444ec49f989ce27e2606c8a30e8e20b44d343c587ce0f12605c8a705b625e25ebc2990fe121762f9889a810304d402080808d6b1ad445446bf8ce22fa2150c8f114f50a6e150829b067d163e164873910ba0a52200ca071126285c44a88130cae2aac556854717ae2c020f6c4ef03d90ff62b2882d103d08c644d882d0d7e13ac2c78874845f08bc1188320866f225c44d84f30aba17f443b825b139104461fe84010d1903be08880ef066d302615180570469301e27a831c98031bc411d4041826a010422a4bff8faa225a5fec27104712fde5fb88a897f3228c279882d08092fde53689430fad2fd62b28bf3905a206a04dc89f0912026c4ed4bf1914e0de416c896e97df226c2b2889b09e617cc3a64a6794ce107a46cc05711b12da6454884d16d121b602e886c8b6b13cc4168768881716d4205876a97db22744f28557027d2fae6538c971466297c5c6c79b186108265c6889a838b08240e2823a97d306ec1b44be7879620b4572404580fa186c0228422973714845cd454d91be297c64788a518fa28cc64b88a312ba1b542a64be5913627e62f989f88b3b2294211885b0b392f7e02e84cd0b0527e64fc889a910b221444d4bdd89e61d4a442c5650be6221207dc89d0c0618f201cc895113a01bc0d480fb00712f6e2fe85f31456024c44f4397860a0e5c2124bd9913620e42fb88ec95f32b742e18af913952f5e09e8898817b224c4de80bc97ab228444944e582ce1392069c03b01a52f4e17482e713412f4645281d505ce2ae25e7c22101160a945d14bad994e14dc5d64bc9913a180c3764bc5914e0e1c17288c2978722544ba8a3b086a130a5e0c6250c612dee5df873d16f52ef61108ba311ae07dc4664bbb840e2aca032c89501aa019239fcaeb0e7d031e39c84770e0901a644a8069018d2ee616f82d910350abe60782ae976f12742424bb1914e0b441c3836e975f2eac43d4bad91f623cc2844ba985ca229a154c2a911252906326897c917b0b94518435395562ab444c8a4106a503ee44e80fb11792e9e4d082a3040e0a42475c55f154623ac44e4ba58c9e1ce434f4585913620b42c24ba385760a525d0c099012e17925cfc52f0a5a1a225c7cb8f11452dc63ea8b70973b26444ff4a858c262a125cdc75709bd174e0d185d281a7034c22a4b998282291a5cbc74711492e563f888a49727078c4678638972326841484b8d88ce07ba4e3c5f309e61502465c197138d20ae4c8825a811f06a44654037912600dc5c88b93171a023c38082dd023e1242076c5010fb1023e45488a31056023c44d403797222e4c07681f1114a0b4417488a30c7600da5c9cb9103e20e343ee87db023212425c8c89303e202da5c7c839011d2e3610e81791125062e4de818a9717226c2768541073216225c4c4ed16ad29e627f8a7483cb04042a980d381a604ca047c8a30faa29e201bc38d134202dc0f2850f043e12441548299006e008c04784310d0d2e1e4548565105e1ad20ebc3e503ad131e263891d0981075e0eb8aa0970b228c3ea84e90ea2198a536c8a90ae229b258fc8a5020a23421b9c11b06e50d4e09e8422869b0d4c1a688b294df22a42b28a6e85c3295c58f8c2c81ef03cc07b82e08a3316242a0825b0a3129960f187e48ac315845324b83829e03c2587c591161d0a6608f8298863f137c4c484f5063d05b607d816c96732a243ec492d995e14da2cec0fd11a1166e2cd859d125a22723e4c7c9193d00a6218802894a30f5c4594a3b8f621ecc59c4163913a0f6c0828162824b22741ed8124906b2b745288b268fb31dc451d83e888d7180c23544fb8fb20dc2270c4fb09c11ef60f187da8e3f0e343ee82990fb515366078b1911be295c053871e89171ef464f44479146076c0ef84ef0d461d8214cc119083d0a1e15b82988503153441a8281050e122c22349ff8aca17cc2f1491b8d6227fa460cad315ba230444d46b78eaa21c235ac819128a17aa2f1c5e3123a))) (q (ReplayFast.packedGroup 6 0x2e4248bc917125e22ac5e54aff95a62be2265c5010edd07ae24087390995079e0f381eb0fb129a600780170fb128d61e281ca928307dc0fc87d8921b19c45ab48d58a3a24c45e587731469104e45186350f6a104a45ac8f111411f662448b5112ce294a3d5c89514122d84210476786ae215461e8b1488271d9c451439b8832103420988b486a30e24493413580ae2082087c8a5084618740e7823d021e0cd206bc04101ae04d213dc35107361eaa13ac941114505660ac88988333325c44641598116285c17588fd011a002c04b8b15012222941f282d1070e2f44082845d0702234414c89a1177e2b4c57088db112e32bc461837906ee0c0c1808a891756263417787d90d661b1c66c8af915ba24c41ab8a9902b22a64542800b15a62b8446d808b142e0bac59c8af9012e2c541ab8515114a0b4444c845d177e2f444d08119070e227c04c889b11860de43598931020a0f94468830105de3364544876f131a0c0c1bb8caf15ba2bf4033827b147e1cec146828b18722434575815f08e2141c534851711a905663b781910082057c0cc81ab02b22bac13a8aff187224363598bbf175614745e58be1128e2bcc5848b2717662f1c2d18ab7121a100460287f31825164e45489670b250eee45483d905a60eea586caf716192cee5df86b31675123e454820b091d2ff604b88928887153c2214bdb932227d255fcbab0a3a2afa5e7c3e712312afe63d8bbf0d662f2c4988abe86530b7c1c483290f451bee4ba86fa88db11b4454481f87ce0f7440f43b5825604e2141c5931151058e21a8c24824b22540df843505061a82040c3cb0769014e44e8105008204940b180530101093612686a8967b22943a38b3c870b229c1c281f10fb5286644e8603090228625d6c67b0fb91cde45483db0e6d2e7644d856510e9248e31a84248ed700ec1c484548ecf1dac49187668a8b13cc2a24b1d8376269a55fcbe1163922be55f88af14792d363aa864d0a152b061c4836e94fb2d344544a698076154a509c3c3092d27be36889ae84ff0f0c10583dd077908ce1e3827f046525a644e85711435158604b8892839b158444d41c38386073207cc96905fe27ba079c0f301f127a63ea876086fb226c2f98208869f0d3c1be492793d21f6a487c7b90ec91f9e02d8bfc86fb0df443a42ed8d4e185c487428385da130c14184248f63284c4524741820e23ba387c4f30fb9132657e84c88bf72e7444f45f985a2230a2efcc9712b22eb22c2c9270a7114c616482948a2f225439c846a892f0f642ef446d87b21d021d4c8a702361c021c7c2111075048e09188a683df040432f412391260a8c0918747044213cc41681ef0faa18ec3b687b1071e17f42f985fb0bf2227c44980971566143c14a867103f207dc16485ed12ea0ea444f80970d921b2c393870f1132046c60888eb0cc2068423643a98d0e10b4298888305aa2264608889c871f048c0f787d50e8e20b4279863b0eda0ea41c78898875318ec3ea84690dae25d42178686871f0e3c2798893113e046c04b88eb14f90e3e09187d50e8e20b4279863b0eda1ed436486cb132229a435141ef824608840f482911132224c0488095171e074e46289788247125c44f81230286224a091c4971126048c2af855d113a1ae444c41238c761f5424b889f012e048c00a81f70a1e0aa4343842d1132125c44f811b03dd048e24b889f0c761f5427981d3024622640f78429085a19bc5c586871382227436b887d0b0907be4528387110611045c288f10fc9074e24b863b0faa20b40e9842d0cde1a1c4e086d7113200345c5838f0a2e22720e9c0130442125c44f80970c761f5445286cb105a220c4768b8505a2074c1d4872b0dae0a4424d86710bda22640c3838f03de01245ed89d2875322944418b8505a2125c44f83a9137e22621d4c82d114a125c44186cb11da2e1416881d30faa19c41858899071f00345c58a391139074e31d87d509e61db4006889f071e0ea444c87e7171626fc44e887503a619c429886d716e1125e11084f3105a15942f98ac11126125c36586c91322159456088a509e620b43ea863b1302198c3b689f505a20d1c08388ef1131125e44a808b15662f3c24b82a90ce21f5431d85ed14021db4355839695831b2c36489910be61594110875111da202c44985250c2a1894216898116e222543958ab294d313cc2f9882d0aca0c12386c6151816268231ec8a90e8e29a2264c8b7147a22740018abf084511e607d8ac10c79059623c870d0e0901864bb89970ffe1322027c04f00c20592221c54708860d4a61fc48907791bee37d88a4987b052c529c89b15a6294a1fdc18f07f530ee2af85650361020604080fd0845209e151882697ab06ec1c4836e843707dc10d8bd493af275c4544c3787ce213c39b45eb841617aa61ac8a9042222a4244873293af23b441686c48b3b0fdc4eb4031914a0b441c38a3f112a20f42ce85bb006203021b9c1e906e52b1e0f48ac6983f307c25d4c338ce21fc2617c1bb178930b63ea8bdc9857307c4544935926a1a3a614c0990a1e0a8c4494c2786fe0e2c4594c258d62185a226c77b06de0e242264c21820e18f23a1c1f10e85307e17281f703f212243c04c19991a1de46474a0f8d62283a17ac21117cd064645282d105e902e644980b9017610c40c847118c4a1c425f5cc0312a3) (q (ReplayFast.packedGroup 6 0x181430b8055084a10d444a824b0492000c03f801303f21554215823705a21e5444c83870f1200ec047801303f2155421582d103d219c45ea868b0d1a0aa4378889b14f2108431783ed059a017a047c6a903b2193432787a10842264459b898909be01ac0f983df065a0c8c27a826702660c741bb813880ab01fc00981f90aaa08dc33881f10c0a1e2458481bf0c8e261c3cc889700aa10ac314842114ea226a02ac66b112609cc02b87ce806701fc11b867103e2181430b8433084a261c44b81f10ce2185c21b80050402226401d8033113625ec0d08895013a004c0fc855500aa0a14360405585760a52019c437112a02740f082030402004c0fc855505a222641c3803b03d219c45608bd506ea0ddc345868d05521bc444d85f30a7a13740d082950fde00cc03e82b30582050421188b300aa08ca03fc23705a219c40f8860511320e1c30b803b11e2154c0d0807f040210dc1018895011e068c44e889f112e0c3c26e85f3113501fe33881f1046e0b443028617007601fc2af889b1592159c2ae8261113d01fe11b822f0ce207c40f4889903ee0a6444b82d117aa24e43cc86050c2e00ec4788553034211043ca87891612057434885ed11260aa4212866b00fe097436986df08a2206c210821d14c200b444a80f505de18da03fc1f1045e24e40f486050ce22c240ae8237113207dc14c889705a22f542f684250cd61a44449868d15122b041bb83870c2e00ec4788101026604a4657879903ca154c22087950f1207e4139807f171607a40f886050ce22c24212866b04e6308c54c8a850016140459c8ae311b620dc3b782a90c2e00ec2a981a1088208dc3c488990d662efc5d581a9033a2c0c44a8401162a2b4c46086c715f2215459389310a3a2ecc3b98bc7025a168c4958c0312963074618831b0c4e08843678c390dd2303c52f886d07ca1e341c18c7d14ae28cc6408acf19b2053c4b0431b913617cc139840d05521084504848509ba217c29685490e6211bc18d889b0be601745ef89ef0f4e1054391431b840e1ba203fc1a1113a16642d0853f00e2108431382150dea034415c82b1113622cc19f85ad00fd0c3e2af857115910986541889c82bf157c3028a0d06161094499866b0da611442b4878080ff0f1c03f415d846e08bc33881f103d222640fb8299112e0b445608377070e181430b803b11e20404099812917aa1e642a981a103ca11043ca878903f21bc40ae8681049218244498425054618a41038421113614fc0d4819d03562e2c58188950be6282418d848509ba0b1c3fb852d0b05057611b82d103e219c40f4889903ee0a641178ac106ee0e1c3028617007623c4080813302522f543cc85530342079422087950b0207a433881f1113207dc14c823705a208bc5ea86050d160aa44e086f1112e2b041bb83870c2e00ec4788101026604a42a981a103ca11043ca878902ba07a433881f1113207dc14c823705a208bc5ea86050d160aa44e086f115820ddc1c38617007623c4080813302521e640f2855308821e543c4815f04c2108431786db07da000c12582cd040e017a0afc3770342081c2cc815f0356263405f830f0479057644e81a9033a06ac5818895086a1b6c2108a09090a081c18d86d1058e1fdc07a80bf131a08f40ae83c7090e03422c0c89f1506010c44e85990db60984210453f834222741308598890f0ac4523431b859a305202fc89700be133442d853909ea0c6a166c3cb07861ada130c07108fe11ec44a82bb035e2a92117c67103e207a43028617007623c42a981a111320e1c0fb829903ca110411b82d10f2a261c3548b5f152209240ec864d0c9e1e8444a889f0842023c0d782bb113a15bc2cc8071056a0b341e5822f0eba1d7c346422f845e06ec5d8422f93821a5434682a90de2081c1308971047a0f4c191826b148e08ba166c67103e2181430b803b0aa62a4444f86a90f42193c32681d9046e1e5407a82cc846f19c40f8860511321e2430b803b03ee07e44518581090e19c40f881e90c0a1e2458485810eca228c30b82130a7e10cc0f08425130e1bcc31a86470cd61b7c13982368a7f19c40f886050c2e1e242c08908890f23c453582990aa614fc01d855317aa121c21282490496010c44f8897099a14e229fc98715220924125889f112e1f542c2853e8f3b181430b843303c2261c5ea89d28f2b1e543ce86a88de724d43794909885607a44518899007619c44848435123622543608b7d0352227c44e88970faa17b42b6878e9213228c21284870faa225a11bc3cb046e012444d868f905a242211bc239046e0aa4378868e96a318d433582728b03228c2c08896859b19c40f88b5f112a0aec3028617130e10cc44c83870f1200ec220898d011e154c210855f03422a442cc889f00e20b3435b821d07b2097a58dc8a309d224843c7c62f08411e263c787890d512c263c187790d512b5e63d8c81159d26de0fb89b69317228c275898a82c3225c0b781610faa10b43ee405391322274452838700a52b2e45486c314dd177e51985de94a325d44bf8a508aef15dc4af46fb95f20d5a1a2c5f3112d0cf637d88a483ff00ec0ff8666818322541a183450b760aec06089bb159506c64b381b083ab0e1c53581d506791fb645184df09ea0c7442d8b1b0fd9043656b88a280a72264452870b0c420434029492f8546) (ReplayFast.packedGroup 6 0xa8c11a409d80ae224a03ec07d086a225410c889280fb07a4338807f112d018e33881e913fe1d1c114842b0c0a018c0f08249084225d4366889d14a20544423898b1135018e4e087d5112d01163028063008901a64258bf480c707a40f8801303f21554338861704921bcc21a88950552027415d8294808b24e40f486050ce210942418635008a1b8c5008896808b07a43028939084a120c1398635002607e42aa88a90e8e19c444b80438faa2804154889300ae135c374840a804310ac00981f1195e0e24019867103d22a1400588990c0a185c01d86b3177e2eac0fb81f9113e2c5c4e7811b18222274574806917f615540218425000a011421b8063142e0bac59c8ae311b62bdc36389cb12620d5c3b9851d17962f84495807d164e2ecc5e385a3180630744a78b8d113600844ba897f011e22a466c884d0aba20b4366881b187219e40754021913607c433886050c2e00ec019838900d2010c2128005008a004c0fc8555113207dc44f89cf1822227408d8939114630d4426811502aa0b64560837506ee224c44c811b0712015c1518135004201c43bb8478822b07c433881e90c0a185c01d8033071201a46578bfb00861094002804503f207dc44f8c7d0d662efc5d58b171132004c4e78c1100c6285c03e8b2717662f1c2d18c03113a0bac59c8ae9150a2b8c57b89cb06ae14745e58be11256002c46d86c712621dcc3c98c8d19b230e44a840eb94be026e6078383117220c2047c97f084a226c04784130faa225a047c1e90c0a24e4212848304e619c416c83c315822f5418a8a55055208f203fc7d513a501f61758b3914a5018e44c81f703f2227c4e78c11113a046c01d809b097a12dc0d1889b115211544268c20808b004c0fc8555113207dc44f89cf1822227408d889515ea026c0d18049009622a422a80450fd6279c426810700c60a141078b7e80872264009889f139e046c01d8435008622540c0804b0576279a034c67103e207a444c81f703f2004c44f89cf1822227408d86050c2e00ec0348249086a010c4e0889503022f5404d889b0abe012c16f88a913ce21344178285177a206a034c67103e2226444f811b0026273c1c486050c2e00ec212800500d210dc44a889315ea068c025807d0b761faa034c033112e1c8444c81f703f2004c44f89cf18222ba444e8b17085607c43ef87e115322a1400581e90d662efc5d5867104c61c9c39485af121614043638ad3167224c45708add15f2294c1ab8b270a3a2ecc5e3812d0b46251c55b894b00d22a243b74069913a1f8439387290fbe226c4f28ad30b5e30e421286330e422ba465789390c0a01a444d889d195e1f843da87bb18fa152c49b8813150221ec6028c1d1862297c5a18cdb053e15a421084e7146d01a633585c50e3620dc36986df0dc2303c419891f1026156c4ff805f98fa24a2019c67103e207a444c86050c2e00ec58487890f2a08dc168807f002600cc047807f085619c40f886050f12185c075805f112a00cc03f842b0ce207c40f486050f122c2430b8799127201a42198897022a0aa4449821f15b10456500862d084229d444d40eb930e1aa4219864d0f42108444b8a751135023e44f89cf02362a0c44e808f0f321f843ef893915822f544e0889703c2092413184251266226c335815f09421b7c3708848811f2264302861700762d7c0f98b7c80d31094319866b0b8a1c7410f82bb0be9017e019807f085619c40f886050f122c2430b843516be10dc21287e10fbe24e4319866b112e109438d871703d219c413185f10da61b7c3708871039a1082019c03300be159c44d405f846e0b44019855f159201fc0098899113e273c08d88ea806701fc00981f90aaa08dc168867103e2181444c83871612185c01d80eb00fe004c0fc8555046e19c40f886051132185c01d803300be225c30287891612185c21a8b5f086e10943cc893902520574151889280bf225404e82bb00d100ce03f801303f2155411b82d10ce207c40f488990c0a185c01d889d0066273c08d8055086e10cc10181e10f3a22544c381a315822f543b587ef0d161a34193889705521bc444d82950be60acc16082e30a7a0f1c5cc4033913a01fc00981f90aaa08dc168867103e218143ca8617006601541b0889703c6017c3cc811503e219c40f4823705a201fc00981f90aaa00cc44e805506c2226444b81e300be24e43cc86050f2a1e2458486170076023c50d809d002607e42aa842b05a219c415d86c10342066c0d785990dfe0b340d4829b052906a618f842112fa142c190408f885601ac24782bb01a22aa4047832506462cda08ac8950c06166425784cd09b903ae44f89cf023603ac21a8b5f084a24e4560837506ee045402b8892822b008415188928043226408d86e904e619ac3788235078e0a54123824104860ae40108139032e186a075c899113e046c00989cf03f2155416883870ce207c430b803b112a068c57a86610092012c07587eb13ce045414282c10dd20dbc0318a4704fa01120aec42b0dd209cc3358629084229d444d412980ae224a047c2730c0a04a444b80030492092c04789890fd9023e210808f063a18bc3ea868c825310945a8866b063a18a45ac408f912e13d4588854280bf10ac30287890d522d7c0ec864d0c9e1e8444a8b3708420c8c4c48c0709bd015644b867103e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d54153811d02ae03e208ec8a51132046c08e88d0830b188c44d411d93560cfa088c44b1132061c1c089bc81f313fc54e88988197041c27f8899113a06742cb405380be08844498053158e229a029c897002e088440a881100be1b2c36489911126226c31181231146099c36b805d012e03e44538b550ce22904065805314f202c444c4053864a014c44e40cb8d7605543498821113a094454f405f802e225c40786cb0d92227c065889500be12ec1c884a70ce20aa407cc6cb0d92225c4c88811102a226c13386230be611a436e89b905dd032e2fd889a816322941ec88a712de1fc407c829880bf022c4494017914e220c44b8815101e1b2c3648625085a017c44980171131017e44f89910b7a2254449808b0576265414d8b711146227c4c888a71136017c2f988a50bd20f640d089bb00622262054c72f04c1005e11088a711061b2c31280b101522de45aa8201112e10b4214880710222054364811b002e06340c7889b0246228c06581f70912112c613836f115a291c46583cf08e1032e453811b16f2050c450807312de26b428782b9148e0e240fe82a908960764344815502a60c8a00bc8a70236050c1008205015210b431284290196005400b821b03ee2dbc23282c90fe201cc4b789ad112a1ea40c2899f114a283444d81a102222462065c4890ba62ccc0c340b1912e10b44538429100e205449e86cb0d92088444c811b1126050c04b80b1012e229c08d8991023a227444d8a39019617f429981870cc227040aa81530342181447889971729032e06586d70dba0d82065c89b0b0e160c43e852f138102c6213803b086e225415d8ab315f6032c0fb80b10ba50d865008b9f11a5017e44f805f13f90d5651784d914590cb663e894b126e278459f43279226225a18fc1f115790c764cd8a4c861f194c14c889884c3222439f424d83d2174201cc89300720154453408f8d5619aa02fc8930072229c02ac21d02f100e64538899049a225410e8893123a127424f803901320984090830f14121894326829f09aa29ec48d80550642266c17980ff0639015612688951126026430a8bab04c2176c58a8a1705d623f40468b3915c60c3c504829f09aa29ec5698af906ae147456e889b093a189448d82c90f362fec00588db0d8e226409085d51532087461c849f0c26281c48e8039113a2ba44bb8061132e1ffc48c88b700aa185c22c8caf095219e45178c0f0a26023c02f430f84c2148444b426181320c3c192830f049a22544498099043a247424e803914121894326829f09aa29ec164891b11361594193805704c2015c151821d07460544604823900c2265c3ff89190de209cc18f426193322084030899712ee09540108260864f0264126889511261854504829f09aa29ec44d856503f21274312891b05921934000830f020e002444c821d123a127c01c82a10532216418e8153029e144403089970ffe24643ef877717aa185c314866b0d2212bc2068bec864b224c22084ff113a0c82191c6f114cd0c8610e8a7b1336018a18fc7770cd50c7644d85650c4a22fc27a831b07ba0e7c121806112ee23245ea8ac10626303218dc89b0aca18940048613108e0ef445183cb082e1d943e98bd50f6a1ecc54785ef072d0c3e12688951126026444c849d093e184c48e8039061e282431284d514f60c6c2b2889a86370b2444d821d0636266c18e811900c50c760fc864d043a0f744cd8999108e018c42c88a312c618bc27a87530376113218dc9970b321ffc2578616861f093444d8895093a127c3098623112d0bbe3028a00839309b40e442e3984e0b0e523836e85830aec26a41af991a323c60c87830d51066e0cd81af148d0ace1c583fe85371cac530889284fb0a8c5dd424d81320aec26a889280b30a7c21040399126212c42683e701320164126821d00722262130c847114509364538059112a213444e83b1029e054415d88b480b3093402c8521112d016612688090fea251413088a7013206ec10e884d113a20243fa84411132225c3ea88a305b225bc44d899b11e217cc273805884c309f412681b9114e087424e83e705b2098441d427d9136228c46384eb0efa1da2133c9f911350986426889d1136200c0a585fb112d09364538099043a1274426889d100e0f9c504862513fe2d944514039912a0aec01c423783420674242423382362262029c899033a052c08d8052845f0adc26a421f981e1e3210cc21d092d083e0dd83790d21080e5fd888717350796163865c83c31d2431883f910e106fe126869e8353226c23480ce82bf22742ab860312ed057664f8ca10f9a0d542218896825b22a410e87ac82530f9c1ec881a822b0e1c2fc40eb915215740918868813b005c0078013115221642c9407f8b462bc4455887880fb22a43688bf680c707dc47889a100ae1a4a022c8531561010e15482c311250086022802103e219c43028617013a011401081f1006619c40f486050c2e01f4031867103d21d1c11489390c0a092421284830c6a09cc021889680fb01f444e807f0ce207c430b89ff085610cc210856d112d01fe03f8896813b20543fe8747045224e40f48671013a225c3ea8115131213a43bb87650eda224c1e186f10c7603aa08ac7470856181408a81e10492220c210842512ea18a42418b51008504563ea860500fe1a34219878e81d7) (q (ReplayFast.packedGroup 6 0x1f5420b4323976a21aa18bcc8114fe287a0f6c8031012178a057c087113a226405781ed037e224a142c66d184907b61c482f30232053c078836f17aa13d418b81170c5e1ff413a41bf800226841904145913e046c34240af8cda193431786b1151e1a9444a8249003a2ffc3464087822e0fe405780871236000427f89a11125021e0578117102a203c44c8001037e22541c7808709ca227c052814509f605541508892810f226408b880f015e06fc44a838f010e08841fc83ed0ffa005c42687550c9a07b41c48975109a1d54326828509fa1d14617876d09de225a142c605084a2d4444b816f036e280419182a90fca1ba4142889289ff13544494145822e0fe40df88950002203c3fe881511320e3c272868509fe227c052884d112e13a427d814489ff2134030889a89d30ebc24481f90ca5139644a8475109a00e4301825111260cbc4d083210b3d0e3e08d83ad112d0a1602b88f083db1ebc54741bf8576215c44940af815e045c110880f0592224c55a89b5112a0eb444b40af913204641798087022e0fe41f6864d015e1ac40df86a717aa0a12057c0af071e045c05781ed112d0e3e44a885711250a16124868c83db088440783ad136a224a057c8990232045c40a87fd101e213415d82b1057222542728897075a054c27d80af113204640b7811705762254272880f075a054c179801704420fe43fe87550c9a06dc274828517de25d40f6832315820c441c7831509fd02be4ec80af028a045c40783ad02a6226408c82f302de08841fc87fd0eaa19340db897503da0c8c560837701f113fe121823c83db1f544268a8f0d562a6c14781ec89f70684301818089d329ec44944e58442203c44b828b057622541d6849511250eb644f80390bc1021e08b822107da22643aa81e9010e0bcc08c8be9075a225a043c001010e224a1d6cbf117ba226a1d3c47500f60942132c89b105a1d3443a86ef084908b60008b22810f07a41528b90808f0bcc00083ad074e0ebc04388cd057623c4023829504ca08b226fc3cb0d1d13661c38aa089af18bc47244d393421852267c1211131133664f87cb194113166078b18897b22a436787d689772ddc24b8432896f02444c744a796522cb2228cb2108a2125e4558bc6890f168c4328a2888ff0ea444c442d829629121f4c8a711e21fc2192c32507d22a6426543b795a60edc44d43ff83b21a9a1dbcaa707fe22dc5758b2c865707a445342cb879620b41db41ed83da228a15aca890401097e22b863f099d08ce5448348827b108c09e8326830b081c0744169913a226c56988b709a5028e3ea8a048143226409c89dc80e3229c3a38071014230ac44f40a18e92226c05087471152087405182df0f02157c1ec82b500f2225a050c97f112e1f540c2407180e225fc119889f085a226a038c747115201c444e83db0466227c05182df05960ad410e889700f31eb444d83cb09e62892038c7471152028c03882df090e25fc215847f08f622541ec84bb05761e0410e80a102d2097c03c832b0e75121e119889f113610b644b84f30be60582119c2df137e2262111c9c7112d06c61cf85c28147121c3a382df0146227c4538c2b04661f6a051c0a3112a229c3a388a90f221e2c108889b01f6162c4cd8897114e0b7c3a3878b0f22028c44a889b1152084407d84f3143a2f9c24387db09f6226408f81b104ea1bc411140a38e8e22a405184bb0116224a051c8a70e8e22a416f81f703f2028c4b3873681471e44051889f0f16166c44e88a70e8e22a444d85a90b4e00cc16488571125028e45387470146307c4544185885a0612243c8a7070e226223ccaf3124911be1f383db04c111965e08420816b013405a420184020fa454c8b2882cf240c0b3418387220e7c46d8157030511561c8839f11b6170c0c1445197c624aa226cbe3156d10ce5f1894688532f8455b44278e7a245a20ac73d1799102e28e891688032c2c42a43ff96162c9a1feca8515c10f1e5428ae280172a14005408d811a2b821cfc08d15c50e46046800a86c3195c3f443498cae1fca19fc65715bd0c96280877085d7140447e420185d61dc20eac7d50401018e1038062802b00540ea41b1836222a2191cb1b0ec904960de812485df06e438842e38ae6139206dc1f101b5045608a88a6853b0ff4454428f8416284a133cc2d114509865fa88a884a3131444a421b8b7e22a20ffc38903fd081623d856f12bd07f61c481fc822f19b44ff40f7822e03da100c4f312ea18ec41c876c83331d1c5b44185912e17cc38740c9857603220b3c8db02cd060e1ab881c82cf1bec40e415b85d623f20abc89d15d222dc586411d95fa00642a788ae8223155c0cf852109ce059a065c08d00162b8c46d405f903e0f945cb405388ae066200bc05f002e025c44940179132017c11080cb051e225c45381f903ee122400b8b8505b20a54029811b030e02bc0c0815b034a03e411080cb052a0a7444940f9914e112c17140cb80a6005c44b80cb1132078c45382b90562017c22082211136048c44988a301f2055415040f9914e0b644d581830896063c17140cb85720ac4029805f002e225c4088221114e03e40aa889b0246188c44988a3020e1aec06582d9022103e64088897002e06141108811112e005c02f8053114e1104478829105720ac408386bb0692226c09188931146) (ReplayFast.packedGroup 6 0x151c25343ed914e25ec0a243cf9152212c54b432f865e1632064c0c91129026e5d98c31178e297c2d1809a875b22a43a383ac877b1db431a862f05a62f6a1dbc6350ed90eb633c8068856f0adc1d64061913a213403043ad83e219ca143c2a3134207c4143438f96960eda1b5c8a3134e104c5e782ca869f323445286bd13be255203fc07f18050ca644e8853132d04be01d8107025d0c761c4838d0d5102f657580bc86372a2419f4319836211541ab88d486030ca41b542d3869e0c14212417388f604fa0b6c26d0c3a05cc0b6429d8c8a19aa142c5a30899079e55d8b5d03ce2eaa08ecaa7023a0eda0bacaeb02ea227212acbb304a909fe21b8b0e817b2cc405e425d8496092429c4255882a1142116c8a30faa2fbc606422b8e1a229a0bacad3138a05d210cc8a706f2219a0e6c9b7053106fe279882d0faa2c1c4e981dd11c106de4cd827e83372b4c56e418595d62bcc44e8925080204745698b2c82eb0edc08e8aa682df2fec5f54145914e0b94383410391520f6417287ac81ef13c43b2408391521d1c14e4067913a019c0ba804f010503a666d803919b1038e4ba876c819b087414b40bd95e60eda058c50d0bbd023e01c86b480eb2294169883c80a7055c56a8af880970f0c5724047943625a42af8ac4808727a4451400d8be626040e6842080030f0c54c800b001e22941728899070e28fc1ec883d043a011c33686b317561b546478bbf000208642af8075002e18b44498a0701c202c4006801302aa012c0a8804d113e2c5444d8ad3019a2274574882f116e0ff44858b0d18721b1c1ab893115762ddc65780bd112e2a2413b8a39064a18143ec8a0117660a6c0218bc7142e168c1a4842900da252c5d78c05183a30c452f838312ae023c5df864b0c82303c262844314ae140c029408f8c4e15643538805101a10d42f0854d084a12bc3844075801e01d44498897114a0b9444c8387147e087415180e90432000404788a50432226400080e300061bc445282190abe0b9444c8387147e0f6441e821d0cda00040fc831d0912226c44e889f0be6040c025804d01ee0bfc52484d481ef2ec426780cd127e180c0f687f9101a203c01780bd028a189a071cbd7001a004c026898e811f1f3c024810317ad01d60078075011e226413988a50432087400080e3053201243e7889281c70004139821d114a0b943bd82ff11de040407180490f9e224a047c273043a23244494075914a08641728899070e28fc1ec821d000203dc138826f04d618744498c09054608d404780010c5e18a403a8896811f225c5eb81f911e21224080889f0cbe22f4436834703b2023c03a40b182de0a6c44a8001053218b400b88a50432157c1c383d9043a19b417280b101c62ec444d8897063a054c08081bb141a20bc44e889f0cbe22f451c80bd0be60d1c0ec84250c0a1b6c313866b101a09742f1852d17c905be0008299114a08642af821d0cda0b9405880e31762226c44b831d02a606ec506882f113a227c51c80bd0c1105163208424819b225415d80cc8207229444c838705ca0a6447881010ef60bfc32f4075843a0a8c11a805d1132302414c889b0006229410c855f070e0f641728bd703f20c744788489113a040403a889f1392035c18c885d0b0e06840cd88b10fea167c437889481ef0874464889281eb1f3c44940e391e22f5a05ec8a505ca0e1c44b889b09da17cc5ce85a70732227419383db163e133c4c9836f03f2266c17e8301020610e2057c1bb1761011e4f98898806b0264148400f808e00d445182d911321934000866d04220f0c44b80af151e27cc007811b09d20ef40a2800f113200d445180f7053e084416c83c30002046c33680470c9a02bc54784e9077a2b041bb837517aa27cc3aa856111260a8c07a86f10a161a34306843105720ac40c2844b017a038c1e740f5853e03d44644145814a05140b783ed14020aa4449829504aa04d20b7c29f0422228c1e18b4d1812224a07ac2431369003e449864d006a228c16c80470cda0a7c44b8899015e2a3c0b7800f036e18a4378889f0fc21f7c1e1821100020a8c42e8235113601742b2822b0ff2217c2c380f5037e22744e489e5086a1cd4142422b801e00041d6889d12ce09fa0dfc00f12ce03c20dbc7550002189c40783ad113a259c13f416f91460a7c1e1821105b21d543268001028a224c0488c090a16203c1d6832111390516478830e815f0844023803511460b6444c80010d621aac44d80af023610b435586b1113a21342ae89190342180c4498097031217fc0aa82a0815f227c0a280af001e07e44978892828b159435586b107860ef41f3827f113a180c48c40af8912259c44d889f02be1094043c55f0912259c44f889d0c06293a023c047112a0b044494047912a022c4494035815e2254043889d113200040db81b90422189426b8a1507ba0aec59a88cd045a0a5401a899b008e08ac21c40af810e227405782f3037e224a057c145007218bc0578087113a22643aa864d02de06dc0dc866d0c4e203c403881504420f7444d865506360f74423814f037e224a18dc38f03762f54617896f0f46266c3ad831a871f19b4043889d0c5e19343aa86270ffa22643b184f511262e0c0df41458cda225c0008899010e22740a282f3113e052c07884f50c5e1d54326816f036e06e431387fd04fe))) (q (ReplayFast.packedGroup 6 0x229444e88b705d604c41cf808107222ba448584a7122a10dc21a8893004e01340f0827e809b084444982a30abe227430188a510a62464240813f06522d4c327815f12ea1ffc31a848316a21bdc08b8a09084226bc02e857b0afe08e4374876107421afc05a4027914a057c21a8975113a2bfc28a89151872180c65788a70abe00ec607821d004e22940af8435086e157c44b81d506fa25fa013cbfb05461e6c0438cdb015225d4453855f0c2a07a4013804d112e21642f984f312de2fa408740a989e22afc1f383a5073a265c48c87ff0c8e2d4405440e592f6104a067c39b0ed902d65ea8b5e8153232418a88c316c60c72043c8a5075e20b43a3884d15362b0458e831509ca225a024c89d116e281c17584ef02620e7c0408aff07222ba448584a70a2a245421a8bbf0c0632bc453855f1126021c24080a902fe0464267811f12f62abc58a8099095212c41268a2f142e0c6c5d58b4f0d66102c55d8b770092057c37c803314f501265df8bab17662f1c55d86b30b461134449889709e617cc3ea853b08620c9c2af889d0c0617a45178a89162a120461c88b715d2281c024889d10721f5427985f309020e1c172860307b2234c5778589053a1f3420888ef06762d24129885114821282024cbfb05460a8460180b5009230745c68ad3129e297c1a4838300da2ebc1018a5709b6336c1d1884f101e0cdc11c871313d502a6277889d010e120448a8603114e02042af87f10152057c37c803281532efc0a28bab114e281c17584ef153204c404087f112822ecc5e3889d116e129c0f386b30b4611341cf8aff07222ba44858515084e12ec0678bfb180630744a78b8d1872297c1c188930546323c0fb81f909122c54569877b010e0b9421a8caf14c2285c05481bb086e10d444e86030abe20b40d3884f020e00bc4778303080220344768bb7112d02a666d848f09b631ec52b816f0406057434e8baf01ba2a2405440cf810213bc44e84350fe205143bd81bb0ce220e42af88970be6033a043c89d116e281c17584ef02620e7c0408aff07222ba448584a70a2a10d45df8c390c0632bc453855f1126303c043817f099e25ec58a88970132127425784a9096218545178a1706362eac5a786b308162aec5d98b77178e168c2268c1b129e237c52f838301ca057c038803903aa137a072cbbf178e1acc2d1844d181e306c4a788df1872297c1c188970be608741728437086a180c2af80e5112e13cc41c81ed03521a7415740e589be0a8c43684d5105a0e8c47684e5047207ec1cb408787b2303c45382e5113a22dc17584ef02620e7c0408aff07222ba448584a70a2a245421a8bbf187232bc3f881450ef607e40fb894103ce2eac5d984270d6612ec5e385a3089a306c4a788df14be0e0c072815f00e225d40198087025a1d2c26f40e5977e05145d588a705d613bc54c813101021fc44a08bb3178e227445b84a703ce1acc2d1844d073e2bfc1c88ae91216145421384bb181e306c4a788df1872297c1c181f703f2122458a8ad30ce21dec10e8435195e157c4498c8f01ca323c1ec82e5086a227441c863b021a336c096831118f605cc0b440e5843e137c1518a570746298422b8a17192e257412588930fce0e1c1728a3f03922a241a980e4849731ec6408c93195214dc2248509165614d4651869d17de225a0fdc309149107b63ea82e511da07b433180a316920c020b9c69d1472225a086c2e5086e10d444e810d17de225a086c8390376005c5a288ed021a0004181889708422a2c477410d821a26cc125842082632a24192410f8556082c1bc81fb02e625c4464805d0212272443e864716a103963cd820b07b2323c3598bab17f62efc503889309962cb40368baf11020f8426d888d19b604c41d18a2f145a0394087433d8d321a6c19e44f1995e229c66d87a5157d13be449889501160b02274c55f043a0aec14d8a4111a61a42132cb3d04c913961d1886d046912ae38b866a855f336c64782af18f6123a1aac89d0c0628bc1aa84ab17d9137e66d821f14ae115c418848f15ad129e1cf8aff0ecd01ee64f8ca10f921a743e5807a88a328642ce410f8fce043a180c34711dd092e315842483671f8c4e486030aae057c09f833d08f606ca00fc01f16010926180896e826f092c12481368103229c040441592fe075213fc89d0aae2d4c13f43b38be61f5427983fc86d717cc3ea854482e70f2c13a81cb060a248a040c0810422105445288970be61f54279825d02c20f7452283b28103224c1518211082a22945dd8895086e10d444b889d0c06155c2b680810c5e18d421089c902e502060af89750faa13cc040882d0e8e1db2040cac506d6010c16f808087670b2c44b87d509e608b413a83b30c5e0b7c2b1839686d722740af85570c060daa14ec63b0396234c57785c5053910e6302866a819f28e406781cb0dce182220ac28f0422137c453856705ca224c01d8781082a229c172878107b2084426f8567112e0e5c2f987d509e62fbc4428071101a1d3c3a8825d02c2072c21284210c6a10ac16287610caa1f341f4810111a1105644e80c91506225c1cb85f3101a1d3c3a885e314122e4a1cbc8970be61f54279825d0eca10141cb4413813223d2200c2cf13090ff63b28405072d0cae1958b9087db229c1f681450abe155c2b28aaf0b1622721fcc8971512) (q (ReplayFast.packedGroup 6 0x46c2f985e31016048c151886d09e6238c110882d0c0604fc2b68ba10f9e0b44306811704822a8431787b90ed9026e07d8c7b0eca099c18c867b0cea06ba010c09b0aca133c08d88970be608841518ad9112a178c400880b09e60c9c13d81190c0615b44bd811718521934478812717de0082093c8a5109a099204dcaeb03620d5c04d40fb8546225c43688e311ee0b441b88bef10ea0e6401940e3912e1f542b284cf023617cc110812305462b6444a85e310162004436813709e620b444e8603027e25ec5d0802f0f9e12bc6148295048609042cf80fb06ca2724083863501c628c2054c101004e22a444988a7015201a4064812682671f5445280a30cc60d1c1688b1e8193229426788970be604dc01d80c9086e05ca093c0270152040445388a90aca224c44e884f04c21d3c3a88117112a022c16041178c0628244bd40a9804e040461c88a7099e225c2f9813715120c94279811b162a047c08c8caf115220b466c82eb112600ec607849102f22efc0998893004e229c08084cf112e17cc09b84f3115220b42b2816f086e02a40b9874704c21dfc3cf81170eca27d421581cc8153224c01388a70202046408f849102f222a441684cf112e17cc0b78a99086e2efc6078c39140e0bac5448325073e13cc08d8b15195e159466c889d15d2060c0ab860301520d5c4bd8ba1093a12a4258861511da28bc50b8bab067e1f54359840b15762d3c5bb8bb3178e168c2268c1b129e237c52f838309b6295c10f84c50cc6028c5d782d1068e2dd409388ee826722943a380a904c2227457581b108aa03241ab84371532132c3ea86b3026614ec4988bfb0f361dcc4a4817f1756026e55d819b16422bcc60d811d013505fe115868304cd05ce1f2889709e617cc267882d0aca2f4414c842b11da0ecc5f788750faa0c9c1688399163e10941a383b6824f049c555416f912a022c160412d85f20bdc604406991521d1c03441019126229c080820702f104064498027112e229c54484f30be600ec04180c9115220b42b28bbf086a10dc080812d114a05163a387d5110a2fbc1638975077904b6091886d054608842f980c90aca18e408781450e9e202c3a88a09119d040644980c9114e2a6426584f3115220b42b28cd9025a22a44538565020204cc431412d82de1d1c0548261109604b460782eb064a06c45758747112621b4103879b05462fec61c8caf07220e7c46d84f3105a08640cd8a23021e1ba45d5818515e609b43ea86b31222102c55d83530ee62c844a48c1b18622b4c5f78a5f165a25d41c188310eda295c31a821f147a121a096c7d5022e3034096876482df21b410382a309e603244168565114a0f9431c8387021e06ac3df87d5028a0b7c3a7875111da2c7c4618a0903b60b3c3b086f112e20ed411d4145905a15941d941338e8e13cc4168565053e0754051812d94e61df45ed410189e620b42b288a507ca1f5431d80f517ba1d845c282df0e9e23b45048b1f03b60b3a07ac8a517620b441818b1e81df091c37440eb90da300413340b591521b444eb40ad94460642041c893016a009c4548897114e020c21b8435140e0bac5448325073e055c279889d0c060e4457488b71216159466c889301d6009c4548897114e020c21b84350be62a2444e8603105a1594449803b070e033c056822102460a8c436810f027e0b7c3a7880b0ea223b43ed8a09058e19c42f381bf013e025c51540ad940e0bac1c88ae9113a22dc4858325073e055c44988a9114e0e1c0678bab12222efc35989310faa30e46578a9909e620b42b28cd90152323c08682a3040e21b45dd8a17021e31ec07a82df0e9e1d4447687db141210ac0ed88f10d3a0404077813311de02b416780e10ec20cfc31a8af3084a110c4928bc90e4a04b207ac8a9105a15941d940eb914a057c3a3884d0102081c075856d001224644ba8c39195e2a6c42f8bfb075a191c1c486970fbe0a8c3cd886d1776303c1aa8a17067e2bcc492851501ea08640f48a95149503d655f8b5101e904fe44b882d0aca0eca096c86516f5043e47b8bb0821b229c4168565168a18ec476826702520b445d8830311de0cd408381d90cb20bbc21040cf86ce2f4c30a40b5840e05e445340a9833222a2043c92510ca2dea041c893112a022c160407d9152159403e89d6810322a44268082804f0204013814f02a213bc453855f086a01244528087099e047c44b88590faa17cc2798223042e2f9c43a8305073225d421286350ec21db43a38ac2810f0204013814f114e224c04383ab05e2266c4974087807602042778027086a10dc48a8049114a053c0a888a70abe224c04388970be613cc3ea899b05ea08443ed887504ea0c143788635084a19fc218867b0cea0c740ec8a67012a008a043c087114e224c44b899b16060a8c108896f10da23da043c8a50abe225c026c8390be613cc1be83050829012627784350102009c0a7815111ce229c2af810505ca0e1c02484cf023e0a6444b85f309e61ec403887d50446085c5f3830510ea25d41cc876d0c6a1092024c0270102053c0a883e8804f229c449895309de227430188a70102157c4498435086e0124452815f12ea009c08c84cf023e25ec16a8897013212742578a0909e609344bf813f0df2193419e81b30b4a272430286350faa29543ef87e1019e120a013c4ef0092) (ReplayFast.packedGroup 6 0x20b410388a105922f0c04189a5124209241f587aa801f224c4538015113a229400e88970092081c3cd8c0f17f605e45df815f0aca180c52786bd162a2eac45b8ae90322285c0ad839112161b1c49887731292003c66c8c39195e01540ad8ad3011901560ab835715762c8460d8c3114be0e0c4188a570f1a2cec5d98b4f056a2b4c56e400f914e005444e88a5003a225c024879b17f62eac65785f302be15943018a4f0d7a213464688b715d2224c58a8c0f0072178426e886110be1fe4406880f1872064402a800b0546285c5df800f1216056c4c886c708f6081449882b504a215ac2cf857b0ee60e7c569894902ae2b741ab8b4f15762ecc59d878d025e029c52b838308ae325c4ae807104160f0c511897113be1bc465385370892142459585351946324c6408c7d0faa0162038c8a314761d9202cca3b0ed9012608880a91302016200ec8951126064200ac897003a123c45184f3114e22a410581030796012446c83d911260c844d08011914604140088bd1002a01c44874049914e22a444980490162012444e801d1152224c45386030c2a02641f640b1932a2252024c8a9043a2eac44e8557116e2ba445388a9003a225c2f98893162a303c08183cb15a6240c48586c700922fec3cd848f114631ec27981cb060a1af461c895303222efc50b893102b61dcc046894902ae24dc1ab8abb1642306c6188a5f195e137c59d8bb3169e0ad456e4049962a2eac44e88b715d222a400e83d9114e0b94569890312161b1c08183cb08da155c44b85f319b6224c01b80e31176012400e848e8093228c63d8b8f09e61f5431d8049191e21d451b80430b560bac04680b1195e30e4092808b09d1049650b81250ce2264c12d8a890d3a08040b441258c761f54302830b0bda109416784090f8e0bb420e887e81632efc5d582eb011a055c1ab8abb0c761f5444e88b715d2240c48586c70d7a24c46078895053604c43438add085e32bc61c8b4f0d3a2dca03cc8a7006e18141ec829b0576022c4508a4103ee0c2c13180af086a0a644bd8b3709660ffa00ec8971152224c45380b1027e228c00e83dd024a082c15581e9013a0cac45082f112d6268c03c824100ba0712092c897027e2e3c452401d82de04fc45180b1114a225c2f988a91126229c44e85570c0615b410589530c2a00740f48099012a0244450897b09ba216416481010a46194c3d587490c9a04940d9416f914e02c44548893132a225209fc0b1114e22a416c89788163229444b88a91126229c058816f11462e3c27987d504160274151808506420254048828b10b2268c5f3827517be1bc409f823a82df22a405883dd114e05ba058cbab19b6224c58a8c0f113a2ba445b8a8908e60e4448586c701622fec3cd81ad195e06fc058879b181e2fec58a8bab113a22dc5748a8908e60e4448586c7035a1acc5df89310ee6252444988a9114e082c65782d902de29f461c8191142e08042538abb1642306c6188a5f0706137c0de8b3a837f30e40c88abf142e0d5c100839f02ad06b645488a712a6224a08bc8a70aae180c2b6811702021eaa058c893112e229445488a7113a00dc5c782d9043a32bc61c8b15175622dc5748a8908e60e4448586c70d662efc4988cdb181e1e6c0c8816f14fa285c10084a715762ddc4a481bf1152229c44b88a5171e05bc1eb889305b2064450b821d0b722ba4058867112de0dd41bb80e715a6281c11940b19756225c4538037177e2a2423988a9113a22dc4528b8f05b2155c0d6860314fa224c0c88a170402129c55d816f07ce265c3ff8caf162a2ba41c8890b0d8e1acc498898102be17cc05884dd15322ca45698b2d155a14a429589c0837f01b45d781af037b2ecc5348941010a2e9c1278964835f303c59d812f165d02c604c8c39115222945c782d91756323466d8a7d185213544a0891b176601344808c7d016106b64498895032106a65d98b3a834f22a44cd8906833318144e0419181160b020c2c03b0c7105fe569883482df22a410587a481631acc59d8c0f16ee10a40978c1b14be2534058413f8482299a09ec9671489034645187d50a42148c20b40a186f20452037c20705760e1c08281ad00de0284068413b87c60aca097cc0f11be04bc60d4137981e25243cd412f8852125c2264127857629c2071c5f3037a077c5c44007977e1acc00340d9843a08845c340d5914a0b5c0f740c3842a17aa054c6cb168901ae03580d88043297c51986430f1a2412002c893004e22a42b28101015208844538119099e046c44b85f30246008400285e31016026c44980bb848e021204dc2a310da1f3c075408589aa024445a40058152009c45480210d9e1b444498101114e225c151886d099e17cc09b84f3023208842b288950116235c55a81f70faa0584193853b087602d44fa8431145610f421f886101760214252861101aa030c251812f12f604ec09e85d7000a0cda010c893004e22a40548101114e225c09182a318720bac1c88a89064a0e7c46d8bfb099e17cc09b84f302362c5408c82210aca3364607879b02f22b645df8895122a178c54c880b195e132c3ea86b30a7605fc5d586c712621dcc4a480e30192008442284cf112e17cc27987d50a761acc193811b195e15942f1880b177e048c3cd8bfb15120c9458a8221105a0bac449809b07ca225c3ea8565099e)))) (q (q (ReplayFast.packedGroup 6 0x2e9c4b281c704822322050c893114e023e1038178809b0744103870102320a1a003c897000e31f43ea84f3002a229401c8981053e17cc2b2820910560132003c8a7112600544528039112e00dc03c8981053e20bc2b28007093a1764504861309c201ee50484e7093a02642f9820705461354501891b001a0c143738262800f2a243cd8c0f112e229c01b86b3177e2c5400a8039114a01244498191142e056c54c82b508aa24c45d581b106ae2aec5bb894918722bac6578b2900f6225c00a856500722a6444988a7001e229401b8191142e2ca461c879b181e1acc5df8b150092056c15a845512622eac0d8835715762ddc4a489370546081c14f8aeb171e20bc6578c8d002e2d541e18a45036e2b4c0ba814f114225bc53d8bb313420ae4158837706ea2cec4b281c3038e05c4097824114be08fc519805d00b602ac64b800d06a6281c516895d08c2001c28189df1632329c52b831680f733640ba8bbf17562aec4528b8f191a2ecc5bd81af193e32845d7835d06be1f143e18b010886281c28d4079853e2e3c41785f30aca24fc06c85fb093a1b2c53b846708c2121425c84b5095a2f940da86050c2e14b4293867108a6299445084250c8e07f2030cc8d18f630e43cd8bfb040e05e45df86b312621dcc4a4893712ae2eac59883d106ae016460d8c3114be28cc64b8ca70a6e11242848b2b0a6a328c6498c8114ae1e3459d8bb315a60e3a02ac099045d00e644a889301160aec26a401d81160aec26a400f9126229c0078387003a17042698119019d007601c8cd9112e005400e889300c221b4279882d113a015445382a3040e2b643cd8bfb001e0e1c60787d500e2218442f8179130201ec02a8897003a005444e85f3040e224c453800f05460184436817913021f54279882d0c060e1c2b282d1136e043c47b8119024225ec1b88085134214ec24e80050ce20b2451588ed17de072c19b86050c6a01e4353407b80f6026424e84d511da105c04d87690cb2044413882430482041c1998bef141501ee58a889d116e2ba450b815b0722242c5d586c7177e1acc4988773129217cc61c8c7b126e1f54279882d195e180c2f280d108f60ad4128839f02ae0d5c02c8c1b1862297c519807b105a057c3a38a3b0ed101ee64789cd0f921334246807a80f3100c3b6407189e620b42f0893f093a078c06888f7022900e600a856500aa227430188a7001e225c00e88930be60a8c103806110da01c4401802f101a217c17284f3105a2b641c389810faa026c136827100f2229c00782e5002a225c00e889300c221b444e8055040e0a8c3018565021e0a3c08c897b09ca021401c81fa80f31d4c20287690c5e26c4505842510ea000c2d2842301fa197c38c811680e3178449f849d093e078c2fd88ed021e18bc1334061914e007444982a3040e2b6450b815b187232bc3cd8bfb001e2c5460788a318fa0b445448201073e060c0ab835712f205e45d580590816306c3b9894d186224dc52f8a3300f2007400a889d112e01541038893114e01c40bc800f11460b4440683d90002018404c8a0909aa110453a82a100ae01d454f40619146005400e889d112e17cc02a82071126229c038817900020f0c4078803001e0b444bc89b70546180c1c385650bca25ec4c887bd118602bc619842b08f618dc2b581f9083e08d437882ff0bda018406a407999b22b3c6408a570f1a2cec5d98b4f15a62b7203ac2410f9d01863cc806080e32c5400a889d112e0154453801d11260a8c1038ad9142e056c00788a3151208041cf815706ae060c63e8c39195e1e6c5fd8c0f0bc224fc04c849d03c626440cd822f014200045a78059175633642138c1b17661dcc4a68c31167624dc010405997562efc3598b2480ab225444982a3040e2b6200ec8970be6229c0078387113a005444980550c06007430a80cf02422e8200ec015113a01540548897114e20bc00785650092260400e84f302461f54476810d0146198c0948121068e0b444778335020e076417789f4803b01c402a8897114e00dc4c08015113a012400e80a9105e003c2b2880d05ca005c02c84f30faa0434051866302420d1c000874113e9016600a856500aa2274301801d100600bc44b85f3043a229c00782e507b220340248c8f006e26043598bab10be218461c8caf01522efc1c388b715d2224c58a8c0f114631f436a8001147e01d4544842101c211cc2738a7515320e44503810709f22a7c48581310cbe1ffc13b807903b21b1c1cf8347142e24c40ab833f06ae2d3c55d8ad30b122ecc5bb82330b562cec4a4806d025e24dc5d78a5f12ae2c645198a57192e2234281883300b2110a038ccd9114e005444e8055112e01246478037175630e4657800f116e2ba44498b15114631f436a8a8908e60e4448586c70322285c100839f02d1016631984aa803b005444e889700aa30e465780a9114e00dc5df882f001e22dc574856511262c542f0893f0bf62a6404c849f03c61b2400582eb0c2a25cc047890b1756323c09886b30cda04341cf88a318fa1b540008a8919b21b9453784cb04f20f9c4218b31107a007202ac893112a064200ecaab155a152c22185290aa221fc5a0400f913a00542b28893114e2294426801d0c06057c44b85f30222003c30a85b303d2026404a8091174217844bd81d30a46218442f85791146) (q (ReplayFast.packedGroup 6 0xfa027c8a3054603aa01ec00f112609f444a82a3040e225c2f988a700422f4400a845d007a228c41684f3009e046409089a1127e14c4430885f1406032402a8b9c809f225c00a802b112600f4451886d18f6003c010845d177e229c00383e5163e09f450b815b0722225465782a3040e1e6c5fd8c8f070e2c5460788c306ce1f6c0dd8bab0ce21acc01c8c3915a62fbc04688db0d8e24c43b98949126e0ad457c835700b2306c6188a5f146600fc4068cd9009e273202ac5b70725013e650869d0eb217b201fc8a309e620b4103809b0eca09c4505403d8042003c453800707ca2c7c543889300560a8c1038bd102b200f414c805700ea0a5201ec2a3040e2ec417f82fd1192090414a4039927e078c45184f3105a17cc08283e50aca01c4068849d046e035c1388067173900ae44b800f114e008400383e5002a20bc01582df05a2228c27981328057005444b802b09e6008400788a7000e0f9441785f302c22f64099402b914e003c0108bd10056228c449811f112e001c1f2803712f204141c38339147e038436a8c7d1512323c54c86b3177e2c545d5847307222b4c04688db0d8e24c461c8caf032204f450b8cd904022ca457c8add06ae2dec08e8a0706c100ae4538893001e001c01083e5163e228c0ac8105070e0d041c0811506ee0bfc17e8a87040e0a8c26a8b79048225b411f805b01ad00a60d584708043005444b80210faa13cc2f98747105a003c00385651126229c10380290056046409080850a82096c16480fb076500ae4538893002a003c0038021112e00a4151820710da00e401585f309e605843a3882d021e099c3b2862f0efe1e0c3c287790cb2108401e8c33170208b201ec261058e2212014c4f30e8e20b45c78123014601840144039914e224c047402b9126225404582bb09a900a63bf82608043001c0078893162a229c60788a318fa0b4401c8c39195e25e45448bab08e600845fd80a70f36013413e8207054633645698bbf142e288c04686b304020d4c0b38af915ba24c41ab877300b2252460d89371862297c5198acf1902295c3c68b3b17660e3c54c8b288043229c00a8021000e228c1688979112e31f414f8055009220bc61c85f3001e1594449806119b200a400a8007114e228c4db8207112e0a7c02a8981105e1594449811902420a645d3808508560b243098421001a13842348032805302bc01485d9168e01ea014c00f000e229c44983870fca19c41688979015e00dc4c08015105e17cc2b280290342179429089911106119c2fb8461036a14b40cc402984fa285c5448a9916521e6c60782d112f21acc5df8b1508e6080422a893117560e7c2e1835715762ddc4a4893705462bac6578039020a0f941c381150c72141c3f2804106ee07e4573803d007e2b4c0ba802b032a2ecc0148b3b025e297c5198acf1902295c58c8baf00da2cb455683530282016c0278193016501864db82a3040e0b440db828f029e2e4202ac893112a09f2010c8a3114e00841bc88970be6001c1688387002a159444981e906da24fc2928b6b112900865d580610f362fec44b85f3114e003c00388a300720b4463e8387002a15944498b15181e081c1518a2306a601e42f18caf03c62a2408a8a9908e603b41bb800b073e01bc46d8a170d8e2ca459883d106ae102c3b98949187224dc0538cd90042015402c8c1b1862297c51986431902295c3c68b3b17662b4c1c7402197561e6c5fd8105162a303c2f08237017a010412a8bb310b6306c0eb8c311676008203cc2a3040e2b6444a4061912e229c01b8893002a01e444a808b0576135201cc2d107ca073c1a184d8800f005444988a7114a001c44b8615054a07a404a809103a6228c4748207052e0b2400288a30e8e099c33e86770c2d001e00380ab040e00544528747112e224c04d826d007209cc058844504fa285c0ad839104e20d4c4228caf17562c544538c0f15320ad41e388db0d8e0184003879b181e2fec05086b3177e2c545d5800f112609f450b815b0722225c00a803915320ad41e388db0d8e24c43b989490156081c4528747013609b413980b1088a09c41a98caf114e30e40538cd915a62b7457c835700b2306c6188a5f070620c452b878d16762ecc1c78a07089d01860308a07089d02c632386ab090502ae0508007195e22944498b15114631f405580e91872064450382070546285c5698a2315321e6c6078bfb0d662efc5d5890305d6023446d86c712621dcc4a48937191a229415a8add15f20d5c02c8c1b1862297c5198831139a295c4ef87b70f1a037400c8b3b089e02c2055c0150072002c63e88a301421acc4528009177e001c3cd8bfb195e2eac646800f11262c544538c0f040e0a8c13e8a23142e056c15a83c711b61b1c49887731292033442f8c39014e24dc66c8ad315ba2be41ab8059183602ac45b860308b6327c650848b13be1f041d340ab98622bac18c8a5f15e6327c650883106ba1f0c52b84c901561e32066c0070f36303c5fd80a10d662efc58a8bab112e005401c800b001e224c13e8a1702b60ad41e388db0d8e24c43b98949114631f46578c8d114a229c2f08aeb0b860d5c02c8c1b1862143461c8a5f014e336418c825f193e328452b835d0f861e342648b3b02fe2eca058c38f176502ae55381a8814f0a8c10382d9078629140db814f019a) (ReplayFast.packedGroup 6 0x64444e88950c06001c24087390aae001428b85d90b8e127c028884f1792135c01787ab0c9213ac1f7832680a3064400388950e72229445482e504220142032c2151152213c030c8ed04c1014644e8603112e13cc2f98557000e015402f8051005d017e44b87d509e617cc00380270c06192412d80410bb207aa02ac89d146a2862028c3c50609013e358825d0d4d012e44b842f1385010644b842f133900a661b802f14321922010c89d15d222dc23c40119146123a007c8a90422012a003c8a7000e003c0088021112e224c04b82d1114613cc2f982e51152159441682e705d20b7c13387d50c7618bc43684d50546081c04d82c905762e9c122898111e2183c215805102f6264420b89f5113a0ecc5ce8a2b046216541f7836a804322544498190802300442b288a5001e0b7c00388970042228c4168207112612544da867112360eca010c00f000e229c16d82dd1126008402888f1174d00864538007112600fc00782dd05b6158444b80110aca229408d889d109a00a45d3819109aa081c151867106c623c444a82c90572058c02b86030092246437486ab027209140108135007605f430d40218a1e14c4010402997fa0ada008c00f000e229c45482f305e2004444e889301260c82008c8a7000e046c00788a9114a0b64451810105e20bcc16f8029043a029444984950642064426a8671112a0b240af8010804319c430b4011914a185c0b1801102aa0a82008c8a3114a1814008851f05960f9c13d4011914625d407b8604801f225c0208021114e224c0038055113a15942f984f3105a21d4027810507ca067404b800f0236036c26a82c9002226fc0c2867103f20e4c50886ab0d6205aa02ac021112e17cc2798161000e224c04b87d5008220b42b2800f054621b402a85db04b614ec515849b07fa0b144764055804200140208893112e21b415185f309e6058400380970faa20b4007819109aa22541648603097e130c23d80d1082e23b405c81b905c62fe4268404f800e224c04b8021112e1f54020882d0aca13cc2f9800f114e2294002874704ea2e3c5fc85b50c5e081c06d809b02c2013c44e819d09aa2fbc442887507660b2412282430d46000c48d877502da177429081e50299013e08884210322135444a82c91412180c5b04041914e001c44980970c2a001c4538041185626fa020c8971756001c44988a9043a106c44e88b715d2336c00788a7181e22945c78bfb0f36036c569890312162a24239808d02ae24441928add15e6249461c8caf157d00a65fe8742801f008445380070236003c21688a90aca20b40148021000e229c007842d115220b42b2847f11261584430885f0b96135410382a30592225c50184f3000a015443a402980be03d40108007114e003c21688a90e8e20b42b288930ac218f406184d50052275444b89810ce217cc279891b0289003e44e88930322225445380070546081c00788a50776008408d889710da260408781230219003e44e85571126001c2b08021114e046c0418041109a013c0c884d5040e225416489d50c0619c4527800e809f224c0038561045d01064538007112615844548a7d02a60554150403186ea0dfc1b74029912a0642010c8a7000e0084452802903f226fa014c8a7000e228c0188021114a2f4444983e5163e0d040828381070e00a40ce85611422260c4de82b109a9008645380071146158444980310236067423f80210aca014426a827d040e00fc44b82c90572225424a85f31302002433881f903ee23c448d8a11088203fc07880f3130613d40c6804f00ba0104417829f0bee1082027c6190f4e0e4c0b5876b03be07745af4041840e209c3e7804106fe02fa01fc37707920ab41fd4031914e001c027803117f615846078893114622944db8207092a07e401e8cd915d2227445b82c1142e056c1c8890b070e00ac5d582b718721e6c6578a8904022b4c1cf8add15f22bcc48889250b6200fa027c0310f362fec44e88b715d200842b280071146158463e88a70236303c4498c39045e2a4c16084d5040e0a8c5df8bab112a285c16482b90562288c24a860302be056c33881f703f232bc527839103e600cc4858ac115120ddc1ba832503360e7c5798157124a24442058abb0ee6252449b834f19b212242258014807b12241474031913a22dc57480071146158463e88a7187200f466c8897006e2efc449861517561acc018889d112e224c0108049112a0642018c8a5191e0e1c36a8a3f006232bc54484730722242c0c88a1704020e7c0ab89111262281c56980e315ba2c045798233010d00fe3b98059065900c6451811b114a0e1c2b0889503460aec060806501aa00c41e983df022a26fc1bb837500d623c201ec8a7000e008441785651146158408d8743043a000444b88930c2a2de401e88a7000e228c2b08021112e224c30a821d16f220bc2b2811b0092225457d8ad9053619c40fb81f901c628e415382630912174c506844b031a309c1b7403d914a0f6461980af01c628e4185860505520a6c4e0850f052a225421881f703f20ae40548489187e00341e089fb031a03e2015c37906e5008645488a3000e229c449821d092a07dc0fc8c34802b232c0c5400f8ffe185a003c8a71126003c0158007007a2f4c26a82d105be225c00a8207004204141f28387009e090419988a317de))) (q (q (ReplayFast.packedGroup 6 0x229c45282d112f2015442f8861000e00a4033806b00d1024e22b8958811f28cc4ac408b94663262043c3911215002e005890a810b3364445408399b223ea040ccd911e501f666d888a80f7336c479400d801a226a026c04d114d01e647c80ba80eb0b640db4013802612da037c1ab027501ae45282d102b22ae412984d480d309a439c86c30aca225c2f9889d1792213c30184810ffe25a4017859f0b5627b421a842f0502114c24687d113820d2c3124067912a022c160406388e62b4c0464029800a228c45388a5070e00a408280668053001c00288a30052018c2b288a7114a0e1c44e884f0c0612045a480678546081c0564063912a022c1604029800a00a202ac00500232294008402b85a20e1c015404f8cf229b2021ca3904c500e610e8257052900a64528010804b283c2284005800a229a007c8950902131a002c007001e001401282d905a222a4452856514c500960078005004a001c454856514c60b7c014806f112d009600782e5114a00145c78896800b001c012800503e200e400782f105e608441438004807301a411080b6800b0094151800f000e00e400282d905b60b7403489a104420a42002c039112e0094007827d000e001444a89810faa13cc32782df004e010c17882f3042224ba021c8a9075a16d43bb85748073003c0fc8039118a084c02a4039804a003c13e8029000e001444b87d5112a1ce427986710be60b7c30b803905e6266c0314039915201a413384d70da22eb2012c2a3001e0b7c13e8895000e22941c382e505d20b445e98567115220b4362802503e2263c149811f0592297454a889708620d1427982670a760014317804313210096003827d112a1ce400788a505ca22a416f8567105a1b1442f886117a60b4417482e7005204141c388970be613cc13387d513021d943178635004a225c3ea84f30be620b4478842b0fba03444fa842f05a50096497898f042a047c012846f0d6e210400280390cea14ec02187dc807300e431788970faa13cc2f986b10cfa16dc33d858d0fba1bac23189d2808717642e68a8c8073225439c8071107e0764381840f0666131c2468ada804f1ce4333400f84fa22540148007112e17cc2798161001e20e413480370e72009c4bf864f0146119453a80050eee199a013c00704d2225c2f984f302c2009c4528387000e09a441c88970be613cc0b08ba900720c1c1a38303014623b40278ae4807322941c3862103b2001c44b80370e7218ec13488390be613cc0b087d50ec623b40028667007219440354039914a019c021858a804f22a4476806e801f225c2f984f302c21f5413e88950052001c1518039004e003c416874710da01d401480a7004d01d61d68069033e06e4290862304421f7400288f712de19c40f88ba50eee1e5c3b6867b00e1013e5578bb08087266c1a840278072225c2f984f302c2001c03c8039112e17cc27981610faa09f444a8029000e0bd401382750c5e18d42b18875060a010c33881f10e72058c03a86168087010c1a88927071a013a03cc8a9075a01a43a38441044202ec04d404f974a1ce4327893b0d41010e193825b16b500e60148039001e081c003889710da229415187cf021e046405d4039914a0e1c15188970be613cc0b0827d0faa22540148043115221b40278895008622942b3867103e2081c454800709ae225439c88a5070e225c03c899108fa127400284bf0b9a173c01c4079800e225439c882d112e13cc2f9800500f211dc26382fb065d01e644b85f30faa13cc29d825b000e1ce44168649088e19ec1c9404f8f7a1f6c12d8172808722942b38387112e1f5427985f305ea21d41828079114a0e1c31081d905ea225c27985f30ace0c1443a87d5000e19c40f88739009e010c002807500e101e63de832704b60e64491804280eb192433d867e808722941c384f305ea1c2c4e8804280e31ce4353406f914a001c36184f3107211bc0994067912e1f542f984f304b622941c3862103b220e45d4863b000e30ec1828b470a32019c167843880d7266c10884f3107222941ed858b17b204ca033c25b060a2d1c21240618c2e1dac3544055825a2312028c8a9109e2b2a014c051113a001c01481f100aa22543018061113a00a402a806711290186452800500d6020202ac2a3063d00a61518051113a155c003802910a6020401382110b1e064444a851702be286404c890d14f500a6028889d000e064444a805503222294014405580fa10dc24f851680530b9400388950e7222743018481070e01442ab88970be613cc02f867103f207dc3ea8061093a0014260804100aa26442f484890051018600380050a2d015610888950e72227430185570c961a9c43e80550212290c302405f8be6155c3de852514f5014644e8191112a180c003805110a60a8c02f81f1000a01ac034806104420afc14b405f8546001c44e805110a6155c0c8889514322d4c0af8739040e001428b8099093e280c02f83ac80d70a8c1088a7b052e026415f4065913a214c19483f70065014644e88a500a2019444a80678c0607c41c38557000e019c301855705ca03941c240679152213c416806112f61f6c5e982df080e206a030c8a90132127424f840700c101960f8808b057a19ca028c89d0322225400380510cde019c33882a30132127453d80651405019e002851680a3) (ReplayFast.packedGroup 6 0x2c5c5d586c7177e24c45fd8773195e30e44da8097054607e45698a8900c608040ab8add06ae2d3c003803904b2183c447402391461f546064021914e0b6407c40198002229c44f815302aa006200ec001114e050c44f4019812e0a8200ac5a9123d004e1ba8a470562042a006ca8908e5002e45283d9000a000444f8097043a229c08d8b7900120b944d58bc50fe222740dd8671185607e40fb855d187e12241e5812b030e060427d81a5005a03e400b88111146099c2da809f054626d4378834d00ba292411d4009913e052c35c400796ba2ecc09b8bc7126e168c4ab812f00290016000889f112a02240d188a70bfe276c0aa8b6e8003225c0098007001209a400088a7000a228c327800b003215944c08613053e0f3c557800c8033002c10e88a8801b26041138229114e1ce42f98269161e264422085c911e226843f2807303fe0e52005c001000e229c004801304d2002c00288a30032159442586c3105e2604309829f079e2c3c220800d00ba0a8c166807900ea00745c840198002001c4538009006e193c2f9801304d2002c00288a311520b644f98ae5050602740d38151114225bc12981bb061a07045338b91061e268414c872b004e00ec00c8022803b071c11f40198862196c4c883948013002400288a30099002644b800700261ce4000864f114e002c00288a31606212c15180090eaa1d5c50489810cf200742104009800e0014453800b002600244518b030546081c24a80190da21b3c2fd87f7052e091c04d4019840e001c00088a7001600144518b03109615941518013059a275401a8297012202541298247118a259437488c9130224bc02e8b4d0882006200ec47d040e009200cc9ef0841002600380130e72000432788a7001600144518b0310960a8c0fb89810042026414689a1088219e4004861308fa0092004c8a7001600144518b03000e004c4c081f700422684220867901fe07e404888c505320a34000801d0ce21ce40b185f30012193c425856505460064166806f04e609ac13780c70e0a11f42108459169a109411a84ed00ba1864038831d01a60b0a012c7050ad609cc3744021800e001445188a70002002c00984d5003b260458182a3051200743aa87570c26282433c847d0049007614489811606091c00cc84b05461ba402e805711e2110433c82cd11922d34210847d0aed004e44a801c801722742ab88a7000a228c0098603001607c4380811f023225ec04c898e8017225c0008007113a214c2ab801314322d4c240815f000a228c005801904d200a439c88a705b227cc4b78625141a26040104029809222a200cc00b000e004c39c8001113a057c429855714322d4c2408603114e001445182a3040e0a5c4ea803511ae024404a897b08d62314329843716be189400c8679004b15ac077401984ae1e92005c00700261ce4000889d116e2ba4005815f10a6155c50c86bd14362d4c2408603195e229c61c80050ce200cc646898116be058c3c389190e2a1e4c00c80218b2227b200cc6710e72193c24088a30546081c00c8679008a11641398a090042108200ccbfb05d607a45d581f903ee2efc63e88a311522b1461a8b150d8e2a2449883250ee6129c4a080591766252c59d8018804315ac3744019926e300c4ab8acd002b01f452f850902ee01ea009c895032100460408508801f32040454003977e1acc4984001800a228c45288a700020b4406f88a703e207d4009871e8003229c00288a3000e003c0008003114e22942b382a3000a228c44b85f3070e0b44003889d00a20f0c4f9821107e6163c00886030902017c50c8981005e19c40fb81f9002a225c29081e30b22045450689ec802b00f42f1401196ce2252000c0051146229c0038001001f22941688ab902b2094c26a4001914a229c2b38007113a00642408011109e180c5a4859f005e0014451804717921ce400182a3112e17cc16889810ffe003c15180051146225c453838705a20f0c108800100be07dc0fc80210236158401f8c3f136a12245d8803107aa0f3400a81130dd208f402b83130c0e0a82007c029001e227430180071792213c3ff8481169200bc39c88970be6229c1c382d10082046c4df81a3015e19c4012876b13ba012c32440418be6208c01084b10c9619b4038400f809e046c2b089bf015e00c4338802500aa1ce421a8041001d0156324876b02fa069401f811b114a0b4410388ef16f20d0400a404f914e229400384810e72213c44b893f004214840f1864b0d9e19b425e83f509322ec43828819041e14141f88419081a1b7c396402989ce15f402740218be6208c24e85fa80332d9c44a4011800a0042001c8a7114a0014451800700aa218442f800300d6001c00288a3114e0b444bc806903222252001c0051146229c003806b000e019c01480190006001445188a7114a0b444bc80550ace2a2444b8387195e31f444e8bc90c06213c2408715005e2d242128ae908e6227445b80870902213c5fd86b317562efc452856705461b546478c3915a602340ab891112621dcc0c88a1704022b740108af300b2252c49b89570142081c39c88a505a200043fc880f07b227ac198827304a61ba414a805d013227bc00640a1810a14240408537194e083452f8acd18062cec5d98865165a2a64594409b8dd20174006406783222252014c0051146)) (q (ReplayFast.packedGroup 6 0x143c15882b904ae094c50181f703f22e2c57489c515322a9c5148285002e31ec00582df101600b40d08661002a063c0c6849b06b61b9c00e400b80022c5c00c8a1702b62a2410080cb0d8e0e7c57c8357081600945df88b7114e0a8c04b850f03ee07e45c58ae9138a2a9c5148abb050a00e461c811b001a000c26a825704a6005c63d8937040e225c00288a911d6323c5ee80130de22fec0058023140e089400d8010801f095c129867103ee07e4362802917160b7c37e80b5066210dc0838b6d0d4d0026607822f0f36143c5df86b30ce207dc0fc8abb00762e2c57489c5154e28a4142803d005e2fec52f863b14720e0c02385ed140e296434e8c17001200dc63d8baf007e0b44018806d001e0d2200ecbfb0045005e45388a5070e0b4408a83030675000e45183a9177e229c00688a500562eac0008b170032285c0ad8a8904020e7c08d83870fca07dc0fc8b8b00a60d5c55d889d116e032c0018ae90d6619c444b81150daa31f400288a9012e23ac61c8c8f112a2b4c4e28aa714520a1401c8023126e2fec004882f1472283452f802f109e120439c86c313da1bb44fb837a802b225c04b811b11d619842fe887713ee1d3400b400f947e2294070800f039e2372008ca17056a27145538c7b11462254544801100da012400e8a5f008e00240108a2702ba2c0422f4011942e2a2459483f9003d003e45280e115a2039a006c8a70236000400682a3012e1ae4003814911e2143a006c005115200cc0068097114e08bc5df81431756000458b8019142e056c569808d02ae0d5c55d86b3113a22dc574800511520ad44e28aa714520a140178c0f0f36021c3638931007630e452f8383002a0044417882d0fee2fec63e800e8023005445380970286006444a82a30a1e19c426a891b113a001445480270aba00445fd86d90086225a019c8a3105a00445fd8b8f112d003e170800e8023003404b88a7045e2efc0a18bab00022c5c00c8a1702b62254151850f09aa2b4c046815706ae2aec359889d116e2ba400288a9004e213416482b5138a2a9c5148285005e303c3cd80870d8e24c401d8c3914be0e0c2ae811b13e200f460b8c8d14b200cc00885a908ea31f443988ff0cc10056453803f001a025c1178bbf02862eac0008b170032285c0ad88950546143c33884d515a602340ab835715761acc44e88b715d200144548027109a0b2415a89c5154e28a4142802f181e1e6c04386c7126200ec61c8a5f07060ae41038b790aba046c01a8bfb105e21a45dc8c7d005a06843308897031a28e41ac8033002900d63cd8c0f11522274426855d004e229c4f8803d182e323452c80330022187c63e8791006900566468008801b025c453820709260a8c4538097113a006444a8481004a1ce43278207052219c44da8bbf00022c5c50b804d02ae0d5c0ad82b5030630e400288a9109a157445b802715d2046c5d5840b0d662aec0b1804b17f62b4c02c89c5154e28a4022889d000a22a4013884d0c9e1ce41518481040e0a443388163048e012c45381f903ee157402086e900ae005420f8829104a1fec3fb8441001a2bb421b87e10c92185c33483f6802b1ce40b180051152157402e8057083e110433c84370c92005444b40418e720a8c3278207052219c40b188a703f207dc00288a90aba000412386e900ba015c462841f005a0684300860b09f6198403b85fd00c21aac35686af008101164518c7b105a21140118c8d006601942d481a110e61982020c4e31121009604b8005080e0ea44d488a305be010200fca17112a2cb400f823280330a8c00c4017912e1f54332842f14a9003e00b800f191a1b5401240419152213c01a4023807224dc4f88023001308340478008807b1e6c6078285005e297c1c189f1007900460078010807b305c52c8046804b024c004c041008a0022008c0470022323436a8024802f2c4c4ad803d002e13da008c0930021011e589895b007a142400bc0810082011c00b8a20802300f40208010802f005c63e404d856a0f1a025c6c302ca27b2024c32300fd00e63cd8038808f32a44964045994e020a020cca7125900f6657808480772ddc4a440398866252a01bc5a3180900c601888a6800714540014035915215745f940299152213c2ae8028805f303c3cd89e2805322a440b89431031009e44e855d109a03145274025908a228a011c01d14bd005e00b8c7a8043221c5d1401d8f362b3200cc207024d005e36a8a5a802722a44278a96801b22a442786790435002e02d8271047500260408508800f227c0a38aa2800b225c45389530002227c453811b001600145c782d9000e06240d2819700122d8c0068377043a03e2004c001113e229c08d8007031206840058005171e0b64004889d0026157400b8b048027000444f88a70236001c0c48197034a002c0028b8f05b200c41dc83bf001b025c10e8b78800f229c000889f02a6055400383b111e21252003c001114e227c0aa8153001600145c782d9023623c43f2836907160b6444f811b012e08744d585b900250016000889f041612543388019000e002c0028001113e229c08d81890342002444e855d12ee065c0d2820b136a025c48d82b1030e063c0108022800f002c10580190002227c4538733114621142368c8d18f6046c0c481a3142e0074359800d00122ba444e88b7010e) (ReplayFast.packedGroup 3 0x44d88991126000c000889e80072264453811b00020a8c04b8007114e00140f48002800f227435c8007029223c42874005812e0a8c28740039756000458b8019142e056c544820101961b1c1cf8003112e1f5445b8005115220b404b88a7023623ac1518c39001a22941c38c8f15a62be41ab840b00122b4c00288a9000620b40008097114e046c47582a3001a22941c38019112a009442784810e721354287800f00022c5c00c8a1702b62a24100839f15f20d5c5d58025177e2aec35980051152032c363840b0006225c3ea84f3116e20b404b88a7023623ac1518c39001a323c45284d5040e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400a00000004000100000000400000008a000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400a00000004000100000000400000008a000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400a00000004000100000000400000008a000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 85, 87, 91, 122, 156, 174, 205, 207, 218, 234] 0x4000400a00000004000100000000400000008a000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb212422809) (leaf 0x129822)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb0d5a2b2)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11a62d26e)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1a224447889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x103e00260)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd0d9a244)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13766727e)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x5a034)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf85e925a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x11e80c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12964b276)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xea1cc32863)) (.fork (leaf 0x1b22644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x134838)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12681c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x141e7c4f6)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12b8a6)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb8d6a236)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12263d272)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2d44c895) (leaf 0x154878))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x109e0c416)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd7da8248)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13be704de)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x14620c11803)) (.fork (leaf 0x11718d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfedf625e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x120810)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13165b27a)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da394568a5)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x114621440)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xe35bf37c)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1448d8)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3545a875)) (.fork (leaf 0xfe1ec3986b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12a8a4)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb4d62234)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11e635270)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xda19416825)) (.fork (leaf 0x16625c49883) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x107607262)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd45a1246)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2744888d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfbdf025c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11f80e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12d653278)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b62744d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11161b434)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0xe05b9370)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x144e82502)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023e478881)) (.fork (leaf 0x19226444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf3de0258)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbdd742e6)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x125e44274)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x185703604))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x10ce12266)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xdbdb024a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x13f677282)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x13a2340e80d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1308b0)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x121892)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13466127c)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee39c6b8c7)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11762726c)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xe65c5250)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x149e8c288)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021e434859) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea5cd252)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb2d5e2ba)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x11c63126e)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16228448889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x105e04262)) (leaf 0x1181cb))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd259d338)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13866927e)) (leaf 0x1ce38c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x6704e)) (.fork (leaf 0x15a2744688b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12e8ac)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc357f2fc)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13c8c8)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x2023e440879)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x110619430)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdf5b736c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x142e7e4fa)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 24 4 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13224444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf1ddc256)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbbd702de)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13a8c4)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xea1942a845)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xd9dac248)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13de74282)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15222414809)) (.fork (leaf 0x15e27c4788b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xffdf825e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13365f27c)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3cc5a8b3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe45c1380)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x148e8a288)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 14 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee5d5254)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb6d66234)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xd619431823) (leaf 0x139842)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2744a893) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x108e0a264)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xd5da4346)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2744680d) (leaf 0x14c868))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfcdf23e2)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xc758723e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12f65727a)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3544e895)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11361f26a)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xe25bd24e)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145e84506)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 21 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x87)) (.fork (leaf 0x19623445883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf5de4258)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbfd782ee)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xd219422825) (leaf 0x13b846)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xf61cc2d853)) (.fork (leaf 0x110197) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x10de14266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdcdb224a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x140e7a284)) (leaf 0x1de3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xde13c1780f)) (.fork (leaf 0x11518f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x102dfe260)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xced96242)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13f8ce)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be36c6b8d3)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11862926c)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xe75c7250)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14be9051e)) (leaf 0x2023c4778b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 44 4 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021e43a869) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe95cb252)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb1d5c2b6)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11b62f26e)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xba16c0e81b)) (.fork (leaf 0x16224446889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x131832)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xd1d9c244)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x137e6827e)) (leaf 0x1ee3bc748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x5d03a)) (.fork (leaf 0x15a2444688b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf95eb25a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xc2d7e23c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12a64d276)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xf61cc35863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10fe18268)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdedb624c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x14267d4f8)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 20 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x110a1f)) (.fork (leaf 0x18624c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf0dda256)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb9d6c236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12363f272)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xba15426845)) (.fork (leaf 0x16a2744a815) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd8daa248)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1418d2)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12222408809)) (.fork (leaf 0x15e2444788b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xff5f725e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc9d8c240)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13e8cc)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1722dc5a8b3)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x114e22442)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe3dc037e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x148689288)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613425843) (leaf 0xed5d3254)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb5d64234)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11f637270)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a626c49883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x132834)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xd55a3246)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13a66d4d8)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfc5f13e0)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xc658523e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13d84a)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2bc4f88f)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x111e1c436)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xe0dba372)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x145683504)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 13 7 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x85)) (.fork (leaf 0x11e23445883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf4de2258)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x11d88a)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x126645274)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xba16c2a853)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10d613266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xdc5b124a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x142854)) (leaf 0x1da3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x11018f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1025fd260)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xcdd94242)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x134e6227c)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a8d3)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x117e2826c)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe6dc6250)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1458da)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 44 1 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xeb5cf252)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11a804)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1388c0)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1422741081d)) (.fork (leaf 0x1a22c448889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb215422815) (leaf 0x106605262)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x123816)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x140850)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x73066)) (.fork (leaf 0x19a2b44688b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xfb5ef25c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc4581300)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12c651278)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762744d893) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x110e1a432)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xdfdb836e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x144681286)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19224444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12c828)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbcd722e2)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x125643274)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1338b6)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x12589a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13e675282)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1005f93f0)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xcbd9031e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x133e6027c)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba354668c5)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1368bc)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1288a0)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14968b288)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeedd63aa)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb7d68236)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x12163b272)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2744c895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10960b414)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x124818)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13b66f4dc)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x11620c05803)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12f8ae)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xc7d8830e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13065927a)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be35c4f897)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe2dbe37a)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x146685508)) (leaf 0x1da3ac5686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x5602c)) (.fork (leaf 0x19623c45883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf75e725a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xc0d7a2f2)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x128649276)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd219c32863)) (.fork (leaf 0x1722644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10e615266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdd5b324a)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x14167b4f4)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a2540e815)) (.fork (leaf 0x14224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1035ff260)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x122814)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x136e6627e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3ac728e3)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13783e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xe7dc8250)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x14c691520)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 20 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 12 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 41 4 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021e43b869) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1298a2)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb155b2b4)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x4207c0e81b)) (.fork (leaf 0x14224446889) (leaf 0x150870))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x103e003fe)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd159b244)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1376674cc)) (leaf 0x1d239c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x5b036)) (.fork (leaf 0x13a2444688b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf8dea25a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x11e88c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x129e4c276)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722844c889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1348b8)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12689c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x14267d284)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10ea1b)) (.fork (leaf 0x18622c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xf05d9256)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb956b236)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x122e3e272)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10a60d264)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd85a9248)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x141852)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x18620c21803)) (.fork (leaf 0x13e2444788b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfedf63ea)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x120890)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13e84c)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de39c578a7)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe3dc024e)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x147e88288)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14785e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xecdd2254)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb5563234)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11ee36270)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x15a29416825)) (.fork (leaf 0x16626c49883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10760740c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13a66d280)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2b44888d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfbdf03de)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x11f88e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12de54278)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3345688d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x63e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x111e1c268)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe0dba24c)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x145683286)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 35 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(finish h)⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 13 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x5)) (.fork (leaf 0x1922a444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf45e1258)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11d80a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x125e44486)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10ce12422)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xdbdb035e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13f6774ec)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xda1341680d)) (.fork (leaf 0x10d18f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x101dfc260)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1346614c0)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac668cb)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11762744c)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xe65c5388)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x149e8c516)) (leaf 0x3dc3f8780ef1cc3385706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 33 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 40 7 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 7 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xeadce252)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb355f2bc)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x138840)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1a228448889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x105e04406)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd2d9e33a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1386694d0)) (leaf 0x1ce38c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x6a054)) (.fork (leaf 0x19a2744688b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xfadee25c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc3d802fe)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12be50278)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023f44087d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x110e1a268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xdfdb824c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x143856)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2023fc778bf)) (.fork (leaf 0x15224444809) (leaf 0x149862))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xf25dd256)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbc5712e0)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x124e42274)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xde19c27847)) (.fork (leaf 0x10e195) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x133836)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x12581a)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13de744e6)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19222424809)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xffdf83ee)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13365f4bc)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17e2ec5b8b3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13683c)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x128820)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x148e8a512)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee5d53a8)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x11b806)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1398c2)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10960b264)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xd65a5348)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13b66f280)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44680d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12f82e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xc758730c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12fe5827a)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3545a895)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x113e2026a)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xe2dbe24e)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x146685286)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x4e01c)) (.fork (leaf 0x13623c45883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12d8aa)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc05792f0)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x13b8c6)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x20238440861)) (.fork (leaf 0x1422644b889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10de14426)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdcdb2362)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14167b284)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba1540e815)) (.fork (leaf 0x12223c46889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x102dfe3fa)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xcf597242)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13666527e)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c728e3)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x118e2a26c)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xe75c738c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14c69128a)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021e43a839) (leaf 0x14685c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe9dcc252)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb255d2b8)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11be3026e)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a224446889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x105603262)) (leaf 0x394368670cc1963084504a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd1d9c336)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x137e684ce)) (leaf 0x1ee39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x6604c)) (.fork (leaf 0x19a2444688b) (leaf 0x14b866))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12e82c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc357f23c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13c848)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x2023c440871)) (.fork (leaf 0x13e2744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x110619268)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xdf5b724c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x142e7e284)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 24 3 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x18628c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf15db256)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xba56d236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13a844)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xda19426845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10ae0e264)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd95ab248)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13d673282)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1322240c809)) (.fork (leaf 0x15e27c4888f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xff5f73ec)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xca58d240)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x132e5e27c)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x17a2ec5a8b3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xe45c124e)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x148689510)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xeddd4254)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb6565234)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11fe38270)) (leaf 0x1be3746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xee19c1b827)) (.fork (leaf 0x1a62cc49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1328b4)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xd5da4246)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2744680d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfcdf225c)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xc6d8623e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13d8ca)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2d44e895)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13583a)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12789e)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x145e84286)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x7)) (.fork (leaf 0x13623445883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf55e3258)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbf57723a)) (leaf 0x1101a1)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x126e46274)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xea1cc2a853)) (.fork (leaf 0x10d197) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x10d613424)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xdc5b1360)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1428d4)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x11318f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1025fd3f8)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xce595242)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x134e624c2)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6a8d3)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x117e2844e)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe6dc638a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14be9028a)) (leaf 0x1161ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 19 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 23 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 29 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 44 4 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12a824)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb4561234)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11de34270)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14227c1081f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x106e06262)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x123896)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1408d0)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x79072)) (.fork (leaf 0x15a2744888d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xfb5ef3dc)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc4d82302)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12ce52278)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762744d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11161b268)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xe05b924c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x144e82286)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15226444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12c8a8)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbd5732e4)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x125643484)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xba16c2684b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10c611266)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xdb5af24a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13ee76282)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xba1340e80d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x130830)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x133e604be)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3946a8c5)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x116e2626c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xe5dc4250)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14968b514)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 29 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x12622c41803) (leaf 0x148860))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12b826)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb8569236)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x121e3c272)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1aa2744c895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x109e0c264)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x124898)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13be70280)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x12620c09803)) (.fork (leaf 0x10f18d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfe5f525e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xc8589310)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x130e5a27a)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17a2d4568a5)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11462126a)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xe35bf24e)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144858)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x5702e)) (.fork (leaf 0x19626c45883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf7de825a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xc157b2f4)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x128e4a276)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xda1ac32863)) (.fork (leaf 0x1b22644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x10e615428)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdd5b3364)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x141e7c284)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16224447889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1035ff3fc)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x122894)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x136e664ca)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac738e3)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1378be)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xe7dc838e)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14ce9228a)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c6421810b034d16b62d685b30aa917ae33086ec8bcf1bd447886f28b9b1bfc40986ee82cb059441f45bb863e157e1fd83d88abb1d243a6885a87fb0ff440f88428aab1bf42aa455b8e521c9442d455985060a141d8455785f21b8c2aac70107a1154e41f87b30b15154642183fb00ea067a2a7c83f0b22238c2c5454b81b2036c1e44539902220041f045238d7a1b041df42f990961b7c17c86e28a430fec4264513850209fc1d8450b84c2099c1e445079986334a23dc47b1649141623d8b2289f711ec59044e588f62c7a26ac47b1639109e2138a388987109c51b44c1884e28d225fc427146512f62138a308237046c51544bb823628a225bc11b144d12d608d8a248963046c511411d823a2832255c11d141512a608e8a08894f047450344a5823a281224bc00b13f9125621e89a6892710f44d24491887a268a246c43d1341122e2178984886b10d44ba4489886a25ca21bc43712cd10fe21b89648857255c21f842b1291121e21f8944890b20d432b4483907212d2238c83908e111be41c846e88db20e4236445d906a1172240c5490b1d11fe2ca853f0add11f659c8663167511ee58c80011635118650785471421116e35886b510b505860b0883e888f1fac41f8051109110e60358066828b05142b84041908e08cc020823a886720f42b788cf0ad910c64be897f085b1294420411d94021014501411b943e288408cc1190a9e1544421811d1099046641f81190236210c2a9884c8853283c4498a10884f28b42048a2e884b1354422414d93da27ac4e0888c8187030c4eb400b8016279c4eb8423001610ec21e89e7029a265c4d389b9001610f421789e7029a27a44e789d1138226d44d284471329108e4d5888b135905364eb898d1102263a005c45b029a10f44d4843b133610e44c5843512f6109c2128429085a10c4211800b19a2333c485400b80162462211c423124d10c62188930885b10b449f44298852253a212c42512bd109e219896c829b10f421d842f086a10dc4de89bf135626b44d38997133226344c3897512ce11842158427128e25244a18937029a24d2230c957018a254222dc43d087610bc4e989d5138211144dc89a71332111e4c2897d10fa25fa222c9c11356221c4d6443f887e24cc1fa8934887f109c49b443d933a101c4cf443b885e10e44c4442f887610f4217842b084e25644ad8953128e25244a18937029624d221ec43712d110ee21a8976887310e421b843312d510e621a8978886f25840018962886b25bc201897088671094217895c884b10a4212894c885310b4214893c885b10c4216892e886310c42198ccf199a2422219c00b122d10c62118924885f1094215894a884b10a4212893a885310b4214892c885b10b42178ccd1996241a217c00b122910b62118922885710942138938884b10a4212892a885310a42158ccb19922412215c00b122510a62118920884f109449484270852331c66289008853002c487442788462472212c425084e33246638902884f002c4884425923e108e41b891a801720cc48640098012233400544218012232c005441f80122324005441b8012231c005440b801222ec00540078012228c0054005800a21ac0034409800a21a40034407800a219c0034003800a219400340018002218c00144058002218400144038002217c00143f58002217400143d1907220d442b43c9906e20cc42a43bf906a20e442943b1906620dc4284375801620c40044373905a002a1b5c82b00150da6414800a867b1fe4005432d8cea001a189c673000d0c2e338800685f319bc00342c78cda001a15fc66b000d0ade33480068543199c003428d8cca001a145c645000509ee321800284e7190400142718c7e000a135c63b0015094631c800a849f157c003424d8aba001a125c55b000d09062ac8006847f155c003422d8aaa001a105c539000508262618006840f13040034205897e001a101c4bd000d080625d800683ff125c00141fd892a000a0fdc491000507e6246800683eb122c00341d58912001a0e8c487000d073e24280068387120c00341bd8902001a0cbc47f000d065623e800682bf11ec003415d887e000a0adc43d0005055e21d800282a310e4001414d886e000a0a5c4350005052600384330009051e003843100090506003842f000904f6003842d000904ae003842b000904a600384290009049e00184270001049600184250001048e00184230001048600184210001047e001841f000103ee202800881f3100c00440bf8412001205ec207000902ee10280048173080c00240b783fe001205ac1fd000902be0fd8004814f07e400240a383aa0002050c1d10011027e0958004813b04a40024097824e0012043c125000902160918004810704840024081823e001203fc0fb000101f607c800080f7021c0024079810a0012037c08300090196040800480c701f4002406180f6001202fc0790009016e032800080b30184000405780be000202ac05b0009010602c8004807f015c002402d80aa0012015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ab44234905880a03f214cc29910950a7e14f884a8ac310242b048c98806019a119c233108d21c61fa802e82cf059c41f42318462211a1a9c35310990d6e1ad884c86b30d64426435786ae2132096c40902590f2e20d83ca82c7058c41f405d800601720a7c14f107906860d088428347068c42141d3800e074a0d2c1a51085095612a8848905f08ec42342398472211a11ac235108d15b62b6883c8adf15bc41e46a58d4a211a2b4c56910791a9e35388468fff108441346ab8d56211a12ec25d1091094e12988488c03002441744a98ffe213a1edc3db109d12463008844886f002420e4423907a1f642b64091895202444fa814d13d627b44fb851f13ae276c4e38437135610944d64091919212444eb84231192024421b89c9135e123443e8431091210fc4498487128221c44a144239382271c2118436812326ac04889ac92072f7c3848be0843b087411283b09203026c04c83b091e7182425184ec82f720fc085817b02c51676537859d14e10c6618c83b0890320fc2ca848091df20fc2a788530b320f4246ac7eb119b1f1447987bc9127224c4aa44918922277a1f8c3f1192d232e1f88c94919312444f044318862260243ec87d13211f963f287c48fdb083c42446df9096194c39f86de8d531aa442346e798f631f43f683c310990bb642582e705da211c32986e68fdb31ec3f68c7c918f2e341348b8e917b2b042f78ac28e072f7c3818be09177211c11980b7046922de17182d6916b16a40c683d1115f00141e448a995fe073457e48a3959e2b445608ac3156a22845564885859e221416c4237846e211a1dec3bd1091223e08b835890df211c11d883b90de08da316c07f00fa05822afc1e9052d138642181a5033e0d64030882a82d305a441f4497822a044c4218625107d124e16a88af059d122e424820f060220ea222c6ff0df6216a220c6bf0d8610f62af884e887707a41f78346885f0eec099838a839b21140e6862d107d10a641f854d0a65109e42381c303ea1a92153c2a70e06212a12cc25910910d5618a8395068d04761aa884c82370fd422040c3971a09d45c7400b8852223c213811b086a287408e84930916002c217843b087a27f44f589ff1356111406189ad13da25fc27040c3930a266406189ab13d603044c640c3934e26544d289bb139e030c4f1448b891626d424b814d1395124e24b814d0926273c4f2800b13fd223e51d8a448853296452b888f148e10a4524488f886a286425d84c3095728ec52144358956223c24889e5086a124c4e8488f93f612444ef89d713f227b444789ea892310d44e689cb088a10de21589b0886b10ac24589b68857124445188a9086a10dc449842a915310c44c148a390fa264a449c95100a6254a446cb0b000e2c32445cb47000a2d22443c84916aa088c5ab430598260c1460a466798e60ea463a43f18cce324c1f88c908ccf199c42748819966108465a44959976002465e4493891626ec24a887d0876265a245c493110210c4245488190fa265223ec84916762ce423e81f71099067e0cf884290fb263403b898e90db27ac4f6852f10d714a41e84869889213a2433c40707912196227857090c715242c648618e761cd442d485f800208540ef81d686e331641b88c5a90bb1f4c3e148578fa21f0a36ec6dd109517a62f4884090ab063c42c4853907e14cc116858a90a32b0456185fd1081069e0d3884287bf0f7c427483b9092142c1e4804709651d863af8761077d15ae2b5883c906f013412948358a320f42419c847047601041a78347017a021c1e44399815e0f221c7c38f07322162418c2e705d213ba416c115033d20ae1b18365079120a619483270761200e424825910ee097235cc6af0d720f423eec84b0dc623bc37247db8a1608d23d1c6df1095190637b86410dd91c563ec87dd03d208ca388c52b0a5a216a293c7a10f3a1e6c3cf83d10a4a149c42d470f98b21e8c62d45b78e221c541e845898fa219ec3df43a987521f6c42345338b1220fa242c84710960be436f81eb0909014e0298848836f2b040db8ac28a6314c4299885a8b6716dc2d9885a8cf319e41df46679922324c333880310951c26387870907a11fee44a81668ff31e943d4885a8f2b1da43b383be84af095c424478d94ea2a223b1c6610eab1bdc46e86f08e4b1b9c4254671861e19c238ec37710b11bd6641841b1909190610286408dd3316462d87af0f620f42368c1c501a91a7e30688448d330f4432786e68d2f21fc067469185a622d4167468f97622f1a205cc1f0816308233acc9d0ce91a2e18f83d88d130c541ed468790920eec12b46658cca329a33ac66519490a6e14d884a8ce71e743cd885a8ce30fbc1f1466f8f2a213214ec83d0c1a090641e856b048215a214dc29b11520a72336c5970b36216a335cc5906ce316a334c83d0aee15aa333cc9107e6324a332cca1083e328a331c8b905ad196e422860d0c52132430041fd83fa0efa0b5c16b107d195e331884c8c8b15a441e4643869622a41a64641865a0f420d6cac1035a2b0a31fc60d0c4d155e2ab884a8c7718a430044b39092096c455825684b7096c424407780ee12cc4214639907a1834311463787ba213a313c72f09a613a2311c83d08aa1f642b44213842608341d84617868e0d3c04383630791184641e84530b3215c22f9c11706a1) (ReplayFast.packedGroup 6 0x7b45944973964e07ac594435f86c20d7a102c6f7040a1bb24b8c6530ef90f2e56085f7158506060c083ca92df2f0c4b6cbd717d901a603488c892d72fb45ff4969809e250a4b3c569039e15ba4b2c7cd0fae216a4b1c42311bf237c2b5496198a231824afc30111090a9e15383c892bb24442728665119612ac33a84c286bf0d7c42c43af875e2132458c7d90fd61f0216ac2d511620b424adca9f15691aae35488ed0d55256622683be875f0d7c1d7835883f3114c35481f90ad5255e35381d10d591a6642585570aaa128434c49558aaa0f4432786e492a70e5c21749519096194c40787a2929f0eac1c5494d8e7a1154408c4a30c2613a21f9c81107e6212a36fc84b101e1b7a4a5c093012a0ec24a4c847073a00f41194895834222540d1494782360efa3fdc44b02351db609a83b08ed7113408d43258eda213c192876b10991e7e11a88a704711d6e24f851709d91d663ac875b077d0c663cf87a107a1059641f87fb02c90c5e3e987c6838f0c5c18c41bf837e071c42c494583ba241a4a1c031012a04c443846718ce2213a48ac19303220ec2487c847006a1cc2486c1e1120d242e0888904916b0c8c19083b0915305bc0b983c88e63211c0f483a704651cb61f783e48cab195439682f5109519563988846851709cc145878e83d707ac32a88468d5f1abc1348846912730e4627488d9872312a25fcc2f181612fa445cbe517ed221e5dd8bd491032eec5e7487d97262ea2432cb6916f9218e5b48b82904f22344434825958e2b6a411cac715c11fd654d8ab08fc72a6c55b44bd897a2a22252c4a514cd1e765268a668f37129453044d5949a2982246c47d121e2f4223ec47d121a2ef223ec43f12162eaa21fc43f11522e5221fc43f11162dfa21fc47d087e123426a8b2e88fb11f45b5443f8f3610fc4498af28f371d4c4408adc8ea71bd443e8ac88deb199c4328ab28ccf199c4318a9c8ccf12f43ce8a8a897b10e43cd8a768873129425e8a628807100c00985130871129625884a5149d00be007800d07ea0134109802e8b7f168c0c488b488431854210873b0fc6203441344798ea611e223bc7f508ed14de41285368973209425c4475904a11d2282c8230b7d10ae2158914873310ac4ed83990dea27ca258c42b0962199c4ee43f18a0a0fc2488c91107e1250662b8c66927f3154633493d98ae319249dcc5518c924e661a8c44926f30d4621493598061302499cbdd17e524c65ed8bf2925f2f745f8492d97b62fc2495cbb1179124a65c48b9e924f2e2c5d04925896e2dd223dcae708f5248e574847a92432afc569491f957a2b4a48ecabf15a9246e5488aa692332a4c554400b80162a0a48bc00b150124564ed84b08857245421589b2922b26bc4e4449599561252261cca9092912ee6558cae895732a46574091812229aa21ac09114d1002e048800b14d910c62188a508123245425584c30976024421a8a1a922b10c452a49138862294a24accad0929199664f866487e3323c1f848cb991a232a282cc710a092446637850489f731b427d44e598d613ea260cc1109c9102e60784c0860b303420583051831102e2058c24921f2ee4486cba712172e44454cb7b111711f45b344b7966e12da25acb350969129e59884a6910f2cb4246447d89aa221c4458b2b08fa2cf2445c88b1695221e4438b5888f72bec23d448995f21222243caf5090d2236578843e89ab224c26a888d15de22a4580488d911a2c3a449cad911032b1443ecaaf10cb2a64431ca870f3b29cc3cdca5f097b129452544b193e20e62252c6f50f3612f42588a1313de12923cdca3b14791bd64ec8667935e2712184c9430611141e4a08308892b141c24a88811971125624a8cc08a0f141c3338881196d199e24a8cbe8a0b1414640866718f1141637a8c8889f713ec63f866718ed13ee37a8c8689cb13941828c1c89cb102c61444c189820c1460d44c18816309a25fc4bf060a305a25fc40b184512de25b84bf08fa2d1225fc88b16a512de4438b60896b12d425b847d168512de4458b50896b221c5af44a7894e12d423e8b40896b222c5a744a7910e2d72246c48d094e11f459f44a791162d32246c88716b511ee23d848d11522c22246c88d162d1226282848911522c1a244c88d1629121e27d848711522c12243c88d162510fe272843f11522c0a21fc88d162110c621884c10122285c25b4431947629021ccc399097e12d42538a14873328ec51f4309891a21f42188489087e121c449423b861221220ebc001108e08ec020839903ad03f62028139022203f2176c2e305d91c4e41f859510c51c4641e859910c9019e201808b00ea019a293c79b0f3a1c4429346318002077c18881d688ff11fc41e45bb839a18c220ec5bb109d00261dc800905fe105420e44c589d6236427843e18942101c2fc871309890f7642783e111720f7234bc69701a5022620380888b17162c41f45918b2220fa410c3e1109d0f661ec884e87c70f8c427435186a221322f6c5ed108518f6003863c8b1b163441f458f8b1e20fa2b8c57110790a5e14b884a8c8f000432347918f2221323ccc79910991e4e3c9884c883f107c4104677800a19da3c7c78f10991e5e3cb884c8833108420c4909880e1312372c6e510951b86370884a890701dc24149078002075a371c6e31095123e001848e8d5b))) (q (q (ReplayFast.packedGroup 6 0x12a640a84a8858f1f6416343a387460e7c42c4a2d909e20a41ed4a2b97fe102a514c3250eca0f6a027c04f10e1289e45a8742921b24341d84a2588aa115c1194a23907a112446c49d988d22762263c469098d222e09186bd0cc2222a510c80d0ffd287e18d831d0761088e1118840943b0c0416d4a1b8dce1302177c2ef10b12866387884c942f10e425e878d02ee296a50ac39d13762292154c2a90e06212a43bc0d110ee0352509cbe914230ffc5fd8304941f1834475418594de06145384895912a210a4cbc599132d0aa65ef82a917c128364f680e513d5282e40587fe91d723ac248496b97ae25ac2054a098cd61ba4426488b8ec2193432344bf911612fa33cc67f0cf1281e26f84dd0f2928163b487bc94071cac39143f387e621024dfc84d06ca043c08e48e58fd61ef2111c8e50bd103de111884881e70d7c07980f71055267e05d83c88fdf2ad45654359907a11544df435180be22a20dbc99f109506b60db81ad10b102262a58088816b0d4405a83588d971f9c3f784448d8f1b1c36583be84ff09fc0ee820d0e852806019823291472b444518aab156927fe224811a8c7718ec422471d98b2316c1b8871c8caf2b042fb8ac283ef07dc32b48a5908e08dc452823493fb211c1ca87da8abf0e5442345478caa1cbc39588470abe212a083c1070a8e20f24f2c36706f221341e487af13c927ee5f68c6117fe314420589f9876630fa4fbc115023927d624f83d093e7137c26e83be9107032c44180cc9077211c1ca82110a1620ec419487b90960a7c43d82988d0f014434348e3909a1e64471879293e3011c34b49ef8a1608da4f4c609094613a24f3c0390fb7211c10887da93cb000c1e849e3908e07a4419487f8cc2191a43ac843034a21fc0d04167907e059c43a816893c3211c179894893bb0bcc4d8499b8fd619f44cd49578b92210240bc1c502c118fe22a863e871b205c40a884d13ba210a02fc0cf00be032a0fec15d04f607f2189c6ad12ae0c4c1e8418d871a253a0c4ca6f14e206240c683c8906b145c41a49b1908e07a41ca8232932b211c0f1882e92ef037406f885892bb02fc1e448d9907a15143e985688d13213c1f7868883ef07dc424463b89b618ea3a2c7390e8a216a283c84b11b21b82230c507132910c62308a5d107e20f452481770862299453c49358a0e25da489c50712b91b9e4d88934897f1b9c4d884be860b26c4182482788c2244a3a9c973104d129e4b984a686131184184875315c112d64b984b4924b25cc492443588c210d24efc46108611296184846109490246230809088fb0c244b9846108fa2f3a37ac46106121bd2246c30912e61184246443f861211844b9843f17511e6e18484610f3524e618484610ea62b6a25ec461061212f221cc461061210e2258c461061212c20a6c46106120532333c4610612199c55b491b8016246a48cc00b12312446283891087e3141c1f844fb8a0e13ea272c50709c924de373893889831b9c49b440b9362102a20ac9b1180a13021ffc6e718610ece3738c3283db133426783be83d707ac0f6884a86070ffc1d983030392105421b49dd822a24124edc1170349131e263811a93b3131c3fd49d591462a5454f49d38f921f3c42d48e1907a1c44227859911c117de2fd85f707a127463a087fe939f1b8447686e2939b023c06849cb907a15c4470c8e10ad5267e395899e9393211c019879e938f211c1338039047127163f5884c842b085410c83b08de727b428f89ea84031c0410086f2938720f422489bf8c2615a24dec30908c210e43c684bd0b3a29724ddc26304ca21624dcc50b03e209724dbcb7910922e6c5ce89b5918e2e045b18b6c8b6b29bc0bb85b5107926ce37389b1186e2de44248b6f17022e745d78bc317ae2fb45ff840b186630fc4d48c3b18620c145fd8be917a62efc5d689af972e2e644638b6310c926a62838c53132625041f884e5122f19944658675135d17b647285ec8017118448b89b314b625d44d4800a936710d4005497582ee291a373cc2b064a30b2230ca0f14221b9c23088408dcf041c41e45078dce2122184c9750612115c2834975907a25d418484590a0d25d6423850700860c224b9c97312ea212a4d8cc09180e0bd24d7ccb1092926a6218809092ab255442549a7876a0e2a4d2c59d1491197632e8646857f0afc3cb42a186260a843774963907a16644b14031809a00c443848d791ae13aa4d1c51b0a3a216a4d0c84b03d6267e25187a291b32364392499d885a128c14d499b8fb21f1a3a3c83d0fc2151432246a983c21d0a163c6a9058e1a9a3a1c1f3120d0bd63a1874705ea211a3a1c743109507d601a887083a307d40e884e6857f0afc3c743e587ce0f924ccc26d079101c641e85950a7e11fc469857080d301c403449978b2a0f424cacc53128225744c9cc6118c619ac6238c4c9323313462e498f94de060c538442b94f229ec1ccc59d14ba13520a6c42b029a0e624c6cb9713172db45c045b194de16c4538417794de05dc538498992ca15aa455c5550eaa179c32f84ad07a10476426811d11560d624c3cc3b1899261625584c2930729bc2d48a7093032a5c54f45b797be16dc5f0497f8fb21efa4bec22104360ec2044c073011125ee29d83be92f329bc2d18a70808b01140b14977909a3124335893b18a231844ae4975964e) (ReplayFast.packedGroup 6 0xadc42687eb057e082c29185068bbf213c54b83d88baf0b9c47c45d58972212c15b828d0d7e141a25cc4b9108a172442044b9828e213409e865f11c60c64146884f151607a40fd82e107de09e425c87eb0f5e21243f687c507520d3c18e831b12020c0416b44b9909a197c471828d0972213c55f8a8a8ab7091c41744b9908a1724420448380761f6a011c1e9143e008c11941fb856e21340fd82b7051a21340a3813d029212e4241855b10961aec3928717144d174e4fc8c508ab72b141468ad5109e2a2c4268abf0cbe238a25cc84d04161fac15f4483958a0a3456a884f15160adc42688f7109a2b141468ad5109e2a2c0a3813d072a0c545738a4f15aa2b1442687eb057e213c146854d056e17542ef86bb0bb61ea454584830972175c2e9884f062a0e5415b828d109a051c09e81490cba27cc513865f0e9a238c18c87af0f4a1244569861f0ab52b9e425865f11c60c643d78ad291ef23dc55f865f11c52afe0a3813d06321ebc1ca8abe95c32b64119455b8ab61c922eaca4f0baa175c25c8483828e197c35d8482958b213415b8ae103f62b12500c2f314012b8642687eb0f792b763ec87c28edb04dc3b641fb8cbe07ea56dc8250ea527f642383c9007227f256acad510812b16562884c95a707a45694ad988ae010c41e4ad58b922112569c3ef069d2b4602184e8875708444dd885907560972564c1e9105d2b1e44084be958b1fac40a820b057d2afe1f781e9062a0d3a3f7cac103622b0a196c1b5152a2b0c54f87ee85fb213c1ec83db07ee0fe41f58859126e0bf416c42b7856e0cb44714abd8602023c16948f98602023c16b46ef8de223e43774a8789a62a1a55bc3bf0d8e191a241c75509061bc2559c287059d26b64d580c70182275c4f58438896312c44d5c9ab084a26b2185caa1156a29a2146c28d0616238a545c847109a2a2c46a4a4f949e2112558c42d09d92aae1ff8b84954f212c39e8aae95332ac44254a8b908e2a64471832d10822a2c55384171096141c35d828715562ac4180884895630b6439f8aaf89461b72555c21f10912a9e20b827903fe17244224a9d8c56216a0ffc3ef062a1a2444f83e283f707fc0fd86f0953719ec34083be9533197c4264a9791820f7a549c5c50b8e0efa47bc84b0dba23dc37044b18962053437989d695172134421854d0fd60afa544c84b0e4e1c92543c60d09211ea642687a911c60adc20f4a838fd61d5c3e148f18d060c5a3cbc66f11e21e5a540c1390276156253fc2fb05be0b4a53ec137026a156201fc03f00aa08da49bc2dd126d29de26887fa94eb17244224a73890e2b2c56f4a6d82060d1a4c0c04d1091019614b8065053d121e30d84868ea7186c3a944898c361222491c61b124511ee30d847a887f186c21f46d989961cbc3914461988e213425b8c5108c2250461d8913186e1c3c630404b8136012c43843ed87da10621aec11706b91b4e39e845509d10c4e56788a3117a2602103c2070db21b4c189476f87521dbc19283468bef17dc4204a6b907e15242cf858e8b7329bc2dc8a7094d32b3454a87f491f721343c788fb0f21266662e8c5f0e1e30dc446459198b2316c3d889e481872e345c780c313310ef62c8858f00a60ef41294a678ae2234e469856e820f041c4204a63827a051c4aa4a618c06183c42d49919322212a52fc00507a129664cb8545086528c61da835c86ab0d541ca89f5810e0d3a4c8c9f50aad068e42586fd146101be03781a2923b01cc43b48cf9876264235ccb8d0d722e3a2f9c5f31099207e1e1837d0f8917ce1e085f28eb72474467875a8a4b149429586e88c372bb430d8aea8123207c048889d14c902460488a7c913b29bc5388a5d113a296a4f2cc5913ca316a1e1c3c31091295e26787fa94ab1894422468b894613a430488448b9717042e485cb1086213c1fd8279082e1a2a529c83d0c0e23622f9c84d07f617ca528c67d0eae1fac3e887c6806304dc0184a4f8b96210226bc4d709b20efa0bac84900a20c04129417182ea05c442c46ed8dda23d43774a4d908e0b840f48040949729e42ce8a42948b2f5c6288bed145627e2521ca490f3a20f453c8a7b02ee296c26a4a418dc6273c51fc2e9108d28f6180897d0d212486107892087230e444a74a3b8e062fa24b9c83d089e25ca2c9c7eb132e164a51cc83d0b2a15042b74a37885a13c251ac84d0a9a1fac3c748a182361fec4504a33888e0582518c6510a0d289e2aa83d10cbe1bda4b9c197139524de172885892430b8416c491d893e145c27748a18086211a403c807083d1b9e490891d15822b0c55c8aad11422aaa35bc6850f7d13865c68b8f118e1adc42344c189c221321d9c6e70765105620a83b2894f10542604487890e129a21ac43514f9207e0488a7e87670ecc49b44b787663102182c30517ca2ff225ac4b512e612dc5bb440b896a2dca1ffc4b516e10c1618283fe878f3004205414588ae05121e1c3c3109a1fac1e3883e8803207c200884287870f0c424461b9082186a354c015144d022600f808884ef086c13b86a8911704944454031811a00c2517c3110d51223e42683fb111d100e006840293b31a044ec427f864209fa4f2c37b13c9273e4e7884a8d571aac423479f8f3e211a215c79d085516d62da8a708f3b209c3ce40d180e603422f6c5ed108520563428683077d)) (q (ReplayFast.packedGroup 6 0x171454981ed07ea28d42ac810306021dcc02180fb0a6a0c042518609126e0bd447984e901da1eec392453581f20b4a242c15d0dae07d44248841094618241dc838707060df41c2842f109e0a0c13c894907120f0c52785c5152607b41fa85590206241408c8659060219bc07c834700860b4c17a84e908860fcc2ab8849078607d41c3838306fa0e14217884115260e24527884f07ea156408189050232196418085c503da128c30489a7109a20fc1dc828304f22524423812b0282092c3ab80f901f6010c16982f5148224dc479853509091eee12486968ee70e1c1c1837d070a0e244d3884d07861d5c3b9466f870e0e0c1be83850712269c42683c30eae19ba29ac6fb000e14d232cc83f0c5214de2348532898f0b4444482d887570bd4568415d9082182436b87bb109a057432f81f50f762124420838707060df41c2842f109a213c0ff894907120f0c5278a93146a19643ab83db07e620fc1e1898114961ddc3e3415d83ea1b5c3dd88491082128c1c3838306fa0e14217884d109e07fc4a488470786293c2e28a930bbe0f6c0f6881d07e605743ab80f9075620fc3148469098e1d5442984430aa90eae180853682bb0e0c1c28a4f07b60fcc0fa86d70f7621342ef881d109221042e281ed09460e1c1be842f107e213c0ff8949108e0e241e189e502ba092c07c8aaf07560c0442f82d91116090c3928a928cb321241808383070a0f6c1f988470cb2128c42781ff070e03e429b4a4b89462b5251ac83f0c5211a44298ae88cb310942698301092514de17e82d9000e0bd452088f309d2121437d8701038614d607686590a6e14d2445c2f509d11eee1da88488daf1b5c0fa88491082222c3dd868115251eee42782830f7621041c3838306fa0e1421783890786211c4a48ac50ee6128c304883f109a171454981ed07ea056c0a8855909d2040c48287370e820d2c08c87970b1a14cc3d687a704a22a72445c841149621041c383851292171451a424f909a152412787968ee72524427827909461824217883f109a203c4c0888b0ab2040c48281190f2e1dcc56ac1b7155d09362a4858d049a1e5a4c0c84d0a921e843cb466f9292213c13c88410c1210bc407888b0ab2040c4828119130219ba525c681152528d60f684a30c12171c549881502a213a417a830105b12796420880f109a177c40e879913031dcc0db8ad491172afc42346d7876a21220fac84907120e141c1838706fa269c4268767085e20fc3308a3506fa0e0c1c48385070e21244d3884d03ea222c420876710fe192c324866100020f0c4a480f90757252442788410c122f2c42489a7109a10bc52d883f0772293c2e08aad07560a144f283f30dae14e41a3881d02061d541d88043130127964d5865d04fa234461b8bf50e062de44248847118e2d944278a9512362704258882701222a3c55186e714ca292c5468a9f0fda248c492892909722ed4347892d14362ad442084a30c12311c645824b10da2ba44eb83010f36010c16982f505ba0b945208557035a1c044c18acb0f1a2b943fa848910460ffc2438b8516da26dc5c08baf172e2f0c5d68bd7177e2fb45e98a2b17d227e45088c51187625044c98c4d07e219944c28675119613ec62e871d152e2792021c301108e10941588901105e08cc081824900860d1c07d8905098a0fac4dd810901da07042858aeb80e60332574c4a30c12211c264883509e223cc573cad90f1f0bd411943ab909a177c40e878f02320c04167890104e7040c48240f989461824423884907720e0c1be8387070a1cac269872311e613a411d874f15b208cc11b82bb05660b741728243049203e41d580ed0d2d07d61c4838507060e1c1be89a7109a1d9c0008125024e205454d827304e20e241c28383070e0df44d3884d085e20fc51a83871292211c1c1837d070a10bc1c489a7109e0f0c4208609158a2b541f9880f068e0f6c0818559006a08cc11b82b1049207d251ac843103628d256ac841094620fc1258aae958b06440c983b1157f00d404d802e955f211c42784b90f46141c17a8555105e08cc1238043006a0b641698559084a040c48284c5023206540ea858c953300d40254981908e26040fa4a978382038c0684a8582122412125c84d0a922a14337824b0bd12a2e48082ce950b08fc127866e81f70d1c07d834a9293211c173894881f3213c1f383e301f20d3a21fc65d04fa26ac5bc843e922f23441f8891693ab1f4c3df497b9046121a48cc3a90f7d1d763e8875d0f7d02fe05f88f7813e0f2203cc07900aa267a472c50b0f3d03fe07f890491c7211c1d3823091a323444268c99103a326a468cc990802326a13ecba304fa2e8c3618ba484fb212c13e8ba49147197454789188fdb2aec45146878d0e21223d4c4ed11a213c22f7c5ef036a210a3d2c44912f51c9622581510296211c45083a7046d1c5e081890a8d5f212c35d872b0dc51a26425864f154d19765278a848bab210c5568ab913a912e642783ef04f20f6a15fc84f082e09e4344420b84162a6442341fb971a1abc5c7415d908207ec14685d5109e2a2c3f6815d09720adc42482bf050e0c0410542bf856e0a34283420b90960b641748aae82bb213432f88e304160a342ea884f0972212c15b8417108a23940ae884111ce124430f862b09461b743a087370ff1082e14684b91096) (ReplayFast.packedGroup 6 0x2de41dd894f0772156c1808a5b05a6135433a830b15be121c2058b85124e26dc30d819d125a2f0c50d8bd717da28ac4fc8c51128202b422787110512041c3ec8853108e1b8c49b82e70df61bfc00384e712ca18ac49c40ad96f221245da883d0b3a1c0c2518a470aaa155c372853910a60ff4083828d0c72195c436884716ca263446382e70a6a27045df847d091a2f4c51d8305015903e642085c50a4603e2052c84d0cbe029207cc83d1082128c111880f11b2210c47880f91449180631586008ab70bd439e855b13c9196632c88448f4b07542734087810e191442046598b922102322c5c9108912362468703097d02b66238c3d11a231340564623907a19b44c44541889e115e28c84c4856320f43e98a388557120441f83d108ce23ba127c2e113c5021e021883d010e183442240ad98c61962043ca4f010d02963d78790810f292c0438a550921021e021883d149616744cc8841015a322c523838306fa0e1c1c28843010e0bd439e8a25046620bc46c8c3709722ed4052422d8aaa179a052c73d16ca211c55688430e062f2c62389df0122228c1d58a9515461b9c4208bf510922de41dd88c7048e296c4f28a65014a29e44e083910962175426a89230cea2494185892915ca186c244892d07fe286c5c28b9b033a2f0c5eb8bed145627e46288941049e2b0456181b10459093e25884d50cea1fd44238849118e2de45b28bf51046121c4c68535177e2f4c5f48a11119612fc440877310ca1d4c56b8824845b17bc28540878086292c4cc88410946213c1c1837d070a0f0c04383bb1091021e127828704f208b414887a507e614e4429834f07fa041c04387110aaa1b94424883d0c461c44426838306fa0e1c155864509d21ed441d828d1269093e0218a4b1332210425180ad109e0e0c1be8387070a0f0c1ed83f30972093c2a088488557211c512845705620aac17382370f1e142c124840701ca0f4434b87558cbe1d523d2c83d0dc6155c37d86ff089e0a2427987cd0fae14ac49c885b0c562112148c84107060df41e1847f049e1ed41f98291069d150641e84a30a82113c14484e90fb22214123886e8a8320f425185570f4a188c2a047a58d821af425187a509d20c04442424f907a210423f853f0f6a093c2f44a4b907e0eec4244999876a21224b1ca93108924ae41e85950a7e15c2478c83d09461f4c51c88e111b215545208a248dbb194c36e4541908e0a1c49582e709d2112422b83010a4608dc559840504862662219c81310b50a4642685490f621e5a116c84d107a1f4c47087570fba1554426883d0f4215043cb822d086502b6021883d015a1834422422384462102056c845015a0a4441f862509210c5e3ab831685230eec4244223901e151411140ad815a2112144c83d0b32113c2b540f985120a441f140ad90861aec0568043107a18341e1884114462a4c3af88f0815b21243958a4b0e4608ec42084a3008620f4306838306fa0e141dd883f149e12e43a780ad0c7201c422a87d9020e298c4b18853132102b61be8387108e03e443782e7011e092411980ad0d2d292e42086850d062a4a51ac7af0ced26ce52d89b3107d070e0e184ec931b2de4424884716ca231c4c64a178e5613a24d9c72513650b3e26982ce93cb0bd439582d283eb128c0fa49d98e7a194c35349bd8bde0f224d9c675134a19724d7cb7910922dbc5c089ae93571d4430040ff821203fa4d4c1a3132116a632687a28b47168c2d483d09333241c4804985902a25463a7872292932b045654939832a07542c54935880e0f423c7c7a90f1e13b2495c55b05b10f961fb83e49237065427349138f4e1eb442d490591ea1b72021c0431089232e61e88d11326196627d83f11196199432c898491a321346238c4d1331227e46586589117213c1f383f7104122261ee887d87ce0fac42c485387e6203c1a3404390821724021446191a2118232ec65d1356285a41ac8d1135109f6468827d13651fee32e89ab13791e6e46889348f1b2344489477384fa21f2184c9ab0cba0c22347c27d1255186e13e868e894b26ac252447d84fa26ac32e861b08f91bd64d5865d0de9123613e865d1356186c246472593561e6a36bc9ab0cba24e225ec9ab0cba12f221cc9ab087105364d5814c8ceb19743c646678cba26ac333466f8cba246a005c65d00162a44554466591a2199232cc8d10ce914d613e8bac8757197454743918cba2a320cec27d175d010e0ce804285fb0bf442383ab105d0bf639e845909d107d639e8950833b0e0c1c38389070a0e44424415d908e18244798ae70989010e29a8849070e0e0c1be8385085e20fc021884109461af4549819d0e7a1a040ae419d909e0e1402182870706293c1ec88410d7a2a4c26784a30c121aec1c38389108e25240ce8387099e0e0c1be8385085e20fc30486290921067618084c705fa2acc17a81c111e613a407687250486092448380cd1202067413940438a6a2124021873d0dae07d41c1837d070e0e14217883f1082128c0ae45359086170442043e3909e0f8c44f83da890b132441a84f2859f0c04167415d8c12171454981ed13b2112c3fd84f309d2014c07dc0e10602023c34b404382ba0e1c36b838306fa0e241c28849134e2134242865f03ea21244208609070e0e0c1be8385085e0ee442782831292211c1c483c3149e)))) (q (q (ReplayFast.packedGroup 6 0x2c1e58389ec9637203c1c34b0192f62c04184438789420e1a58bcbe9078d28760478a1c960720fc3148b1692df102c5c243ed973625ba0c9cb030d71019e0c98066837706ec1f64949920228723f1c49f1635130e3f1830a883b064c20e44ab8956130a2d0c5c910890cb619689488b3f167c2d0885a96871cf422589e89683053426a4b3f973610d259ecbcb11012cee13c82e1098d2ce62ac843c965301d446447bb848e1eea589cb63162517b603b85ec96332f645f6418b94de062c5384b1390c614d45bc88648aa3064c2a84a898e4e2a24577c8db0dc9061e0c381d294d3210c480811510e9154642181c50aa10cb6556884315de0cb45344ae58d0a1a0c4b14991828204a44c84ad595aa29ba492ca6f0b4629c2491c559092524261e8855512110ba639582e8896b248c25a447b88f612d2347c9231249199623d89248977199425d44ab8cca12aa0cec19d0d1d29ee0ce8bc4886b06745e143ab886a0eaa048c091075512265728488872329ec1c840238046211a57acaf5109d18e631c8844859f10941674a7796262112531c5c1108928062e088448ab7156c42248399402211a0ffc1ff109d207e0a48a628d5300443544089803a022230cc619165111d62e08844874b0c7423a408d881e0e92017c08d005d07d60fa884a8cff19fc53b47978f2e2132237c3a9103d0c462e08844828b041c0a24277862209da236c05308dd11ae029883908d502fe029846c80f701ec05f475396321d4a36fc2e30dbd2c7e3ca8b1e93e32a6c3e040db81b627c2535c83f0c3e29aa4d7c03d05ce26ba59bc27905c60b52489c91318b52cd639e89e908962a4a023c04701d6033a0f7c1ef120d2cce03a80ca966303b443e4a998cc6086610c8a98962b2c545084b2f826204bc1d846d78dae1d4a596c20f05ce175c595c8b915792a660988a9895532aa462c47a78f4e316a594c74114412bae0728aea8bdb210c40d86250bd9198e1428b2880c3067c03081a48c03206430042e985d2198c4f24b298ab2287c23a42fd85fa08da586cacb12f52c2e13c8b0a86172c341854b2794222c565f4879997962f4a319c55506322c541e844878c921b92184c309090d11de18c8798859711dc31942bb85960aea592c8490a160f240f7825a96471d3c3484b21895a242238bc93b0e2d2c7e54d8389077d2c7650f83e296371c0437246758cea1f8a230cbd317da118258cca950dad248613c8920962f11a429949858e56132c4c24b158cbe194433b45ed8a9a17b24b7c19d12de28aa218c4310721290e52183908a6b2e6429a4b138992156a588c73711e51e6e4fc879a961f0c3c1be4b0d96022b2a585c2e105ad26be285823c931b2f4c4c689ae865b19d4002832d03112c264f680eb13d522461a78891069110661f983ef0f450e961d283eb05d606ec20c4943863a287c4be8942960f27ac438c0ed10e12c163ca88cc82af0efc0ab8532960710240614b01917a2ab2433cc5918b61ba41bd837910cd2bfe3e88a82847f08fc2f449bd95822b0c0d8c1b113792bf6121882288eb04bc23a4825838a032a0d6c753035a2092577caad159629a4577865692830de41a748738ea620940dacac11586195c0da81b1115d20d66288835128230ec61b870f10e52bee5608ac3036a06c42854af9896e314257bcad909d111c6029847095eb287c25c434b869623041a24af3943e217a578cb65108e21245bc88c708552bbe4c186748387070c2744aed97022b42574c3f307b903d607a80f295cf10241e44ae395c6122256fc847007a0e1253cca79072123f63e088fd0f792656130899495ab16fc5384ad1972e14d2562c4d50ce92abe3e887570f852aa634f8c5a88c328ac5f484608f1b2e6c496819d14362f0c49d8bd70f1926b64e089ac952319d45504a8f8ede1f023bac7770eea1e8a230ca1108c11ace33a87f48343020c0d044e1971a2e3c27086b310b52a364e987c494ab2dbc5c04a4b8fea2b6a4fdcbd3136f2e5c4d7c535177d26665c6826d171d26264d7853492c329bc5388189080e168a3c6c9fb0f19253e002886c914727e464588a292732f4c50948f195be121a468c67515422ad2465c8470076099c11b48a398a221ce63084e5122d21c607788589047208c42342bb857608ca41dc98d0a69208e417887304711dce49d89f90e2f25843c64215863a287c10a8a988d3f0de41bd83c888fb194c3e8847c88eb064438b42418c0e09042268a9288bf11d422f4033895a179a017c033005d19a622686690ed51a46393867d0e451966406880910b502ae0558558840f0b9c3e8880f0dbe0bb424d8a9b040d18e626b855a8bdf171c1df455b8c52239c248448d918e2d8a23ec5430ef910ae43287728713192c43f43878e02273a1c2c84705ce08ca1c1c6510ef902ae0268697015621c21bec5c9109d0a462a5869684470b4c3488a408087010c1da884881f319242834043949e010a056c84f04f207fa021c043107e0eec4244087958217bc5614043810e211426788410b82010c35e8a928087010c52389df0122228c1d58a9515461b9c41e8087108a13244eb814d08560e4454f87ed12462b5c5718489096a0e141c1838706fa19642128389109e1a7c26784d3109a03e4421888b155a12e45da884109460a4461b859d099a1e54623870317962fd464583c31092) (q (ReplayFast.packedGroup 6 0x2a24425494591aa2132402c847007620123fec1dd15fa25121edca4f07e61ff41ed4b7f872a01024d9c3c717d22fac3818bb71101225e549884490172a4c422480584ce1e7a401c8051016216a3ffc9b31005187630e87fe91231724422435b909a0d6c44b83568a770c544a94359907a1f6422a829c859716ec16580be867320f43ec8358866b079c44842a797c20aa41534133826620f207ac83d0c1a28942b440f38672041419a887b00ca2572078c0f301ea03c441543598a760d625bdc30100a2017a5b5c68114ad2d9e1ce88a496471aec5914b599526211255dcabb10992cce1808b6691cf239c24848d391a61f0258fc89902c52c0621284d305ad2bde17188f88d0f1a1c52148e1907a1834470406780d6019a564c847072a2b22318c1f30c612b1642688b5157707c42f94a8197b224cc50d893b1222125444f84e518c231444fc8a2b14c31e645f74a3f898a13c4275842d05ea0a5a401ca5b107e20f4523859d15891c3640186f08e0b1c14386885a93ef21341fd89f691671d5c4594a0b8c2624aa1f2c84d07ca0f224eec5c91089276e18588f0939707141b249c3885a0a5a4c7c1e906a90bf643782fc8907211c1ce80170032120a4afc21d16f5245e1cb8a6c8367211c14b8233085a2bda0d5c0651065022604481ab03662162489c61f0c5611121fec3fd109d234e47f87be91671fac3e2473f864a1ef43f5830f10991a1e413883f14ba29943434313953e175455d83128a9b04642a6819e89db128c39584ec8ccf1cfc51f430b8962209c5328a791542199c1858840910b3184412c4e5122d1dae1718a1c8ddb1f4c3df4451827a114424246d98dea2c0236bcaad0dad1aa64898c588d1701d44124393893e0e4a12ac84904aa22cc12d466d907a19b43458a6111a51a2e41e866d16b106265378a71031220f42ce883f131e2daa0b3c0770a1a032a040c081010a059a2afc9dd108d13fe3948a0a8917005c00c801b091513d622989ca883b1db41ce838a8013087c00443fd87f618da004c009109e191442043e5905607c41ad43938e7a115427341f98cf21b62051c5b910cd002605188410b82210c0e285c70b8a17240288009149e0c541dd8417060207e420b83150776109426982cf099e2acc540838b072a0f9458f884683f32534423839507162a04599800115261124345872b02cb0bd426340a3801213240518841129a211c1ca815d0a2e0eec18a85c1108617243068541082e254c1c5849113b613fc27a84f907b210741fe884d0dda197c33083d1152614fc224811b0f6e270a004ca4f077607e40b28051108217042e48843038a0c5420b808f060206341c5888b0d2e0e4c004897689b3105c4af416582ca07e452783150776105c142828312a60e2c1d48395108e210430385c10b9217142e3884307ca25441fa844d07621aa42b443e5909a223c1fd832f104105960fc83150776059420b855e82cb21042e08843062a09042e385c50b92181c0fc8a4f0776105c4a9818d071610f444283e507520e541c9884d05f621644238a9b12a21364226876b0ad6014c234817f02c925462918b1e83f307e4423841716fd09062e0884308220fe41ec41f995022e2c5c689511082170442186bb038a17142e386790b9201443938133149e0c5420b830116fe0afc59987d9168a00040fc82410d31254639384db108217142e386790d7625425c6c60710812e2e20b8a8112bd27d64fa834684a7095c05782528abf1aec1c58b230abd2e262ac8a8a9707186c4964b7f85ce2a0450e425f83e2098412f4b7d915205b25bdc03107610b464a582d096ef16c42dc83d096eb181c2a2856e900707dc40141f983f2211a5b9c3f9060e10da2b6c5990ad92006400869896b329842b841398dfe04e2120c241108100261fc80088eab15543aa83d08d53041c07e441d8d5210745ac4b7193860efa1c7c9bb071e20ba18bc815062d2d4e5758b528ba3174442743ed957231845678c5115c60fb25b5c17d07912da6024825682731bec2aa845302712d9e48082d696c3172442749fb942227ec5f44b5f92960b5a051c0a3109e172442040a3843e028a353c7cd0f8d06a60d489ba81470c5420b80a28c7f128c31f40a387761a9c453838b1502028a353c953108207ac42387d906b214ec423873d0b8e1a9a577c6990aaa2bba5aec33306b52d6609d8b588107020c04e81668b5f16bc2224687873216ce4ba8a788453113c26281d5139504e62d9856a81470c041dd81750d0e028c1138229129204e41c5495f843e257a5adc80f1341276e09d81390ab105e640a8722825b05e4096491d90860fec4ed442f873a10ba1ccc79d14f20e641c8436581b22472086c84d021a0d9408e47a78f4e3162599c13b02720ec44808b3295170c045454b5982720ec2353c84708aa1f6454d86a689872a5454f84c310812d5e06c80d095972b2c2444b058d022c12238c3250f790fb61ff89f9170a0fb222fc45f08e12d56228851909d52d0e2678b4296a703ac1e44b4d89622d32553c8f5154d2d465cd819c969f2b6c45e8840969b1e7453c4a8f951e1ef25a5c0c3080e1ae216fc2df06bd2bb64248b79118e2bb242bc49f1211169e54d8856897715542d38444892b12ec24a4b498cfa1f02591c4db16452d1e55a8a79153d0f6652785c907b12d161f9880107c5) (ReplayFast.packedGroup 6 0x20f215ac301163d071e45f8bab038d079e0af891a82e3212c45481e7015e05c415a829e9133111c1e1883f02c6226402c4c09874a25f2585c20f161508ae285822b13e927be1ca835513dd301e2e4884087170e5c3b6838a972702e41a6495389ba27cc40a887e878b254c5c94307908e212c0f482790355072e0e583070789301654d897e980703dc1098b4f92fe211a36bcb4f0dad2eae42381e910712c7e028868a947703dc57b88488fcb1f343f248af941a2c24457886c8343221c51d41838eda2eaa00cc019020a0d2c03d81a0808b20fc0c18044902f20fc1e08117102e07140288b1e808b20fc0e280448dbb203c36e47638d7a1d8a5aec83d132e181c03883d108a618442b5810707520d1a59ecbb7110e2cf2483cb5d120d00b601680550d2d1b36366884e90cb1d7c54988408a6b14d45bc8864943b0b9c50e4817907e01441e088168be721340f985f282e30a941518170941f21142698a0e91af134c4f444ef91ae13ba2b4c83d0fc211342b445f7829217da1dbc3c3076e23f2600c8470e7a0b1a59dc0f71675058658f8160905b21143048840891b2de44248927125212341ff423993f208e20bac84307f620b2057c175015e095a55ec2e7041e2af25ffc83f14b616744e24bfd86262b8a50bc4d3142d2f7e17a82d487bf0f7c4628636887b245421e47fb8ff61fd20b4c169107d125e08c84970a652ade3308ab68e0b1c145ef4b85909a07c41b1835a924f249c5bc8b8497f725f43b54bf98b9e254226ac4b109a9214e42986e497ef09e45f84a0383d61b92429c1eb10a5248e10c89228ce309e43384817907e045c40b478d87fe24a45c2861b0f190cb619688f086a31aec501415382a60d42573ca0d16122b9c43649c594ca29e23e3c3250f7e1f1c18f89c497e720543ca8bdc97e325f457b459588020fec4268a270b2a153a5bfc76511a90b7e17582de8f272dfc4234791909a1e4c47f8790858f211c22a82c694972ae4567485b8ec21bb22d5c7fb149516965378a710b4a16ac42d4aaf843e2aba49ac5b912692fae3958b55894613ca3a2c74516a92f365ee85c517992f9e3e987c482df03dc10888fc82d3042c0b781688067155401983d097cb01240b9816c895312a44274bdb8c122f6a18bc7eb062d2da641f854916052ce659c884e83b307640f749d997ca21324dcc44b13b124661dc8be686ff0c941bf89188987212428583c116d226e224fc49f098527664ec884697cf0fe421b4aaf81ee083c55743c5878a10da0f1c26103c52f862a28572946719f43e888d293572a5436c48c195b228fa02dc8190c5e1fa44d54059878628ca011c84b108e07a4460802300b6016414b47058e0a2f825f2c7eb13012f8e3f788af0cad2f763f587bc97b712743d4416b8fb205aa34ac6950d2615a24a7ca0d0b62253c0c44bd587520e543e2438d88020e344104bd1908e0bcc01e8730979f0e541dd838a8f1f2a743c74b21872a010c1c5497b80a22baa0edc1db03dd130e28b870116410c2632e8a950fea12c41cc84c3108225ec18480870cae00140c445af8b8a21022d6c5ad0b5d2f362e388149793210c08b84c0950b04045424aaf955e211a08dc6850235107618f841c8e8f20f430387468b7f29c45378ac11586021c2fd85be9283041c21d469f87de1a7c4a08643020a0f224a0c1e712812f1e2a28568910b210455a8475155921e604388788473314449e888483c7078c11c4bc589460bf25e1ca93108921e645e86571086000c3f783c888cf20fc23385990a9d0e263b3838882d719f44694169907e05a443c816a977b234c5ddc6830d0a202a5dcc5c110892ece5d9868511a52ece3ca87c497630e543f58bb0926b16c449a818897630ea43e14baf949e172421e4bad9206000c153441d873a08444d34217842e10725d5c3b1038e09ca5d4c9ed15de27aa5d3c84f07de0c3c1fe4ba584f2212a5d1c84d07f60c3c4df49b993720f225d0c83f0fd612025cfc3a9072a234a474c00905ee20f2254c8e909512e661288570972f2b445df8a80972b284459ecb3d17d520ae20b821f0ed50cd618783c910560cd2292c5250d512e4e004883c8ed709e43b54b53838a01440b64ac789321ea254ec4f10f52207656c88468fff10fc56347fb89621ffa32ec7fb0cba20f2200c401103a2132535c48114d62a7258dca4103d608ca570c4c9093e1cf428b889b88aa18342794857828e04a40a088568ffb0efc23489468107211c1088ae08103020c040834487570eac537809113be2924523889b14e111764238ad908b90e3e108838e827304e441e4207840e212a106c20d0ff91b6636c884095df147c5a94229845220f24c2caef10950c261858308897b1aec4c2430b897a0c2a087c84d1086043c43a809f0239276e25e89da88a304ac228447d901e11f256ec315064a0c3c4e28adc9417282c41e442f8b92211217bc211085d06ee17b81ba8fc71f8c4254387870e212a3f8cb1b109518063f886009323170442249698b822112473c14713210e2635e83888fe70f0c3f9428191ce2112033c28100cd18c6106863082cf07340b348eb91d62112112c22112d100c61128030854f0a9c5ef43998732290a5c8c84705c2243a254c4a9109d2e3620b82171675005e00d801703112e2e010801d03112bf6426830f111d1e6e61b879a9513))) (q (q (ReplayFast.packedGroup 6 0x2f324d8c72b09a618244da88d6931f06540af8b54914b00f456c8a1688bb057c22e4869863a29b222fc15f09e10a7e42581e907de0a7a22ec45f08b91b1642581e907de0a5a32acc07191518ee107884888c3275c0a68a95153e2ad44208309161a0d3e58481b486230c643be42f1943e0d3a11ccb67108d04ee5df8aa681c70e541d487be81ab133c306844909e50156090812310d100ae52d883f14861c945a74029827620fc420887b07ea009c0148137107a2124015863b004a08e4188884301aa211c071884b072a08cc0f5805512c62b94362876710fd038e09b883d027620fc31d8847109200ac0128027005208e44208311108621ec06a8bc707ea1954173884b10f60c4442188450c0e235c2698a8712c6128c22784ed039a1b14180869715de14a420483d10aaa121a06ac847072a0c5442283ef114a26c44c782f10a162a1c0398a4f039a035443b80e316e910ae4258bb50e062efc230402d80be00b20d0c42b034118ee09b883d027620fc02a83f50c762102056c417015918ee42285c70c75283e05b8348936b03845f5463b8f2a266a21acb3f136a10d2037cab5117901564268239026e20f4507884307f62114306813b107e18ec54381cd149e00a4013802b109201bc4248ba3109a0ed41fd831507ca0c0402a4b13908601be039806e80ab015434b488583d208f23f0caed162513d641e87e11472265c27a83d08473213c42285c91081068644381a117de0f1c2538238861b21341da830c90f7211426d855a88632b5c41f883d02ee10c4548888511790a6614f887b053210b417a860909d12006400884a981f28340c44ac78c122b1a0b9c17300920172478cb6d11e12d563048b54981b2acc1114c0b87de0f8a2cfc0530b3d1d3e18a874e90ef0734312806f80de21da59ec529093a139a038c83d0c0e01c2461c2f505a50c1e423884b07de0b84183486385ea0b843d1435796de218a0d0c1a116790d4e426835311860d5a0f1c1e3108d2ff632e86b3141a2b5212fc3c100a20c0412f46b98d72211c46388488187030c4244be3908e0f242858b4c979f0e445ff8a48969b0b9c5a64a4394b6290a5e6cbed17ae2f2621a8b7917011b4618080da811701d4028854b01161b425e3c847072a2e72450c68511412ae6423826115712e76423826103ca08da3adc4c90eb50ade1e88997089e0744297848e851b0adc14686e4969f2a444d2879c80ab0154259489d839a124240ec1e5104512c607b820f169d116622c881c872312c453c8391113a13520b0c161107d22f654a884114e6226445e8aad0d652e6e20b8be6970f1e8418c855509422a825bac3f707f226ea1c1c3d106320e0a5a6c0390f3d2b365fa8aa797ae24cc50d8a6117a62a045158c5918b612dc3d88a11175a2fa241aca7912ea053225bc4b710690eee1e183bb0f892a9642683b506b525c63f0897095471d4c2154aa19096203c370459f80a214ca25dc6ff0b3e12ea0bac19102e9113641e87e1089921a60f6860d10d129ee5ba883c94d72b8c24646ef8aaa1bba41bc7fd0ba91c2e424821d106e0ec2383c41f0e161c1c1e84a6789aa1aca226c44d178d229e1a688a70691257656989f512b9185e554893d1222125444f84e518c23144623830f0c2d05360a68a79072222745a04a43959e29941c88bff14922d020fac1f5109528ee41e8a470b3a2d320fac653101e2a9c0fa4a1d8cde2f8a4d5c7f50ffa1b9c2ea8c0a932b2f2442644a5959e129221acb9d0869251e5ce8a7a833b2e740ce4927973629ea205c40b124d246e2058b8687ff0ffc49348f187fe2e1a244cacd0911226656688f087570eac551482787562a92005c3ab001502460488aa28ffb024455247f58122002a32ec65d0fe91e7632e8aa0896312c43ce47c78962209a0a6c14d0f3911d63ab8bcc887b29ac41f438f871e211a103c2e3040d0c2e3f0847483f305040fc422b861626aa106c20d108d089e113822a82ab10f4427415382aa054a3a7c211179d1cce2e0884489af135c3fe46d986161b62391c7eb11311b7633e8a3a8d0f1b744254497841e2872089c113092d01663f580588cf3265442343df87be213a30ec7d70e6618721c4c67b071117de09585f68b0f1d3c36387228ae70f0c5d183e488f7171c2e28a9a88eb151418c8653101e1df21ccc5390d3103f65fe884f01fa134c596884883f3265c29f857281fb2b5c5fe884f14ce2d9407e839913ae053441380910b8207e21cccad708ea07e41d58a7714b907e648d847a81fb182407e860903f212442e28511073219fc3634399965a21220fcc5c70c1212442e2851503f22cb442440fd93ae0534413868714860e645ff85c1148e124452785c70b8a210c2c28587181a023c22a8679128e00044248219056a1f641d887c71692040c07e4c0d965a21225e3c83d0c0e2f1a5fec5c910892f8e3738bfc88f711ec5f18ae298172b8c23d4bfd97fa11ea5f1caa50ba92b3e0a6882694cf2b5c3328a67108a02441d589df104e2974524814d13ae18a4264860d092125ae4b58ace963f021c00b85b917c52ae60f2886e94cf002c3738a95154525ae5568ab89237002c55286e69037007c010801b0802206c1f2430d909a0c345c246f5841e087c0b5884682670024099402d805a0f2236bc6f50dad1e6e61b892f143625ac3cd48bf94ce) (ReplayFast.packedGroup 6 0x20d42e0883715c626ac2468b7916ca2aac5a88007176a2cfc4258703125e128c41e84b1188e213463485c91916213c2ff85c70b8a30dc071815b0296234c3de87d706d60f1c31084f9097a03545fa873714361aa449d882518c231444fc8a2b17da2f2c5eb40e3800e212c41e884d0fca17143048a930a461984071862f0c42143c28485cd0bce1bec0be40e3952630dc4248847118e2b5c6088acf0b0a297453288350b8220dc57189ab091a2de45b28aab16a2001c5da8b3f10961c0c497883d0962291c5a0884d18d21724645884f155a210c2ff85c70b8a18242358479179618d45eb8bed094e057461b8849118e3044567858514ba299441a883715c626ac2468b51167e24bc5eb8bed094e291c6348aad0752038c5ea8c150d060dac1658bf5165a09ac2da89c113da276c3a9827c82bb02cc40a8ab70f7a07ac1b585bb04d62fac0ae8459070909461d487d90b92213c423820f060e128c3e687d70b82210c2ff81cd0c12014c170843b03d20fbc38a8833028a26bc128862f09f2143c284844501aa1b3c2f3446d970e1df21e3c8490c120c0413d82cb04d62fac59684c484f7128c304898f08be023c17442059096128c0cbc6e50a0e1cdc32c417d888a19644b289d08167211c4248c47109a2fd45968a2b138212dc4a78a11156a2fa438b898c800f211c41e884d0fca212425885c9109e17042c2860904f20b840038973144623645f386ed0fa611b4549845906d609ec53d847304a21414165850f0a1205f40f480b314122892059c8470f3e2b642854007908e20f442687e5109212c42e4884f0b82182405984a3000e0fd40ad814b11a61ef407187d706d6065c31084f90a1e142422280d50d9e179a0cbc849108616140cb831b063a305c50f4007908e07a4170883d0bfe17145498523000e18bc31084f90a1e14245048a2516aa1b542f340078002172442783ef108e07a41708279107a21242e088430bfe293c2c281cd0c12014c1808801081e08140008849109e210c02983a901c62f542378c150d060dac12b82cb1666001c18e8948840b28944d78833063a24044d88b328167211c0f482e10b92213c13c8849107a12c442685c1108617fc30486c5085a16f45db8ad7107a161452e8c11148e2d042e08843155a2b3c53288350b92213c13c8847161a2ad438b883b177e0b84362842d1092231c5bc883715c62d945558b3f03d226ac2468b510962311c4268c8b0bfe293c3048661078e13e42878205046602cc3c743c7800230dc5ec893314c2129c423884f04f20b8456c86c507de07a4424883d096231a4645858506022f2c5e98801081e104c1e38c37109231a402983a901c62f542378c150d060dac12b82cb17ea098c003871d15010f1e1838a4d0cf228941198617063a0f2405989f91666102427588b7078d16f654983f502b6234c0718715060e008c0598a1f12061e3a0bec40902fa16f2504c3a90c3211142f349b19362033a4d7c30116f62bac047815c92932dd431b490389f20ad2102cc37188e213463483a901c62f5460a8bbd04f62fd45408c5b14121e1410248b792062fa2400c84f04f212e418e8948832f065c21d82cb020e2e623f6c84b07de0e9c0f482e1053e2b6410789f50a16257401d823c8e8b1a8c4f446f392022c2c54546bf95a2251a2c3c84b0d7e2002201c21f07890ab65bc8849041e2d8c5b68b810442086c48a806d17ea2b3c5328835104e05dc5a08a910fda2b8c4b78bcd176e10d461b8065074a2a9c4be8bbf00d2030c568406380da2b3c5328835104e05dc5a08a910fda2b8c5bc896f10922f345db843510961bcc45c8403074a212c1f78c37159e299441a882702ee2d0454887ed15c62de44b78849176e10d445c8bcb05820ab45fa8aa7177e26243a980631381100e45b806480db1cbc51b4065986e2f345db86f30c1227045638bdb0ea62a6c3a28989177e161c5404063844a26bc032806d03c20a6c48a83b100c6100a4d7cb791092030c5688b8116da2d8c0f483a7135d2c2e15a8c088b0f2fd43978586946f19f42c3499f909e0fbc58e433d907a0ce422a87d9153615ac46987c106d60cf2016c3c30e46094c12b810b0059043608683e487af2a5418940bb86022c2a020c84705c207a456c829f149a267c4114019908e0b8445c829f0d8a2b640f483a7060e2e44411804107ae0f5450f80bb00ae00641e44547946e151a586ca95153d0596167816491832ab455a8b0d09111fce13c884705c207a41f78bd111821cc219ec33d0fe52b660f483ef00c901ae42582f300d61b12275c19508be13ac2168546928325bc21a4197832e057c60a857107522502184cb41155a210c54a84610612303c359471794e62c7c45e40a3802e028a288caad15b2210a215cb6d169d05960b284e886f3311c5da8c3717962aac59f8bd717da10ac5158ad113f22e0438b8b6d18b2316c53983790f5e21e210ac31b074a144410a8c1792020ad24a7ca91129e1e7260ac19702be15aa037ca9100dd304e548867488ef2134102847688bf065422f4c118a22275a603c03d15392f362e38950979319ec4694b6795be057250bc1170782058222ec14b08b908ae50b822a969f246c5e44ad9952a256c56c47a78e7a2d523a2cc5918b61e9c50487ad0e892c3654a86b295b322f450bcb1f14e526d65b68a2b1236)) (q (ReplayFast.packedGroup 6 0x105c59c4097800e212404b8009107a172442780a1843e105c29d40978b82212c00385c9109e02b4421406586d210ca031cab50e2d001e2e4884f149e1704421800707f60c3c1ee83eb07ce17fc02981cd0b0a17142e3891d022e0184031884b012e1cf44c78a9b094618244248065142e20f419e835908aa0b1c3fb848508f202fa04bc84700a607342c28a4f0b9217044218007109e24741fd811700c20c3c1ee83e707d6019642483c1041e058c04b80a10986142c17f82fb04b20d7c42c83a303e206041e44063909e09e45d3401990961a8417081e9138613a2003c84d0bfe171c2e281cd00a6212400c800712a20e2459a814b0f4e13e4180808f02b9001e56b8c11159e161452e8a65106a170441b8ae316f2006442685c50b8e2a6c46987d914922d044218aad000e05dc218896f0b92213c3e883a5186e1f541d489ab091a21246348c8b0bfe293c0e6860900a6212c5db827907de186c21a80f315ae3044567858514ba299441a85c1106e2b8c5bc8019109a17142e38a9b11a61f645248b4110862ab40038177086225bc4248bb7086a26ac246861b0b92213c42582790fa20e9461b87d50f96311c6348c8b0bfe073402983c306d6058408580af0c4213e4382892f01662d8c5b68b8102b6038c549806500c600044a58bcb0559018e5678a65106a170441b8ae316f225bc4248bb7086a26ac246861b0b92213c425827910860e940bb8c47109a31a46458aad0b8a2a4c036806500020b8c168894b00c502be42783a5109202bc4be8099161502be42483010786213c13c8177188e21346348c8b015e00b45d4808f013602644e0899f0ea60b345e5898917ea04ea079c8cd064a1e5451487ed07ba0fd40a58b63179610045b68bd7170224cc079862f0c4213e4287850908c6056c07184ef09e6102408289f505c612744ce83d10e12190c0f5865f054228d2079c32510960fbc13c8bb7074a30dc0bb8849188e21340118301002a086c0f081d905e21dbc4fa8ba901e6270451f875315de26240678bbf059a2b320aec0e1019d03ce42582e3011e1b4407940e387ea052c23180e282b7311c426872f0e721a4c5fa86a9171e2e5a071c5c9109e212c1f78279176e2de4623884d191617045568843149e182427784f305c610b424e85db052e1ba454a8ac303c21acc1d8894b15b601a44c48bcb01862efc5eb81a08167212c13c86a10d461fb4277806b128500660038849109a172442785c1108617fc2e385c5149e16140e6860900a6211c10780e30eae1e5400c83f502960e9c1d280b30946198c27c84bd180e13144188b67173a1e7c0ef83b116be252c123806902c2042c5f140e39092211c4638ad718222b3c2c28a5d14ca20d42e0883715c626ac2468b7916ca2aac5a88007188e213463485c9191617fc2e385c50c12038c5248b41086220ec493817d0e0624bc0ad84f9097a2fd40f78bb5177e2f645f68a2b082a12dc5088be917962f4a0adc00701c616142e0815d02fa2124423820f109a172442785ff0b8a117418083c704f60dcc1b583690f7a056c54985230cc211da0f7c849108e083c2e487f3109d05f64248847041e172442785ff039a1824425817d09f21fca0bec5c1108617244278849108e213442583a504f2083c10c802300022a4c0ad88d30f7a0ea4391810b008105765bc8ad718222b3c2c28a5d14ca20d42e0883715c62d945558849108e231c5248b411086001c218883b124e26ac2468b51041e311c4268c690b92322c42785ff0b8e171452781cd0c12014c61b801901661c0c27c84bd125e1fcc5fa8a1b176a2efc5ec8bed14562c5425b40e3800e212442685c9109e170442185ff0b8a16140e6860900a61f940be815d17ce1bb43e98545101e0dac0ad8a930a461984326877d01661e14310850f0a12038c37c415d8946211c10785c9109e170442185ff0b8a293c2c281cd0c12014c1d383a502ba211c1d3820f0b92213c2e088430bfe0734304805305c21fcc39881e907de13e40a189af042a20ca0aec0b30c5e188427c8b67180e07ac0ef80e3040a1b0c29183f502b6052c1d887bd098a20c404983c30f3e01a40ae816082fb212442385850b82083c2e4884f108617fc2e385c5149e0734029884b04f20b8400c8be70dda0f0c0ad881502c22a4c088800116650576085850a81c71bec37f817c81670e9442383a7041e182410c866300460c6c0ef885f03de26bc4658bc504860f2408581608047240415a83b08033211c42582e1109e09e4107884300321fb41d387f3121e2bd40118902800f2b5c6088acf0b0a297453288350b8220dc57189ab091a2de44248c47109a31a42e48c8b109e171c2e2883d148e001c19287570f2a23fc61b815b0f820ea43ec87d7108e2d94463820f15560c1c5a884a30e0609445da8b3f125e02cc317862109f212f406a8bf50e6e286c354893b104a318462889f914562fb45e58bd68167212442388c715ae3044567858514ba299441a85c1106e2b8c4d5848d16f22d945558b510e062cfc497820f0296056c5a085c91916213c55688430bfe0f1c1b9835117ea2cb450d89c1129e2ad438b883b177e2f645f68bcb0165001e41e85c70b8a301441e884d0b8a1824003884b01c625cc51186ed0fa615144078a930a4609c423640e39092211c4638ad718222b3c2c28a5d14ca) (ReplayFast.packedGroup 6 0xb2a191c8470fa22a6c4dc8bf886430c8419186830d0a2a4a191c8490596212c13c832101ee2bda190c0a1009e1d5c19088470fa21efa190c849008a0284027884b064228cc13e432190922cb4165417d894a29e20a9c7eb0f8904be0d481d280b3071413c81fb15ee04bc0888059155d04c659588f8809f05f4426804501420b2c42482250782013c42387d10262025448a85c702a60c8445c87bf0eba0c941b583fc86430284165817d109a21241e0804f108e04c42e381530eba0b2c4268849026201141128095122a0fec12841538d022a6c3b0853d064104c62e08842809f21344248323008a0b2c01e820f009e04c443d88168263212459682ca809f025442681531202008c098804e82a7023c0a943238b82210a190c6530fa2203c42683ed15f9096630d892e82fb0b2c42582791092011411285c1108621342e4843282a70c8c0a94095909a0c842f94093874e2212022c0a1107a1f4c02287570126234c35b86831015024e05080450eae212441e8a530fa6181c2a289670596096404988b9096202543e988d30eae0c2c346870109422bdc3434095965a211a049c25901420114424883d14a61f4c46981510eae20f43e982cb0c0e15144b38a4f0b92203c04985c51526148c0be4093966e02540494259814201143ab8849107a0b2c425827909622bda022c0a1109a096423185c50b8e170440a804484b30b2c424836704b22cb442343678e66210c1658479101e212442683c1107a151423d884d15fa0d9c4b8447b965a211a12cc83d0a8a096223cc84b0b82210c1658279109a293c2e48ba68143028420b82ca8143028418a82ca814311e40508848816b089405a4479907a11e4004884888f311e44258957086111e623c8417059511e623c88490012028441e44799086212c424821f0ed6174223bc1cd050111ce26d842506c911b60008a9282b7014442181c5109a056c235c843022e15420adcac51086213405a811707f60f04097819102b5118e41e87d314f615f43e288fd0ebe1a1454940b5909a22d42f983b0808b210c0e282cb07f6045c47e83c3107a1f4c4ea8a7b11a60c94022888f016a293c43a806111ed117e26f86c712a5028605082ca82f315740bc425184a2213a22ec5c70b8a12f221ac72b11ad072e20983f9039510ce4278277122a2e9a0a9c84d07820c0455d85f3022e0ad440b8153165e2d4a218c84f04f2302a003c4d30c122dac0038490873718241cd43ed86ce1df21e5c1ed11350e6e251873d08a10b1e00586e7152a0eaa0f0c0cb14ad06ee1cd81ba80c71f1c53282c70e4a078403143c794e61c941ddcb09076f0de40da43a38d06225a0d4c1a90a150cee23d88d2837b16c42dc81bc85cb0b9420782d886570cec19583dc870b1d7c2c4437993da14bc4f5436b909a0c3c1db8337111d0da63eb88d2867b00f41d381df0709035e28f80d685ff2b0c2fb8ac085e3008400f80c285a304a409586b8848f212c2aa82468597172442742c78b660e420deca5f0311057e0de815f0d490ab63598a0d0e490a865158c8b0ee50a5e30587cf09fd09ee3e9827a84fb211c01e82f303d22f4445688e281272bd40498b3684f7181c5f04259907a181c2b48864848f126c36089ce82b701845be40cb848e133426780cb02b621342e2895084a3198c2ef4247848e1704421424782b6032c424884d00a60e241238a9302961e9c27e80fa848f21340ad80cb07122cd210ac6751179056e0ad85c9109d00b64248301038a00b20adc15b082e1714065884d00a621242e085c710862a6c10a84250992133c3ca87bd060207144bf802d1079085604b8280805b2c2c01642058a6a2efa0fdc06717e107be22f83d082ef299441a415b8b8e05dc42580cb149e17042e485c51086213c15f84b904f20c9418d831d1536056c264897f107a1bcc424415b82ee07bc527884b0b92213c13c84b9063a0c6c2e088430c1221240ad86f283df17140658a4f1096172415f8a9b09720c944bf883c80331a8c00c415b920228f413c890117be056a0eccb3f086a07ec4cc8a73126a2d1a0bbc09709a60a020adc07500ce13f455888c88267172442740cb8196172442740cb8b8e170406540f384320582065c84d02b6212c2e48c8b0e062f2c55688430c12025c09985c515ae105c25180f317ea2d9442380531092083c24884250992133c0f689d70f2a148c5968301038a2b3c174869701962dec0f3807702ee1fd442488c716f231a45da8c47109a050420483cb0dd2142c48f82570cca0eec49487750c3630dc4968a1b12762a54412809107d905de42584a30aaa155c37285dd0c9221ac484406f955a01ba099c5c10c12056c42584a303b21324079884710922cb42128301041e27940f38ab313820b3c4638b790e06275c32a884317ea2d940998a9918d220f45238ad702ee203c3ba85450f4617143268b7083c31e744ba8a9082ef30dc5e58bb50f8e0e4441b8ae313560ffc30d892d14362ab4623884d02ee0de44338ab516121e720ecc09705010686423820f04ce2d320c0c2250cc504ce099874e82fb19342364177906e26ac571878c82c30e9434583b082b705840ad842501e6211c05d884882c31724427415b8c12025c248413b89462292079c09709a60a02020c0411095038e0da896a817f206432040b395222302057c84f063e))))) (q (q (q (ReplayFast.packedGroup 6 0x209c2ea412d937606a409641af909e1b243b284a8810b29bc5388185031205fc04241ab88560a820bdc64d062104e62a287d3070503ee3e988b2808b30dc381892f1632011206fc6bb130903761d7839081ab31a4272409d835e06a204acc6109f500e601c8846809331244268bcb00ba25b45158415177e2f4c024408b8e521854510404994262be43358048810b0a8c152885880b31f4c3ec83a90355012649d8360806f20f409c87df0889001e00383ed062a012420b84031091001e0248037000e1172022ca1b14560112003c849000e023c4e585c11085011661b884d189219ac1b3400796c2021401b8049008a01644248051011e2c2c15a8225005a0c8c33e83890b8e28141df8006810b17044214059808a21345878059038a045c1fd8849078202545d18abb07ca022c5978be480b31704421404590920fc45e581c5107a00dc1ac816b108e231c07e80490b9201443818045186e1bd404780fb03960c040d082e70b820ad40678aa901ba037c2e38bbb11a602141d4871915722de452781891252171402c8b0f09660fec132888880b3311c0ec8bb50c3624b456b89d7148e05345678837107a05ac5b28c6915c601644eb8a47029a20f403784a3168203545f98a5c80b320ec2158058810b012441e835910920fc401b81c500a2023c18080cf01be0374022816b0342072c37a88d307522ae41e483510216234c1d481c5140e1ef45ee83c302f6058c43e809d010a0d140f585c508bd01665df896d17a6129c02c41d983b20fbc4f143f18b82210a1acc849109a2c3c1ac8ba315760f241e5c08f0da10d662e0884280d72efc0358c5918b60dec1ac405992762c5c4514049879600dc1f6884b00ce212402c883d04fa19f413c83a5044a25f41d88a2f000201221f6c5c9109d0d661848a1b17a60c8451585d3127e01ac13a8c5b092a1ec412f8bad06b10f2e2e0884280b3172402c4349813a0d221d7c975138908c612f849480d70c245e98a1b064201aa01cc03904ce08c20ecc84703d20c9418e8a1f03b220e21b5cbd305a226da0bec14d12ea05f2035c93b1456228a02cc84b00b202b42e0884280b300dc02c884b109e09e4022816b108e07a4035863b075e287c1b58306875f20e41b5c3a917790166425884f109a170402c8842854324b44b68a1b05410d8613a8c6106c212aa09cc83d027214fc2d688be86cf0ce4451436189ca097a1aec93f067219ac62343599426139461d8992865f30ec197430597d20c1219dc88d18bd0ce64fc893c865f27e4629432197b22fba184cbd712610bee5eb8bee85af1fd4373400b80161b9a13acc8b122109be64583f084bf322c44f423d8b2a20fa110c9d7061101b6265806c843b18a443b421b956e0efa0fcc4d11141078637d84ba83b308746014149829207e20dfc671109d06ee56c884a830314444204175950e2112086c20f04bd03c620681ba816b171442240ad815a213a058c175108502862e0884480bb2504424404f87221e7201bc0370b92213a024c1e1178500de4248037165a211a01bc0a1006e01242e285c7179a2a6c0f040498092211c59688488093013c02488b900ba0ce442483c10b920fec187821b03e61d0c1ae8333149e0ff202ec83d0672212411283a50762170423540498672013c41e83fb061e172442483c1030208941f1815504360122027c0a1006e1f644248009067501260f9874306660d7201bc339109a045c18783fb075e02c4424811d012a2aec1b081bf011e0ce44268117061e0fec424811d03b222e40278333065e293c5dc840f0442211c0228339109a0c3c1fd884903b2103c45c8bb9149e045c08e804f065e0ccc110842f1916171420980f115ae0164050800918d22aec5d18bcb0cd6171c3818c370fb22a6c11e83a5016a01a408688a9009200dc02e82750d56115211ecb7916c62a543378bb5155a31245fa8a4713be0244373866506b22d2c494861b125a286c49d882518c231444fc8a2b17da2f5c59f8aab15c6292c11e41bf907a02341d28181044a02d44a5891500d204344548049006e0b5c20980f100ba09bc0df8a1714ed0b5e1878bae847b21e46004221909a045c08e836107820ebc173820f06d60b5c11e82fb00720d9a0ecc08f14022ab44248b37176a0f2c4238b63014200246348339008a21341878095179602c43818bf515ae10bc6458a950cde08843618181148e277c04886e70cca2de419082ff00e2292c52e8ae314ca0ffc555861b03b21e6a190c607064108860aa800f04422a2a1e5cb2d10910dae4268117023a0d841e083af04c6099c1b3c1bf13290cf630587d514410ce65dc884286432b84251873d08a22552058c0b1108e2cb442440b1811e028419081c5067a0e24424830100a2033c07d84a30e7a02c419c8b0b030223e219cc83d06720f2a19ec321038a023c426830f07f62124368836502190c862e08842821b21341e0810c814302844238b2d10910286424884b014220f41908279074a07ea190ca01108502863ec8bb910860164426842f015a0cea02cc3ef04f20c3c027c42f149e0ff2022c0a10596011402787570642016442485c11086171422e808f00a2171c40a802d0f7901661658059108e2cb44244323908e0e9419e83b080b30b2c0228323009e07d402c884886470c8402788430b86173c1918849165a) (q (ReplayFast.packedGroup 6 0x296c0ec8843102e212c38183fb176a31243e38ad714ee06b44d58ae313ae31a410a884b0946182402583a708aa2134187820f07f61aec39585a1114a293c1ec81bf0a720acc4d08232842b2fd45e58a75152a2a7c10a840b0c360a845bc805c8093212c42081f51086213440b845500561c0c1fd8bb515ae29dc4eb81ad18d229d4024884b101e128c26982970d5e2b9414089130fce23f2024c9c10546296c0ec82c716ca1a3c57183ff0c362f2c4968bf516f22a5454f8215107601220d6c04b08aa213418f841d14fa0f620a4c17313ad00ae22a804b005608640ad402b9086213440b8a5b08aa2b5c235838313ae00ac4208a9513820a8c54f82150c122e8c18784170f8e26ac0ec8ae318d2103c180804b041e22e42098aad176a212c5bc848b091a186c02e847909a62c045fa82dd008a2efc41d8989068a16740a482ad115e2e143928323075a06b223cc843109a205c52d845515ae11ac1c189d70056210454a89c105462a7c10a860900960e9c5d1830f082e31a41fd8a4f113a0bfc1ee8bf507e6212c25186090602012c10786bb05720b342768435036e2294023869d11750dc6025873d0e8908565568ab5042a210a17fcbb513820a8c52d81d915c61f1c4d5848d0c362de44208aad1086212c02e8045177e20ec4c4894d068900ae4208843109a205c235802b1492012c426848b1086115420b87d306e206d44258703176a270415187c715ae26ac52d81d915c607d45b283ff0c36231c5bc8aab167e24bc23c8bf518d22ab46248a95153e2ad4539883b177e2c64515841505fe2f2c5e9402b90961c0c5da89c105461f1c22a8ad71356296c0ec8ae3108207d45b283ff0c36012c4638b7915562cfc4978843109a205c23c8bf508d60e0c4eb841718d22ab462484d500562ad4196883b177e2c64515841505fe2f2c5e944799096203c251841709a60a5c57286af08da1b2c47e446d8c3e1814248446b8b922102230ca6f14e2062c42a445590820df442243718c260dc2211c84b094611fc1448556878f2c6c3704215829a167410a42ad955a210c4de83c9055a2b6a1ddc83d0c26288a1dbc3b715b50ebe224881082fb05f415143718b32113c5f0414988aa1f640a4434f971616c4457434593ae0d1452d8a49107a27041a7837906e10e8629683468097293c025434f9492275c4e08a5b068a0d64439404b8096213c42085c91089053655689c114920e4454f8ab5108620f4539832d029a10e409e834e873327041c88a9f156a2b2c24483bb0cb90e164f585aa86b3275c00b8358842b27041e38214809f013c55a4377929a29221a3c84b088a0d1a1b8cadb0b7e1d4a1b7c84b061e0fec220839886db212c39e85868097012c42440978c12133c5b58097092103ae42585550e7a128c4aa83d1050e2d14344404b908a21042e48847108221140258b4301d60e2454940eb9082211c02580eb108a2d0c39e84a3109a0fec18783dd07e60fbc1b688471082012c4228b430d7a2a4a1b6c7a30c962a4a0dfc3fb061e06fc29c8b430e7a128c22087a30c962a4a1a3c6590dc500ae4e082a300562a444f689eb141a14a456a40eb908a210c2e0884081231e8423e406b87d20fdc1ef404b9082012c2e488448097012c15f884a8097211442085c91096211c13c88410c1231a45db8b6313821f1c54a809108a201ac425884704f22104075884b108e09e4420836d06de0e945d380cb16d6012c028806d005a23343b38a9281d720f43ec85c110862e9c42680cb11a62dac33d8a9280d720fc52d82a306261a3c4b48843155a0dc41f78ba7109a23543f583250ed21d9c51483dd03da12445e18bcb08022b5c2ad81cd0c56171c2258b6b08ca2b8c4eb89f100a615fc2bb8b7907fe0c043ec83a90faa1f2c538861b14920d142308b6d17020d1c0358bf50e5e0b3431384ef0d2e017c2f285e10bb603ac298834d0d3e108a1b8c3850c122a4c2678b6b0d0223f42c1849080db11b4480404b9082212c13c836f074a211c264884b174e032c5b5860916b212442e2800100da140448087a9085a2ca4597804a86df21042e0884286db212c13c8841109a2e9c2e08842869b1584383434793822b443f083af0ea5012e4be87a909320efc00083b11666012c17a845909dd0bfe5098af9127e09d424a825f09ca0a9463042ef8eae054a15ac887172906163cc832082ff087c4d34173899218342a040e986da0f2205cc3a1068e0d3405c836f079102164258a6f14e20614042817f05de0a7a073c20f04322e2201dc0e71552099c01d817281cf316462d837115520ddc07380e8829b053454f89c1156a29cc44c82ff0569118e424825308de19e222ec4590f3d093e127884688a3024416b4433908e0e5410881e504c220ba217c325118a100e187894480d7311c4268c3700ba01aa1f8c05311dd024e133809281a31e5446a404781a2011c1e440d181ca03421f6c14110d903a60748858878307342cf436194b60d8441f434594b620fc4e0883d149213541a240938076024a1d7c9ed13d62834294819287271f2c3f38b48868b1acc4d2834487071324314882d09210d9e294839286c320f4523859d14cd0d6658486d6868b270435989790cba2ff40a3886c86471acc4d2865c86231f4c3e242b590da1972152c66b14310a8e3e38bce844b211c01e8a1483b3) (ReplayFast.packedGroup 6 0x311c4c0893b10da09d439284ab00de12a20d8c04b09320e9c421809b122a026450f880f108a00ac10785c9094618241fd8a6907ba0d0417e8261036217a43bc82ee83fb211401587571096012c5ee81530f921f3c268842505d207f2268c84b094618244b184910c9a244c550447b884a11ec0f64485907e13242ad4173938213543e380dd106e2b8c5568843108a212c2e48703176a0b440b985b913ae117e03784ea87ab27043e3883715c62aac1688379167e10e44b6806f1456136a1d6c73712c908ae19c83fb04ea311c115422d89ee140c5b4822c822b04540f3858a83fb212c25185c503da07f40df439f943e084c289890c861326dc16c8bb7129a2bc2074c3ef03d22c1c1cf89f501d22b4a15ac4d1075d03a65068b0901d22c1a0d2c54709dd0616285809d07aa27d20bec0f7173d0276421850b021602740d2401793821f1c0be883715c623c44d583ff176e2ab4015898b136e0eb41848485030a286c0948a2b10ce035400b8aa305690c265db8bcb167e0c2450d89b7090a06145e9859114560aa422f43b780960b8428443598dae0d641db4509841e2892282c24515d50c463f58757062106ae52d89c109aa0a8c41f806f12f206aa096c6bf0612121450d8bb712761c0c09641ab94b6270426a82a3107e2ab4196806f0356013a22fca13069f117c1a742f585ea24e2102c35704090d3e61b80d480c72ab442189c101ba01bc1a7806288bb311c22e44ff9456035227ec7030645136e4c584da8953262c254825e814700ac4e08c370982174c509835d17a609d44db84ab06ae097c3a980a3086508061008a2689e713cc42544fb9096128c20086eb0a721aba27ccc3716f21f1c4d5892916ca20dc5718aab167e096450d89d7087201bc4c589b7163228ac2608a1317962f4a279c5570aaa214a275c9c109aa2fd4215896d145613045098bd3136e0d5c3a98b0906f206d456d8a950d65011622781e703a20112274ca2b09b726dc26d44e592da286c4db8bd31456284c06ac32f06ba09d406a849489b72f4c50984c089972f4c50984b0898330dc25844bb8bea1eac2b044b7900a2bec40e89bc896b1f143e086850f2912c6197835d04ea12ac06ac25f086603543358c47130d12a621989b708f912961878538816702cc2df8aca8943171c2e284bc893320f43e98a5889172f2c5e944898dfe1bec3658a8c890b1afc4db83ad030a08c223ecbf5164e2be21d1c3bb07461d7c40543a3907a0eec1d189d488d71f44235447b85d206fa23ccc5d08a90eb65e5819c854b0eb459f896d1456105452a89b717a6284c57c893f04ea0a942554231943628ac118446b8cfa1efa22fcaf9127e09d424a82a584be0a94219412d92da09d4515812d092908c62e98339088210cc118445d927625b413a8a2b045712ac096c5d30866097a00ec01d021604b200ac04f04550046008801515e503763e380dd054505de5218acf02ed09be631826e81ab318c06a445598c613ea220cc6104dd10ce63080d487b330f462643c79876224a1d6cb6f123509d6634827486132d44184419d833a0c221c1c61b06110d165a8892c866706744964323833a24ba17fc535128d0bd629a8bc085b32b445e042d7868a20fa00cc01900950ae64e783c6812f025c42242b3940e117a156c43313f9022e3eb808a85430c04490402b80562244420423f8eda1072015c84108aa25a4421802b109a09e45278ba6842b13444ff402b805621120e7c6bb156500ae01585c1108106fe425880f0b5106b6425872b0d76134c0e189a883572e2c4574115839e1e92015c02b10890126309872b08450116295848e80572124527884d08aa012c1078301108600ac08b83fb1746071403084c28057293c08a8c69008a2134421884b08aa0124187844107f6210429c8bb5138200ac5238391107a20fc2ce87c70ffa175452d84d501660b5c25a8aad15222ad456b88bd0816186c025866b186e0c041078c4914ee06fc5fa8bcb035627942128a75035906ae0df8bf5109620f43068703176a108c3ec8b6513ba06aa08ac045109a210c4258455061e11041fd88410a72128c025802b107a20fc107860d037e085442683b5061e0c0442183fb0e7a0bd44f282d9013610942ac828114ea27dc08a81cd10420ccc3c984c0842b108c47382f90dc608543eb87cd132e079c4898552842b212c251883d107e183421188e705f2155c37187b30fae1f344cb853f122608fc2c741bf9096128c41e860d0e561874357817508461f344894049805620fc42088e1107a183442582b111b20eec2aa80490d7a258a087c10f0a15012641e84491096203c25186e10c9a258a022c9c10f8e00ac52383910ffa175416b883d107e167452d84d5016612d45568a91156a0c04025820f08aa213442183fb176a212c20b8ad70cb622f4205861b00922fd4022883f005620f4306884b0fa628e447085551082128c1dd8a930d7a056a022c841061e29d40d684cf084a0ba40228a4f15d1011642585af0a46212c4208c69107a18345da804b08461f645b2842b16da01145768bbe835b2a546348ad705fe20fa0adc64d1541012622a802b107a196c025820f0c1a213442183fb1096134c15c82cd149e22745898841174610d431f850b08b900ae22a804b005608640ad402b88aa2134024866b0056210461b89c10546))) (q (q (ReplayFast.packedGroup 6 0x11b441b8491186e09c44eb8b7915c624a45558b3f04b2286c030883d149206ac4c589b7163228ac06a8a1317962f4a03ac051038a0c04025820f074a086448083b100460ba403a80d711e50186422862b0056054c42584a30fca1f5c4898196802b212c29188490602012c10788c71086211401584a315ae258c000838916ca2f2c00a883f14ba0714073883d148e03e4264842513ae0ba45bd81bf0496028c1f6806081f3012c421884912c6000400a883f01ce291c41e8a5d108a00ac425820f17960e245b285230602128c56b80f90282101c0a3870110da053405189d70eb6127c3b182e90bf610040638a4f112903e6422802b10961724421804b1092083c4b1800117961c0c5da89c10f8e0aac56b838916ca199400a8a5d01ba20dc57183ff170620fc073883d148e148c18088c709462fd43048035186e018450d813d01f2092c3748b7905d22aac04c809b167e287c48a896d0a7228ac11540a390961c0c5da89c10f8e0aac33280dd106e2b8c1ff8b8317ea30dc50d84d50096231c5568843108a172403184eb085606244b6810d1456311c051414d82b6212a030c84b0e062ed44e087c70556199406e883715c60ffc5c184d5155a21142e48bf516ee01bc215896d14560ecc26081731426195c5e989b706ae2b6c54a86b2806b20f40158767101e08a43e9854502f50056422802b10961724421804b1092083c4b180010712148c18088c70e06128c5da8ad717ea27041a0806109921094174824b002a039c41e8a471476167401a883d0b3a270451d8a47108a1324425802b0712012c46385c90e062ed4304892b09c627b427c403590da13e200ac84b09462124180804b041e211421282e9049613244eb82cf186e00ac3f589c10f8e0aac56b838916ca19942e4884317961d9c4638aad0e062ed45fa8a5b054620dc57183ff1706286c0f383f3029a05043f1886d03d609c43e18bb1002a101c42483011096012c10782e913ae2d94463884315ae211430488690ab2013401a8697173a2cf40c48567149205220a6c8490602212c025820f108a109417484c913ae00ac3f58bcb118e128c56b8609124a17fc08a8a9507a22e840a641e780561fac3b3884b09461e8c13887bc80c30d0461b89c10f8e0aac56b884b0056258c1c48b650cca21142e48843009621240008bcb0a46231c5568703176a2fd40f780e7148e28ec41b8ae307fe2e0c50d8061028204a40a3886d0cae079c2ee8a95093e256c4eb8a730cba10ac56d896d06ae13a20f3c84b0a46258c1a081ef00c21c0420388431092072c0e2802b07121d9c180804b041e128c1118a410a0e293c04c809b098e07ac1388a1f176220cc41783cf07d60272095c12b03ce0ada125c84b0dfa121a0e8c4d508bd052661b8bf510961c0c5da89c10f8e0aac33282a3106e2b8c1ff8b831436296c5568843108a17241df4117908a00ac3f58609022a079c0e88045089e18ac24781530a5a2592030cc3717ea2114015884b0b92210c025884900022f2c3818bb513821f1c1558ad707122d9433280e7147620dc57183ff1706286c556860900c2293c2f185dd152a1c44561895b0dd229cc215896d14560ce413a84ab04be10cc2e98c4707f61292030cad71382012c42188490002039c51d8a47107a01440e581c5108a00ac42585c9041e2f2c1c48b650cc21d9c18084a317ea182407c8a4f0292012c107884307f6045c18783dd00c20fac04e84b28293032c228853f049605241e8424b986e212c3818bb513821f1c1558665106e2b8c1ff8b831436167401587eb108a1724251860904960f445bc83d488a320f44cb884b005615c4388856f08b20f441d487cd0fae0ae42a489130b25039e1d280e685572a5422841ef908a00ac42585c9009621244b18bcb07122d941a08c370a46231c5568703176a2b5c5fa89c10f8e0a8c41b89ab15c60ffc5c18a1b03de0504094814710da195c15585dd152a127c4ad89d714e61fec2158adb12da0d5c51589b709950aae425870100561d9c3f5850704e21ef20f7c341186e2fd4425802b12c60e245b28ad713821f1c15189ab106e2b8c1ff8703176a21142e4804b10922f2c5c18a1b0a46231c55681ef0bba2a54561895b14e610ac4b68a2b0962284c5e989b716f2262a0f7cc3717ea212c015838916ca2b5c4e087c7054626ac41b8ae307fe1c0c5da8b831436296c42287eb0b9203e449281ef13ae18a41558a4909aa01bc215896d145612c45098bd3136e2de44c541ef81f22b5c54a884b00560e245b28767108a1fac2518609124a05340f78bdd02a61f9413887d71226141a1dfc1ab09d503e642586fd01f1053661b8bf513821f1c15189ab106e2b8c1ff884b0e062ed45c18a1b14b62ab442188450b9229240a684ea83df00ac24081ef11dd005641e8a470b3a0054275437793821f1c151883715c626ac20583ff03560ddc5b243419096148c42483010096083c251884508f6212c40785230346012c424820f1086128c42283411526193455088630e02131c54c8498868321144248b7903ea2d94425880f0a46068c01587570e1e1fac180804b041e231c2e4870309462ed456b8bf513821f1c52d82a3090a20dc4d589d715c624a45558b3f04b20d04092896286830efc000864d037e2a8443182e90e02249424c8bcb100a25b451584150362) (ReplayFast.packedGroup 6 0x133c001883f14ee275c06e825917ea1824248846d0c5600ac3f583011086293c45c820f155a172418882ef11fa29243e487cf0ee205445bc81ab088a27a44c5873705d226dc4e980651632201c51585fd07662a5416b8af1110e284c1a78c4707f618c4534403b986e015433387370e820ba425b86a9179600ea02acbb510961c0c4e087c7055621145a18b650cca0a8c41b8ae307fe012c46389d701ba096450d8843155a17242518055149206ac54a82d706ae26dc58c8a2b01aa284c5e58bd280c320f452383bb075e11242ce84d5186e199c39b874105d2188c03786a910a210ac5e5803b93821f1c1558665054620dc57183ff04b22fd450d804b041e231c556896d1456035419c8a1304ea2f4c24a89b704be10cc2e98c470c622a54599895b016229cc060838506ad000e4e087c705562b5c422884b002a2d0c5b28665099e0fd40258849041e231c55688430b921c0c5da8bf50c120c0406389d71796000c0e280510076199c17484c701320a0c2ac8a99143e245441e8a47077611241c88c37098a20dc5758ae307fe2e0c50d8061077630dc4258703176a27043e382ab108a2d0c5b28665148e0e4441b8ae307fe2e0c50d883d0892210c08881c50b92012c2ce8a0b16f22aac59f896d145613045098bd3136e262c0378439135a22bc2f880c9033d018652e80a309aa27ac031852900c100ee424800300a2210c0e581c50096211442585c91796031c18089c10f8e0aac56b801516862d9433284cf07ea083c556870309462ed45fa860900aa23cc41e8a4915d60e9c54c807507220b9418d81df106e00ec1f182fd15c62a541f38afb0a160ffc4ad8105003a2e0c5398337085630dc50d8a4f01ad0326080809f079e229a001c04b108a212c2e4884310922f2c06389d7060227043e382ab15ae00545a18b650cca083c4638aad0e062ed45fa883f14b60a8c41b8ae307fe000c5c180c90cce0ba426382870506033441f884510962d0c267804b041e00ac3048757101e0eec0d1880501ca05040d889d881cb012c1d3884b101e068c10784a30aaa0f4455082b90ef62a7410485e8819b30dc50d80cd13821f1c155884510962d0c5b28665054620dc57183ff0e062ed45c18bf5186e286c025820f118e2ab442185c9096e03744b68a2b0982284c5e989b7152a256c53980e6819b20f4523859d03a1032641f804b108a00ac42585c9108621245e580c713ae0c0400a8b4316ca133c1fa820f118e128c56b860900aa23cc4f480f3107a292422c81510d8623d40e783a7173a0324263809902920b7450f8a6f14e2062c0c483e3168a063c43e807301ca082c0e483f9019a07ac21b824905f903ce015884b0946211400a883f099e27a40a880c90096015441e83a71492000c06389d716862d941fa8849118e2b5c07982850ab22f2c50f8103029225e427940f38056212c2518845002a20fc26789e902a203245a1804b00aa20f41d38849041e11645ce8a49018e275c1808b6507ea231c4218ad70926026450f8b4505f225845e5814881cf2de44c540dd93821f1c151883715c62cfc5bc8aaa8193212c4078a830eea1ddc482400393821f1c1558ad7108a212c00a8b4316ca1994151883715c60ffc52d883f018e275c4248301099e012c10788c7155a172438184a3176a2fd43048129027a000c1bc89830386110c39282e916f213140b2806f1556262c0ea828308562f2c1a289b712da2f4c5158a130766130413d81b11492311c3a982a4818f21241808845002a133c1fa804b041e210c425860901ce199c17484c70192031c1438283122a037454c883d08921314280828081bb182426780dd005620fc3f58b69160604642a681a7080208b4455875511ba17ec42b40e7899e23cc280828081bb110c22b40d797ea09445e583fb08b901860de84ea802b00540938bc2802b212418089c10f8e0aac025820f118e210c422802b1096172438184a3176a2b5c5fa8523002a22e4549800107122d9433280610992109458089d705d206fc61b80d7038a01445bd80cf179603cc41e8a4701ba212c251824b00561d9c422860900962f7413888630dca1f8c40687e50256244c1e884090a92130c065859281bb0e4452e8b79106e13544948ae300c62e0c215898b09c9035e425852309462114424801515260c04025820f00c2109417481bf186e092c45c8b0100560e243b38ad717ea20fc3f58bdd04e2218c37287e31012203437d80d7107e00ac42281530fd613244eb884b0946037452485630fca045c21e83d081bb2ed442587030096231c4e087c705562d943328b7912520a8c41b8ae315562cfc12c8a1b108a17240d5898b136e2c6451580d514262f2c5e940d7907a1f944cb843d022e1552030c9c10f8e0aac56b884b005621144218849002a2a4c1c48b650cca000445c85230602012c46385c90e062ed45fa80d700a20374015876700022114304804b17ba29dc236849104e2018441e83a5043201b40b040dd94ba037441b8ae307fe039c000804b041e212c2518609101e19340a688630e022ccc1d2803481cf30dc03a883d148e13545bc8aab167e096450d8bcb12da28ac06a8a1317a626dc0c0898a81af27043e382ab15ae212c015884510922a4c1c48b650cca1d9c29183010096083c46385c90e062ed45fa8609107e0a8c0fe8bdd14ee)) (q (ReplayFast.packedGroup 6 0x210c42488c7108a00044258b7909a600ac2e285c7102a234c1b88b6513821f1c15584350ace29241c888370d1e24a42518609114a083c00883a7173a12f44eb872b03861c0c5da85c9155a30dc52d8a9504420e64478842b131613f44db8b19094e2b5c16b8af1110e2c5c06a830517962202001c04b074e1824001813b0465004642280010022134c30488ea802300041d1884300561d5c4228001146621242e285c7102a2f7447e88d3107e205c22387770196086c1fa81f9005600040d783a500960e9c008802d0046077c15d4011908a00040158475107e06bc02583a70eae11ac2e48a4f0c7617142e38815097a234c425877703d209e41708ba7043608cc06581f880072e940204001908a00042e4884e8003012c0018001084a02ec42440018002211430488ea8003000c0258001084a02ec424400180060fbc02581e900c6103c209884500c2210c13c82e115ae2fd430489c10f8e000441e8a470c8a0e441408a4f0b8e20dc0e68ba715c6311c00e8b6510922de4463820f002202ec5558c370132026c50f863707ee03a400b804b000609e4030806307de2114000883d003a0a0442480bb0136026450f88430826103c0088609149e191431b83f701d210045e58c3716ca2b5c4e087c7148e0e4441b8ae316f22aac0288301041e231c4d583ff174e311c0e68aad05c22fd40158035075e112439b87410d9e1314280826b15d6275c127804f08720ea438b829d0ad6262c0ea812d04020dcc35440358e06012c42488c717960d1450d805116f22d9462388450b8e1714140864515ae00ac4e088970f2a148c231803513ae013c21c871713161afc096896d18b2316c51587af01aa24d45098bd305b22bc43a98a5d0fd62f742c0828a802f01641838bb70d8a06ec59f842d010a015422484f10ad614042bd8a9513ae297436c801680ab212402883010096083c422802b0f2a01b423781530222095c31681630692142a01ac50d0a2a17aa00ec845012e006404e40118096083c304883d149e19140f4827905c20eec2a287d314a6225c07a8459067e0cc419581e30f3e0fdc133801d0792101c01a81ba8003211403180611086000c13c804b05c20e94424820f01762ccc000809700d9000618d827900960a0452780550c12172413c804b03d2083c17083a7105e099418d820d0e621fcc00080510602210c0e2809307de103c2098281149e016c5e1863715d600441fb8b75164a05c40d4887103a6042c09f816c80ab01543f6409d80562f245e1405b80960b84107873108b207a41d3882f04d218243f985190a3e146c28e85170cf2156c015805b108609e41408a4f039a027401583190eae203c4f486330db61b543a085430efa1f244e98065014502760dd8041013a22a40b483f716ea04fc09740a38bea201a031c00300960a8442440198c120dc400c4061955a210c001827915ae2fd44228609005627043e3804b107e296c151883713562b8c031883d148e167426a806f0816028c61b83ef0162104c207865b14ea275c4248b79118e02ec4b784250132026c44e8a4f143e018431b8c4717960fdc074875314aa1afc096819d18b2316c50d837b0f622eb44b68a2b01aa284c1848bd28163000c02582a11091028e01587eb00961d5c5cd8b3b10b9018e422883f1086000c13c804b05c21824424820f01760c042128099013629dc44e8063108a20fc025800310920a8453b89d701761094140862b0c12171c2e2846d10862274527802b14ea026c04c840f0826083c4638ad713821f1c151883715c626ac3f58a5b155a09e41708bf50eae169c18882ef0f9e2d9452487c90e0a2de424681ab1556262c35f832300c2311c0f483ef143e208c31b826304ca2f2c1fb8461160e25b43a98a2b15e20ecc17a834e80c707a41f783a7143e27d453687ed00da24041cf84a31686075c3c785051045018605d809b01320a8420784130602083c421827905c209fc1fd88b5166629a41fe80b107d201cc06281a90965004e0098099124500ee0158527162219ca001c8450b82000a00aca731369000e422884b0b921c0c5da8ad717ea18244e087c70096210c42488c7041e0aac00a83f5099e2d0c5b28665000622e4209840f0922293c0e68301007601440088c3700aa20f452383af08920e4439b874105d2131441b80990a0209ac5758b7915c6287c4eb892915562cfc12c8a1b00c2073420784130096083c4218609005618ac2bd86230ae215ac40988090dfe041c2ec83a9083e1eb4453834b079a077c04e802304ae0564485406194ba1354031898b136e2c6451580d514262f2c5e9405580a20c040e6840f0826012c1078843094618241d3807503be0bf43c7850115d602741e681848023014418081cd1686133c025820f1086128c304802b07760e9c03a86310636076c00881df03ee0bf43c782430a022bac285809d1152042c20081630e46160447d403b90920c044228609002a133c0018491039a22e44e087c715ae212c5a18b650096083c01585c90e062ed441f8a5b054629dc236862b106e275c571806117ea2b5c0258849118e005442280030c12133c248883f08da29dc4eb884b16862d943158301039a210c45c820f005617243818bb501ba00ec5da884b0e0627043e382ab15ae211400a8b4316ca1994151883715c60ffc0258849118e) (ReplayFast.packedGroup 6 0x7ac0db40a383d60aca024c089108a001c41f883d002209e445c8a4f011617141fd84a50b8e205426984a302ea01241a886af0c3e1f3437f855c8113004413c884a80cb211403285c9109d01ae5bc898a80cb21140328845000e20fc42380111172212455e887b011e09e44258287041e0b9c42683fb0c12134c3958ae50b82128c1408351149e073430f862b0e9212941b289a10d5e1bfc0358adf10460dfc087406b907a259421140658b82210a01cc441003311e400c402388822f4c0118494805f04f409480d906ca1a5c0e683f0802f2c5c5e58bd28023211400885c110850046423801105ce212410788f8802300bc00880170072212402ac847108a001c41f85c900d6264414081cd0c3e028c01e8089186e01544228007107e0a0430f81cd00061aec43d87eb0b8a022c2e384b5102a2fcc3e685630ace15945ee83011226046c029857f08ca220c03b85e70e921574032865909761bbc32f877f07a217e41a64055949221140038a5b107e21ec4eb8b4117961c0c42388c7176a2de45b28ad7148607645718aab167e25b407e89291706129c1d3803d155a0b9c107808f096e22ec1b2818900de262c4db8bd300aa2bc40488ada814720fc42282810c3e1aec3f5883d0b8a022c2e384b50f9a244c251872b0d5e20240bc4091952a1aca044c0030d761fac459880f0b8a1d5c14b88fd02de0ea42448091102901ae4228007107e281c3908bdc80ab2f2c38189b311020c1406a402f8022211c0d7806b109100a6014802e8033097c24a4011908e21241078011108a2134003883f10f603144278849161e2e8c42383a7007a2e742a5884d05ce125c180808f0146023420980950f3e1a5c54b8263048a0152008c845000e20fc0448017176a212401c884d10f61c0c0628b65108e03f456b8a5b13ae006452183d715c60ffc5238b41152a20f42ce80110856171c2e28815014a30dc12c866b118e31245bc898b136e2c64253893b04ea125412f84330ba6122c58b40c58b92211204ac84705ce023c3dd823481132114424884706fa01ae20b8496802f212413e806b108a001c41f80c50fd621ec044884f00ce211c42482f3107a03ec00b82810b8e073425a83a9041e023c1b28094818b02244268a4f174d029642288fd107a1f4c42d8a7b09be15e414040898b922112035c849108e0844052803d04720994131803913c20a54147829303ba0bcc01880c7109e019c0788915145a01ac208822512ee02240e081b901890296063884f00ce211c4248211038e2114003883f107a181c063884f00ce211c4248211149e033414080cf014a2114003883f0192030441e40a581960e542af83ef080e2b4c21d83df028a10042bc8575014a265a067ca4f018e2e9a066c845107a031c527806b109e09044248067108e084417980cd108a001c41f80c10191033606581e9159207fc2398263081a07041c740cb908e0bcc1ca8094819321342e58844818f1724422403980722124423820f0bad00e6424884b04fa032442780c7108a001c41f8849108e212c179883d01961fac06085c503d20fbc14f81bb0b8e00e425a8815075211c44ae40cb9096032442780671092211c179884d04fe06ec5d18ba70a16064448a8213139103262e48844818321142e280c0818f212c424827d108a211c42582f3109208442e4884f00ce07a41ca81bb0106294c04a40c5908e0e743ed81a9030d030618b811f024a225a05dc537107d02c60338bfa8147211c173803d041e239204ec83d107e16642a9805a80d701ac42740978fde021c4f389bc802f137c26e8016812b0fbc4f18bab143d00e64e3817d0071024e5e98c3707060c8450d84fe80b32ab44218a5b107a291c02c8b410e2d012642586bb0091024624d82b8810b037c425407b8fb22b74458807b0f8102065da842b01020e0c1184081976a10ac4c58bb5109625b417d836b0b6d016e41e84530b32237c02d407b878601d64df83e480b7016c41e406d909a0c3c1fd88fd0ae62122031c0b912ed013e1518a5b107e1c9402789a511a101863ab809080b7114c2b640599486296c41f883d148e16745a088d080af1c0c58c405586be0d6a028c1f312bd010642584a3084a07b44f281be806b1cac15a402d93ae2a5442089c106b1008e12f8a13119e0252005c3ab00150076413800a803305dc4134011982622f2000c0011081000e3a6860080032114000800309a618244754003805600040d788450c12210c2698003107a293c0b580110096212410785c90b8a171c40a88d306d20ea43e6801903d20fbc13c82e1149a0edc5d387150cf210d40d28299037606cc18383c90e321c6c18e831b0e7e11c4204883f07861fa406582151526198400e802b0a32268c38488130ded007601180250101006601588450002205446987cd06d2134c304884b09461cac35d84ed06a21d343a4834704d605d200bc5c517e5000e0158001035e21142698a4f0022012c1d385c50b8e20544698849041e005c0f483ef04f20b8400c8093121e1cc40018459020a27d421a8299151e0d2c50f86c50fd601ec02b883f08ee17c200bc04b10862124107802b108a00042e285c7102a234c00883a7035e134c304884b094613b445284bd06a20dc411d8017038a072c028807515d60c6c0ef82fd04660aec1318265044e2cc406740178096)))) (q (q (ReplayFast.packedGroup 6 0x14438080690dc20ae40f581431641011e01a884b00761c0400080370006105c2e284a30c1220f41dd8069029a258a01dc0170096000401b8003082e00d42e088431096011c028806b006e000c00b80351096011c02580010422105c01585c50082182418084910c56187c52787570fd6128c4ec80550386199c3a082e9098e00ec04d809905061e5c08c818280d701ac20e40518002105c193832900d9004e1808001082e012c4748219002620a2023c02b0eae203c304883d0562238409c4041859e0a1c1808040806b000401b8003171a012a00bc001006e105c025883f002e000c0258001171a00da00bc84b062a23a2004c5d3002d000e01b8001082e00dc0018a4f0002224418a84b88007000c24e8407006e012c000821110961c0439586bb086a1abc3f187dd08b20fcc0f5869d062a27ba001c4d3005601cc4258003006e105c000400380060e2459a40038c12002402580731096128c45280010422011c5e38b65006e0c5461b8b7900561724269872b03861ba427684350d761c0c5da88c713820bdc41f8a5b0546000c3f585c10942076456b80b515ca293c2488843155a275c57185c706a2073430f888b06ee2aac5e5874909f600a459f8b8312da129c03a87b50f2a18641fa8035068e292420d8375035616944c58051136e2bc45e98881162e0c1419c832f007201e44c34075806e000424881cd0052212c39584a303861aec025807b07ea052c03a883f00560a3412683d080f7212c39583010946070c35d804b00020e74108802b12c6086c12581eb07a20bf404182bb081209942858a97126d01e66238075883a04d405740478c12134c039884b09da1aec39584a300960004004839d042207d44078b5b008e06b417e84090b8a1704285884300ea171c25e4075838a0c044bd4047907e01cc53188430c12134c42584ed0012012c25188a5086a1aec3958001073a08440fa880f16b606b417e80830ab612442048261055e073415d804680e7000453a8a4f057d002641e84d3000200ac039884b09461cac35d80350012022c41f87eb000605d457288970c3e0d443b387490d4e0d1a039ca4f0c8a0afc000406d809600041088a8b171229f455f40698096000410882870a4611240b240559096203c01b804b000208441e8855503461944143820a80a3000418a884b009627044eb875313d628345848ae701da03bc1e486fd10fa280c1aa403d86c200b201bc8450b92213a017c83d08a61d1a00cc845003217044214019908a001c41f8019006e004401786bb0e4e0cf41c9803d108a134a01ec69105021d343a4861f068e128a01bc845000e20fc0088019005e21ec424803711aa0e2450382810602023c0e68054806f21341fd83ef108a001c41f8011003200dc13c85a1149e18da017c5a1007a212c4228007107e006443d80110cfa0b0c16082cd05c6104c20782c907de00dc42483cb00d20a040e68365005e01b446a8a5111a61d9c1d4869f00a2293c4b183dd16d610041fb80530afe1a5c3c88977015207dc05c829b04b6041403c402f8cfa20f4017852100f501b61f7884d174601b419a4069908a134a028ca4f174d00f64258845000e20fc0088019006e10c413c8845000e20fc00c801116fe21341fd830f0e5a06440588848806f0c942014019807a212c0088019108a00dc1c482810b8a27ca01bc84d10920ed41fd8037072e0c5400c8845000e20fc20b808f043e0c0418189a710f604d453e828107960b6c03a8473152e0b7c552811d00a20664034406b94fa2eba032c1c9123100f64158848806f2114003883f00220064527803d00ca000c42586bb0e4e211441f883d0c0e17140388281084227cc3258a89010a00dc3088599013a17640ca863c80cb20fc038884b0e4e213441e841706de01763ec805a807b20ac4244019908a001c41f86290022006401e884b071221240e68301011e0156008884509a6258c33f844b00a605743d3404996f2017201ec82b109100be422883d0c0e19f43ec899b140e1d9c3348896805310441dc8b728033213442483b5063e0fec4228007107e18a40e68301011e0f2c5ab8074802f11044c380188023211400b88450022170442140178b92213a008c84710922cb400b8065109200bc4228007107e21ec008801710921724014402f805e09f4424402f80aa212a014c0310506245418a884704220e9c01e88b9050a0a0c0468a7d042e222c0c683b912ee025200bc849108e2cb441e8845000e20fc0328017062217143f585c7176620541d4873f00ca21240088847041e09e402a8306802f211c4248b2d01121c0c5b28845108e03f456b800714b6291c4ef883f107a16744e280a103b22b8c1ff8011179609e45da8b83072a21241088ab905ce025c0d08aad00ca29d4463887b0182275c61b8b4100b201ac21589b712da005c5e984a70092311c2e9893f005201cc4228007107e21ec00882c5057a0a1c03287eb1092101c01780d906ca1a5c0e6805305021c7c11e40739552110424a825f08f2261c182888115e2024456d4029811221144238007107e20f4050801104f201940608849062a29d445c8029149e222c2ac82c5057a0e5410882e7050e17141ee853907d6027c4228007107e21ec0328849108e01cc1b28a97043a07244dd8281014621ba04fc2ad0202042443a809f0696) (q (ReplayFast.packedGroup 6 0xdc1fb8007107e048409186390c12295c2678053113a1a5c02f80628153291401a400d801e003400c800117ee2122052c8411092028c425827900020b8c00c808f05a9028e42081331089027e1658844813b0044420409b81360064420409b8266210204cc363141d022600880eb0111000e00882070005025e39d833c812b004436f800281271c9c461409186160042046c9850021022e34c8010811300441b6884e810b091c008402f805e0042014c1c90051020e415801280b7016c008406180c2004202cc00700b102061c3801080f71fc4008407983ea0042038c071002101d6226801080e70234009406d8626287453540518ba600d649d8051086600d424a406b850e1b32005ca951082001c52d800a80d32a54420800714b60eaa008c011000500d601a825e801300d40044065806a024a02ac0350101014601a8274809f00d406a404b96fe213a023c0350159011601a8154808300d45d3403f806a0ff201ec035111500ee01a83e2807300d41ee4037806a18da011c4ad004500d642085c9108900b65e587031271006600c8002805700c42ac40259536256426b40238df61d2c2f34017907e16640af854e800f000c003884480272104001c849108a00dc0258001042200ac0018417002e00d442584a3062a0c040118425059e133426782e915660a0c14280130fd629f4036823f12d21e545908abf080a040c42181eb122a060c0f6841910fe04641c6828a802700dc0018001082e012c1088023059e0a0c0098315002e00d44258a770602109455982e905a60e542518609107a0284421802d028204a420388e70fc613cc1f981eb044e2c8403f8b89009a009434b8367046d00b60098003006e005c0008315006a212c20b804b11d220f41808211004610941698ab305d200ac30484a3005a1fac2e281ed0496265c01c802b004620f400b8037000600d44258001082e012c18a88e90c1229dc1808211084a028442185c503da198426684cf0f2a1fac55983950812282c5d0847f0e2611640e687b700a62f1c323805f0d2e0f240f5803e80730f441448045089e04543e687d709ce18ac1d0402d80020c5442584a30c12012c038822f103e25545ae82890d361062011c003006e00040098315082e005c01a884b009623a453b830113ae00ac3048a7515ae2f2c4e082a314b60e5461b84a30e062ed45fa82110b82210c55681d9149e17140328ae3005a0ddc5c18a1b0082311c01c8b650046050409481470e02195c4368725009e0cb4215896d145600ec143806907b6082c5248a9503d60b5c465820510ce01d201dc0351096000401b8003082e012c18a803916ca008c3808407025205040168a4f0b82210c1ca84a3042201cc1ed828314fa01b459080ff0206079427983c90cce120a01cc02b07122cd2011c609006a212c2518017000200dc00184170096004c18a88e90922187c315802300561ba40e187410e6e1aa2011ca7713ae17040168ad7007201046238013186e000c5fa8037002e000418a8bcb006a2ed442587030c12105c2e0804b11d229dc4eb8ad7005a0ddc5c18a1b092218ac53a89c10546296c25188c70da6167401d8023006a212c25186090da62d9401b8001082e012c18a88e915ae27041518a5b0b8207645718bb5118e2cfc5bc8aaa80472d9401e893b12da2de40114039949206ac0208c47186e2fd45e58bb50e060ddc5c18a1b13820a8c52d81d915c62ab44218a75085625b451585d306ba00e44c38a1317a6081454a82d68047262c51589b70ba6008a020c02d006e000418a84170b82210c035804a807b2ab442189c100de1c945848379036a29cc54a895a807700ac374844f038613143a087370a4900b601a8001006e000c20b884b0096004c18a88e915ae27041518a5b002e18242e081d915c61f1c4d58aad14ee275c53a8bcb186e128c3818bb517ea20f452380590da616742058b65170610ac50d896d145600b40a08129028e21b432b8753040a2f4c509832f06ba00ec623866b00722a543ff83c680772d944eb8bcb0e0627044c3826f092a097c22a833b097e220454a843e805b000c5fa8037002e00040098315179600d44258703082e012c4748ad713820a8c52d86090b8207645718a7713ae01645da84a3107a1b4c5b2842b12da28ac61b87c71356102c5c18a1b0b3a291c4218a75092218ac30f8aad005a20f40158c5918b61ba43d68289075a070a016c02d107a16745238a5b1382081454a803c805b0ce45e98a13065e00e41e384bf11022a541b0802d15e1004e01a884b09461c0c5da8017000200dc001841717ea012c108802b13821c3c0fa85c50b92203c5b280410b82210c5568a4f0076050409481470e02195c436804715ae156c180801300a2275c5e58065181a296c1518377009e1c9404d81d9170602cc196842b12da28ac20a8055149201e402a8047138200dc00180351096012c0008211002e171401d84170082004c1518141028e21b452d85c11086156c4eb872515ae2ab4027832d03ea2d945da8205152a0b5a03cc07900eb212c3818bf517a6284c5da8001082e012c4e0893b08fa00e41ec84bf111622040398287098e0b9454a82dd08c210fa039c84b0002105c0258a410dc2131c0f58a7d164101560258001042200dc0018417006a171430480471096128c01d880f073a) (ReplayFast.packedGroup 6 0x210200fc3010026023c10f80050322210400c84d9015604c200dca9700360f240268a850ab100260238005908221142e088428007212400183ef1096013c4228013043e00fc0028841107e01c441e83f30096105c04784d9060201ac049808b0fb2016a002c00307de212c42083eb07ce0fcc18a804f107e105c4228013043e00fc0258005072e023c26c83010062007453f806b050a0a0c53e83d3080a040c040838b031a05fc0c183c3077225dc42c884d023206e41c480090036014c2c685a3132e053a00dc6970bda034a004c83f0c5202ec2f7400380060c54025800900360076009802b09b1006e1cb891702062e4a00bc19104e500260018315009e20fc422804b0026087c002883d0086005c26c830100d60a1414180510086005c027883f108a0c3400486250fd610a2004c30d009e20f40218017107e00243f587128013000c61b804b17ea105c0098bcb003600841538083176a2b5c0278a5b107a291c4ef8bff003a2af45b1866503b22b8c1ff8b831436010c00b82f100120c340418bb50026012c20b8abd16c620f4021821f007e013c52389df17fe20fc2ce8bcb14b62fd4002802115ae00dc00f883f108a18a42a7899715c1007e4eb8b4100de2de44c54009801228ac4b68b3f16f22aaa004c003186e006c00f8aa906720c34009804b09b20a0c1808043002e0c54027883f108a00243f58c4703e20fec1b18a31007204640cc819b122a14cc314804880a3210c3128051108a20fc42186250fd610a2028c84d076a07c41b1881b06a604641de89970e0212bc386870b00fa0262021c0831095005e029821f0602094c02c8042800701540358279000601ec42040038026105c424821f00a2211c02a82850506013c13c884b0ca60c04047809300c2012c098806b000a015c1e88013082e211c180821f011e024c32988450fa2057c00b895f080a000c4204017908e194c213883f107a13d44cb8453002e183c301848f0c561ac422d86b510061bfc176406190920c04423821f108a21341da81f10fa2094c12e870b00a609b405e86ad06a61ee4089405780aa09e402b884a80b3029c05b825480af018442040559092004c02584d88067119c01940519092012c5968012809f001c420404b80322102024c04d110500fe4238395157100b60168019108100d63818258805b0df442040018002210200acc3700a100062e0803f000200344268843006a2ed400a8c3700f100560168001007e00644248007165a2d8c56b80630cca296c4eb8a4303b22b8c1ff8aad001a31244268bf5010e2f2c1548b831436005201ac0190082212200ac66b006a2a542e9895b002900fe0998840805b2104003883f14ed0036006883f000e2102006c00d0eae2114424804b0fd6003c0008841002200642e28aff0b4e03dc36080730261003642288490002027452d804b012a2ab43f58ad7013e2cb442388d50ed21d9c4208a950c72275c521895b001a016401f832c801b00043f5809510862124422809f011e0c040258b2d108e23543b48767108218e40338b7916c62b5c04e8a5b13ae290c0ec8ae3152a01a4036800f012e2fd44c5800d188e1e1c3c4878b00aa02840e6861f0c5601045da804900ca014c2c681e100ee000404a88430096212404f87eb108a023c1808b2d108e23543b48767108218e4033800d188e01045da80a10c56187c3c580550f061e1c5bc8b631316003c04b80e1005a26dc168819309c2028c0a0820310121c1a016c09f10920254421804b17ea00040478301165a211c42088d50ed21d9c31c8a9500d22b5c04e89d7148601b43f58067001a311c0208bb514b607645718049001e30dc38182591436015c515802d009d01de4e680770de2148c5b540658c56187c007809700021a5c0b38bcb01c2028c4db80648147064c1f084e0808309e40fd81910081028642288490096000404f8b2d108e23543f580951086023c18087690ece210431c8067001a311c3c5809d0502171c0ab406781b6316c554878100ab03641b283c10d2d00365bc88490096000404f8b2d16c62b5c04e8a5b012a211442388d50ed21d9c420863913ae290c0ec8ae3152a01a40368843058e19945568bcb001900fe5a08a490b8e2c14458400d80022cb45b1898b1556023c4eb8bf5186e296c007800d00020d940e6828103d9003601f840917161fbc02a800d14922d043598adb0e06019a01fc00f01861c0c1a286bf007d027e02580191081027600388408097012c0088840812b2644420407389360252032c02d00c9019e1ff88f113160bfc199803e80c7001c52d82c680a319ac028405f908a0e6c008400f801e212201fca1b0151003e007883d1096210404f800d80221f640008279007e09e4050884304ee01040068914807f213436e88d2806f2d2c5d689fa801f028c42582790002210400c803f006e003c0fd8848806f028c01b884d109609e44248277007e2454020403f908221142e08842806f00dc051884b013a017c01f883e80bf09e400086dd15fd00fe0038840806f211442080370b82210a01bc0a3109609e404e80a5108a2104003883f085e212401b801907de00040338bf7032200fc42685c701a100de4248841000e029441f81210146212c42281230c720004033808f013a1a04217801908260fbc039827917ee0f2c18081910206))) (q (q (ReplayFast.packedGroup 4 0x1f6402d401d8026005c26c401b802e004c0048a7d09b1000e00b800900fe0074014801f107e20f40048107108200444228607117e165c2cd861100e2008c002804710960c5403f821f0006105c009806b050615644a58027004a0fcc46d880d101200ac1808093011a07ac0108147003620fa010c021070227d2015c84b0aaa0f444aa865f0c9e024c34a88610cee08ec05f4029802e1364009402590961554008808101160f44476873b0e6a024c34a865f047619dc51388190ff1008e002804710960c540048417108a0d0c407803b00d629f403d883d00e200bc03a8091010a1d62010c3010521006e314801a803f001c420401780322102004c009000e2102004c417002e213418f8841109205fc1d48845107e087c008800910960014009839700b601c400f8841107e211420b8017109a0c7c424817f072e01c41d4805b107a0044004884b000a2b84044401f803e023c180809306dd005e18a8016803720f401980230ea219b200bc8490036087c004884b082e21141e2884100222114591801309b2171442285c7071220fc31480050bde0094234883d107e0c543f58a7d05060a1400985330232005c4af401b843e002442580050006105c42280130796007c04783010052026c53f84d902620bac1e2818d007a20fc42c89770036) (ReplayFast.packedGroup 3 0x275c500805f01c50026009884907962104003883f14ed00164228841000a17040018849108a0034426802d002601044214005908201e2001c8490026000c035884100321362001c841000a000c42683fb063e0024527803880130014023801b07e6001c41f8011002e022c00e80190012004c53e84d8803b017441e401b800e20fc001884d076a00141fd831f043e002420b884500e229f409b804503e6241a00bc84b043e004c00c86670261000e001801d04f2212c00b821f0026199c09840038042006c00f883f108a21040388315003a09e4425806b0006002404588db070213ca010c01b107a2104008801f107e)) (q (ReplayFast.packedGroup 2 0x4cc422802d1092004c59688410002210c2e0884480032de40018845001a21340028c3718922d8c424802d17ea00040078ad71746210454a80690016030c332892900121c0c0038ae3155600444228003001a2124426802d0082004a008cbb5167e00d450d801514562f2c4b64007800e296c007831302ee) (ReplayFast.packedGroup 0 0x8451082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000804000000804002000000000000020084000000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000804000000804002000000000000020084000000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000804000000804002000000000000020084000000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 86, 91, 101, 157, 170, 179, 206, 215, 235, 250] 0x400080000804000000804002000000000000020084000000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)

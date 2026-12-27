import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc958b240)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xea15429845) (leaf 0x11fe38270)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xf3de03be)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x14d86a)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x12689c)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x136e6627e)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x108e0a412)) (leaf 0x1f236464899)) (.fork (leaf 0x13a25442815) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xd55a3246)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12be50278)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12f82e)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1558fa)) (leaf 0x1021fc3085f)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xe8dca252)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14ce9228a)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x11361f26a)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1422744d88d) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 7 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 31 7 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 35 3 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [47, 48, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 16 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 44 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 28 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0xd0599244)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x126645274)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf85e925a)) (leaf 0x1b2344648c5)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x176ee62a2)) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe35bf24e)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x141e7c284)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x10d613266)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1b22844c819) (leaf 0xb7567236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd9dac248)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x130e5a27a)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x2b5)) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x12b826)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x1576a7290)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x13783e)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1be2844f88f) (leaf 0xc257d23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 9 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 33 6 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 41 5 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 36 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(start h 2 (by decide))⟩,(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 47 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0xccd92242)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12363f272)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf5de43c6)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x14f8ee)) (leaf 0xc216410819)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xe05b9370)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13b66f280)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10ae0e41a)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4b887) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xd7da8248)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12de544a6)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x130830)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x18bf102ae)) (leaf 0x1422744c895)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xec5d1254)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1478de)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x115623444)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ba2744681d) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 32 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 19 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 39 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 35 7 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 17 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xd2d9e33a)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x12964b276)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xfadee3da)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x17def42a6)) (leaf 0xf21a42c849)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe65c5250)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x144858)) (leaf 0x2023f47c8f1))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x10fe18268)) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11c808))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xdbdb035e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x133e6027c)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x106e06262)) (leaf 0x1ee35c69897)) (.fork (leaf 0x13a2644a885) (leaf 0x2023f47c8f5)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xf15db3b4)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x14b866)) (leaf 0x6a0940a805))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1388c0)) (leaf 0x1e23bc758af)) (.fork (leaf 0x1c62ac528a3) (leaf 0xc5d84306))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 21 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 27 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 18 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xcb58f240)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12163b272)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xf4de23c2)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x14e8ec)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xdf5b724c)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x140850)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x109e0c416)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xd65a5246)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12ce524a2)) (leaf 0x1f23d4748b9))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xfedf625e)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x1887092ac)) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xeadce252)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x14fe9828c)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x114621440)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 32 3 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 19 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 10 7 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 35 5 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 45 5 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 28 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xd1d9c336)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x128649276)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xf95eb3d4)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x17a6ed2a4)) (leaf 0x1021f42083d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1288a0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x1438d6)) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10e615266)) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x13a26c4988b) (leaf 0xb8d6a2d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xdadae24a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13e84c)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x105e04262)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x2bd)) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf05d93b0)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14a864)) (leaf 0x3205404805))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0x11ae2e26e)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1822844e821) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 34 3 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 20 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [30, 32, 62, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 12 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(start h 6 (by decide))⟩,(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xced96242)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x124e42274)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf75e725a)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x150870)) (leaf 0x820f41081d)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x12789e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xd219424829) (leaf 0x13ee764ea)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0x10c611266)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1422644a819) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xd8daa248)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x12fe5827a)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x102dfe260)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x158900)) (leaf 0x1622b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xeddd4254)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1546a128e)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11762726c)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 33 3 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [14, 16, 30, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(inc h 36 4 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 46 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xd45a1246)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x12a64d276)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xfc5f125c)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x19226444885) (leaf 0x1816fb2a8)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xe7dc8250)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x149e8c288)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x111e1c268)) (leaf 0x1ea394718c5)) (.fork (leaf 0x17626c4981b) (leaf 0xbb56f2dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xdcdb2362)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x134e6227c)) (leaf 0x2023f47d8f5))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x132834)) (leaf 0x1f23646b899)) (.fork (leaf 0x1aa2644a885) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x12c828)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14c868)) (leaf 0xd212414809))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11e635270)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1c62cc538a3) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 34 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 21 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 43 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 27 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 37 7 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 31 4 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xca58d240)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x139842)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf45e13c0)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x168eca29a)) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xdedb624c)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x137e6827e)) (leaf 0x2023f46e87d))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x10960b414)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1aa2d44a885) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0xd5da4246)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12c6514a0)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xfddf425e)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x1857032aa)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xe9dcc252)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x14685c)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x113e2026a)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 38 6 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 35 4 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(inc h 28 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xd159b244)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xb215424819) (leaf 0x13b846)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xf8dea25a)) (leaf 0x1b234464849)) (.fork (.fork (leaf 0x14621441803) (leaf 0x152874)) (leaf 0xfe1dc1f837)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xe45c124e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x142e7e284)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x10de14266)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2744d893) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x12581a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x13165b27a)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x105603262)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x2b9)) (leaf 0x1f23dc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xefdd8256)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1fa1f43683d) (leaf 0x15aeae55a)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x119e2c26e)) (leaf 0x1f23c474869)) (.fork (leaf 0x1422744c891) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 41 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 36 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(start h 4 (by decide))⟩,(cycle h [91, 92, 123, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 62 [54, 30, 126] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xcdd94242)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a8c4)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12d8aa)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x1706d929e)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xe0dba372)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x13be704de)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1338b6)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13225c4a819) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xd85a9248)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13d8ca)) (leaf 0x1f23a45c879))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x101dfc260)) (leaf 0x1b2354698c5)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x18c711620)) (leaf 0x1722dc4c897)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xecdd23a2)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x153ea028e)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11662526c)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 13 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 39 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [75, 76, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 17 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x123896)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x129e4c276)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xfbdf025c)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x19226444887) (leaf 0x154878)) (leaf 0xc21742884d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe75c7250)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x148e8a288)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x110e1a268)) (leaf 0x1d638c51863)) (.fork (leaf 0x1b62744d81b) (leaf 0xbad6e238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xdc5b1360)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x13466127c)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x107607262)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x2023fc7e8fb)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0xf1ddc3b6)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0x161ebc296)) (leaf 0xb21240c809))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x11de34270)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1c629451883) (leaf 0xc6d8630a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 34 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 27 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 18 6 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 31 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x121812)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12263d272)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xf55e33c4)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x16ced229c)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xdfdb836e)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13a66d280)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x10a60d418)) (leaf 0x1b634c6589b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x124898)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x12d6534a4)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xffdf825e)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x15787e)) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x12a824)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x150e9a28c)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x114e22442)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ba2744a88d) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 32 5 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 19 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 39 4 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 35 6 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 28 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xd259d338)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x128e4a276)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xfa5ed25c)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x153876)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xe5dc4250)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x145e84286)) (leaf 0x2023fc7e8f1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x134838)) (leaf 0x1d639471863)) (.fork (leaf 0x13a26c4981b) (leaf 0xb9d6c2d6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xdb5af35c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13365f27c)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x106605262)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x63e)) (leaf 0x2023e4788e9)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf0dda3b2)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x15e6b5294)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x11be3026e)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1141a1) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 34 4 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 21 2 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 42 6 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 12 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 37 4 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(finish h)⟩,(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x122814)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x125643274)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf7de825a)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x173ee02a0)) (leaf 0x10218420821)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xe25bd24e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x142854)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x10ce12266)) (leaf 0x1fa3746689d)) (.fork (leaf 0x14226444819) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xd95ab248)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13065927a)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x103e00260)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x18ff1862e)) (leaf 0x1f23a45c8a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xee5d53a8)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x102a03) (leaf 0x1488e0)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11862926c)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 33 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [16, 32, 48, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 36 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [84, 92, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 47 1 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xd4da2246)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13c848)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xfcdf225c)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x181efc5f6)) (leaf 0x1021e430859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x129822)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1458da)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1358ba)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xdd5b3364)) (leaf 0x16e2cc51833)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13f84e)) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x108609264)) (leaf 0x1b235464899)) (.fork (leaf 0x16a2744a885) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xf35df258)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1656c3298)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0xea1742a853) (leaf 0x11f637270)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1c62cc558a3) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [44, 48, 60, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 31 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xc9d8c240)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xea15429815) (leaf 0x11fe3846e)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xf45e1258)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x14d8ea)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xde5b524c)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x13766727e)) (leaf 0x2023f47a8dd))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x10960b264)) (leaf 0x1f236464859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c0380400680a) (leaf 0xd55a3344)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12c651278)) (leaf 0x2023e47b879))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12f8ae)) (leaf 0x1e234464891)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x184f022aa)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xe95cb252)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x14d69328a)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x11361f43c)) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ba2844e89b) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 7 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 31 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 13 2 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 38 5 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 14, 22, 38, 70] (by decide)),(prev h 10 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 35 4 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 44 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 28 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xd0d9a244)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x126e46274)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xf85e93d0)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x12621441803) (leaf 0x1776e72a2)) (leaf 0x7a0ec1a833)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe3dc024e)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x14267d284)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x10d613424)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xd9dac356)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x130e5a4b2)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x104e02262)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x2c84d09612824c41012) (leaf 0x2b7)) (leaf 0x1f23d45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12b8a6)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x157ea8290)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1378be)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x14227c4e899) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 20 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 41 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 11 7 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 36 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(start h 3 (by decide))⟩,(cycle h [90, 92, 122, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(inc h 47 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xcd593242)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13a844)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x12d82a)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x20220430841) (leaf 0x16fed829e)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xe0dba24c)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13be70280)) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x133836)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xd7da834e)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13d84a)) (leaf 0x2023e45c879))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1015fb260)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x18c7112ae)) (leaf 0x1722d44c895)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xecdd2254)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x15369f28e)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1368bc)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 39 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 11 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 124 [128, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 23 2 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 46 5 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x123816)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xf216424819) (leaf 0x12964b494)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x17e6f52a6)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe6dc6250)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x1448d8)) (leaf 0x2023f47c8c1))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x110619268)) (leaf 0x1ce38c51863)) (.fork (leaf 0x1762744d81b) (leaf 0x11c888))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdc5b124a)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x133e604be)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x106e0640a)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16a2744c895) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xf1ddc256)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x14b8e6)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11d633270)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1c62cc528a3) (leaf 0xc6585308))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 34 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 24 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 31 2 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xcbd90240)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x121e3c272)) (leaf 0x2023c4748b1))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xf55e3258)) (leaf 0x1ca31442845)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x16c6d129c)) (leaf 0x7a0d40e815)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xdfdb824c)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1408d0)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x10a60d264)) (leaf 0x1be36c6989b)) (.fork (leaf 0x16e25c49817) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xd65a5348)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12d653278)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xff5f725e)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x188f0a2ac)) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xeb5cf252)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x15069928c)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x114e2226a)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 32 4 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 35 6 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 45 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 28 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xd259d244)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xc216424819) (leaf 0x128649490)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x12e82c)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x17aeee2a4)) (leaf 0x1021fc2083f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe55c3250)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x108a0f) (leaf 0x145683286)) (leaf 0x2023fc7e8f9))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x10e615428)) (leaf 0x1ce39471863)) (.fork (leaf 0x1762744d893) (leaf 0xb956b2d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xdb5af24a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x13e8cc)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x105e04406)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0x13a25449885) (leaf 0x2bf)) (leaf 0x1f23a46c8c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf0dda256)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1021fc3d83f) (leaf 0x14a8e4)) (leaf 0x5209404805))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11b62f26e)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x340380600a113c26048020) (leaf 0xc458123c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 9 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 34 3 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 15 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 42 5 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(up h 74 [73, 78, 66] (by decide)),(start h 7 (by decide))⟩,(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 30 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xcf597242)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x124e42482)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf75e73cc)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x1736df2a0)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe1dbc24e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13f6774ec)) (leaf 0x1fe3ec7787f))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x10c611420)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1722844c889) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xd8daa352)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x10c15d) (leaf 0x12fe584ae)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1035ff260)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x18ff182b0)) (leaf 0x1722d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1546a1540)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x117e2826c)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 33 3 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 20 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 14 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 11 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 36 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [82, 84, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 46 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xd45a1340)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12a64d498)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xfc5f13e0)) (leaf 0x1de33c6388f)) (.fork (.fork (leaf 0x15222442809) (leaf 0x181efc2a8)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xe7dc838e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14585a)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x13583a)) (leaf 0x1ea394718a5)) (.fork (leaf 0x17626c4581b) (leaf 0xbbd70238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xdd5b324a)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x134e624c2)) (leaf 0x2023f47d8dd))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1328b4)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x12c8a8)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14c8e8)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11ee36270)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1c629c51883) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 34 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 44 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 37 7 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 31 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xcad8e240)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x120e3a272)) (leaf 0x2023c4778b1))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xf4de2258)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x1696cb29a)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xdedb636a)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13866927e)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x109e0c264)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16e2644b893) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0xd5da4346)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x12ce52278)) (leaf 0x1f23dc5c879))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xfe5f525e)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x15687c)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xea5cd252)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x108177) (leaf 0x1468dc)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11462126a)) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ba2744d895) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 32 2 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 13 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 38 7 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(prev h 10 6 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 35 5 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 28 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xd1d9c244)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13b8c6)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0xf8dea3d2)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x14a25444885) (leaf 0x1528f4)) (leaf 0x820fc1e83b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x128820)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x143856)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x10de14426)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x17627c4e89b) (leaf 0xb85692d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x12589a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13165b4b4)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x105603404)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x13225449885) (leaf 0x2bb)) (leaf 0x1fe3ec5f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xf05d9256)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1fa1f42e83d) (leaf 0x15b6af55c)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x11a62d26e)) (leaf 0x1e23a454869)) (.fork (leaf 0x1822844e899) (leaf 0xc3d8023c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(prev h 20 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 66 [68, 74, 82] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [29, 30, 31, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 36 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 74 [73, 76, 66] (by decide)),(start h 5 (by decide))⟩,(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 62 [46, 30, 126] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xce595242)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x124641274)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf6de625a)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x1706d95b0)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x12781e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13e6754e8)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0x10be10266)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1422644b889) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xd85a9350)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x12f65727a)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1025fd260)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x158880)) (leaf 0x1f23645c899)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xed5d3254)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x153ea053e)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x116e2626c)) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 33 2 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 20 2 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 40 5 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 11 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 36 3 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [76, 92, 108, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd3da0246)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x129e4c496)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x19224444885) (leaf 0x1548f8)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xe75c738c)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x108175) (leaf 0x14968b288)) (leaf 0x2023e478881))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x11161b268)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x17627c4d81b) (leaf 0xbb56f238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xdcdb224a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1346614c0)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x10760740c)) (leaf 0x1b235c64899)) (.fork (leaf 0x16a2644a885) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf25dd3b8)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1626bd296)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11de34466)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1c62ac538a3) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 34 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 27 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 18 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 31 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x121892)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x122e3e272)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xf5de4258)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x14f86e)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xe05b924c)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13ae6e280)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x10ae0e264)) (leaf 0x1f636c6989b)) (.fork (leaf 0x16e27c4b817) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd75a7248)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12de54278)) (leaf 0x1f23d45c879))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1005f925e)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1578fe)) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12a8a4)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14785e)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x11562326a)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1ba2744a81d) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 32 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 39 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 11 2 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xd2d9e244)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x128e4a492)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xfadee25c)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x1538f6)) (leaf 0xc216428849)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0xe5dc4386)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x146685286)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x10f617268)) (leaf 0x1ca38c51863)) (.fork (leaf 0x1762744d88b) (leaf 0xba56d2d8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xdbdb024a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x13365f4bc)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x106605408)) (leaf 0x1be35c69897)) (.fork (leaf 0x16a25449885) (leaf 0x2023fc788ef)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xf15db256)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x15eeb6294)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0x10c151) (leaf 0x11c63126e)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1c629c528a3) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 9 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 34 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 21 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(prev h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 42 7 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 27 2 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 37 4 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 24 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 39 0 5 (by decide)),(inc h 30 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x122894)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x125e44274)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf7de83ce)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x11621441803) (leaf 0x151872)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe2dbe24e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1d21a424829) (leaf 0x1428d4)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x10ce12422)) (leaf 0x1fa3746685d)) (.fork (leaf 0x1722844c819) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xd95ab354)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1306594b0)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x131832)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x2b3)) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xeedd63aa)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x156ea6290)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x118e2a26c)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4d88f) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 33 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 20 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 11 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 36 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(start h 1 (by decide))⟩,(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 47 5 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xd4da2342)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13c8c8)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xfcdf23e2)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x15587a)) (leaf 0x1f23643c859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1298a2)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14c69128a)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x112e1e26a)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1422744d895) (leaf 0xbc571238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x12681c)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x13f8ce)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x108e0a264)) (leaf 0x1f23646a899)) (.fork (leaf 0x1aa2744a885) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xf3de0258)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x165ec4298)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0xba15429815) (leaf 0x11f63746c)) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1c62ac51883) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [44, 60, 108, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 28 2 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 31 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a435c4cbf9086216442d8bdd107932ae6558b7b102932ae6558c7b100932ae6538cab0fe9329e65e8ca70fc532f63ed87dd196f32dc35d834f0d7d32de02086b906961afa65accad196a232a656c8bd190a22fa65accb5196632bc45c88a7197632b442e8845108e20cc4138085103932b663e8cb5194e32ac63d8caf16f622e465d88bb114632e44478877195a1f8c3fa8cb7100a20544144cbb9152229c389884c997322a4453887f0e36220265bcca7195631ec5bd88a9114e21dc43c886510ce21644218cad0fc61fd44028815104a207440f80a9077e1aea656c86710ca22a445387db0fba02ac1e086ba996b31f465a88a498fb225c63e8898996b32d46578cb31126225443f8881195a209c4238b7510ee32c6432871710cd2dd65ba885c995b220443f881d0e1a207a659ccaf196620b2657ccaf16f6205a657ccaf18f6201a657ccab195e1fda65acca7196932ae6538cab0fc9329e6538ca50fa1329e6538c7719461eec3de87b10f661e8c3c787890dda1e2a65accb5195632bc6598b7b18f621f45ba885d10f6219c43287e50fee201c40b882d108e209c414881d103e205440287f50fc61f6c3ee80ad078a1aea5baccb3194e32946558caf18f62dec5ee8b75195220ac3dd88450fa2217c3f288410fee209c4038816996732cc5bd8818996732cc63d8808996732bc65987f8995f32ac65787e8995732ac65287d29957329c65587c0994f31dc65387a498ef1e7463b879e995332a44264cb5996a2dec63d8cb3195e3294655886110c621345ee884516ea20ac40c88090ff21fa43e987bf19531ec437b87b296eb213440e8709103d2f7642688330e1e20d265accb5195e32cc5bd8c7b194a329c424884b106620d45ee87d30fd21fe44048819105620b440e8817100e1fdc3f287d116ea1e943dd80870f612dd63ce8b750f3d2f766558ca70f7e1f043d987a517ba1e7a65accb516f631ec6598caf194a32ac6538ca3105e20c440e881910121fe43f387e90fb61f4c3df87c10f621e9c00987890f1d32be6528caf0fa932963e48c790f9532d65bd8cb510352dee4068c83101d32d663d8cb5101531ee3fe8c7b0ffd32d66598cb50ff532ce6598caf0fd61fb43ed87d50f922dec3e54cb5996a32cc3f74cb5996a32943ec4cb5996a32a43e34cb5996a32b43d74cb5996a32c43cd4cb596d62da43c34cb3994a32bc3eb4ca5995232943e24ca9995a32a43d64cad996232b43cc4cb196d22d9c3c24caf994a32ac3e14ca5995232943d54ca9995a32a43cb4cad96ce2d943c14cab994a329c3d44ca5995232943ca4ca996ca2d8c3c04ca7994a328c3c94ca596c62d843bf4ca396c22d7c3be4c9f993e2c8a650cb21193f1b4458f4c939926284264ecc93141d326e6498a0c9933324c5054c979926282264aca0719271b245024c9180121d1c0054c8f80121d140054c8d80121d0c0054c8b800a1cec0034c89800a1ce40034c87800a1cdc0034c8580121c7c0054c83800a1c1c0034c8180021c0c0014c7f80021c040014c7d80021bfc0014c7b80021bf40014c7980021bec0014c7780021bcc0014c758da61b2c3714c738da21b243704c718d961b4c36f4c6f8d921b4436e4c6d8bda002a635c5eb001531a62e6800a98cf172c0054c658b92002a631c5c7001531862e2800a98bf170c0054c5d8b82002a62dc5bf001531662dd800a98af16e40054c558b6e002a629c00b0b6a0022628c00b0b660022627c00b0b620022626c00b0b5e0022625c00b0b5a0022624c00b0b560022623c58f000d31162c680069887162c0034c418b12001a61fc587000d30f62c28006987715c40034c398ade001a61bc56d000d30d62b58006986715a40034c318ace001a617c565000d30b62b180069857157c0034c298aba001a613c55b000d30962ac80069847155c0034c218aaa001a60fc553000d307600385510009306e003854f00093066003854d0009305e003854b0009305600385490009304e00385470009304629d8002981f14e40014c0d88a6000a605c401001530261ff800a980f0ff40054c0587f6002a601c3f9001530061fb800a97ff0fd40054bfd87e6002a5fdc3f100152fe61f7800a97ef0f840014bf587be000a5f9c361000d2fc61af800697df0d740034bed86b6001a5f5c359000d2fa61ab800697cf0d540034be586a6001a5f1c351000d2f8619f800297bf0ccc0014bdd8662000a5edc2a500112f66151800897af0a840044bd5852200225e9c28f00112f461468008979f0a2c0044bcd850e00225e5c009050a002a5e4c0090506002a5e3c0090502002a5e2c24100092f0e11f8004978308f40024bbf847600125dec23900092eee11b80049773084c0024bb7842200125dac20f00092ece10680049763082c0024baf841200125d6c20700092eae1018004975308040024ba783fe00125d2c1fd00092e8e00281fb000d2e8600281f9000d2e7e00281f7000d2e7600281f5000d2e6e00281f3000d2e6600281f1000d2e5e0f18000972b07840004b9383be00025c8c0cd00112e3e0658008971b03240044b8b816e00025c4c05500092e1e0298004970b01440024b83809e00125c0c04d00012dfe000804b00052df6000804900052dee01e800096f300ec0004b77807200025bac02500012dce011800096e300840004b6f803e) (ReplayFast.packedGroup 6 0x1b126b9c3bd18e135c6112821b18dd35be11586cc9adb349c32b8c5d0bb231d26b4c11308b2041a5e0c223043231ba668c6d50d663342673c6c50d8611e46734ceb9576322c55e4d558566358631086c09a7b1b1c06281a697b30bdc5ec82fa984b0a742f386bc98b7197436a4d398b2616646384c218d82185426084989a6f1a8c36b4d67887231d2695c6c108ca126a6adc65b0ee6195a6a6c46509352e0e5c18d63174e09d26a5c17f02f21c9c0c08d4b1a9a356c69585d91acd2f565ea8c729acf03140d38d6708c21af26aec3470a65359e36b86c30c521aac30a865f0cc61cfc6b3841f0822107435c8d5d1a6e3084234802909560e2c0494c21805203fc14d86cd1ab315ec2ba8c709acf1b5c36186290d56185432f8663191a359c6ae8d371ab231c461085bc9ab31cfc30a86c3186615d425386cd08620a6c0198d590121357636b86670d4630f434a4d2b8226118c35e4d65805a0cec35c4d6384ee09d45da8bbb18dd357e35e829b1abd359e36184691ace12aa6afc03301fd356e6a5818102f205fc6a6872702f6356c6af8d630d7a031423081a69ac71b5c35586150d8618a46b18d650cce34ac63a8d5d0bae0b2c14d86630d9a34dc69c857b18e211a406284ab0716359c04a80930dd21ae420986be9abb358c36b8d650cce34ac63a86ab0c2a1b0c3148d5d08d2316c6128d3d0b9e198c2bd86cd006610cc07f4c5b8dae1aac30a86c30c5231c469c866318b6317c6b0869e9a731b5c3618c33185a129c632869e984b358c36b8d650cce34ac63a86ab0c2a1b0c3148c25094e10942178c5f0202198c2bd8d38984b1b0c36b8d650cce358c6958c751aba11ac2348c8f0cd619a435586150c52128c61285cf0cc5309630a86d70d8618a439f8d370af6309436680c50066024c0488b83197e01f403b84951aaa04e408482d719d60b1c00880f501e62e340b28bc1178a09ea6aec6d70d5618543618629095a12ac6328425085e317c34f81050cc630e469e8d6718e2309424f4d2b8dae1aac30a86c30c5234ac2338d5d095a12ac5fc8d671ad2041408086eb0d72127c1c28c71186600cc33185e10d9935a614e829b0cc61b34619857b18e135966b186d70d56185436186290d461a946b286cf0bea31d469584671aba12b42558bf91872359c6b4829d05960a6c33186cd0af631c42d180c51ad709ec39a82769ad3041408086eb0d72127c1c2837d18e21aec61e85a301761a3c117825504f5359636186290d56359430a86949acf2f8c24f4d658c2a1b0c61e85971ac2319463a846717f212ac24f8c3917c631c26b1c6d70d561b0c31486650bde1a926b0c6c3095a129c2348d57987231c26afc11308c61af26adc6d70d56185436186290cba197c6ad8d5f0226178c35e4d5f8dae1aac36186290d4a357c35e85ef1aad357e36186291abe17bc6ab4d5f8ed61b34019876b0d9a0a7c62d86c30c5204046ae85ef18e935763618467085612b26adc6c30c521854355865d0cbe1dac36686670cca34dc6ab82350d7a00cc06286150122330435f85cf1a8631d4233849e9ab31af46aa80fe9aaf34ac2ea8c749aab330469e8137092934de361857f0af231c423483870955353636b86ab0c2a1b0c314819d1a9a0c4432e865f0ed61b34187822d0bca173c2f186bd1a6e199463a8467095a10ac01981009a6f1af436b86c30d461a9461685ef0d2631d460f8c3d08ce31c425684ab070e00cc69b4d539a5635462128c749a9b35343614d4f871612aa6a6c6d70d56185431483110bb2197a6a5c4bd096a1b1c0bc86c29a9306a439381a69a8f18cc31586c305861b5a6a2c25504a21aec1a686ce9a8710542028c749a8318543484d3f805201940484d3d882e1afa69dc6c50cde0ef426a4d3980661b3269bc6bd08562fe40808103034602446608137092934d617e86d69a67323c6394d318442085c6374d2f827e1b02696c2fb0dad34ae361842108ce12b2694c3770929349e36a865d0eda196a692cb5d16d9348e5ad8b6c990332045434d2199022a1268fcc81150534766408a8098ff31fc4a74d1b98fe253268ccc7f1295345e63f89489a2b31fc4a34d1398fe251265accb511bd32b665688c89a2332b44634d0f995a2312686ccad1185342e65688c098fb31f44514d0998fa2282683cc7d113d341663e889c9a0731f444d4cb399662242680ccb3111d32be657887499ff32bc4394cab995620fa67eccab1079330e661882299f7330c4104b7b96f6204a67ccb7b102131ee63d880299ef31ec4004ca7994e1fca65eccbd0fc133d665e87de994b32943e74cf3994a1f3263bcc770f4533c663b87a09947328c3c84cef99461e3a676cb5f0ef533ae36882c499d31b240e14ce78da2048a672c1430d81338e00e86b899c3119423881510d85337e3608cdd8812125266dc6c1030605fc36186c508ca126266cc1070d79335e36886d50c2e0ad266ac53d0bf2183a669c6d50982334630a8656999f1b5425c86290cb13336211842918e9332e36681b503ce0722664c6150c2e04fa663c6690d1933163608061027d320653e8c8114fd31fe4a08c7f12852dd64af811f12c132ce657887919662dd265fc07b00fa1b0c6378393190e31c2657ccab195e32fa659ccaf1966211a655ccc319562092657ccab195e20a2661c81d103e330603186bb0702)) (q (ReplayFast.packedGroup 6 0x2a8a776ce9715493bae74a8aca9dd33a545664ee79d262bba772ce9115fd3b8e7478b069dc33a6c4ae4edf9d3227ba76ece8b168932b665688da9db739bc5954ed99cca2cca76bccad11b932d665a88f69dab111421e8c749da7033c06a8c72975b2ee45d680949a8f0af46a386d49da30a9c1548c729d9f140c2de4ecd863a0c5c36d4ecb806600d42934ec98d7a025c0a381069d8f117c35f4ec599820df40488ec380521ae2616c6d7185a30c43514ec185a61b52662c6c1198a01840a280949d7f017c0484ebd8d82126c5f384949d7712f40d34eb98b2a38aa75bc6290dad3ad636084bf1b553ace6328c749d6301ac6374eaf97e231c2756c17903593aae0bc81810dae1b0c31486a29d53300463a4ea7818a09d2752c61d09293a8e1d88d7e99bb33743604ea197ce35fa74fcbe917da35fa74ec465093934061d583b118e1374e65b8345069a374c35c4cb3830a13b43614cef8daa0a6c1664ca38d8631d46a8847b095932ee20684091b0d31f6360849d0ec6125a652c6b9002a1b9400c4cbd8456024265cc115023e1b0c25b86291aa212b2654cca910a932d665a8cad995a32e46558cc316f631ec6538cbd194a31dc3db87b118fa22d44538cfd011220ca65cccb9195e31f445a8cbb10a932e663e88b71a1222d465c888a995332a45ee8cfd10ad32a66548c770f6e329465e8ca718f62dec6618bdd107131de63b8ca319da1de43bb8cef0f121b9c3c54c7d98fa32cc67f886710ca340443f871711013a6e35f845f12a13a6674c86c51d361b1c4f1818113c13a6674c86d713c613ac4f04e9b93c6383c4f04e9993c638344f04e97953a321c54f4e959d2a1aec563825715893a5656385a115893a4e5748c8d15d53a4657d8c2515f13a3e5808c9116053a2e59f8b411d163a3633886c49d172d046f48b3e9cdf2c9473786d51aaa2c9a737cb250c2e2c9a732cb2d165e39946f1cde30dad39967328e6f0da93a2608a813e9d0f0d9c6384e858bc2183a741c0ef01d21b62740ca1309fe285273fca25144e147428886da9cfb00a407f4e178c52316a5cec6bb17462e845ce81711c2d39ee0148e189cf338546d64e7789561b0a73ac0291bb62ed46f54e73991631c2738c46b02421b0a737cb2d057a2cba736c409093939ae24e86c09cd32d3c5a94e6785760b52698c09d014634c26d7cdaf0d8539965968d47165d398e2ce868c9cc318e471b4e5f82d21b12723c0611c8d39763638311034d396e07280e10db1396607380f118e537760f58ddc9caf0c4418486d51c83390436b4e558a7e183a729c3110da9394603682049c9f238421388e29c9b1b3c29b87690a69392e124824f18dd39261158e4780660242722c3290d71390e0bf817903021b5c3618e418c5238da71fc6d71bc638da71ec2290da930962f28c250da938ee6528cbc9c731b5411782d29c6f1a9436b4e359426142450a4e3389fa1ae2718c263042a09f270bc6bb1c2e31bc02d80b29c5f085413b4e2d84f209d410f8e1e9c570e1c1c48c709c531a9c36b4e278a6e1b3a705c6a10dad383e7078e0a979f2f3c6394e2589be138c36281150d85388e036805d1c3d388622f845b0359387e12e826118dd387636184ad0eaa129270dc1410d8136ae2078daa9b270c046c94e099c122f0470ccdeb00f2024a70bc09b013e31ba70ac0eb01c631ca6f5cddb01221c146f54e1385760b3a708c6c1022a0502707c19109c21b12706c18b03261b1c705c4e50d8538260378057012d381e33486ab1a8138163638309030606a2701c6d50d5e189c3304e01805234fc04886c11982125a6ffc6d50d6219826dfc50d0a2a36fa6fec5770afa31c266bc6c7018205cc0d34ce9814a35d46374ba98d9a1ae42828ba919d2335c0e282ab056d37ee26f84f69bf311bc24b4df78d720cbc3a5832a9bc7378c31d86c29beb1b0c09081509be7076c3674df1845e1b526f7c3db0d7537b602b8deb80ce31ba6f4c66b05b61b5a6f3c6650d21379632f86d49bc7351c16086d49bc31b542c18dce9bbf195c36a4ddd8a821b3a6edc0930dd202526ecc14f0d85375e16786d49bab059c3624dd38d9e079c0da81da9a5b1b5c0c182bb1a59374635d83d90e9a0f5a6e7c6d50bc2195a6e6c0b10d75372e361846509d212b26e4c18302f2061436b86c50cd21a926e3c1c90d99371635d83d90e9e0f6a6ddc6bf0d7636ec36d83d517c211426e1c5f50bde31d26e0c5ff0c0231d26dfc3a7075e1b6a6dec17f035935462108d509b770d041a186da9b733304032849c9b6f05bc1818db582fe06aa6d9c5f70be631d26d8c44109ad36be0c5817f1afe11943624dad82021af26d5c37d0929354e3618d53095936a61be840f0939369e2c182350d99333e36a86af199d369635c86ef1b47005c35c4da18b3a1a226cbcd97155536566ca8af49b3f365c5564d9d9b2e2aba6cdcd9515ed36661d883d69b2f2a9c6448aa89b2b2bc46478af29acf11046b34d9384ba091c13d4d9183061b0c0c1817f03161b1423284aa99d733ac55f4d8f99d62b026c6cceb1585362e567826915a1362630a86171b0f04ec3604c2b8d760f4c1eb8c2b17ca31c26c2c6bb1afa31c41d583d49b0732246374d81991a0a226bfc4d50d8935f61b6838318e135ee0a986c29af307343664d699ad2116435e4d7782061af26bac3b3014e) (q (ReplayFast.packedGroup 6 0x38ee71d886a9db73b6c4354ca7994e21aa7d7cca710e132a66538ca89dbb3b745a54f159e2a2d2a64fcb17193d330e58a8c9e9dcf3b9c5864eed9dda330a781cf0319853eb67768ad89f573c0c56c4c8194ce3202780ca671e0139465328f009d1b28ec5274ced9472293a77aca3b14a1324e6498a229de73bcc5114efb9df63bd26cecd9d1de93b7e77d8ede99e7367476f4cf592ee263a63dc975131d34164ba899098ff24a463f4ee992523ba265accb51221342665a890e99ff33fc6844caf995e341267cccff1a0938ee71d8850994f329c4284edb994e3b6a5bdcb4d16a533c63c48cf099f71e2c6784ed98f123b6278bc78b1db13a4e7498b0a9ddf3bbc78b4cc39dde2b6a689ceef15a93a5e74b8ad29e2f3a5c56b4ca7994e20e2655cca7195538ee6538e3a9dbb2cf476e4f1596763b72745cb391d15327e58e8c9e99432c6c6504ee795c63b9a776ca951dd93c0e5498eec990329ec6404f0194f23202690ca771a413b8653a8d209a3f29cc68f4f0994e2347a68eca6f1a393a665368d1c9e0f3c1c5154cf799ee286a783ccf7142d324e5018c929de728046494c9d93fe327264bc9fd1939326e4fd8c9a993327e464c4ef19de2325a64ac9f5192d33de67b8c949de333dc4fb4ef593a23bd276fc9cf1de93bde4e68ef69b2f272c77b4ef993923be2786c9c71df13c2e4e28f0a9b3f367c7864f0593823c3267bccf71e09367e67b89c29df726ac77d4d9d93523bea77ec9a71df933ae4d28efc9dff268c77f4d8f93423bfa788c99f1e213c4e4ce8f109b1b36347894f0f93323c4a67bccf71e1d36364cd8cf799ee25f274ac98119ef33dc4b14eeb99ee259a63fc93d18fd3ba649f8c7e9a3724ec68d4d959272346a68cc9371a31345649a8d189a2f24cc68b4d9b9b36345274dc92f1a2933de67b8e9a9b3724c467bccf7122d3a4648d8cf799ee23f2772c90119ef33dc4724e8f91d233de67b88d09a1b33dc46a4d1191663442687c8b11a1d3b8e7718d0c9a1722b46864cf799ee342a771ccf7115d34264468d089a0b222c6844d079112341a737ce6f1a09340e4428d0499ef33dc6814e6f910e33de67b8868995333dc4364cab995632a267eccfd195133de67b884e9db7214c67bccf7106d38ee67b883a98ef31dc71d4f199e3238ea691cb571a4539965ac8d2299e31ddc6784ed98ef233c264fcc9f1db132866508e64993f327c76d4ca1994239ba773cee71dc53a4e7498e8e9dcf3b9c7724e939d263a42773cee71b353a4e7498d949dcf2b9c7734e9395ca3a4a776ceed1dd13bbe7778eea9d2f3a5c74a4eed9dda3632777ceef1b1d3a5e74b8cea9ddb3bb455c4eef9dde2ada74bce9715693bb67768d9c9ddf3bbc6cf4e979d2e365a776ca9b1dd93bbe54c8eee9d2f2a5c74b4c9593e6325277acef51dbd3bde77b8ef09df33be47794f0b9e163c1a786cf0d1d313c1678289bf1e113c3e4cb8f0e98ff31fc7704d1b9a363c0268ccd191e05345e68b8f149a2b345478b4e9b9d3624b46894d0b9156342a681c8831a05329e6538cc299ef33dc67d4ca7994e2dea67bccf719f1329e6538c7a99ef33dc3f88cf50f6a33ca678ccf119da1e326f4cde91d1934965aa8d2516a22d3c5a68d2316b21d245ab4ecf88323b3a6b6cd6d0da9321e6438e509d5b05ac7564ec586e63b127d4ce890d813aae0bf8eaa9caf0c4c72b4dab9b561b026d4cda90d8135366a686c09f4f32dc0214ba9827e1b025e6cbcd175136de6db86c69b4b36946714bd997b21b5a7d2cc8b04853e8e17b86d69f4313643624f9f89ee1b1a7cec4510d7d3e6e26886c49f33134c3624f9783961b327cac2cd0da93e4e34f86d69f231a7436b4f8f87b21aea7c6c0190d713e2e08286bc9f1303fc35e4f87894e1b0a7c2c6590da93e0e33086d49f03135c3624f7f894a1b0a7bec4af0d853dee25686c29ef312a43614f7789361b027bac4990d813dce1ea86ba9ee332142014f6f99060d8a65fc071197d3db664485729ed714ac3664f6985f21b5a7b3c1650d893d9617f86d69ec714bc3664f61991a16f27afc32b0d713d7609e86c09eb706a43634f59835e1b1a7abc1ad0d8d3d5616886d49ea70b5436a4d5b9ab61b527a8c65b0da93d3e0d386c69e9b06ac3634f4b87ae1aea7a4c3d30d753d1e19786b89e8b0cb435c4f43892e1b027a0c4950d813cfe05986ba9e7b02d435d4f3b990e081279cc1dd0d9d3cde00d86b89e6b005435c4f338a521b32798c52d0d99378e29386cc98d731ac6f14f2f823611e43614f2d8d8a300460184d69e5717646f24f298a661b3a793c06500560242792c06f00f231ba791cc870ac13c860bc81830d8a19a436b4f1f82f2060c3628cc70dad3c762fc85fb0db53c6e36a83071d5f0aec7604de398ca3aa26a3cd471bc531061e98def183e31047574c7798ee1ee278ccc770f6d3a6e74d89529e2f3a6c4aa4f159d36255a789c9ad13613c464d689b29e1f26b44d74f0d93a6275a785c9d313b13c264e989d49d333a644f34f079d3227a2782ce9913c93a5e74b8aa09d2b3a545644e939d262bb2748ce9115f93a3e7478b049cdf39bc5944e659cca2cc2745ce8b16853c0e74d89589e033a6c4ad4eff935a26d277ec9ad136d3bee4d689b89df3274c4ed4ef793a6277277ac9d313bd3bce74c89ea9de33a644f64eef9d2e) (ReplayFast.packedGroup 6 0x2dd44de86d714d61b3c7ee8add13261b0c584884d0066079c7fd900b012609f47c98bb51fb231bc467902b178a236443288f51f76407c4858d071206343c46b88f1120e249c4918ee91a3631ec4b88cf313163bcc6758d97192e28848188f611d9e142c51f8dc71d1a39444958f9d1a2a25b44c38d8f1e1a326c50f8a37149629847d68c991e163c4c4c189691a2e24744898111021a39ba818c5f500b201ac6e18f9d1daa301c7b381291ce533966d38d3f0d720d1436186d70c52392404a80910d9a00d401880270aea356466a902907163b3c72280d71fb2101c672860f1f2631d408f85430a8a11548188f7f04fa31e421685a90db539167a38e4517e63dfa722ce451e8e14846028fca9d9f32347674b9da0921b0c36a86c11a9612d434886c51a5619b46a18b8b8b9e18bc6f24b798d8e03145bc872b08be3d3a5bcc6d50d761b1c06290190d9a178451e8fdd15ba01846e68cb71e7e2de45c5888120921b0c4538b0916323f8459a8e6513e221345a386d716f632cc63b86291c8e2e7478a8cc31bca1b144de8da7096e12d40bd8fdb02ba05845588d3f012a024447d897b1752339448986b9006a00c401380f712562f3406b80d51d9e1b644708a13119e3d143678a6b206207945688d371f2609f43338dc3172e35641908a2507163b6441a8e8e9e8b1ae466a86c30a7e13f43078f450bf6370c22e8c0b180a3b341c78f7e973b1aec36a86291c8e37fc36285e1173a027c6b886cca097377c3b28f829cfb034c73e4e478cd21a426b8cd711c8d32ee35f84590d793fc62058ff119752f5e5eb8f38a0933c8434850478d7633040328f49068a1ae26eccd671bb231d2822c6c31aa21b547bd8f8708ee11d46388c75186617547c250439ace11d47c0504198b61d747c1503f8c4e189481ecd011ace3e6281dc6251f0540e665986d69ce71b0c019822b19b2024c80e8f7f071601f41c98e7318dd4076217901ca06f1b5c36186290d8a19a423c8e411a6e35fc7c08c43206b31ac7bf501f9f76341c68788d7203d40ce013809316e63362818c6d91f8a079413e502f8c5240b618486d6a05729540e98a529fd308947f4502986d60dfc6384dd98d8a34046ec8c70a04f1b146328c6b18ea37662408fa097672ecc6ec4d578dae35fc7cc8c071dd52fb633386651aa23dec7c38bed186631c2621cc431aad40965678ad12047097c1318c6ea04300cc7378f88a03f23ac68588e31a06128441a8f18a03b10ac63a501b89fa3ca280cc22b1c8d380e36a85751c05405e08d81151f35405608d81151afd3b465888ed1161d404e35d8c711a020dac6f75011812a40246f086cc9a9f11fc6a7500f8dae05fc362500d9f8a09f2805c22b1c6209f412f8c6ea013025437a8096a00f05e43625005876a0eb46384ff9874a3fe2801cd1712d140060f3827c9fff3d643958f4e9ffb330c78a4fad8d9e29ac7d68ffb942606dc50a4ff987521b6a7fbc66d0d213fd618486d70cca17bc72b4ff39d8e3d3a7f8c0650d713eb650e8ee114662a445238fad14ba3b9c7848ae1151e344a7f7cce11bea1b127f6c3730d753fae3618e2b18e211dc7be4fe983663cea7f3c6bb068a3f961b88f4899971b341a2834d0d721b3c0178cca9fc7245476a89129cf31bac06c8e789fc31ec401a87b29ce3257c73889609b672c446d98b0e9fbf238c07688e09fbb2a2c6ee8a889fb7219c050886497f72ff45fd8f809fb3101c20c8dc29aaf2fa46ab4c0398063e1a7ebc6291ced3f5671586311ced3f4e27e8de29fa33cfc0b18ba89f9f377c7c286130c6231c27e6c5d30bba31d2743c3791d0d3f2e6e1860e9f7b2b3c7e38ad09b832c446e08b0e9b3731d423684391f0131766ef8c5d18b53bae63a8cf99b8633e267ac6d50b02373a67cc6251c6d3f1e2d38fc69cdf0a6414a8c7298ef2c442fe8b0e9d1f3a3c63b8d071a1e235c7378d0b1206363468b8cf91a2223644778909195a342447a890b18fe24946ca8cf51dd6248468a897312de366c4c5898713063b7c77e8eff1e223bcc6cb8f0d1e1633b464b8c9b1932288450f8a1d146a28c45168a4b148e290c7808a6314be3ef2741c27b0e5e09e272dce5b1d0631ca7e4c5d30c5e3d427e3c5a318e13f16132826b0db13efe51b8a331ca23efa7e1c5cf0c4a37927e0c5cf0c4a198a7dfca4b148e298452e8fbd9dc2329e7848a91151e3eb46898ae11dcd309e6138c709f5f00bc35c4ee3857e3b02686ca4114b53b965208a569d2328645144cf799ee28ba64aca19145d367e6cf8c949e0b3c1464a4f1192fe3c42787c97f1e1d3a6e74d89649b37366c4b54e9591fe24626c6c8ff123d3bc646988e69a17234c4764d039a06342a783cf0719ef33dc7788d9f9b3e363474a8eeb9dd6366e6cd8e911dca3a3e7478d0d1cdf39bc7714ecf8bb63b3a737cca91cdd3ab675686c698ef31dc7d74f199e32329a67ecf1919f932ae78c8caa9f773c647d74f079e323c1a67bcf1919ed3bc678c8ef09b3f3c646cf4d8d9e32363274acf191d293bae78c8eea9b373c646cd4e919e323a42772cf191dc93a3e78c8e8e9a1b3c646864ee39e323b8a737cf191cdd38ee78c8e3a9db73c6476d4ca99e3232a27dcc60308913ede0ca825a9f6b06540f74fb384da020a7d8c2ab01e932be16e8080995732ac6574faf995621ba67eccfd1f5d)))) (q (q (ReplayFast.packedGroup 6 0x219c1d98864a0073c2c48e8f132006260a63cc1e71e3b2fb413a503d906601ec41a500b89f63ca26bac84d19fa35d44194bf594aa1ccc5294d75909a33f47dd883510ca35d465f50378dae31d46e186371c6d2e76220843917393cfe6fb8c091f392e762e885db18e9328e76c832319e13d1680e8f7e9ecf1b040698d86998b284c2828a149ff331d46e185d10c1d30362ed8cb98a063d82635ca5514a6075c0e786d8974f0a4c6395045806641126cdcd9b0d8933364718ccd11c131866308dca98bf289c0e38a2497d732dc5f68beaa03328b45214cbf871632fa6d3ced9064a33c2725c40d0d7d2fae1e88dcc9ee313e479450458466024265dc66d0cca403a759cf21030a4052796cf2d1d653dee29f8f7a9fe31b1c0628ff10d8e32ec0898f589fe31b1c0628ff09aa329540ea8a529fe31af465d84631eb141067928094996720cc1c58834997732ec5f686d519661b0430a868899671b1c659817f0d8a1cac65d8bed0daa41047f886bf0d1a354482281131e9e031c8238d891d53035c06986b9068a3aa46e850458d8e02ec0898f4e9aa31b1c35d80bb02263d3a7f8c6d5197632cc82086130c22185c363817f0d8a060c3618e0d17da1af425b86bf1fe21a34336866f1aa2411431786311ace31d463884751ee22fac7be504197da1a22659ccbb17da1b5436386d719661b0430a8d4b0d8a19a43474cb38d8e1b5c6598cbb17da1b548208e4b1b4e185c30a86110c263c7c66386c30d8a18a480c8c5f19822e9c02c80650d721afc82383450d1a3dcc06386670cca31ac65c8c0d01ae101c7ec8e1b18ea3e4c08f85cf1886044c22a845d0c1e3dfc7398c0f085a1b347fc853f18e233143674cb99972102c7b38e1a98bf40643638bed0dae1b5466386c51e3e1b0c31486130c22185430b8cb31b0e332406b80d3023a1afc35c83450d1a199c332811318be03147248d3d04e61b340488095006a3d143678245049631bc644902918e23dcc5f78df6a0331b1c5f686d70daa331c3628f1f0d8618a430886150c2e32cc05d80611b0e035c06986bf0d720d1434686650226317c7a7901904a609cc36686cf0122025401a8f449b4f32ec5f686889c9741043638cbb17da1b5435d80bb00c2392c6c480d30d7e1ae480c82530d9a1b3c27e853f06923ca2725ccbb0d122fb62d0859f0d763dee12986cea0831b1c36b8cb30d7a32ec36a90410b423c7c3618629096e3dec30886130bc63e145f6868c9ef716843444cc5848a360a820c6c70dae32cc35e86d50d7601848208611199232e466286c30c5212dc72085ef1b86354423e8f7a998b1af435d80610daa1b1c8208cc90c2a185c05d8cc5023208647254cb98cd2199465c86c49a9f353c361504181761b5c65986d504ae09243498f210cce19943618629096e41046f28da70bbe175404a8d51194632fc7c34ca7992a29245318ee11d22291452f8ca6a083410436a4cbb8d7e32ec36380c508be3d6265dc6bf0d8e32ec36b872b08be34f265dc6bf0d8e32ec395845f1a7932ee3638cb30d7e1b5465d8b9d1e7e185436086130c22185c0629037198201ac02c80650d720d145fa867d0b3a1654367900b0c52189431386c302f240f4362500b8d7238dc69b8dc31fb2402c3668df706420c7418b8c710b4a117478e500b83ce402a5fac6c100ca1ae41a2806b00c2330436380c519661a3478f8cc7208e3dcc33286670d861b145fa862902f631ac60680d71fb2101c70d8f9318ea047c62185cf1efe183c22a845d203a10b46ee8c0f1ad21b6c0188027011a31e48064c0d8d8618a45fa86c50d82019402c806b19821b1c0628cb31ece386c0ad811f19723e746068be108be117473983eb0d9a0fb46fb8fb919c93d9e36281291f3a3d9c0888ed31da931ae67483ad191231c281bc0c50c2a1b0430986111b12332472480d701a61b3435c845d068a3e7481b867d0b2a31ac31486250d86359c8034c6b8d720d146598e371b8610e46048c070d8a37dc0bc8c6b205140de06b80d30d720d147ce845d08aa178466a80c519661a3478f86650cce1b0c81b8629023a057408f8c01205231c46fb8bef06420c6c18a83dd1b861b6c5fb8f92980331ac7c9860f0b4e30e429f8ddd04fa3dfc3678bc118023e9463a81d11da7323c7694c6b8d86370c635843b1efe0e341c88f1c99f3173c3074f3f8c2a1b0430886c70d7602ec0308d8919923cfc6e680d702ba32dc3628f9d08be10e46b38f4f0e561b5c659866919f13aa62678f9c98bf192430a86c10c22362466480d701a6047c35c8f7b068a317c7548f9c99cb30242234b798726025a5cec6c719761afc36a80c520921b0c5ce8b790d221a242ce859b0d9e339461285e30bc2176436680331c9208ac0f3809300d601646658f9704ea09f48058e1f176e067436b8c6f1f1232cc3148e470cca2f1406b90311f25339635f86c7018a339422f8f4e99cb1afc65d86c7173a2de4344859d0d9e166c3488c3f20921b0c0628b19166a1b5473289f1168e067439586d716f632cc63b86291c8e199478a8cc31bfe37943628da7096e12d40be817b1a7e25ec35c834519ca330403580591dae1b346ac8ecf1c8a3f643078f930a8a408c13e4e458d7237dc1908beb1b863914291860e9daf23ec4538fe100c221fc6558d111dae342402c806b204a34fc35c8ab10d8a) (q (ReplayFast.packedGroup 6 0x34d669a86d69b6b36d436350c1a1821b5283dc17520f5419683286c0a047408c360504780c2411a818d0310da93f063578fc0a10f421c3634d719ae21af26d3cda70d7132f60628cbca1cb19a46bf50d1948629148688a3e9d5f1b541178eaea1c714fc6ae50e18d5a1a3286fc6d5062242d2854c4bb096242a2798cf31185e378a6a9cd530d85437630a906b1d8136be7028daf1eb534d60c78d349ed33da43928f64a1b70d1c7a44e819daa3a0436750d981d60a546bb4d61a0d60b846f48690a0d741ac6b050d79c0a1b0a73ece7d0d7943564af8f2f12c12ebe0488baf012d434e6a08c3f0d1134d615d8d349b9b373435d50d1947a401c7484f7d98ea2fe45fe8f7c9ef31b0c7158f78a19f3dac3b48f32a19b16443464c038d8618a46018fd69d4332dc7ce4be597ca3a8275ecebd0d81432e6b38f991f4219b423a8c74a19334847768a8f218f3c2468f8bf514b132d62c88cb49b9b3cf438a8dcca18b19b484950c384fa1d0413a4d33821a34ca860c6270af2316a85fce2b1f0d41a62259069217e3cbc08a90baa17f386c3858f5ca17b098c85e4fd79fae1b0a85ec25f1f8e320c63750bb8d8a19a47c050b98cce31c2694c4131a512ece5da8bb2a16f31d43328690a16b1b541178f949abb1b3c27e8d5ca1673dec68850b1970a31ba819d0330d792fe662c8bf918e92f7e6f18bdf1ec53bae36b86af1dd5355e6ab86af0dad42be6b280929aab355430a8f52990f0ac4110824b037e321a674c86710ca403467486c49a673f8c84a8d32a15b2b7c5ddce93162541c641980711069343e6879070a087410c3624bbf977e2eec69650ab83821ae27b6c5131ed9427648a8443122536d60b58db49ddb2a447768d132139429e8538a26a10b0dd46384ffba1423fec5e090849b4b2e1c6d25043a08631d2854c6c3018a3812853c51b144942962368c7c9d7b350c75e50a3a07213bc7ad50a1848a097413c4ffb98de2f04125827499cb1aec8148ce49f9b1b5436086151f99425e360841306fa425c3af8f409dab3b547fd86b8a13f0174637509d95c23b9a84dc16b0d893f3636a904b0ba61b046a18fcca133238c80e88e09d87105c2098ec31f113afe0148ebea12f1b04209837d1e85424e360909318e939c64af89611ce211c43624fcd8d821b5482584b51f9a119c7bb5095922a244c22181110d89424e6a1846d1eed424631286d69b631b14318862f1a02359c82d504ba0961b526cdd0391e4205e46cd8db10d89423e5708c9f15be3a4a846c61f1c55422e51385171449422636184651ef933be1148ceea10f3d5c38c8f5aa10b098413b50838d8a119469d508187560ec46fe507f84a6373283ed06b055a1a2283dc17302d61aec65886c4a0ef137426f9076a0f33d9c35c50778dae3c6c3614bdb9a723d2a5c6cb8d17b541d60158e189c9b1b3c29f8e4d1e52311427c8c70a0e7019404c4d118a8a09d263fc6d70c4e169c80fc6691a6d329e3588dc30c22391a6bac25d04f541468288d749c972c247258ca69f7f2c247258fbe9fc33f84828901e9ddf392c7774f079fc241447834d099a1231fa78cd0511e3133f68288cfc9c77414471d4edba0a23b6a654d0511951342e7f08d0a995732ac6884fbba0a23eea781ce4b1e0533de7f0905119ed3bb67258eec9de33f847784ee796123b9a749cb091d253eae7258faa9a27392c6894e979c963a5a6cfd0511fc2367a838cfe111ad41be7f088d8995b32b447a506d9a963d326d4c6c1096211946d44e2589863cbc08a8e250d8618a47158e76a0d7185c15986d4a0d3106c06d86b89acb359401a86bca0cf3cbc0af8fdc9877117c35f4dcba072372c7be8d7f18763402832c37320c712cc7ba506189d6137c7ad4f8f8d7634047c7505f8daa15e425c86311a4d37fe36a85cf0c5a37fa82ec43f086e1b6a5eac2d905d13e4e36b86291f252f6e5ed8bd4a0b71b147cc87611f3541667158c710c62364282bc1bb09fe1b3282aca550a62294a829cd4d0d853c8e27c8f2299ff3a6468e8ee597ea3b927f6c17502ee3fb43604cb18b2a32d6337868c9e5f047c79786c49a1332b468488fb11f232d4470872111c532ae8288cab110221fc6588cfe97eb29a45fa8a6a9c972ac41188ab2995b32b47f0cfe10d72392c35e88cf01b623327f0c6bf119e106c4664e4b919a392c46750518f6641443668fe10d7a0cf43d850518f6600dc3d84cb591e632d267fcfbb19fd33165fe8f9a9ff73fec66286cca09f30fc6384dd99bb21b12826c6291a4d35c67c586f919b13b363988f529817284c0dd8a149b0306e406e8d809d1f08cc7ca4b978cd21b125e6c6b9036a3cd2775ceeb0dad30162fa8e369f5b219c1dc88649dd3359c7cc8bf11f012fbe5f78bf31afd3f763628d671f0140e6706903896eb06dc3665009984a178436690090066052c6d6502381a2391608b8f5c9daf1afc3ac8f9c9fe31b5425b862f1f09332e3638ccb02263fc2818c23319dd3fc63638ff1018a3972754cea90d752e9e14b8ba6976f3d0c3ad8f7498671aec1a2837d1e91308e6118c331a013e5e2838f609aa712c42328d5299971af422c86be9f4b0c4463c4c019706024a63cc59d18f21b3a803ca270e5a289276aca1303822852769c73504f533966808f729f7305e47a64be1897e3d026bacfbb10ce21941da8d74a01b) (ReplayFast.packedGroup 6 0x381436184651a9a10542258d6921263e048078c7ba17231c265ad0d11a1e1afc0b686c502e61d4c1bd8369196a31c463d86d51a8218542bc8cd318ba176486250b98d8638ac31e8e76a19f144c8674c7ba1a2343c060816d18f60da41bd875321721b1465a8c7122f21afc0b98373198243d422d8f5b1c0a40e482c86c308ca38ac73b8d470c7a18e47fb906b091e187486e8d551b8a3b347ee8d691ace31d43668de91f423a84642853f1a622e9c3078f3d054e09bc7b24ff79fee44d28bcc6bf0d8a1b5c3348e47090a187460290f520c1301636b8fdd0c6a301263dc6bf08b21af2725cc9514923a0452e90c714b2459c74c8d1322e62b8474b8adf1d25343e68786c69d272c647494d0f88b61afa868d0d11a1e1b5c18480c122721afa687c36906f61d4c86886ad2172030489c86bea1a31b1c22d86bea007116435f4e719ce2400a740ce8121a1455e8ab8d0ea2933a048a48e4a9fc3455c7f04f079ce2455c7408f069a07455c6814c939d02324a748ce811d213c0e8a48f0299ef39c48ab8cf6992b3a0464a4faba2923eaa6cfce7122ae367a779ce811de53a6e7388e9a9a1334247388c7a9a0b39c46848d04a2ef39c44b451759d0228728b9d149151932b66568924995732ac4785171995a249a8b7ce7112d945b67388970a2d73a0450f51699d0228828b3d149151d45968a48a90a2c732ac4775161963231da860ca270a3e28928a6ca47145a4576531915ca033422c80c4ecd9d9a3b027edc8671fb6453285cd0b906220c242c886d50dae18548608c70a1730c3c18883090daa1b5c35886150d26430485c51359a8635327c8c6d709ce18e47c84eb180b23ac27dfc419080e31d2776d149146e28cc5268a611dc232047768fbf151e440489a515f945a457652190c9a2924322852d0a50d81456e6ee8bed04e933fe6868cfe9c6b3f8c35f50c994be4322837c6bb069a3dca717c2611c5d3b566b3851920b9450e27991429a1332b44958d08995b32ac65688ef1daa1b0c8378fdf11f13b566558cad11de41bc86ace4f11f539c673890d50d813a0674086cd1daa38d43675159882a18647a04f2b8daa1ac43088f2a9bf737ec3634cab9956455e45490e9114d302e36084091a9938d671a8c0b0d714556360846520c9454e2348f74a1cb1b1427390e4a2a319b4346514f8d8a11946808d7e9b9b03041298dcca29b0ef43625007946e292c5268a3d200e28c2791cdfd1e4631c2856cd131d2e2b84856500f8cde199c8074c0d8c3a107460650ab8a0a42aa8a5d0bd04f1443e35d859d221d45265458ddd1511451e5c38d62a28b40e47908d36a28740e47ad51418d2a1a24334816f0d892eae5d58f25012544fe0bb8688a27b351c3148e38a03f1b5c273901ea17f1b0c3188c19182612e485f4dc59a8e30943228f5297af2f5c6f950eba1d61afa5dac6bb1e922ed46e24d118a7e344412886cea27717842f186cd00661af289cd0f508b63d3a89bc6c100ca3d9a89aca2d1e12292452e5133984a192c7ca50c397da37748614fb99f721b1a898c6d504664432897c1770d2144b67638e04a0071b144dd909d200544ae2378c70a0b3060c82c86c2a25308c42c086cd061e09448924bcd8ce63e627d7ccb7068a3ebc5e650b182f23d6275bc17902fe3adc3614f239a723c8a7e4cfc90da92e165c28dd498db31b47d04f2784563c9a5dac5991a012f165e28bb52161449e35e8e151ae144960f38274a247064470686c309da1b5a694cd290d81448635e802f21f9447e1178ebe9cb300a4048510ba216396288ec37d00521ae288dc3050dad35de80e8d76a233433c366511784463cea88ac4cf1dad444e59a8f1497672ecc13e51118e463d72887c34d1e91443636a829b1bad31de36b8b7b18ee3ff27c8c6d71a6e1dbc7c85109a2121b5a885cc91203944267ee85f51c7d441e0678ba6a20b116c35f51039a8a09547a45101947e401c51e4c37986e382a611c6150daa308c88083110d8d440622d86be9ad31b14627866d1fb9308e61186c71ad21aec0b990e921ea3d3a611c45b0d7d35a66b48c2302d61b1c22d86be984743a435f90f508b63d3a6b4d0e91ad243d47a7845b0d7d372e87484f120723d32751c6c50cde3a8a6b4cd690c3e372c22c86be98d305d4363845b0d7d35a687a86c521d2121c6b486c71eb605d481c81830dae3c843568c691afd35a622d86be98d30f0c6634dcba1ea43a46e58f5b08b61afa6e5c6c30d8a13a487a812f09261244243848d0d7e116c3638cd702ea372c7ce83c11f41372e36186c509d211346e58f730cfa35fa6e5c6c5088218746b3845b0d8e1b0c27490f50786133c680868d1b9618f4305860d203a31a473b8d711ad2308c6b28f32a1ff1b5410b8ee2a1fb0a6c7c450fb8a121ae284fc06d213d43e615c8ec098871b5c3618fd70c52310c69b4ecb9d961b0a87bd0f700d601647928bc1012543de048809700de2f02765c3931ced38ce0148e331d9543d622f86bea1e71b146b38d011f421d9c7cd50f19ace3e7264fc6bb0b423e3a739ce730d7936be1848dae9d273a4c64f4cad995a2432837ccad121532ae655906ea1df20cc41a903d197e1b0a876c121022a3d0a875c41b0d72037c20b86c0a1d302fc35d83e9018e1b1a7becc591ef939e673c86bca043408435e4c4198821aea873ce9d0d81))) (q (ReplayFast.packedGroup 6 0x17d463884390902406426d8179188541a63348c2917ea41a43618ccf09ce181472b50698d7e116435e8bf51fb61854360817320d6446c22d90f5061203047ac903920d21afc30a86c10c2201845f54fdb861e2fd25e5cbcb0d793eb64328fad1fb52f2e5e591269c7738ec5ee8edaa24f033c8934e418dae139c7204ef19de245a2614cbf5223630a45d486bf1fa205cc820845b19952ea61878bf49c2f12d470b4fd197ea3f4418886d49fa33f443608bf5175230a405d86bf223645ac5f090411d0e05b466581a51f5212f47a08c3f21d61ae40148ebf1f1208c46128cd09d0f3f4488d8c2917ea1b1472383090dad3f461878bf4a0771b542e7903a97532fd45d483110da92ea635e8c2917ea1afc88d916b17c22ea40b9904108ae332a5d4c30f17e92f86360840917c130a65fa8c2906221b52614cc2900c22fd40b9906b0c2a2ea47e886111e5e2fd40b990f50d7e446c22d9175199640e43958de902be419c6b48c511dd53f461878bf498532fd461483110da930a630a86c0a1073e246b8829922152fd635f845b0d8d320619c83a29e033c046408bf514c1434e3678a6b21a543267de90c8996732cc638912390660e4c41a50ada2ce45cc8564fa98d8245ac16484bd1d7e1ae461fc6c10826358630a8f40990b3b446428db2a14b1b0420290a49bff1b047ac8d2f20723cbc7eb517582e602ec7ac4ef19b2e325a83fcf1920fd41066f482df0d212e665cc9040986330c46384c999a06326477891751d2a28cc6ff516b8d7e11648b5515f88b21afa5deca69177a457a750cd031d41389e8ba897b1c4d410610e9040a2d745ac363830f1ac1416633486949ac345ac36383110daa1afc6b0916b0d8e1ac482c86c102e6330418480c10dae30fc8358cc91b12184479790eb17d61b147d486c3097218a41ca8e772246420a5f5c6d70d8e03043348cc717d63e7422f844108723d6481c8eea987f1b1c06086d50d8205cc35e86910d12391c61f866518521b147e886c320be12e43148e8718e233d47958de50d722f9c3668c2501a63de40178d769fa31b1c0bc845f1eb135868b586c70d62416436081731982332c05d8de91ac21a443468d870c222fb41e78beb21d63f447ce86c508be110421c8f5920720bac7754d738d9e29ac6358eeca2af238c88588e09cb729545298d5103ae073c72d4d079a0e455a5cbcf630e963cca869d02b1dd932e62ee8cb8a2bf294c776516b88b61afa6ffcdff22f1326e36689bb22c6241c8b886c5213a248468d916d131633ac6cb8c9722d233f4683915711d6240c48e8d1922de261c6c78f0d193645ac8038d0919e63bcc51e8e8d1ce232648ba8a3322f2291c7828a631e1e320474d8e951de2340c78c886710ca0eec1db915ea0331b1433486111fb93f4e35c80331aca44ec7e986cca0b3416488dc6b70daa1ab488d4dff9bfe3c12864d0c9203231c282cd05921a60c3c36350d388b61afa82cc0bd21a2416436a861521a612f436383090dae2e5c6658de90d21434e82c86d50c2a1af486990d1198235cc72486cc9ae71b5430a90d11bc2373c6ac836f1d7e1ae282cc31120b21afa841d0f51eb1416622d86c69b9b0434639512f8d8e05dc7a74b9782da2e5c897507f9a0641fa6ffce9b1e1d41fe7828ea19de2343c7874f099e12459a7fbcd031de143461bb86b921a21b3c01f837319823fdc7508fed20fd3a867fb8ea106ee1ae486886cf007e1d4c1b9837b06d2330483f86d50d6218540b681730d8a1afc869869118e219b42bc8dff1ada31348494ff79fee1afa750c3770d724344367803f06e63304750907f1b9a4164750903906ee1ae486886cf007e0dcc1bd8369198205dc39381990d8a1afc84186d70cd2391c66384850c3a2fb46bf8c051ae63cf2841ccc106d20dec1b9875321a21b3c1bb86b9007e41647508dcd033605dc393819902e61afc36281830d86119481c82531e7a420c6388e2b217236446a38d311eee1a4420a90c49a631b1430e90dd1ace34c47d04dcda0b23a8481c83770d724344367803f0ea60dcc1bd8369198203046e6825320fe1b1435f8f3d02e61ab436b81830d8611948418c71217236bc8ae8d2a9b5f33041b990d10d9e0ddc35c803f0d7e37343a9837b06d2187434186791b5d3a8675090590d8e383c3a983991f3d3a8635a86c6a0ff030483f4ecd8cda1a4282cc6bf20b20c4406090f508b63d6a7fbc45b0d8d416635f845b0d8d334e7898cd29a4b2d24692508f9a263a5c8474cfb8d723c5c67d800d001e1b628bccc9514923a04844ca6321113f563618fd518e1389e7388c98a11332048644fdb9fb631c274cce9922e5319e73b8c672111311633390cc9a773c348bbcc9b22d5457e3668a3d1cfe457a6aac6150daa0aec6aa515d882a35a4849515f948e457a8a4d149192a4404524915c9a2f345c8bb4d33922a34cc4894c7b8576375a669cf0b196b32648ba4d0f9d2a3a6a868d0d11a1e3fb4363845b0d7d343e86883770d721d4c1b9837b06d23304687816d0d7e32d46698683090a187433c8dae99df33bc36a4daf8d5a1b5c18486b5018243d430691431c0a36bc7c08fdd089a31ec69d8c451c4e00fc1298f3c99a7343c65a86ad0dae1ad486886bf02da05cc060875306f60da4669510d8daa08a48864c5d8cde16443454cd386121b1487a8f5b2286) (q (ReplayFast.packedGroup 6 0x42c67d8ca89b3f02e4039809297372e6c85690d2a11328d45168a4b211133de361818d00e635ea68cd16319fa341c4758903124645c44c58ceb123a34644c38d8f1dee325c68b89831e263be48bb900714663dbc5318ee11a123bec7798e8d1e02328c67b88651b3e3c1c64a8a5f1a393dbe5248a47220228b2856cd8b215a1b5a771c6d5043a3b8a74fc6c517de3a7c7b74bdd85361b341178d109edf34047b74c018456079c60051278d8a403484e8c989cf339e47c44beb90fe3c647fb86bf1d2a116447d4ccf8d86333c87a86c30d661b1c0c1911b018a3d6a667d11b1d5d399e73386d498873cbc70d4c9993763eec6838d0b22de248468a898d11d6240c48e8d1713123bf46cb8c971a0a3b7c77989831dfe3c348bb8a371dea401c3618995207a39c478c8c9897871b5431885751ea12ec613f871104f133de67e8d071a16248468a89871b1e3c348bb88eb1206247468b89831e263c2c65a8a33148e32b44c58ceb1b2e325c6848cf31de628dc77a90071e02328c1d6886719ed42161b290849b0f42b462f4bdb97b61aea83fcf2f08ca3d7262fccfd1a0e342c4908d15130e363c786917711d6240c48e8d1713063c4c7858cb5146632b44c58ceb1b2e325c6848edf1de628dc77a90071e02317c8bc8ce920fd309e6588691184e1a326fdd11b060a37ec36b4bdb9a022f6a888d1111b0d3ce65f6827f1e722ec45e1909e9eab0aec7aa4d1d95ba347280cc6f11a5d329e1178ea6977b321c35c50db8d76167486d4ba397362e8c8128245177934de35c80651eb9438e367859d21c53d567a9873d1ea943862ce90e09d8710247614d998d7616546cc4c019c9200cc6004ff99ff2176c3074f478d9a3d7c7a381b71aca371a7f2c6bb068e3f92666c6bb182e306c1b28f8e9e470e1c1c48f22a133426466686c31fbe1af275cc59b1d7137fe1a283711bdd38963668dbf172d3aae133827aa00f28dc8034ea58d8210447524ed3845e387c1828ed31ff53cfe35c84071e7d4246363816b19953a3e36a829b1d1d44b687186ce99eb32ec3634ea19a46330486883851cb21ae282acfc704f53dbe2378f6e992735941ce80909ddf308c24f4bdf98ae2f7c82e4e998d9a087c0f381b31b8d3c0e52e8e951e123a6c7818f0f15c23c1474c8eee9d873b0c35e4e999d32325452c4fad9e6231c2891cfbb19fa448c7d64c9d995a262c6758d971a16248468a89871b1e3c3464e8d0919e6324c8bb8a371dea340c481891d1a2e260c7898f0b196a28cc7768a4d22f2415478290991d4142de36184650c3e19b43378e2b18ce3df265dc45b0d7d39566e18e549f8b2b3c7e28ad09cc3370c7304fc39f861b525c5cb8b0da940be83586151f292e5e5cb86cca2eb063c36b506988ca3dd2691c6c117ea348c3638173018243d47a74e938d5a391a80dc6cf0692406a691c45b0d7d3e5e20c8f969e4731c41ba8f229dd31b1484590a71dd231c28b0d1611a4531de63b8d229cd339a46914b7b96f6348a865d0cb0d8945a66868d1f1a262b848b48e9299f331d46e18cf89ccb088c85e4cf79e0e33dc5228a5f1a39348e691911b1cc945be4909170995723ac65550f9843a43e28b6c66f0d1534766868d1c9b9b245448990951b993a2674486c0a2d32b7c7728e969d0344ec7c44cb98d7e3e7465c8d669fa700a47e94c95992a3a02722c6c1019e391276aced50a1e359a8b3cecf19f532fe65f80949b2b0abc7ca4d1b804e02427f8c6d50baa3fc268ecd1f1e062b847778ee59d323b9468e517382fe06c2773c22705623b02781cf031dcd3eae7d58ee69a3b34748b95171a2e2346a656ccad1b2945968b88d94995732ac4844d0b9956241a8b1d163120d340e6818d0a9a4334848b24d1f9a3e459a64ecc9d22d1346e68d916c9b2b36548b64d199a3245ba68acd1522dd3f6e22c90f519b134a625c8d28a013402435e5083a1061af273dd0e91cf53a7674e86c097972f245e54c7b98f61b528a2c183228945668ac86c09ad3312c6b4516b97da09628a6cddd03d9410688d9040a287446c8a14f699ed21b5a899d06b2265317e3668a3f18be4532856cacf217a2b42614cf210d21401e5259007147d433633390cc9fd711dc63850bfa17e3faa770cee122c9325e64b91689a53199c3328d28a113290c8444ca399461ae25facbf518520c4436a4cff9aa23bb274ec4b31d3930a65fa83111851431e8638cff215930a66148bf5223645ac7ed906922ea1b0c25c902f0b9e176465d86c11eea119c85b902ca05f12e488d902f1bc932ee61491750d8612e4834911b17163f6c35f8bf502e630a48ba86c3097241a488d830901821b5c72386290d8a316c6f28f2b0afe43d422d86051eb2390c81c8667197634a67158c0318e945d68348c2917ea1afc88d916b22ea1b042608cdd1e8234a435c86bd21d6130487a845b19ea1b346b8802f01c63e246128e6f1bca324405d8d43225a42428bacbf51fb6446c35f9069209243d422d9174a0d32fd483483090dad41a65fa8fdb0c2a1b040b98c290d7e446c83486c521ea02ec22d8f5902f230f430a86c102e601846644c3d8cce1a3461e8eaa99931b0c3098e2b09721854360906b199238946ff506997ea3f6c30a86c102e6184c61486bf223619a483487570af202ec31f868d061243d422d8f59207234dc71b8c3d194e) (ReplayFast.packedGroup 6 0x32ec3588ccb018241b436290b118b605dc35f8ecd1c8e1b5c87a8e050d8612d46958c211816104c6a186bd0d72447c5c54c5b8d76348c30a8d87018232ec87a8f4ea1631aec69186151b0e030483686c508ca1b0c65d86b1216243d489750b1a09243d4843506d9976348c0b6906c99971aec69186151b0e43d465d8cd6a08303140f3822b1e3940b635e80c518013f0e1878d870d823f0c0b586c51d2640b27e1c6b106121b5c7e184f50e3a391c82086c5199612e436190f52161379e6808d569f873f0c35883090dae379c38e831118b618a43618ca921ea3d627e1c45b0d7d379e18886b11bce13d43ab90411995379e6f3857f0e3a1ac418486d71f861afc72386910d8a43d422d90b10d863d6431490391e5634a26f3c6b10d7e410422d8cca9b0f0c246c34e81984a3a026c3cbf510fe1aec35886d71b0e1b144de8d4b1bce38d461d859d0b2a166c56e86cf14d61c741878311168e2cd48b0913b13e23a640d0816b0d7e24ac4bc8d091bca12fc26084b50d7a23ec42686c3132a3f7c8b1903d19fa33cc8b28d071de6262c4758ceb1206365c4918c971a2a261c6c78f0d22ee401c51b8ef51e02334c6288c49207633e41188ddd1d8a363468b89831e263c2c65a8a331ede2e6c5318ee12182307c69990051e323fdc74a8e9b1e1e3c1464a8a5f20ea14948538a3d1d22347283ad03d109a21fc83a86ba9a6708c448a8d330896113463e8c4117e639ec6fb8f4705321b32860cc1b1c0643047de8a3f2111363667e8d0711d6240c48e8d8d12263fdc0ac88651e31334e35f8de5096a26544bc892b0d8612fc35e8fdf11f6458c8b2898b19d6365c64b8d0919e63bcc43f84c1207a213467e8d0711d6240c4918d15130e363c7869177146e3bd46a08a6b0d9e1aec6a18cd31f0608c47628c7d21da306c7018c2f1f7a1b3451f8a2703ce00cc5189171148e3efc8448c07196a31d47858c8d1ec23c4c0db89831b8e345c14a8dcd123943b63618d430d7a1aec1188ec521da26547ef88fb22c645944c58ceb1b2e325c43f903d109a33f468388eb1206248c68a89871b1e3c348bb90071a1233cc7798a371dea3c0453586cf183e40142398f1918ea3fdc6468f611b1a345c4c18f131e1632d45198f6f1736298c7708e151bea35ec67b8075229224544898dcd021e042c5e88dad00623f146b95149a2c621fc81e884d19fa341c4758903124634544c38d8f1e1a45dc6c68d1713063c4c7858cb5146608c48b2898b19d6365c64b90071a1233cc7798a371dea3c0435d8e951d363c3c782914915a21a64307852120eb1b3451f90751a313c0e84a8f029c2b03ac70a8dcd1e0735447814cd3932a25e43618fdf22c645944c58ceb1b2e325c6848cf31de621fc67e8d0711d6240c4918d15130e363c7869177146e3bd435d8d470c4e1a5c6be900518e22b4463e8f1908e63fbc7fb8c751b1a323468b8e151306334c67f4de59bbe3f0c6f28ebd18613a6687a8f58a277116c35f4c3b8d620c3c3444e358d622fd435d86d71bce41046c386c5137a21fc61285d90b9e178c2f08e3511f6426461d84c11b3e12d432a86c3132a2cd489d903d1d320c3c3444e9993e221342ce859b15ba1b3c1878e99168e4244856916112f2317a61dc5cf0bb21ac45fa86bb0dae379c63a85e10d9a178c35e8c251b0e1b146a58c3b06fa447435c8ba921ea3e248758f77180e3e741e691410d7e116c38e8f589753178c61290f51cf930ee35e8c2517fa1afc6a1849f180e30ec7df86b901a600bc7c44bfd9e822ff47ba4de7861e379a6c3c6d7061e381a832d0e904620e84048504fa07205fc75150d186e6434260fc6910d12307c8274c218d82308483290d1a1a21aea82fd05f18e142c685886c6981318443484e2f9c5e31ba7f1c6c702f23ab438e8f58a0cf2d1c36b91611d26193c59a4fbf8d7e0d147df8f9ca11f343468f8ee5211d3db631685751ed931b66368d7e9d5702e47554b8597122e126c9cd931bd535be6f08d6ea19f1b3419390cf1f7d454e2ba86c11ab235f48a94fd99d8a3d02693c6c1208e034c8884edb99761b1a62fc92b18bd3c1e187884d1e0e1cac36b819f13e240e40cd911b168e332c6f48edb15ba0c4472b8ff516321b5459a8c770c2a184430990371a4e1af447d91370d7242644bd86c10bea37a481c887f0d761afc4958fd9068a410c8338fe321e230f47ce81791a5e26f46598c09132633040358df71b0d349e22c86be9db70c44395819f2236066c6658de90d8605e436290390daa1844309868d1db63e646ab84410d7d3b6e36286bb0dae34041e486271c6e17d46e18bfb21e1400611590009e0f0c44783906b0e561b5c81c819b033e446c36a8629061e3b6c6f48f21199612e47e18d271e5615fc6945095a12a1afa878d0f10d7d3b6e88d86909e0f41ac88d86c3061e3c843484cff8d9e29ac67f4bcd9ace2f32654d11b061e4122802c867200a219267dc6c7018a0c246da4e198c26166c3444f098c26166c3474faba112330a712cd591c4932e67df8cb89b3f116c35f5171a2c6213481e8cfd1a0e23ac481892322e2262c6758d15130e363c77b8c971e1a45dc8038a31148e298c7708d091df63bcc51b8ef51e02367c35c8fab21122b8465a8d131e163c247898a5d13062954529902b1a2e073c70c891d1b1a030c48a89131fee))))) (q (q (q (ReplayFast.packedGroup 6 0x3f6c35f4fab963231448538db31f5538961d583b11c4a34028a0c69522823c848174f399e7241626f3cde70d8937663628c1b1a461aec60b8d01189a31446ec83090d8e137486586be9bb31b146ec8e0d09ba1b1c35f80c5223d376660d8d230d76305c60e8c53189a31446ec86bea1432e5c35c4e2d83ce38b412590a097a73e245e98cd89947328c71d4e4f9206241447d8e4f1fed447e87a845b1eb541e68688d230d7633041b89078976f2edc3604d1b9a361b5c87a8e04a2d3362c56e91689a37116c35f4bbf818a08bc36b8307177e35d27bbc6b11e721a22630c6d51f0a184431790caa05f43d40d851479d8a116435e4d619ac21b02881cbed22053cde35c806504563cdc8a38098a24b08ac8924e2f8d8243447a04ce38d82427c7b34fd99fb21b02769ced301322e1c67150a1a14238ba66bc18302fe44ba735cb3522c13bbe7778e6aa25f2fd489750459f563c52897d0f519761b1c0608d870daa348c3628f5b225e08bc8228cd71bae40bc74986d705de35aa66bd04519761b1c06086c50d7e348c36184651eb640e46c386d5045e335c30e90dd18c21b5c1778d6a98c31b14356866905e2442266bcc25197627c44dd89930d8e335c4bc80c112561b1435f909d195a262c6758d97192e34246798ef31b0e1b5469186c318c233d4117884d225e2d1c7ad8b3708ca3ddc7a18e930962330436b8e690d7a23ec0488d1b0312061c6c58f150536447c14b8ea11d8a359407d803116321b3451e86b92246220447090b31d1a0dbc6068d0722c6321447589211986240c68a8e71130e32d46c78f0d22ee317456e8d7298bb1b3462e8faca08b32ec36380c10d7e361c36a8d230d861b146308cd719ea08bc8978f5b08ca1b3c8228c25175a43747bb8f4318ba12c466086bd01220a6c88f8ea11aca1b3435c90b306de3eb627e8fac975b1b0c6c386d519761b1c060912f1a461b146308cd719ea3d3c35f84651eb640e41179045175a09ec17786d70d5a19a4749861d22112eb66a3822f0d86348c5f680af0492093c04a8bad18de01c473b84b10d7a0a6c88f86cd0d7242cc80d50459a4633d436a84651bae40bc7bb8f431d2612c466086d70d7a411472c82ef0d9a1ae4859901b17da09ea67ad0d11d39361e6c38cbb0d8d31866918c6108121afa630cbf50d7a318467a8edb0d6242dc87a9142a16f348c36a86bf08261ae488f90d10d8612cc3628465227205cc7ba90b708963e0267acc610d7a348c65d86c71b0e1b5435f84130d72447c6308d2321a21b0c2598cbb0d8a119467a8f7521ea335a67ac6c51a461b0c2328cf50d7e4344259902d19761b1c6c38c65184a42d2632c6c30966105436386c508ca117c3078f5b2072319485b8d69208540b665d906b1eea43d466b4c6181763182890cc4d18a642627bdcc49189e426286bca331edd43f687e86bc99eb33d486b86bf1ef61b346c38d230daa102487584130d7243d48904e858d5a331a86bcd870daa2fd46ee80c1045e09d285dc6c509ce42ea74fc36d1d3d3b9e77386d49d3f305c74f4fcf9f9e1b5279fcf3f0d7d45ce0b591729eab3d5436a4dfb862237ea709ce130da9385e70b86d4a22344443604c93a1d2324a5cccb9f1731318665d86c698cb319463050d59a1643546554b91818a3b126b8c6bd1ae23e245c88e6ea09740e426f8f569997422c85390f29d9b43a41f38e049e73031435f91391e7211647664f398d6241b436081750d2205ac36286690dae3ce48ad8ccb0b3a1b3c3589041045e1b346e785e109ea412c86b4ecd8d6241b436081750d2205ac36286690dae3b3435f8f39199616743678e85205a1b0c22d8e049d0b1ac483686c102ea1a440b586c50cd21b5c35f8ccb1d0a3784361845b1c0937862ce86cf0b3616545f686b10972378436681e71c5a08a4641905e9bc308bc6f04e858d6241b436081750d2205ac36286690dae3b3479c8ccb0b3a1b3c2cd859517da31e413d86cd08b617847428f5b1c0a40e436184b9209642fc3318c650c6231c46ec8c831d9e2ef470f502d8d7a1afc81686cd0bc23a14825822f1a7e1ae45cb834518c632e279cd06d0d82332c2cd859517da1ac41188f390d9a178406285811ab215d413d915b0c1e1afc22d845922723d6c35e872702ea40e469f86c50d22412435c8d011d9a19a43618ecf204e1b5c23b90cb1aea09843178eb1197e3dfa79ccccb0b3a41043674d799af21ae42ce8f391e6941b6062906c9a9743ac7c4506da0da1b146a58f5b08b61afa836cccb20da13d425a90a31d763d6c36181571e4240241e384831afd4026665859d0d9e130425f86bd18021b342f084b50d86060c36b8f210b36165435890091c063502804c4b50d86060c36b8f210b362fb4117864704f6451463f8e9f20a941b6836845b0d7d350674f8c70a0db332c2cd85950d623d6c7a7903920da3c840c18d410dae05d435f90091eea45645fe846f1b8631c43138dc8a0131b5c66090d11afa400c61686272012198a836cccb0b2a1ac4361846520da33041be90d11afa1ae43188ecb1bb608bc808506d8d86119466586b11eea127c0ba86bf1d9a10242098d430d7a1ae42e78c670c5e3ae433182311a7d361e66586b11a4632ec30a8d87017641b436290f5210e3d3c8978173227e30a470383cf0d861b5c25a8cda99971aec69186151b0e) (ReplayFast.packedGroup 6 0x2e6c360861320d643d40629111208e3f9c35c80d3226e349c7ae8ea120f61b147978cc7199a1b5c184845b223e381481c8fd4a2231dc430a8d230d761afc8488b9b018a43d47f286cf0d821844309906b17da165433e8687168e4444184904122e61b34362858108b638147ad86c320723ae425c8db11cee326483f80d30d720dc46404c99811e35d464c4b9b88b61b1a888c6d71a461aec2ca8add0d7e1b04062845b22220c4459a9161173605ac7f18f590d8640e47218eb90972300c6e14b9b8d7e116447d845b13e21b5c4958d2310fe1aec4bd8d090d821b144dd8d57201a42742738fbb195a1b0c4ca8d0713163f7c6798ceb1a1623ac7798d971242240c64b8d151ce2261c65a8d8f1e1a45dc51b8ef51736326481090eb01a61ae41b883451bde13147ce4c998d76019475886b919123262810c6c51a461aec3608f5d1c8a3cbc8108fbd07560d947cd844d1bdd408686b8cff20421b3451e8ccb2111444636b86bf2272447c0b590391aad32661a29012a123424436386bf018a326436b83092222383488f5111a1221b1c0628fe50d9e18543608c990dae0c246008e69222205ac36289f118d22d1c35f8d230d7618443b88ee9208e454484c868d196233b47548cab0306447a655c9bb0c2a25ec49586bf0d8a4274656898b1a4621fc35d900d1f76341c65589211a2a261c77e8d97192e23ac426861319663c64727891d1a2e260c77f8f0d22ee401c7fb86c120d641fc7ae8a3d0d9a0c246c580c515ba29ac36789931ce232d486b8a3314c63b845f58ffb21ea116422a845d223e1cd40f488fb0312061c64d8e951d363c3c7828cbf166a3c54725902b18d62f048194cbf8c82193c1178e771aea32fa5f5cd09125632b44c58edf1de621fc7dd8d071956248468a89871dfa365c64b8e8d1b162b744268c8317d62e246388e9b012a422c787822f211228b47828b3514863a4478a8a5f22d13ba636386cf0dae39a44f886bf1dd233b618480c50d86060c88f4ee9818a18541848c01147a26ec4bd8d0912561afc362909d195a262c76f8ef30d9a348c35d85950c22184c33e8ee919da2b7443f900d1f76341c4268cb321aa3c644908d031c9e345448e89871a2e3bf44c18d971dfe325c78691771462291c8218cb51ce2264c0c1911ea0871b342f08b190d7e185469186bb0b2a1844309867d1dd228f46c587712112410c588860f1986430c1179112a0871b342f0867d147a362c30a86c10c22184c83590431f56318c78a8b350c9a08bc69f90c32141410e36685e10d8a1afc69186bb0d82410c7ee90cb0be23cbc1e490f108ba18248758e251a6d326684886c7018a444430a86c102d61b1463486bf1fca1b3c30887710cd21a345f68c990612410436685e121ea447c8308e0505ea1b0c5d88ddd0c1e17d42f790429933444430a86c121221b1c0b586c50ee231a430986111a461aec7f286690d1a457c47d8b1917da031456e89f1168e21fc4bd906b1aae139c64c8c7720ce2cd46fd8ec720c132664dd892b0d7e1b1484e8cad131640347dd8d071a16248468a89871dfa365c64b8d091dbe3bcc4ca8d8f1e1a45dc51b8ef50d863f7c47589031ce232d481e884d14d61b3c64c8b9b215a3ef487b806b1fd200a451e8d189aaf1b1435f8d57207e38da6abc6c50d7e370c2f7843917f6355c1e48f9c9ccb3a9c7328bb0a123116c35f51118d7e116c87a86151a461b1c0628d3d1e0e3d62634c6bf0c2a1b0487a845b1b121b1a750c6150d821afc0ba845b0d8d3f967f28ea10d8d3f967f286151a461aec2ce86c10ee231a435f845b2222398c6f48ea921221b12888c6150d821afc22d90f51b1305d41878d3c98d3185469186bb0b3a1b0463481751b12411c35f4c699fca185469186bb0b3a1b043b88ea11cc637a484886c50d7e0d347a580c518d13f9630a8d230d7616747f286b91d421b1c30a86c101a6348c35d859d20d6031403291110d8a1afc1a68c691e953a8622d86be98d331a422d86be98d3185469186bb0b3a43d43b886c718d23d3c7ff86d7061e331a634c6151a461aec1d586131a020ec42ce90f50d8218443b88c691cc6331c35f84cf098e133436b845b069a11647ce8ea121d640a40198e0521ea1b0c31890831efe0e4c73980969d43185469186bb0d8243d47ff86bf069a1dc46348e6320f61674308861320d63a847d984cf098e13341d58f9d21d638cc814ce051fab1b0c25c8fd49f67185436086bf08b2348c35d834d0ee21674634915120f605ac87a86110c2641ac8378f4b19821d447d9902918e21ae46418be301a600a47ae8fdb17a62e3c04b8baf1d922dcc3618fb119cd3ece30a8d230d76167436086bf20de1b342f0853f069a1dc463491510c2215d47d986b9172e433c28990f09f67322430a86c101a6348c35d859d21ea18443b8906b02d631a48a886bf069a11648378f4b19821d447ae80291fb62f4c04b8b8f1d922dcc5c486c319ce0e4c7d8d01d024a049c7d88fb301e62df403f4e338d9a178429f90f51a461aec3608d010aea38cc79886b900ca44dc7ae809718d23cbc73191510d7e131c22c8fdb1d921b0c31883931e893cc668086cd09fa389419b8f309d43115435f4e7380d6016487a83091c0a33ec7a78f5b0d861b1463490391a02454473186bf0c62133422c8e72971f18548358f5d171e)) (q (ReplayFast.packedGroup 6 0x42648b38e3a9e3b1af46c58bed15ba1b3c6ca8f1d04f62c640f482f305de2c3c7608dd7198604d47138eec99ff2dd47288f8721ea391c362816b1a793bb635e829b147a29ac36790d71dda33fc8448d731cb6441c5128b6f19b13f0e7e18f769d4f39447534b759f0e1b1a84dce5d1bdd40f6363816b1f71343e6c78eff132626147ef8d0e996732cc81e86c29e9b08a463c5049a2121b1c72890491a363d34749909aa15742ac5ba4bdb99da2f6a82bd05721f52eae5d580909993131c7b9507da0d641f43ba868a987b1a2c3b8868c9caf45b43b88cb09e5b31a47de8f72a2db31a48b64cf599ea1b026decdbd0d8d327e568825f159d30266048eea9b07092c6c18c9e9c1300a47044f8788b61afa7facff50d813f26118822b1f921b327fac41322963d026abc4c91bdd39d613d8d751ce9343e7fb8d0ea02740848094f078d9e33b46658f289da7116c35f510988b61afa784ccc70dad31fe36286d718fe19a46048f091bce314c8a88db9a2b63f2a6aecbed1ab9441614d90e30d99308e61186150da9443e81086b900ca034c7d74c338c4a189c8794c23984630cc887848d0d7e44142438491018a447c81086b91b7208bc06290391f0200a422c86bc9f03351c0488099029a1c3c73b4c239866443c6118f810d7e44142498487212a2fb430e867d018a08bc843911f04f640e417791089867443c83586151c71443e35f8311220b116c3634f819f0244143634f819846124c34190950c2a1b5435686d71f0204bc09986bf221e30cc36786b9190e3b4c22c86bc9da71ae488786cf196e031411780291da53e0635686d71846124c3419095090e19e488d86bf1c4240e40bf844d1f01397681086b89eb341ac243901998863cbc80c4fffa1ea116c89c8e511ffe1b5c7ac90392236397418786d50c2a184430986c11e0e3f8c78f8f211aad3c1e89c8e5108b643d472e86d50c2618441878fff0dae3d64783903922361b0c25c8ff51f0e1b143348cb1217e3cb472b4f8788b643d472e86d5227239447ac8f070d8612e430a86c10c260c3c7ff86d7207241ac88d8f87187a1ae46648e2b0de2310c7eb4fd59e063ef47ea4f8788b21af422a845d21ea44e488d8e5120d63d647ff90391e0e05e436b8ea10d8639741878ff50daa30f430a84b90c22184c3148e2b1cee3e1c6018c431dd6370c63a8cf921d619f47c9842d181e42445fb8dbaa10f44e4393911e9b7b05ac6de4bfb97f6421a6abcd57210d451e8a390869fb33f648434de79bce421a888d1111c9d2fd65fa8dfe9af335e48434ecd9d9a421a7dfcfbf210d413e8279086a2a7454c8434b919722421a783cbf51e0d3c8e7919086a1c7438c8435085a10a421a86dcbf521b53c267849086a1c343848434e9f9d3e421a613cc27210d386670c9086a25b44b48434bdb97ea2f6a6cccbf51b31449e8889127210d32768888c9c9fef44447fb4d03a222340a683d1111a0d32c665890869b4336848435155a2aa421a887cbf5221d453e8a79086a0df2fd48374faf9f5e421a88ed11d210d2ed65fa8bb49abb357484350f3a1e6421a64fcbf5193d3a8e75190869b6336c48435097a12e421a674cce9210d33965fa8ce49b5336a48434f8f97ea3e3a7a4cbf51e9141468289086a01b40348434c7998f2421a7d2cfa5210d404e5fa90129fc344447f04fe797ea3f9a731ce63210d374e6e990869d6b3ad48434ec59d8a421a680cd01210d36fe6df90869ba32fd46e84dab9b56421a6ddcbf51b7530ae5fa8c2a9b0b2fd46c24d7d9afa421a754c599210d34e669c90869ee72fd47b94ced869a421a774c59b210d31a62ca9086999716748434f9b868e421a810c345210d390e1f2908699030f8c8434c998706421a75cc3cb210d45ce1f39086999b1d448434ea186e2421a8a5c37d210d3e9e5fa8fa6a2d72fd48b54dc5875e421a705c3a7210d38fe1e090869a4f0f248434be98786421a651c3bf210d3ef61d890869e070eac8434def97ea37ba7a5cbf51e9542565fa8f489887310c3604d95852e365283bd03920ee3d6a619cbf51865420684090869ca30c447e186d49dc3116c35f4d51a22229ac3678d51200e29847708e51212a3eec68388eb1206247468b89831e263c2c65a90d719fe3c0c7de8ca31fed2fc65f88be91fad335e843822f1721411e18780c5205d37b6062902e9773376c72c8bb91bd935be1178d6ea2232fd443f508797ea1aea6b6c179205d312e36a8c4d189618646b64bcd979a31d2691ccc121a202526c3ccf50d8139b673686c09b4b00a435c8ded1b4a0262897c72705de1b1466386d699770c447f9845b0d7d2f76117915b17ba1a225facbf519761b1c89790f501823d3a897d0f5225d418e868846520c544be65d86c702da44bc0bb8d870daa2fd469190872222412435686d69a472fd465d86c71a4644bc0b680c121ea3d3a691cd2319761b1c06090f51e9d348e65d86c71a46185436a861d0c3e41ac0bb816d0e321afc36290472072335c79086d70d5a3a145f68d271b86372471f8e0b1b8a3b043078ddd0442452a693ccbb0d8e348c628846d1b35411e65d86c70d7e1c6488f51118d8e0c1c66b908697f71afc3628bfb08723e741e48f98998b1afc36290f11ace331463a4e118d8205ac70886f11d1137fe6ff86ba9fc705ac7f150918ee2185469186bf2122) (q (ReplayFast.packedGroup 6 0x65c82986d70d5e3f046ad8e171b9e312c8498c250d861b34648802f1cf1414e35f817503063dd48294eb782de3adc8175069a0d21b027bacf870d8e3dd464586c29eeb3e1c36386bd0d8211947ba8c131ade2e42609c6c108ca3dd4660915508261ae435e80291f0e1b1c6098cbd0d99304e360846518263dd47c386c70d7a10543b680c519ae2e446db8bc304623f246be8f511b6219dc8494bb5982a42145da4de79f0e36243634cc98cfa3322602cc051ad2379a6c1c2451b05443e676910f0d9d2ed66768bb4991703141818183223e1afa5cdc6bf17363e1c3634b9b818a2e6c6458f8721ea3812645cc8b1d5a1ab436b4ead9d5a32c436b90a50daa0c447708ead0cea45d48688fbd1f7243d48308f99089a3cb27dcc16f1f7142968ba8b9321a23ab426090a522b23a8c1848183223d3a8e7568e57061e3ef436b8675223e05e481c8f9908823baa645cc6919152eae07e8baa99173ab48ba8c8b1d461ae470484590d793ff65888ffc988b1b1c0b78fb89d47452c7514ead9d5a3e1c3634ead8d8a05e4756816f208d38a671486d69d5b3ab436a91750c2a34e2756c6c521ea3ab41888f87018a3522756cf870d8d30663588c1899bb12c466e51758d821afc7c386c722ea3ab46348311188a2e6408c8ba10d8a05ac0bc8e1120d60abc83e8e5f1bd21a2a72fc6d705761b1472f8b851a6938463638e111cba40f25d0c6c1188a2e6408c8ba10d7e3e1c36391751d5a0c446348fbd0cde1a2c8358d2f213e3d7468d90e90332374435c902301ba433483d86ad0dae3d5415d8f1b04e22f645e78fa2a19b3ab472b4d1b8d821afc6228b9902323ab46348fbd1f0e1b1c337868b20d634bc68d86ad20f5427e6458cc1213e39748664c459d5a1b0435f8c450d7240847c38c690d8e45d418882b1207a1b1472b8d98a07b1b1c360816b207a3a248748cc12129366636086bf188a1ae481091751f0e1b1c1888c69219a36646608ea121d2089c7738095029a447a622d1750d82311464386ce97331b047c386c722ea3ab41888c69191631bc5cc86b91dc6060c0bc86d70d8a41f472b90fe97331b0435f8f870d8e45d4756831118d240845cc86c502d635b48748dd1212a311c6608f4f0d153b8e8ba82bf1d5a31a43608f870d8e3b8c362816b022a384483582af20fa1a2c6f48e5f1baa34b469a8bc517192e667de8c6922ea43347a58cc121d233345cc4ee39d5a31a4337868b20d6395c7714eada2ea1b047c386c70d7e05d418682ad1d5a1b147de8eb30cea426c80a90391c413ace36b86c122ea3e1c3638175061a060c71086be9d5b45d43608f870d8e0c3487a8eaca2eb1b047c386c722ea1b1487a8fe29c5318942fa8e28a2eb1b548ba8e569a5f1b046978e1b19821bc472e8f72a2eb1b047c386c702ea0c3c87a8d3ca1371afc3608d2f1c36426c8749138a1373304378909a9d4740848664d398d62410260ec6ab208143367de8f729833185434a4e6b861e0c441848b471cd531166228c1903061b5c35690cc98333e1c36350cd988a43340bc8f870d8d43368668f870d8d43363628c4503061b5c33a90391f7a433460c8c1d1a723a8c34a906b22ea1b040ba8eb31eb234bc35c8cc11f363cb28bacc1d18323a8c3628fbd1a72121483786bea19b31148668f870d8e060c35686d6a19b32c486691750d8931166228bdb1f0e1b1a6ebc61520812f6e7c380c521ea3d6a7a7d06b1d1131166228f870d8d30567de8ced1832307469c8c151e9e2f6a873c30d0da93d3e6668f72988b446c184830f188a1b5a8b9d0e922e63d3a824c4652092439a609cc1518261b046be8f74a2cf18f47bf4e0192f6308c4bc4d538c9a194467f4e938d8a1104336905a994f33b46658f4aa2031ab48804b9398660c445c98f8721ea34f25c9cb9302ea308c0b586c5194e3a4c36b4ca78d7a329c0b586c5184605d48808135199e11946a9813318660c447c3848b096608bc06290b51c72380404880fd0d723d6c8828f1d85de35aa653c16b0d8a308c0ba9101026a333c23286bf18660c4411780c519ae329c24f84130d7234fc01490730e1e364488f4d53984605d4358910098673e1c6118c33208243d46c44c338d621b52653cd470c863b025c9c4590d7d454e1189153045e2e4c653512b8c4e44ac6194c6d8d8611946368d52972708bc36a85e904561b32824cc23093d3aae71f8f98a11b1b1423291551d464232653c6d50c2a1ac46ef5153897e37c25c1c0c51bba2e0a7e6d0f508b635225c2cb85171b2e340aa50419b421afa880cda10d7d3a367e586d69deb3bd4746910114693f0e0c18dec9c8f34046f74b758d8e03147024da188b236843628b751ca243d47c380c51a9136865ba8e510d1231a45f686910d7a33fc3608da10d9e19b472386d71f86425c83186b9018a41043668e750daa3f3425a91529ceb08bc73a4fc396ea391c36b90f50d863e1c0628e0499ff2dd487a8cff1f861b5267fcb7519fe329c36180c51a35329e7c389f116ea394487a8cff0dae36f44dd892b0d8a42746568d05201a3eec68390d5124234544c68edf1de61a443368e690d122fb46d086cf168e3ddc59b8f1508b223ec062822f1a7a329c8208eab1eb6412413d8b9303d21b3451e818713260bbc6758e391b2e04d464b897b1d1a261c6c78f0d22ee3c7448188eb1a06) (ReplayFast.packedGroup 6 0x365468a8ef5220241047fe916d130e1b5c3058d8f1e1a45dc8bc91571d9e3e5c3668c010d9d45e67f28c43200e362c56e86c5213a40344dd8e51018a213447589031ce232d451991791e0a3c3c74d8e951fee3c648778ba31ae939667f28c430d7a1b544958c4520a2341c86a91651ca2262c6828cbb132633ac77d8ef3045e0c4406286bf166e213447d8d3f1cb2019c02b86c11982409487a8fcd223e1b144dd9039201a427423290691b2e24846b48f431fc2325c68a90eb1a86112c4818ef5130e357c85d8e711b1e1b3451e86d7196a3c34853917721ae39d45a39045208139d67f286d506221af40628e751fca1af436a86bf045e031472c8cc100520c445f68251048e35147b98bb91bd63c0c8988c891c9a1b32622ccbb0d8539467f2897b172625e265dcf871fca32ec35e8e51018a31148808bbe99773f9435e86d50d7e394436280c5045e2efc35691010cd2450465d82e705c63ba487a911f02ea3b0483086c11a8e3a7c82a9144977f3f947c386d5045e031436b8bbf16ea3abc5d58c7a997732ec7f2514f8d8a139c8a74c439f0e27c27f2cf870d8d37e67c386c7061237e48358fe50d86119462186bf19da3cba621c4650d8241ac7318ccb0996133435f8ced20de3e7466090eb20fd3f966fc86c70612060c7f24f2f8d8205d47978c43213643ac7ba4df99a7237e436090f51bcd37e623286c321ea2dd27f2c6bd1fca43a488f86be9afb2e4483186bea01737745f68ced03b2402a8a8c6c522a22fa4749512b8d821b1431486270d862e6c8958c711afa10546fc4ed38d56375a7bac4c91f393dfe8858f7e9d3f306c74f4c0b896a302c7ba51098d7e442476986c11f0e1b1c87a8d889da7185476986c7018a442476986c717263064358830b045e451c6b0915917c22ff487586bd21ea3d6c7618e8119b62f747464c19a2123b4c363830b096a1b0c60c845f20d930660628c191e42447a884d1090d62375a884d1091d8e33a43608d5322121b1c188822f018a35943588d390c96116435e9091073a324c69f90af0d722e0c60e8ff308be183c095911f21fa40e43668b9718c62fe2674d1090d8e0c440628ce91f9a1b12763c6c7062203147e64ce999d234e43b891090d8e3b1c0628311212237b4220866d22a2421c5f4905a9bdb34e484886c120d61dc4320864b22121b1c3088613018a08bc6f68d531f4a11646584fa58d8e0c447d28be91d7219f48ad845f0c1e3ccc6a48c63198932c665891090d8e031411786c11d8e368477b80d300ca00a469f907f1ef240747ed4ef7a21227c4495899312f640347dd8d07213223ac47d89030d8e0c4436080c5198e1b5c6da8e71196a26ec7348b19196232cc84e822f1aa63b1c6d08b470d7240846728ef721ea442436380c5045e0c447068d3c9def1ae4656898b19d63eec68390d5124234544c38d8f1dee325c84c88eb1206247468b89831e263be48bb900721ae298c6c58add1a1236747798ef5052e0a6c8828c850d9a28f46b5908b04d228b48448a431986297c76e8d211942431c7488f051e1e3a6c74a8ff71c763c646d3884d18ea0e247b64e0d998e1b5c88486c71eb6383465882d7225e09dc6b58ddd0d9e3f4c7c48dad0256407485f809099d3116435e4deda2121b1c1888ded018a08bc60ed10908be381460e4ded8d8e05e40b58dec9d8f3b1c36086b11bad3b1e76386c302f20c440b58dec9b43194c3278da09d8f08bc7634c7fa2be1af2763cec708b21af2763c6c31f0e307469c909121d23b1c7024c1d9f0e1b1c36286d70d56331c5f68c1d0c960c44062827b1d8e418463f4cfb8d8608ac366822f0daa1c44831823121ea116c3638cfb06121b1488f8e0d1cae33a425c8f7699d333a422c86bc99d3213422d89f119f626ec4c986c7172625ec3618219044633a47dd8d0721aa1b1484e916f131633ac6cb8c970e2224ac4908d15130e363c7869177200e418c11786d5046208ac630802901161ae44198f191a0644447388cb514663dbc53186b108b61b1c3618cfb0612447c706892b0d8a42745c9897b137627c451e86cd0daa33fc848861119e6359c8658fbf17d24542630c84d08b627c467d89bb13261b1c5c9897b0d8633a47dd8d0721aa1b1484e916f131633ac6cb8c971256248468a89871b1e3c348bb90070daa0c2488f8e0d1cae28f43668c6119fe3864848861119663c6468191111ce232d45198f6f14c633cc5fcccff0c22386436286c321962fa46808ca31c7e30f48a8863121e2133463a8bf91e7e3dfc0328b7899e72b744c98d0919e63bcc77a8b350d862d1c6c58c511ef6429c7f88ff7145a422447d8e9514863a6c52f8f0f1a423c147488d0d22d2347c7728f151a263a5c7348d2515c22b7c6e08e8b17762c646504c618d621b527bbc6c50daa3ddc35885e118c23c0c7e7505388b61b1c18490f51f9a4232822c6070d5a2b7458c8b11208a39a27fecb47208244043038ffd1cd1418e11790629f8305bc7c386c69b3f08bc8314fab8d9a28f47d55063a0c61b546cf8f870e223f0482986c321ea3812831cf870d8e05d43888ffe9b3f1b146cf87111b6d423636090d10d8a1b1c7ad8e0520721b0c84684b320c63a742328c671ad23df25eac301048e2f527e0c22f0daa185436050538d82454c25a8f759eea35327facd3902ea1afc7fa86b90d82)))) (q (q (ReplayFast.packedGroup 6 0x33546fe844d20ba2e7419a8f7320de3ba43678c710a2a3dac79990ab1bba37ca755ceab1f39450635e91731a9a1afc6ab8cdb21d2414c36b90e719de1b343608415080a45043568e54a0a7414c35f5141a2e61afc22590e719b643a488f903921ea3f046a68d570d9e45048318f1d1d8145063608405082a1b5c67a91330d8643a433486ad22822fa47cc517399b6439c87a917299b7336c35f50d3a1a6362266dccdb0d8235347ac4cdb99b61b5c5c98d2719ea1b0a693d0d11a4e37bc22690d11a4e37bc5c990e71f863e5422786870d0238bc7cc90f51e72428a693cf031726336c36b8f951a4e439c5cd90d10d023ba43428f3918e23bbc20284151b8641827caccdb0dae3e543608d8708da3b5482c4d878d821b5c8738cf50d86416430e913318a2366c65d911e9f2b35347ac4cdb9aae336c3618f951b0e35347ac4f959aae336c3618f950d8235347ac4f95a1a23e542278f489f2b2e4c34391549cbb355c65b8e5d20f23d646a686bf1f2a3d2461b8cdb0d861a1c8aa4c379cba3d6435f8cb71a9a1b5c67a86c31aae41e47ca8def1e921b048738eef080a10546e186811dd21a146808f3920c343d488f9061186e3722777cf9d09921a1c7a14f959cba3d6465b8d571a9a41e47ca8f731dde1a1c7a04eef8d7e112c65b8d571cba41e47ac8f951ee643a435f8d4d1f86439c34391550d86336c36b86691f32364681c911e9f2b43a46ab90e71cba33bc3668f590d7e32dc22e8d4d0d8241e47818be9173a3e7420284151f2a364489986d720c63b0487a84551e3a36fc7264d919eb21afc6a68d5722aa1b0c66d90590dad3e567ac86bf1a9a1b0465b8e5d1aae41e45ce8f9d17d2439c67786cd21023e548aa86c319b61b5c82cc6ad20b13e5635f8415080a43a436690e72266122436b90631f2a3b046888c251a8e3ccc1cb8d91223d2e765f48d5721ce33bc3669081190243a435f845d1a9a1b042648b9d1dde3ef47998df11a213b5630e91329f7b10dc2648fbd0d823b546df84151b0a188c7a14eef8736112c7774e5da0061af26abc2e31eb13d0636090d11e823d0c7ce839f1aad3d6687a8eb71a793cbe3608d4d0d7e3f0c3628f2f1eb239727b8ceb705ca43d469e4ea98d9e3aa47b84cf58d8233d48aa8405082a44ca83ccfed20f13c162bc8627221133868958d0719c13c3e65d8df101213a4674a8e911d363c3c7824f2f9e5e3f927c3cfe51f0e3522846cf8721192dd67c38b749adb35b47fe4e6b9cd63f92753cea71fc92e4e5c98fe49fff3ffc7f24dbd9f0e36f2621cc431aa141de83b8fe49fc73f947c38fe29ccb39947f25141a2823f92827d04f1fc92e465c88fe4a097412c7f251279886449a64ecc43193932d66218cb4a2c335b48b0500fa01e3f928a1d1431fc9437e86f8fe4a15342a47f24db59f0e36d26cdcd9b1fc9428e8518fe4a0f741ec7f24fed9fda3f9281cd0391fc93c867908fe49e373c6c7f24f159ada3c52782cc431e093c7e78f8fe49b9337247f24e059f0e38126c8cd911fc934f67c38d3c9b2f05ac7f24efb86123f9265dc0c51fc945960cc8fe4a1ab065c7f250518e4e3f92622c19b1fc944ae0c18fe49eb73e1c7ad4f579f0e3d5a75bc30f1fc93e0e3948fe4997b1b0430a8cdea08f3f948748ffe99b73f948318f1a9f1743d422c8f8a9f873f947e086bf018a3ffa7c2cf871a7936266c48ec0a21344247c24ddfa212377a7a8d1091ea1322e15886d498170abc36a4d8985721b52869c2170da93a167f283070da9421e14b86d49a0f0aec36a4ef385361b52729ce531fc9439e8738fe498db31b43624e818bc63a027eecfdd0d813fd630a8ff4a0df332c837511da1a2447276fcc431dbe3bca7ddcfbb1a0d3bc66218ef09a77310c69d4d4d82ea3f9278ecf871e3a3d6a7eecfdd21a239642588d4c9fbb434424784091cb1372e7f2867f1b963f72899cfe50c2a1b5418886150daa08bc7f286150daa41ac062913308b21af467786cd1b861ab4843860f0d8a34448ad8e84a09b18e48a750f9a1f21b527fac4bf22513d367f286ad0c3a184436086d502d63d3466386c49adb2cd48848b369b6f1af40148fda9e7303147f24fcd9fca03147f28fcd0d8944a67f291291e7234e48848e590d7a36dc3628d6d02ea1b042608ff5223d35b67f28f391ffd3ca65f682511e5136de7f28d391cb23f046db8d6d0dae413436151299fca3ce469c91290d8a3f047ff4db79f0e36da894cfe51cb23ce469c91290d9e33b42c086cd0af215fc1188bb51a02333463c8f72a09b442425c904c993f327c8694f39818a3f9286cd0d90d7935f612881e704fd39667f28e591afa1b0479c8d390d7e36247e086c51816322c3614d899fca396469c8f391afa1b046c48fc30d8612d466d90469f873f9472c8d391e720c0c7e14d7d9fca396469c81750d7e03147ff4c33a1d2391a79ccf871fca396469c80c5061e3ce436290f51a913ce67f28e590dae1abc69c830f21ea3ce26c4cf871fca396469c911d0d8243d46c4511d9fca330472c8d3922121af464c911d018a30cc1878b911afa32f435f82310dae1b3435785e11f063adc8954e599fca310c72c86b90d7a1b544958c4520a2341c86a91651ca2262c6828cbb132633ac77d8ef3045e0c4406286bf166e2c6447d90f51f9a1b144dd909d1b2e425c4908c971bce) (q (ReplayFast.packedGroup 6 0x261c6c78d3b147a1b346568d05131a3b7c77e8ef11dea426463a88eb214e240c5188e71148e32d47d550e58d7a3534820906b20e2365c06986c5198e2fa4872806520fd40de35f915121d2410436286d70cd2139c6638c2717f640dc5f68ee9185a18e47c88c0918aa315c71b8fc7186a394c3048e831ec541c660b8d971a9a1afc8a890e920821b1435c8ffb20e21b5c33484e7184e302481b8c2d0c723e447298f4d18aa38dc5fb845d0c123042838cefb1b2e1b146a686bf22a21ae47fd8c1721d241048358b4720e23c54734866909ce331c89e8e6317da3ba436791251f12318c2fa8ddd1cca1aa27fdc6bf18a210e47df50719df61afc35c9021182e365c6a6915121d2410483586c50d7a41c47fd906f22be3a3c716822b006639245f48ca30c22184c367809302561a3487a8db118ea37e41c98cc91c0a420c8b350719b163bec35f86b9182e2b746cb8d4d22a243a48208e0120d61b148068fbb213a26ec49586bd00b241c472486cd21c63e2463185430a7a3dec71d8f191db233c44268319063e320422a86da9ef71b348538f7b189228f46568d0511f6342c4908d15131a3b7c4c38efd1de23bd435e8d032222247468b89831a1e34ec7fb8a311d2a291c74d8fab1e223c2c65a4f899df641ac7c44e49a2be3922837cefb1a9a410483586bf0d7a3fec8af8e2d1c921b3c660906e9ff73bec6a6904120d61b348718ffb1bba318c7c4cc750c2243d47c44c639a9a1b348718efb208241ac35f907b0ba243d43078e0518c633ec5cb8f1d1ab23b0260bcd971a9a1afc874904120f61b1460b8c1b1e0611dc60586d71df6308c35c902119ca19f46bf9039223d308e6a68d971816410461186bd0dae376435f915121d241ac0698e7d184a01940148f5d20ca36dc3088c750c5e442425c8d3f012e052467d4db79a9a4104611906b0d7a034c0328f5d00523bec8748d970d8a1afc6f88e391d5e36dc78790731a8e03e41cf90771a9d39f687a8e7c9e4f457c7934c118d7e2e5c6318c111f7e2f7c6b34ea1a1ea3e266f88f1d1c7136d665d86cf1a9a365c3628db50dae3a14820906b1be238e487a8f1c9b6b1ab46634c0b8d8a3c0c23b90e49c7b32ec69c4d4b9f3a43d46a54d398d7e457c83590e722021b5c69c86c32256447a69cc6bf22be41ac69c91551f9934e6873915f20d634e471e8c790d161afc88086d7181636d43628f891d4211648108f730d7a133426784c7221a3bcc63d8fff1f3a351c09684191c3a442c7c54f898d7e439c8af906b22021b5c6da86c51a7238f463c868b20821ae47c48f4b196e33b436781e7036a3a9a7c4d0e722be41ac69c86bd1de6034c01790f51f113d2e7a58ccd22293a9e35c906b04563a9c0158cbb174a3cda7a5cf4b1dad457e8af8cef0d7a116435f515f8d7e43d48738d390d621854360915f18d241ec61e900f1ead457e8738d390c2a1b048af863f045643d478f90e90afe15e43ab8c71210a1b146cb8fe31b7a3d5c36186d7207238ac5f88e7717ea406435c5085a2be15e42bf908521ce08ac87a8f1f21d234e43588c470d9e079c30a86c10b02404c7c78e470d7232dc0da8c051af200bc63f4f1f8afe15e463c90e7187a1ac47c38f5b1e3e1b148078e191fd61b0a623cccb1cc633b46538c471855457e8738d390c2a1b048af90f51b2e34f28afc6bf21ea439c8af86c51a72185436086130d621af472b8cb7204233b435c86cf01a600bc0da81e71f5e3e346528cc11ae22f5c7848d829caf439c3628d390c22395c2e790f121d63a0272bd0e722be34e435e8e5709721b0c7828ccd21213c1687386c50d6208ac7829095198e3b3436b4f05997631e26d8cd011c8e3dcc8748c789caf439c3628e571a72184c358822b221236c43618b750dae3c146639085186631e26d8c6c50c22184c6d886310cfa34048428f729e1343a475c8e2d1e113d2e33d84cf1e95445688a8f729e431ac46eb4e19a072439c69c86110d8a395c3588e191e421b0c7ea84b91c56432c3178e76980b1afc06984590d793c8635890391e4244ac60250e7a1ce3f0c36250e7a1ce336c6a68f831fda1b0435f8615098232f48944cdb99b61b3487385e10b02355c82386c10c2a13048aa8ddf1ea21dcc66786d6a08f1afc22c86bd1726355c8738eb70d7e44a482391370d71336e66d8d4d22e5336e66d86c0a2e745cc5e48bc71aae3dc47f386b91b0239bc72186bc9fcf3f9c35f4f5f98b2315c7af51739d6e45cc6a68e1aa2e7439c36091730d7d386e70d86b90d7e3f9e75b90e708b244a4823c687208e3f9a70dd0e71d6e1afc72191290c22336c3608d4d1d6e390c35e80d31aae386c87386bf22523cbc7b8867f0d0e41e40178fc31ece370c6288dcb2206374c7a44dc38dae1abc6e18e410d86045c86c8c7319223bac87a904a9ecf355c66d86c11a9a3dc47b38d9f17aa388c6718d7d19121b3c5da90e92271390e22c86be99b73adc87386bf22e7185422c9128a1cf400c6ab90e7184a437a873cd5721ce1af467786cd22e61afc66d8e43199a397422a905317da0944123824d1a8a3dcc367912d1e062e74840853f1c9a3e747948c891b7e43ac82b8c6f223200d46525053a1ce45cc35f8cdb21d2447c81c8d570d7a33bc3668d4d0d823f047218c81199a39747b890530dae33d43619141173619a43568e9f1d56) (ReplayFast.packedGroup 6 0x116435f8cbb1ffe41ec3618d4d0d7e365c36286bd1976401c115910f00663f7c86986d70d5a44043348cc718f243d47298bcb0c2242446b38be91a9633146488e6e9fbf401c56e8d97125641ec4ca88fb0d8a40347dd86bd0d863f7c47589030d7e39447388cb5197626ec84e8d0b1242345448e8d171312363c69d8cad1a0a263476f8ceb1de23bd46a68b47163231446248db31cc61b5c7348d8b1df63c5469c8cc3109a449a731c22b15ba32ec35691010cd2331c8358e6317da3ba463c86cf1df6394c735900103ce38a464f8e31217a3ac47f4500795ba365c4dd892b0d7e1b1484e8cad11f640347dd8d0b124234544c6907b132a33ac77886bd0d863f7c4758903123a345c4c48d8f1a76401c7288e71196a435c5318b931a0a3b7c77a8f01173635345a386cd147a38f436b8b7b22c21ab48808669198e3c548358e6317da3ba43678c9f2192320c5e0915b191e4264856806b1c8a3cec0df81bd188631ca8adcd4d1c7a1b5c35686bf1b2e1b1466386bd2202456c72990911d721b342f08611188a26ec495909d195a341447d900d1f76342c4908d15131a3b7c83d899519d63bc477a8add0d863f7c47589031ca239c465a891d1a2e26246c78d3b168e45843348e63193e28f48038f0121ae2e6c5318ee92192320c5e08f0318362fb48358cbb1726359c87990f1202e12048758fcb1eba37745d98eb0a2b7365c4dd892b0d7e1b1484e8cad1a0a23ec8068fbb1a16248468a898d1dbe41ec4ca8ceb1de23bd456e86bd0d863f7c47589031ca239c465a891d1a2e26246c78d3b1a9a2d1c71e91610dae1ab43348e63193e28f48038f010d9a435c5cd8a63198e3ba48648c8317823c0c60d8cbb22b6313c87f90f309021b146c88bcca1ff365c4dd892b0d7e1b1484e8cad1a0a23ec8068fbb1a16248468a898d1dbe41ec4ca8ceb1de23bd456e86bd0d863f7c47589031ca239c465a891d1a2e26246c78d3b1a9a2d1c71e91610dae1ab43348e63193e28f48038f010d9a435c5cd8a63198e3ba48648c8319763c0c3678bed220241ac308911f21fe40e46378eb11f322fbc5f29117089a06fc7af4c4f98a2313c2fa8ff89c7b32ec83d86c30d7e44ac77d911ea1a71afc83d86c3225632ec77d911ea0f741ec88d90d320d6396471e86cd1b2e1b146a686bf22da04b409886b119161ab436b8d8b1ca22d1c7348f1515ba24ac35e8cbb1be2332c6b5825d04c2387c6418dfd16ea264c84c8ecf1b4a1ae2767c6bf223638f4366845d0d8a3b3c19c8d670c16183422a8fbf1e66378c7498dbf0a0234025bacdf119762dd47098f2501fa0262665cd4d20f61ac46f88cbb2236434c8358e591c7a1b346cb86c50d7e45b4096813119161ab436b86bd0d9e438c665853f1e461ae43458f07005241cc6f490571b462dc479a8b8716ee387c6b1827b17023e9c02380451f6a3edc657914d22d62dfc5ca8b9f1ed201fa869d07b0d5a1b5c358911b0d7e365c36286bd1d1e434c3668cbb1c72437c7578d47210e34fc70086cf21c633b429f8c150d723aa47838e2b01a6019401490f509f641fc7ed91431efd42666288c4f1892426269fc6b11be232ec35686d722361af469f86b921c63c746b580fd04ba3ac47874e018d62446c71c8df119761ab436b90f51e3941ee6a68d970d8a1af4820907b20d638043088c550c36315c62c86d70cd2139c6058c711ca630b47c886391d1e30d471b86091ec5316665d8d4d18b2332c36790411c021844742906b1d4131666a690411c02316430891511b2e1b143468db50d7e33b465384cf1f3938066a68d971c021b1436b866909ce302c6638c2717f63982700cadd22a2365c4dd892b0d7e1b1484e8cad1a0a23ec8068fbb1a16248468a898d1dbe35348208e01130e3bf47788ef520d62d1c58c86bd1df6362c8908db3212232ec8188df1216a3abc3668a3d184a421c4c991571b1e23ac69d89031ce232d486b8db91cd23c5484c8cc31d2619b48448f032116309a6dccdb9198d448665d8d97137624ac35f86c5213a23ec8068fbb1a16248468a8d4d208238044c3912111d6240c48e8d1713063bfc69d8b4708ea10e485d8e691e2a314c7fd86b918a2362c77d8add22a232b4682898d1dbe3bf47788ef520d62c6435e8f270d9a28f487a845508ba447c70290391326432c7388dc51c1632d48488e7f21ae42246618b0f190a0bb48438f52a2a3365c35f86c511f635348208e0120d62d1c58c90e922a22b7460b9071206e3bec79386cd147a439423a84391ff642ec7348f15137624ac35f86c5213a32b48068fbb1a16248468a898d130e3bf4778912111d6240c48e8d1713063bfc69d9007087231446268d8b1df643a46828edf1dea43d422a845d223e381481c8993219639c471f8dc51c1632d47ce8e7f21ae42245168bff14c6290c78b8a5f1c7634847fb8e91211d439635e8d4d208241ac87490711b2e1afc60b90371df63c9c51e86cd1b16034c56e9151137624ac362909d195a341447d900d1f76342c4908d15131a3b7c70089871dfa3bc477a907b168e2c648728e691e2a43d488f8e052072264c6c78d3b2132184430d8cb318e2422c5188a4718ea330c8448cb51ce2240c6818f19109a01940148cfb1c720e7c83f8f8098eb3bec35f911f161e0bb471c509993761b1484e88fb201a3eec68589211a2a))) (q (ReplayFast.packedGroup 5 0x446c88f908d20d6330c3618e051cce03e4670511fa23e1b0c8aa8fdd0d7d3c563618f1519863b2c6808c6ca23f44ac88d86bf1976447a7c1cf830d7a3ad46d486c322a63c6c8358dab21ea42a275ad08d1d693e0e7c18f211d0a4124747914b197639a2747cf831e423a148248e8f0d9a438c80390e91cd2435486e5049a0921b0c8958cbb1cd1412682491551cb1452e7c18f212296436c367900721aa4372824d04920f53386670907aa11b185483d4fff9ffe4232636cc6d20f5454e8a9907a9cdb3ffc7364d239a4641ea6a6cd4d193945567ff9154a15342a483d4da99ffe36a275acfff1d693b16762907a9b573ffc6d54cc388ca41ea843c61f20f5437e30e907a9933326483d50d1a1a241ea8a5d14b20f53c56258907a9cd3365c7c18f211d0a43d47ad4ed39b2e3e0c7908e8520f63e0c7908d97168e3b4c7348f1521be421c58c8cc316222c3c6428ed10bee17cc30e8d070d862e4488e8cdd0d7d2e467ff907b22a612c45c88ea49a0f41ec30e8d971a0e44ac5df80e321a21afc83d8fff19ba350c7f78f42a1bf41ec7c18d9721be355458c8d6ca1bf3e0c86f8f219e4241ea86fd07b0d86437c6f88b910d7e337683d8fff19ba39648aa8fcca1bf41ac86f4ed3a1ea41ec7c18ed322023a3c3669051184a1b3c86ed07b1b2e37c465d8f1d21b930967c18c250d5a365c870853f0d36183a828d07b1f0641ac76990de9b2f41ec8038d970d8a1afc8288f830dae3b4c7298cbb223d365e7c186d71b2e44cc356907b0d86119436b90bb09ce19a4820861f0c3a453c826901f1c6e30e481a5133a0f63e0c7698e53200e414435f8cbb223d365e36b86bf20f63e0c8808d971da644cc628846d1ca6366c65d911e9f07401c7c18fd920d63fd46888fc11d5e1b5a7e0d07b200e3f647e086c50d7e43e48738f9d0872187489950e7a00e344487386bf1fb241ac7fa8f8320421ae46f88ec11976376c0a6911e9a2341ec7ec90070d7e3f046888d5d0d8a1b0c232844d2175357683d86bf0d8a43e47ce84390c3a44ca87cd07b082a10148994d11a00e1b5c7c18fd920d63fd465d8e8f0d9a37c46888ec10d7e43d488f82ef21f21ae478e8d5d04f543e68038f831fea3f6483590e71be21b5c65d90f90052364a7eccfff20f6439c7fa8df11cb21afc2048cbb086a3f627facfff20f6439c80386bf1f0618547fa8e5919be454c5c8511ba0f6446c75b8dd69d1f3a3c83d4fdda0f63ffc2328e591fba2eda747d06b0c2a3a3a6cbd07b0c3a4402803d0f520f6401c6cb8f84a00f3adc7c24d97a236375e6eb8e529a9b3ffc4bc507b9ffe1b02824c40f229612c48244fff8d7e) (q (ReplayFast.packedGroup 2 0x421a854d0a91cd9447e88f908d20d6446c7c186b91982434464c8cbb1be23abc7878f5b1f0e41dc7628d231d8200ac17786bd1a8e3c74366827b04ee3c54367900b0d7d421e88f90871c0a446c7ad904f19663e1c4dd90df1da642346c58add201a3eec35f892b213a3ffc42690dd1e321b3c5348d4c9c0b) (ReplayFast.packedGroup 1 0x223e446c65d90f51f0d447e362911f1b2e400c35e511fa1ea446c88f8cbb1eb5447e88f912b0d86330c4c986bf21521af447d900722ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2002100100000000100200000000000000010002000000000100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2002100100000000100200000000000000010002000000000100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2002100100000000100200000000000000010002000000000100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 97, 112, 177, 188, 224, 236, 241, 253] 0x2002100100000000100200000000000000010002000000000100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 88 ≠ false
    have hv : Q7.OrbitH7.ext p d 88 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

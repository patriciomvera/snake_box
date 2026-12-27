import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x2023fc788c1)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xbdd742e6)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xda19431825) (leaf 0x114621440)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1b634c2d853)) (.fork (leaf 0x16a2744a885) (leaf 0x15587a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xff5f725e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd5da4346)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x12c651278)) (leaf 0x1fe3bc6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x11e21c07807)) (.fork (leaf 0x19623c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf55e3258)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xcad8e240)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x11fe3846e)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xb355f2bc)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10a60d264)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdedb636a)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x13766727e)) (leaf 0x1f23dc7a879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 10 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 35 4 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 31 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 13 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 38 5 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xf3)) (.fork (leaf 0x3105209411822042804) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xf05d9256)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xc3d8023c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11ae2e26e)) (leaf 0x1c234450861)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x2b7))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x105e04406)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12589a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x130e5a4b2)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x14226410819)) (.fork (leaf 0x1a625c4a893) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xe218428811) (leaf 0xfa5ed25c)) (leaf 0x1ae31c43847))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd1d9c244)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x126e46274)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xb85692d0)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x10e615428)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe45c124e)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x14267d284)) (leaf 0x4007c8f61e83a05c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 5 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 36 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 21 2 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 33 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 2 3 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 41 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x5b036)) (.fork (leaf 0x11621441803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xecdd23a2)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xc0d7a2f2)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x11762726c)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da3345688d)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd85a9350)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x13d84a)) (leaf 0x1e23b468871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15e23c1780f)) (.fork (leaf 0x13a2344280d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf7de83ce)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xce595242)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13a844)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb5d642c6)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x10c611420)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xe0dba372)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x13be70280)) (leaf 0x1f23d46c8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 17 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 11 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 20 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 8 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 1 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 26 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 39 7 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x18e23c44887) (leaf 0x14b866))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x12c8a8)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xc758730c)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x11de34466)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x119802)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x1328b4)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xdcdb224a)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x133e604be)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x19231c24847)) (.fork (leaf 0x13a2644a893) (leaf 0x153876))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfc5f13e0)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xd3da0246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x12964b494)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xbb56f238)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13583a)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xe75c7250)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1448d8)) (leaf 0x1fe3ec6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 31 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 37 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 10 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(prev h 34 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 3 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x42004)) (.fork (leaf 0x14621c42883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12a824)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xbed7623a)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x115623444)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x19231444885)) (.fork (leaf 0x16e2644b893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1015fb260)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xd75a7248)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x12d653278)) (leaf 0x1e23bc76871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11e22c0780b)) (.fork (leaf 0x19a2744688b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xf6de625a)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x121892)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x121e3c272)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xb4561234)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x133836)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xdfdb836e)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1408d0)) (leaf 0x2023e47a8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(filled h 1 (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 2 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 11 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 35 6 (by decide))⟩,(up h 120 [119, 118, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 20 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x14a864))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf15db256)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xc4d82302)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x138840)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1a2334648c5)) (.fork (leaf 0x13a26c4981b) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x106e0640a)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xdbdb024a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13e8cc)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1a626c4b893) (leaf 0x152874))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xfb5ef3dc)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd2d9e244)) (leaf 0x3603c0588ae1582a048030)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x128649490)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba56d2d8)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x110619268)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x145683286)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 24 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 9 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 2 7 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 42 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0xc3)) (.fork (leaf 0x3043085109211421841802) (leaf 0x1488e0))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xeedd63aa)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xc1d7c23c)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x13783e)) (leaf 0x3bc3806f8da1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x13225444819) (leaf 0x158880))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x104e02262)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd95ab354)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x12fe584ae)) (leaf 0x2023c468871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1322540c815)) (.fork (leaf 0x15a2744680d) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf8dea3d2)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x122894)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x124e42482)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x11b886)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x10d613424)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe25bd24e)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13f6774ec)) (leaf 0x4007c8f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 5 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 24 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 11 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 36 4 (by decide))⟩,(up h 120 [128, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 20 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 33 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 40 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x5209404805)) (.fork (leaf 0x19224444885) (leaf 0x14c868))) (.fork (.fork (leaf 0x109145) (leaf 0xf45e1258)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x120890)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11ee3646a)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xb155b2b4)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x10960b264)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x12681c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x134e624c2)) (leaf 0x2023e47b8f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xe21b42884d)) (.fork (leaf 0x13a2644a885) (leaf 0x154878))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12f8ae)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xd4da2342)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12a64d498)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xbc571238)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x11361f43c)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x129822)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x14585a)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 31 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 34 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 28 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x2023e4788c1)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xeadce252)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x11d88a)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x114e22442)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ce38c33863)) (.fork (leaf 0x13a25442815) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1005f925e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd65a5348)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x12ce52278)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1322240c809)) (.fork (leaf 0x19626c4788b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12d82a)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xcbd90240)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x120e3a272)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x11a884)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10ae0e264)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdf5b736c)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x13866927e)) (leaf 0x2023e47b8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 22 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 35 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 7 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 32 2 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 38 7 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x7e07c)) (.fork (leaf 0x3105209411021441004) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf0dda256)) (leaf 0x2023045c841))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xc458123c)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x11be3026e)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x106605408)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13165b4b4)) (leaf 0x1f23d45a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1422741081d)) (.fork (leaf 0x1a625449883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfadee3da)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xd259d244)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13b8c6)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb956b2d4)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xc217428821) (leaf 0x10f617268)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1288a0)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x102a03) (leaf 0x143856)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(filled h 61 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 5 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 24 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 36 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 21 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 9 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 2 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x60040)) (.fork (leaf 0x12621441803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xeddd4254)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11e80c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11862926c)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1f23645c899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf216424819) (leaf 0x131832)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd8daa352)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x12f65727a)) (leaf 0x2023c474871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x3205c0a813)) (.fork (leaf 0x15a2344280d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xf85e93d0)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xcf597242)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x124641274)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb6d662ca)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x10ce12422)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12789e)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x13e6754e8)) (leaf 0x2023e474879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 11 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 36 3 (by decide))⟩,(up h 120 [116, 128, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(prev h 20 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 8 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 33 2 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 1 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 40 5 (by decide))⟩,(up h 124 [128, 116, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x10a20c02803)) (.fork (leaf 0x14e25c47887) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf3de0258)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc8589310)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x11e635468)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xb0559232)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x108e0a264)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xdd5b324a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x1346614c0)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a32c2684b)) (.fork (leaf 0x16a2744a893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xba15429815) (leaf 0xfcdf23e2)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xd45a1340)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x129e4c496)) (leaf 0x10f1ed)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xbbd70238)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x112e1e26a)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe7dc8250)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x14968b288)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 19 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 31 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 0 1 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 37 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 21 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 10 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 34 6 (by decide))⟩,(bitC h 53 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 3 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 28 2 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 43 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x5602c)) (.fork (leaf 0x12622c42883) (leaf 0x1478de))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xec5d1254)) (leaf 0x1822fc5c8a1))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbfd7823a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11662526c)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x15a29446885)) (.fork (leaf 0x16e25c49817) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1025fd260)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xd7da834e)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x12de54278)) (leaf 0x1e23b474871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12223c0880f)) (.fork (leaf 0x15a27446885) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf75e73cc)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xcd593242)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x122e3e272)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xb4d622c2)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x10be10266)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xe05b9370)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13ae6e280)) (leaf 0x2023e47a879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 17 2 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 4 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 29 2 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 11 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 35 7 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 20 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 1 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 26 2 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 39 5 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x11e22443883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xf1ddc3b6)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc6585308)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x11d633270)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4688cd)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x10760740c)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xdc5b124a)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13365f4bc)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1a62cc4d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x123816)) (leaf 0x1161b1)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x128e4a492)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x11c888)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x11161b268)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe65c5250)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x146685286)) (leaf 0x1fe3ec7b8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 18 6 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 6 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 31 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 37 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(inc h 42 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x6604c)) (.fork (leaf 0x12a23442883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x12b8a6)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xc2d7e23c)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x119e2c26e)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x14226444819) (leaf 0x2b3))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x105603404)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xd9dac356)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1306594b0)) (leaf 0x400788ee1d83a0680b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x13225c0c817)) (.fork (leaf 0x14224447889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe218428849) (leaf 0x12e82c)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x125e44274)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xb7d68236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x10de14426)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe35bf24e)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x1428d4)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 30 2 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 24 3 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 11 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 36 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 33 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x5a09406805)) (.fork (leaf 0x19222442809) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0xf4de2258)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xc9d8c240)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11f63746c)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xb255d2b8)) (leaf 0x11519b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x109e0c264)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde5b524c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x13f8ce)) (leaf 0x1f23dc7a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1aa2744c895) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xfe5f525e)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd55a3344)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13c8c8)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xbcd722e2)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x113e2043e)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe8dca252)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x14c69128a)) (leaf 0x2023fc7c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 31 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 13 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x2023fc708c1)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1468dc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x11d80a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x114e2226a)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1ca38c32863)) (.fork (leaf 0x1aa2744a885) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xffdf825e)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd65a5246)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x12c6514a0)) (leaf 0x1fe3bc5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xb21240c809)) (.fork (leaf 0x15626c4788b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf5de4258)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xcb58f240)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x139842)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11a804)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x10a60d418)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdf5b724c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x137e6827e)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 35 4 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 38 6 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x7c078)) (.fork (leaf 0x3105209411821441004) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xf05d93b0)) (leaf 0x1822e450841))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xc3d802fe)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd219424829) (leaf 0x11b62f26e)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x2023e4608b9)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x106605262)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdadae24a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13165b27a)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a626c4a893) (leaf 0x151872))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xfadee25c)) (leaf 0x1b2324638c5))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xd1d9c336)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x13b846)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xb8d6a2d2)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x134838)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x128820)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x142e7e284)) (leaf 0x4007c8f61e83a06c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 18 3 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 30 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 36 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(prev h 2 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 41 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x5d03a)) (.fork (leaf 0x14624c42883) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xed5d3254)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xc157b2f4)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x117e2826c)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1422744c895)) (.fork (leaf 0x16e25c43817) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x103e00260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd8daa248)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13d8ca)) (leaf 0x1e23b458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x19e23c2780f)) (.fork (leaf 0x19a2b446885) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf85e925a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xced96242)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13a8c4)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xb65652c8)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x10ce12266)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x12781e)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13be704de)) (leaf 0x1f23d46c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(prev h 1 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 39 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x18e23c43883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xf35df258)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc7d8830e)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x11e635270)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x119882)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x108609264)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x13466127c)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xe21a428849)) (.fork (leaf 0x13a25449885) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xfcdf225c)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xd45a1246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x129e4c276)) (leaf 0x3d83f0780ed1d43905606c)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xbb56f2dc)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x1358ba)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe75c738c)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x148e8a288)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 19 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 25 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 21 7 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 34 6 (by decide))⟩,(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(prev h 3 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x4e01c)) (.fork (leaf 0x10e21441803) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12a8a4)) (leaf 0x1822fc5c8b1))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xbf57723a)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13683c)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x13a25446885)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x101dfc260)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xd7da8248)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x12d6534a4)) (leaf 0x1e23bc58871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xda1341680d)) (.fork (leaf 0x19a2744888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0xf75e725a)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xccd92242)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12263d272)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb45612c0)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1338b6)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe05b924c)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13a66d280)) (leaf 0x2023e47a8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 35 6 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 8 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 1 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 39 4 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x670ae13c24045086)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf15db3b4)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc5d84306)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x1388c0)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1762744d88b) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x107607262)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xdbdb035e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13365f27c)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1a626c49883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xfbdf025c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd2d9e33a)) (leaf 0x1101b1)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x128e4a276)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x11c808)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x110e1a268)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xe5dc4386)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x145e84286)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 18 5 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 6 2 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 42 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x64048)) (.fork (leaf 0x115183) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12b826)) (leaf 0x1822e4588a1))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xc257d23c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x1378be)) (leaf 0x1151df)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1b22644a819) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x105603262)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd9dac248)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13065927a)) (leaf 0x1e234458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13a2540e815)) (.fork (leaf 0x15e27c4780f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xf95eb3d4)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xd0599244)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x125643274)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb7567236)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x10de14266)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe2dbe24e)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x142854)) (leaf 0x4007c8f61d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(filled h 35 (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 5 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 20 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 9 2 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 2 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x11221404805)) (.fork (leaf 0x19226444885) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x10c145) (leaf 0xf45e13c0)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xc958b240)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x11f637270)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xb1d5c2b6)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x10960b414)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12689c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x13f84e)) (leaf 0x1f23dc7a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xfa1b42e84d)) (.fork (leaf 0x16a2744c895) (leaf 0x1548f8))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xfddf425e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xd55a3246)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x10716f) (leaf 0x13c848)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xbc5712e0)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x113e2026a)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1298a2)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x1458da)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 7 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 31 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 0 4 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 22 2 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 35 0 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x2023e4708c1)) (.fork (leaf 0x12621c42883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xeb5cf252)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xbe57523a)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11562326a)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d638c35863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x130830)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x124898)) (leaf 0x1161b3)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x12ce524a2)) (leaf 0x1e23bc768b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xd212414809)) (.fork (leaf 0x1962ac4788b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x12d8aa)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x121812)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12163b272)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xb3d60234)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x10ae0e41a)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdfdb824c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x140850)) (leaf 0x1f23dc6c8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 16 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 35 5 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 32 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 1 1 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x7f07e)) (.fork (leaf 0x3105208c11021441004) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf0dda3b2)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xc4581300)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x11c63126e)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2023fc608bf)) (.fork (leaf 0x1762744d893) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x106e06262)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xdb5af35c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13e84c)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1c628c31823)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfb5ef25c)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd259d338)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x128649276)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xb9d6c2d6)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x10fe18268)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe55c3250)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x10c17b) (leaf 0x1438d6)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 18 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(prev h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 2 6 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 15 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 60 0 5 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x43)) (.fork (leaf 0x14621441803) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee5d5254)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x11e88c)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x118e2a26c)) (leaf 0x1fe37c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023c4608b1)) (.fork (leaf 0x13225c4a819) (leaf 0x18c711620))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1318b2)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd95ab248)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12fe5827a)) (leaf 0x1e23a458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1a624c29813)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf8dea25a)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x122814)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x124e42274)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11b806)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x10aa13) (leaf 0x10d613266)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe1dbc24e)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13ee764ea)) (leaf 0x2023e46c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 36 4 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 14 2 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 40 6 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3205404805)) (.fork (leaf 0x19222443885) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xf3de03be)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x120810)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11ee36270)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb0d5a2b2)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x108e0a412)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x108177) (leaf 0x134e6227c)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xc21742884d)) (.fork (leaf 0x16a25449885) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12f82e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xd4da2246)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x12a64d276)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xbbd702de)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x11361f26a)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe7dc838e)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x149e8c288)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 19 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 31 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 25 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 37 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 34 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 43 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x5a034)) (.fork (leaf 0x14622c42883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xecdd2254)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xc057923a)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x116e2626c)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e27c4b817) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xc216424819) (leaf 0x102dfe260)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd85a9248)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x12de544a6)) (leaf 0x2023c476871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x19a27446885) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf7de825a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xcdd94242)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x12363f272)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xb55632c4)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x10c611266)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe0dba24c)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13b66f280)) (leaf 0x1f23d474879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 4 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 35 7 (by decide))⟩,(up h 120 [118, 128, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 8 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 1 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 39 6 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x790da1ac35061092)) (.fork (leaf 0x12e23c44887) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xca12422805) (leaf 0xf25dd3b8)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xc6d8630a)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x11de34270)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023fc7c8f7)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x132834)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xdc5b1360)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x133e6027c)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1a62cc49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xfc5f125c)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x123896)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x12964b276)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xbad6e238)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x111e1c268)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe6dc6250)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x144858)) (leaf 0x1fe3ec7b87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 18 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 6 4 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 21 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 3 1 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x73)) (.fork (leaf 0x14a25442883) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xefdd8256)) (leaf 0x1822e458841))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xc357f2fc)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11a62d26e)) (leaf 0x1c237468861)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1b22844c819) (leaf 0x2b5))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x105e04262)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12581a)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x130e5a27a)) (leaf 0x1f23d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0xc216410819)) (.fork (leaf 0x1622844888f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc214424811) (leaf 0x12e8ac)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd159b244)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x126645274)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb8569236)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x10e615266)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe3dc024e)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x141e7c284)) (leaf 0x4007c8f61e83605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 18 2 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 33 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 41 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x9a11406805)) (.fork (leaf 0x15623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x107147) (leaf 0xf4de23c2)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xca58d240)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x11fe38270)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xb2d5e2ba)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x109e0c416)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdedb624c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x136e6627e)) (leaf 0x1f23dc7a8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1aa2d44c895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xfedf625e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd5da4246)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x10a16f) (leaf 0x12be50278)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xbd5732e4)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xd219431825) (leaf 0x11462126a)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe95cb252)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14ce9228a)) (leaf 0x2023fc7c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 19 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 38 4 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 35 3 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x393e4dd89b912ae216c4ac4e559ca239544b34e519ca232fc4a84e519ca238744a04e519c9a39444984e579c92395a726ce491c9a247a724ce491c36242a724ce491c96391447a88f711d623b446e88c9118620ec4624e579cae39347288e55197e38744db8cb5132e26d44d0899f123e24c44a0895112ce26044b0896312ae25644a7893f125e247448a891701b613144054cb59caa392470d8e4d1ca2387465f8d5b196a391c4b288f512fe242c4cc891f12f624c44b0894112a1395672a8cbf12a5395672a8e1d128539567288e55126539467268e51124539367268e1b121939367248e4d11f539267258e4911bd392e46b8e1911b1391e72389869caf395c65f8e1d1caa394470d8e4d133626744c38d5b12fe32d44b28953128624cc491890d11f2391e475884511d932d64c3895710b225626adc98712da21744b74e579cae394472a8cbf1c3a386c7248983130a25b44b78d5b121a248c499894312a625944b3895712a22504498891f121632d446f88f5015a23aa65ac8d7196a23626adce4d1c9223e447d88ed11be356c46c4e579cae32fc70e8e551ca2386c7268e491c8a25a44b5895712a6250c49989211246245448688f911f623ac470801711862322728ce1b1ca2243a70dc9031c36241272bccbf1cae255265fc9471c4a252272bce1d1cae251270ec9371c3a24e272bce551cae24d272ace551ca224944938915121e240c65f89049caf395c72a89289caf395c72389129caf395c72589009caf395c72788e89caf395c72988d49caf32a465388c09cab391c72889109c8f392c72388fe9c97393c72588e69c9f394c72788d29ca7329c65288be9ca3391c72688fc9c8f392c72388e49c97393c72588d09c9f329465188bc9c9b391c72488e29c8f392c72388ce9c97328c65088ba9c93391c72288cc9c8f328464f88b89c8b327c64e88b69c8339046334e4398ca390640f8c629c6b38d45a74e3f9c6a2d3271ece35169538ee71a8b489c7338d45a34e37968a38d640b8b429c670024443800a9c630024442800a9c5f0024441800a9c5b001444080069c57001443f80069c53001443e80069c4f0024433800a9c4b001442b80069c47000442980029c43000442880029c3f000442780029c3b000442680029c37000442480029c33000442080029c2f208440c88329c2b207c40b88309c272064410882e9c23205c40f882c9c1f1d9c0054e0d8eca002a705c763001538263b0800a9c0f1d7c0054e058eba002a701c75b001538063ac800a9bff1d5c0054dfd8e8a002a6fdc743001537e63a0800a9bef1cfc0054df58e7a002a6f9c73b001537c639c800a9bdf1cd40054ded8e66002a6f5c731001537a6397800a9bcf002c39680089bcb002c39580089bc7002c39480089bc3002c39380089bbf002c39280089bbb1bfc0034ddb8dfa001a6ecc6fb000d375e37c80069bab1bdc0034dd38dea001a6e8c6f3000d373e37880069b9b1bbc0034dcb8daa001a6e4c6d3000d371e36880069b8b1b3c0034dc38d9a001a6e0c6cb000d36fe36480069b7b1b1c0034dbb8d86001a6dcc6c1000d36de35f80069b6b1af40034db3800e1aec0024db1800e1ae40024daf800e1adc0024dad800e1ad40024dab800e1acc0024da9800e1ac40024da78d3e000a6d2c69d0005368e34d80029b43156c0014d9f8ab2000a6cec5570005366e27b800a9b3313d40054d9789e6002a6cac4f10015364e277800a9b2313b40054d8f89d6002a6c6c4e90015362e273800a9b1313940054d8789b2000a6c2c4d70005360e26a80029b0311bc0034d7f88da001a6bec46b000d35ee23480069af3119c0034d7788ca001a6bac463000d35ce23080069ae3117c0014d6f88ba000a6b6c00308b600026b5c447000535a622280029acf110c0014d658882000a6b1c43f0005358621a80029abf10cc0014d5d8862000a6adc42f0005356621680029aaf0d040044d55867e00226a9c33d0011354619d80089a9f0ce40044d4d866e00226a5c3350011352619980089a8f0c3c0044d45861a00226a1c30b0011350618480089a7f0c1c0044d3d860a002269dc301001134e617f80089a6f0bf40044d3585f60022699c00905f2002a698c00905ee002a697c00905ea002a696c00905e6002a695c00905e2002a694c29f0009349e14e80049a4b0a6c0024d2385320012690c27f0009347e13e80049a3b09ec0024d1b84f2001268cc2770009345e13a80049a2b09cc0024d1384e20012688c00504de001a687c00504da001a686c00504d6001a685c00504d2001a684c00504ce001a683c00504ca001a682c2510001340e12780009a0309340004cff831a000267ec18b000133ee0c4800099f3061c0004cf78206002267ac101001133ce07f800899e303f40044cef81f60022676c0f9001133ae07b800899d303d40044ce781c60002672c0e10001338e040800499c301fc0024cdf80fa001266ec07b0009336e03c800499b301dc0024cd780ea001266ac0730009334e038800499a301bc0004ccf80da0002666c00100d6000a665c00100d2000a664c00100ce000a663c00100ca000a662c00100c6000a661c049000133060238000997f01140004cbd8086000265dc041000132e601f8000996f00ac0004cb580520002659c027000132c60128000995f008c0004cad8042) (ReplayFast.packedGroup 6 0x134444584ce9fc720340be818519de353470a4fe190461d443ec4fdf901a0d6c0be4fdd829a04547854fdb89fa15dc2d54fd99bce377c1ba8fcb104d3f5e120881a9fab202c268888f09a53f4e10282289fa31de43bb8e169f9f0e5c1cc85a09f9b077c4084fcb8efa1dfc70b4fc9894612ac4154fc78aca18ba7e2ce65011616a27a6c5031e993f0e193814e9f83157c2b1882a9f7f20242278fbd8c7e10827ddc82507a63ee643d83f09f6f0a8c4124fb5902208647cd4faf82223eba7d9c357070d3ec62b788129f5f044c08b8809090216827d6cf5f07193eae406876f0aca152a7d4c10b023e3d7a7d3c80d0ed614842a64fa5829e34e418a8e149f4706dc3d285a09f430a944124f9f86ae05f27cec6ed052e206a7cdc1dd10213e66404883f1f2f00744044f9590161c1c27084ca9f173e2c5f44f899f1230d27c9cf8b17d53e467c58bec9f1f3e2461b4f8d90161c0425784ce9f172f947158be69f1330c47188c329f0f3d6470985730b513e16406834f06b238542a68e311e2f148478b4f83854620927c0c20b1022082c102820f102615bc2db4f2f9e5e2ff27bfcf2f17fd3df67978c009ef70b841fd838a9ef3302c1698c0c9eef31441ba8c529eeb17c42fb85f91022209c1d281dc9ee70e1c1c58d371ebd3dc60dd880e9b77202c26584cf1b7635d47094f6f854620927b6c80b1eb2384c25384cc9ed708141114f699dd21eac7a288269ecf12a47a58f1f1c5638427b2ce2f06053d8e07984dd01893d8640584b30e06133a7afc36b06c638527aec5f70c693d6e2f488129eb311d42438e129eaf1d540a94f5583ca20427a9c70b104a0ae440e4f51901a152c2a98e051e2d3d3e407839703753d3619381509e8b38ac7a24f27904e0ff4793836b1c293d2e25880d510253d2640a84dd0c5d3d1e71583b11e8b0b1c1404f43902a1384403862e9e8320342a585531c0a3cfe3b88e169e7b17c431a4f3b85120a147084f3987a6209279bc8150ffe3cd62fd86349e671bb437580c49e63153c4064e7f902620442bf8e7e9e5f2fe47168bfa9da314a47684f2d841608a2795c81501de087a794c80d1a92354c0c14d4b901a352c6aa81829e4f0ff46a784009e4b063c0e24f23831e204a790c7df10453b6676c81b70b413c7e38187091c253c76085812d02ad368641387f90fee368478dcda710553c663fb88269e2f146c70b4f158ade169a789c7dd115e1f62788c56f0b4d3c3e6698d171a453c3641387f31baa1fe2785c14d029e33a4784cd451c293c1e22786909e0b1b8436d8e129a470bbc68f8d231c213c0e1978f018076053277fcd4d1aa60e3277ec87705dd3bee1c68879071135ce6b98e129df320442dc85b30ae63bde6e38e129deb1c347094ef3902215c428685b89de3399476c81b50b413bbe10082151cf53bb61ab83869dd710a44044ee98f6a1eb440883b3104d3b9e15782ad10163b9622b881c9dc7140427c8e169dc300cc04580bc9dbf0f543f488269dbb20340c18edb82c205a470a4ed9822e140c4064ed78dd21b9c37280bd1dab00ec40d4ed38806209a768c52d02ca385c767ce311c293b360df880e9d9710044134ec98c5e2052763c24310353b163d2839f101d3b0e64d8caa9c47388c5e24ec19c462f0a75fce2317813af67118bbe996b32d45424ebb996a2a0a75cccb515013ade65a8a7e9d6b32d453e4eb3996a29ea72bce571431396672c8a049d6339645014eaf9cb22802756ce5913fd3aae72c89fc9c9f393c4ef4ea99c9e2772753ce4f13b53a9672789d89d47393c4eb4e559caa2732750ce551395394672889ae9d3f39444d64e4d9c9a25e274ece4d12ed399e733895c9d37399c4ad4cbf997e253274cccbf1295387670e893c9d2f387449d4e499c9224b2730ce6112353a5673089189c37386c4844e939c36241a725ce4b11b93a4672588da9c8b39144654e8f9c8a2322746cc9d11693a2e41085809d13206420c4e87903e0f8a742c81f07693a0e40b823c9d03205c11b4e7f903e06aa73ec1c3101d39ee31a88149cf3007c4044e77874a204273ac81307a605840d481fa9ce715bc2bd8e7183c62042737c80f0416081440888130ade1692736c81b0456095c1204e6b90361aa4357881d04560902734c36906de3852711cbbb1c462ef265aca771c4229e272ace511366395465a4e63814e02a44088e11092a38a47094e519c9a39447314e559ca239544c04e4d9cce39344af4e519c9a39444b14e6792ae2564732c0891016121404788089cc725f44c989951ab625da726ce4d197e253a726ce4d1c3a24fa726ce491c9a24ba724ce611c922472730c915122e396e72d880b08a2116440480591019396e02a805b101211544064e579cb2395c5034e5993f2389c4fd4e579cae395472889f513c6397c72c899712fe26044b689610156255a72cce4f1cae39247268e1d1ca232fc4fa8e5f13ee277c72e89cb1362396448e892f1cb624fc4a789629cbf27944f18861130d39764f289e3137221944dd4e5b9c92393470e8cbf13ca278c4d889b3133e26844c9897d1cb22474497893f129e257c4ab895901ae12fc4054e599342267c4f289e3122a245c06c84c11015395e7278e5713c1393e4e98e1f13a9395e72b8e511caa273c4e889b91376393c4b08981196a26c4729c99f10c6268265accb5132d)) (q (ReplayFast.packedGroup 6 0x1ab43ce5009a0123b7c4095167812e029470851659c521b12802c3a521fd43a66fb90e89dd33ba48025163899640446da8dd121dd4586193814ca2bf15bc7fe4e4b9c9623ca8aece4b11e1456e5438a88a2b32a1c5455157950e2a328aacae315cd454e5718ae8a2a32b8c572514f96162c3a8a6cb0b1621452e5858b0ca1bb437458f5149a1ba2c828a3d0dd1639436e86d8bdea1b3436460250d7a1ae30b286ad0d51879434e8698c44a127424c6365095a12a31d2851d0a3190945165438a8ea2872a1c548514195c62baa89fcae315d944f65718aeea2772c2c589513996162c5289bcb0b162d44d686e8b22a26743745925131a1b62f82897d0db17c544b686c8c06a25743646045129a1ae30ba893d0d5187d44968698c46a2472a1c5495121a1ba2c9a88fd0a3190d396672c8a16a23b424c637511ba12a31da72bce57145d44662b28386a22f149428e8e16a22b0c5c09c8154a227042408d8e149a33348468c80c29dd30e9c7748822a22320941e9835707e1443e20784091055443601d803d0cd944260579108a217031c884c1c902ad441e76283970fb1441640781bb1e9e3b143ec50fb852622ac83b90faa207399424080bd220300cc40450ff8792208a87ec50909fa385a87dc3c5104543e640785a71af2168287bc7ab104d43d672d8053099e224c26650f381223842878c17f101943be6bf8e12a1db053408d8f0aa1d70804103882710221eac3fb50e99b22385a873cf41103943967048e16a1c7209c870c3d3102533ae7a78ceb1d99437e2b785a89c37021470d4ea1894e12bc7094e55884a2022747c20d0c0a2042722c3d10801397e40785a9113a168a727c54b1019386e086819d03893ece35586a91f6541a6834814c9cc3033c7084e5d851e02f2723ce47131d395e72b8e599cb239747268e67197e38747248e611c36392c47888eb1c9e27c44f18e9d015e25b272ece5d1ca2393c4f88e5f131d397672789f31d5227c472e89c69c8f391c6ad8e9d1321391e7238e4b11e2386c7308e491c3a32fc7338d5b12e5392e7258e451d1a22cc4588e8f118620d44624e4f9c9e395474f89a1133e3a844dc88631375437686e881321be205458d82071631437686e88271636180c58c50df963640bc58c50dd963640b458c50db97b638a45ee50d9a1b2202c1598c02a1b33d4c60150d7985238bc61550d5987641dc61c50d3988238cc62150a3a146204c4128c831dbe3202851cc8320123202849d093104942566388c73212a40168028826a12b42548518822a1a3063c0df50cf9c2a3d7c18a8388a19b06ec40750cb9ebe3b4a864cd291c21431e289882aa18b3ba43d58ecaa18704f409a8828a1832d443208b52a17f2d8c5b2865d0ca220aa85ec157029a42ee18f9036a17300cc0a650b78136027c41450b58f563c82859c083011a4112858c0332079414e81b814ea15f3814412825d1036096c40e82631c1e42bc85488091ea6414422b9052a15f0abc40550ad8b6e2042855c81d0c7e114c34b5097902617c484b50a9903a113c31f8696a14f38b470950a58aea068c40850a398e20e9c6395053901a414c1ab9048a14313042619050a13f16a4407509d9926325284dc3a50795426632a864d1f81425e2b78f5a9f5f04447d7880ea12b31c47748c72a12731a47628c6aa07315bc81c509190460a441e3508f83f6204a846c7b31021422e097812b10514226088839b210f40dc0aa5085826204fc70a508386ba3852840c80f037639f41ce81931c2141fe4068111030541f64068357030541b68368826a0f70e2c69e8386a0f306144258182a09320348248182a0ef0ca419688230eaa206a83ac81d0d2a22a43495073851e00ec05e507188422022837c2050402081c413881120db1eac831506b904e401483150698ea60cc441150679c363982832c82305220f22831c7f9104d418640781112085417e5a8864b16a5417631f8808a0b7063c73e50598912122c70950578ff6209a82ac80f0c6a17342d450538a5a05ac40950518d2a2072827c7f5104d40ae3aa8eeca05f40bc815504d85462092825c38b070e353c69e8e14a093203441e817ea08f17dc2fd8813031e2042772c35706aa0d64772854aa08b0afc1638e10a0870704407504181de40fe8148f3b207b402c05280bea077203c0428ecca07320442f885bd0b71338e40981f719c607ea81bc139025a3852805cff7017a21548055013904616f48098811206b0e941e35033901e063c0e050318cf61a14415502f842a17e4409502d841e086440a902b8bfa2042814c097204f020c0635025902a082c11050238c9a19547e45021805e0254060501f81a23d2c708501d826604dc414501b8bee18ca80cc8090856222421150178066020c0605005a00a1edc40850159022068c0f150138b920a44411501189a6202a807c823014a025c708839505160f227d8cfb110214036041900b811a3842804d00907c2209a804c7e9104a0f7440950078fc2208a802cee9075a208a801c0df1015400668b8d2719aa38427ffc4e110153ff64088ff50af6068c4094ffb90461bb47f04ff98fb2208a7fbc0bf106e030a7fac1e110213fce1e388229fe3204466c8cd303c13fbe0fc88129fdb15944068feb822605f27f4c8270ffe1eac2fd87f89d8b0e6476288229fcf33bc70a4fe59016) (ReplayFast.packedGroup 6 0x457488e5067a2ba419a84ad15d2129391e8ae8e46a43b457490e4e9da2ba3a7291ac71d0e3548ce38e84bca4631c7420d522f8f0a14c2916c7eb0b0548ae3f58774a453086c1f35227843608ea912c2d70471488e1be823ea4430df40a1521f86fa0dea728c3e5035939367268e50a43739344d4521d9c9a487274ece9d2435486674e9218a0cf419c4d25095a12a2692724ce491349487683389aaa43742544d552199c9226aa723ce491c8d447e88f8c8ea42f447c6464e4198b2390290acc571c8132fe62c8cbe9d2b315c65f5129a252313a74dce9b189d44be8978e949ccf399c74a5213a25e3052908ce671829388e5d28e229d672e94759520f97463aca906cb791719482e5bb8b8ca26f2de45c74e359c6a2d82891d12316c144f689e9136a26b44f489a4f939f2644d2904caad1589424e5558ac49d532aac5634cb594b632d2896ca5b2259395e72b8a429d3f3a7c7544e519ca2424a903ce9f2125419e833898a9c9339244c550959c924252746cc9119293a464618e909d272314748511b9186446a74cc8c52235435e86b8c4ca26344c474c4e95a262305a70ed1311821436e86d8c0e9d33436c6094e499c9225ca726ce491c99419e7249066a23f31fc88f50a398fa428a720cc611c8132fe62f8e409c8731747215129984644a274dcc21225144be5e9912e9ccf2f448974e239772388a759cbb71c453b065da8ec0a2b32ecc7604ebf97623afa8abcbaf1d7d3af65d68ebca28b2eac75e5143a2862da274bce9716b1450e74b8b549c6b2d0471a5123967e38d271fcb3d1c7d452e59d8e3e9c7b2ce471e50dd966e38f271dcb351c7538e65998e3aa293452471c4e37965e38e274bce971c6d452674b8b30a26f2c2489b5135960e44da89ccb05227144ce5819138a2772c0489d512195fe44ea8a6cafd2299453e57d914c9f173e2c8a7514795ee453a74bce97228d3e2e74b8af8a27b2b8489e4f9395be44f289fcadd227d3e4656d913ea2832b648a04f2f95ae45028a9cad522a5455656991529eff3dfc8aa5151959e455274bce9722a13dfe5688e979d2e2aca7becab71d2f3a5c54c50d99d2e2a7265aca73196944b653a8cb49d7729c475d512b94de3aea75cca6d1d713e265358eb89d6f29a475b4eb594ce3ada7c7cf8f1d69456e5318eb49d2f3a5c8ad4f8f94ca3a5e74b8a48a1ab293474bce971465449e51b8e979d2e287a869ca231d2f3a5c5064ead9d2e2842758c9ef1d613abe4f68eaea24b44947564eab93d23ab274bce971d55449674b89ea9d5327247545093938e3aa2753c9c51d4d3a964e18ea6a23b44747524ea3937e3a9274bce971d4544764e08e979d2e268a723ce97134d39367268e469d3b3a747234e979d2e262284ac98d1d2f3a5c4b850679d2e25d2725ce4b20cd45768ae90669d8732647614e9191623a4288dc8b31d213906720911a9c87390c84a4e419c824472721ce43212544a68949124a1af435c8695129a252449a86bd0d721a944a68948f8ea1af435c7c45129984e44a286bcc2521ad44be897912aa26344c489650dba1b64362897d12f1ef944c68988f7ea1b7436c797512fa25e2fda898d13117e9436e86d8bf2a25f44bc7c85131a2623e4a86dd0db1f1544be5ec912ea2632f5c89850db97aa436a71bcb2d1c6d44de89b9120a27344e4899513ba27644d28a6d14d2291453e8a790dca28f451c57a914aa2a32b348a84cb5996a448a75dcebb22853ae675c91449d6f3adc8ab4eb59d6a45628add15b14c23aca755c9e71d553a8e4de8ea29c9339247334e979d2e3a6a724ce49197d3a5e74b8e989c93392470e4e979d2e24ac74a88ef1d253a467488e8d118d48167628824a407325c64c8ec29f0b0d147c25055a0aa20527c3cf87101d404e2e490129f4b3e940ab510388f6440a900d0d1101d43ae10290eaa3ff0abc412502b8ea240aa80dd01b102947f610f8814a3f73cf440a4f119e22203a735c6ad1cd547e672d805ca3ef0f1441151f5837e203a8f9c185101947c631a88149f3f3e7c4064f999f3239e28f7ce33068547b60fe8812a3d707dc40951e99c4e04128f3c1f3102547961fe8826a3c717b440951e18c662052710ce210ab9477e2a8880ca3bb153440651db8a9e20328ecc6371029475e3188814a3ab179440951d38bce204a8e8c3c51045473e3f98826a39b134440551cb8b6620428e4c7db1045471e3f18822a38b17ac40951c38b7620428e0c5b9102146fe2da8810a37b169c40751bb8b4a203a8dcc4cd10153a167748e84a36f1a6440e51b58d262072731c0991cc546ce7188746a36319c440d4e1f9c3e03928d7ce2b050146b61ff8826a35707d440951a9880a209a8d3c6971039469633b881aa34738bc39b51a1884620228cfc1bd101d46760c1880ca337088440a5199830220328cbc185101946560be880ca327089c40a51918796208a789cf131045463e3ee8822a31b087c40a518b844a20528c4c3f11049461e2a9880ca30b133c40551838996202a8c0c427101145fe2d1880ea2fb1684407517b803620228bcc675103545de337881aa2eb19cc40d50e98cda206a704ce0921d13b460b68ed0a2e706542bf88109a732034878817d02d2058469c8e14a2e32054403881509c218ca8b7c25b070d45b604c8085018545ae348881ca2d3022c01a80bc9dbf))) (q (q (ReplayFast.packedGroup 6 0x4bac8aa5369953e2ae2975d2eb15714d9e5238ed1148947be12291eea6cb1f0487f536392da029c4b7535f930e48649af896ca6c32e4c43a8b90a6bf261c90c923712de267c7a58e62a6bb40646cc91dca6b7446c20a8e90a6b3203c08c8f70a6af2d443238b52a6ab19148d15353862e38529a8c80f02223dc26f9cdf3209d49f693e88129be737cc78c534f96d62e02731c48d1cc54d3688d84171d214d2e76791169a7b34f49a4cd531c294ce655c9338a68f396c8c15345a2ce030a9a1c60126831eac8e0533f9c5a384299ece6523714cee4b6848d12dd4ce68aa914ea66f20448b38ff507623842999c4b32665349e66d8d271c2140ee0c9903aa4c738ec5c38ba122b248f45c18b9d24c54cd627f8808a667407c2548e2b1c254c7e08e8119263e393a998c43710554cbe3d89006a65b3fe445091c6a657046485c5329a526206a993c64322c94c96605871118194c8e0548e10a643202c732808b23064c7e2268808a63b3c5c2be91c4a63738248e05319a03e3fba98bc25b10394c563d391c69d1f3a3c41350a7892a429c70853058a2a4c12989c02f017e41a665981569dab04443a88ed520d1363e404863f1b1e3efa988d07702a94c3e23984831c254c362099018a61734747fa4ef5904e129c77a8ea0a61328748428a1a9def375c77b53079816303416182cb1c21481e01d920702994c162868e16a60718fc8b54ef59dea1ea478c53018db21b7c75052ff86be207297ec34d1c294bee2408808a5f3202c7098ea108e6404297ac0c325ea3fec40d4fdf9cb6113c7ef881ca5ef0db41b28e14a5eb030c42180c6a5e7022c0918e7ca5e312cc2548e12a5df204c0cb92ed82c2423a975ceb5153d4ba625284ad10554b9e5a8822d16a54b96523816b14894a368e48df910364a3445491b09ce739cc80a8812a537098c94d52e38bee411c40982151ce14b867af8e691fd1330608a8107206e481c0a74cbb9976032c0698cc12022399473c52df8a5a14a470b52dd9016113496dc47923054b667a99182a5af376c83a4e6d9036113422b8809103a00dc73652d5a05a209a969ca47222e2912829c839023e414a85dc15721760532968c80f10220f6c0c790331cfa0e6c1ce90371eaa39c4967ccd31a423842966c32b10354b2e4058ea120214b264058ea11fa94b1e23c8808a58b0cac12e8eeca58723ac01e88eca5832a548528a96a57f097483d52bd98a639a462852bb97262e44957867d10554ae650e813b14354ade4098161033e47b277ac70f1de94ad67138fcaa567350c70a52a384ba4a8a958c9a1019a267a957cb930d122e42956cff51a8e3d52955c4dd055e202a954cd8d1b1647126c7cd8f1dd53bde6bd8ef69b27364c8e552a7a06e3e6a952c7ab21594a8e131825b2536207282cd0590f6642b2950c80d0ed614848ed529f9b161484949529d9cfa05546788f08a4af396c92b529b903610ec94cc63f21d14a5e3d98e12a5271d349495295832239f2949c74f1c2d4a460c89042a51f497c73d528d9036208c3a691c91bf245da945c7a10e9e18f48d15279a4f2208a944c6a110554a1e188831b1c294a1692f8810a5071da470b5281981649cc606527f98a63f2c6284fbd9f7a202293ece170aee146c8e24df19ff237c479052399c2e3f4491c526590461bac7f052398f4e418a7dec43b1f7943662298faaa4e71c5493952099a423d52903c32306323852892cc530ef63142725cead1c963a947578a13224a3aac51c90d31d6a481c7588a15145228fc72c8e57145a290465a8a572256482486c8a531f122aa4552923915822af455c9135227e45048a99123226644848a7920b2296437471c8b5f16ba2d6c5b98b6f16d62e245c28b811d662e845ce9264a4f746749298154a44b0de4740922506fd430e84590c31c2949e63d3874d239149de3b585211e6149d63a687b1231d4956409900924be4952939c7131c2549c64098ed12389344e6898e10a4df0b3c16a8828a4db2e4c3418b90a4cf2dd45b8920f24cd49ae33f8e12a4d309741958386a22b445476e526797122e145cf8b9b24cb4564931d157179e2f349098e1d183a3a6a930c3ab1fe5497e2f885fb21c549760ad8e14a4b70f3c1ec9259904e17dc40952578a8e465292ac56f2389494e6778e15062a35141c64dcda06e05526dad16b234e36d46e68e12a4a30f4c4138fd120c5493e0ab884702a949362c591c4a49700ec924c32b029935966af8d651f81491e8db8e0322d549164068eff06924672921c44b105549065bf8b98a47f2dfc5ca523d96ae2d9a74bce9716d938ee5ab8b6c9f173e2c71d5147a28e38ea71bcf8b1c6d45468a38e36a2a72ad48a94f7d9efa454291dcab522a13e3e7c78a9aa2b7456c54d52399f1e2a82893d1271495392651a8a4aa437449c52850d3946a29428a4ca0f14413aae5078a26a23b44747554ea39d463aaa8a1d1431d2f3a5c8a48f8b9f163dfe7bf8f7d9efa436686c8f8f9f1e435686a9127a24e3ab675690d29f0b0d5c7c24ead9d5a4496892911d9c8e4472725ce4b243545768ae8e48a433457490c4e4da2ba393291bd15d2435450e8ae91429d2f457474b5149a2ba45227c5d15d1f153dfe8ae8f7e9efb45747be50d9a2ba43627c7d15d1f1d43568ae90d4a24f457489350d3a2ba434a756d15d1d5944968ae9124a23b) (ReplayFast.packedGroup 6 0x444aa31c3a5079951860c9919ea4e70b2c93952a5a54a2042939c2c324e63894708545f881a101c7e0530b9a3e4c2a7e3c8051f8d51761ad8386a5bb202c26e92dca8b70ac415782ad101620742279246a8b3208c14891d09e0f207431f8f06a83f507c4114e53a40a394aa2bccdb1c2151566fa8df920c5514e406942b23b936266f78d891c2d51468e08dcb238535768748d5d2349513e8e3889d239148e641387fd247151366a38d451da5512e01e80bea893307c7bc90daa88f26844cf936b203e204a767d2d328423b3a90ed14f229a2bcc91d942f2439511652292d3284233bc76754439836510686b8c54a87f202474980111d31500e4b6809912dd3abe7579402a63b4c74409543da2ce3fd2a1dcaf30bb62bc2a17ca470a462912897cbcf225e3874a175433a8662d92a1cc1991cf950de1fd82eea86b3c3c05e531da63a385aa19c65b16c54e7e2bb8e5e9e13042408d8d531e124e7aa18cea110254dce405930f26e54b9e40784ff090250a444c917ca6ef4ddc9738808a85f307474d542d943a4c1450d542b8a0613fc880814ca1733ea485c5429901e13fc240917ea81f46e47ad8e65281d509e0199334a62b1d3498a54258416464a960ca95152e4b042bd8812a84715c48de5421948e2914872c52302ea204a8e9c8130f661ec47508f1723a54cb699688229be737cc872904ea83f0c9c8e8541d98b63ddc74a541b96ca195c5b15419902215bc8e15417840208a2710ce2110555056411828307463fcaa09d04505dd4b5e96b9184a8233f4c413540fa2e6467aa06d3591011502e82385f7211d50262f885f710220e9441350838696420aa03c457101950161a8831b070d3ac62cd8e7ca7ff460c9ff9010996b4f141c34e4ba5d2498e78f9184a5f333bc7844f8d9f1a202c98792f90e0a460a9e6c35522dd4d7e83b83c31ff1353640e86a520ea45ac6ed863b1c25465e8cb8d4d23294b0e961935ea7974f2c9e69262a4cf4f2c9e69266a4274f349e59212a6af4d5c9e692c32796392a898d3cd2261450e9ab92c322853dfe9ab92c31efd4356961935721a93ab69ab92c31d59395e72b8cb4a25b395c896515da586457290cd2c32431419e9619066a12b4b0c84a4e47a586391a74ed2c31d39486e961935724353aae9ab8eaaa23b4b0c88e4e4d9c9a3ac291bd2c3246d399e9e68e669f174d5c9618f8a9d2f4d5c9618e96a25f4f348975129a79644a28a4d35722913a6e9e58e9aa1af4f2c86b5211a79a484270ed3cd1c39436e9e690daa24f4b0c9ab91269efb4d5c9618f7c9c6f4b0c9ab8e369f1f4b0c9ab8f8ea8074d5c5095401a6ae285272cce59145935366a68cf51c294ffe6bd8dd11c254ff621e9160a7f720941a2925b23114fe60199160a7ef39942408f70a567353c95953f5904a41341558e1099f346548ce8cbd19f220a29f9c47b0b7e46ea9f8c80b1d4247329f7c6a50d4e0e1a924c03724914fb612d8e9ea7d7147c28b882aa73b114c9ce53e99dd21eac76953e78d0219e441553e5904e1eac8e74f099aa63c229f1c80f072e410a8d1c7712345474e40991d3113647527d9ce5b08ae4652966c6a3259a3eca9f0c80705d246329efc36b062a0e329eec2310c82206a92ec15f24b94f6e5c9868717214f6641283c306224f5e8c483cf1c2949ae9359074a7ab041c08a8e14a7a718ec8b253d1901645f492b8f53230548fe9b0923ea79f32c468188289d3f0c9c1c34e539cca167c9a85173833645cc4094e579cb228c472b4e4da58639344dd89b91ca63a7a9b0cba726c22ea29e6cbef05262fc29e5cc4b278a312272cce5926af4d5c4048a0b024228229abd357101a282c2838a08a6af282408b8a0a9d3f48dc74f52e7a5ce4d5c40d53c982aa211c0ab5367a5ca4d9c40953bd83264ef29e3c825201246229e2c35910494f0e5a8823116a54f0614a91d0a77f0adc41253bd812e3fd29ddc17110254ee605e80c71a36337c70850cba196209a9dbd11b08223a4290ece4922b53a7674e8d5b24394ed6115917aa7671a3c34591809aef46046bb9070a69341ec9a4838aa76332bc41453af864a4eb612e8386a7570e2c439838ca47348e441353a99afa36047ad53a7855e20929d2c8131e2e47129d1d30523814e8680388ab1e414a560849294a73f444c6a18e70a73b0adc40e4e8fa05a3a3a9cdc3a91ce14e660c8919ea72f1ec48e453958af246ea9c9cf9d0dca0bba77cc44d09fe393a9a9c32126a54bfe406880b0902460c72d844f232a4bfc7f152fd901a0c8418b92fd1df14e466be8eea9df30c8418b8edc9bab37543f687f11df14e3e092810d1ebd35d68c18d7523094e36405844d0902460a6e1cdb71b863a829c5c19720854e2673280c0a523043494852ed9026067c9765387901e3d647c38db722f94dfe405844f26fd4ad662992b518a1484e5ba8b89173e45647598bcf2426499c74d8b5b183a38e470e914f179a45548ab8ab917362a7c5c28eb516de293c5b28b630cb64b4a9c2c0951c214e0e5e48263178d4e066cc9180a6ff4c3c8c14f0f9e1e02fa95ad2b51cd14df60b4908ea6f73fdc80c537996ca21c45b1537796a208d45a95375810a39f466f80c2a6e73a848dc53718116048c7b8518b8416462a9b7c20123154db666b8e90a6bf48dc4d0899f09664d7a9b5c9a10962267a975d14f149e)) (q (ReplayFast.packedGroup 6 0x4b7c83f537ba0120f4c9bd94db031e00f47df81191f8a07129bdc82710224a943d58ef71e31537e2cf880b103a53848dc94df1c0a513e7079074a9c33ecc22781191011537e72088150c4e1844405882520125004a6487a30f42167c2ce85930b2e1304a6f881307a6209ca708f19289e3bdc6eb86db1f3a42b470991671afa4deaa70c7ab102247fca6d544f8b3e16742c98597240a513c8ff93f4a9bf17847508e2b0db6384404294df289e1ecc3d7881125be385ca6d9049007a363aa27c085289e0a44061916d012e42b2a6fd3a50f5e52d4a27829101795376a6d80c721c7438c40854db9a36024404291671e7602fa92cc3d107b64962a6cc1c502ae05346a08cf11c29346e05e80c7012e3cea8ffc03d0066417483850e3892a42b2a00c82509ba0abc4054fbb9c22459c05492a4a68304fc09c9340a21b00cc82e910ca74f204c78b8ea123c622948ea539d889a4e72720ce4101e24632a69c3d327493906078859d0b26165c30b8e4129a64e9c04380851f8a20247dd940110393eee2cb859d0b3e20944058fbb0b264814227835727eb202c41287a327ea462471582851ea602fc8dc80a9014a3a8495290e2a74f4e9c8ff880aa74f534c90288251c82185c31680f10f46167c2ce85930b2e4e9c68d93c5231247fc82694011ea620748dc94b5252f0aac05e80c729aa3e74148828f05c6459c413881b205620441e991c90f6650c268dcfbb017a031c68d828f0512206c3d191ff209a50049fa8f5322ce389404c91b920ea20448568ddb252d3eeea0094b51039400e412835723114e9e41280f109824e9c8c483610546207422788090066048c05e80c7038a337c79d53a79cb640247ad83d307b6209ca6a8033101208a4226844f03d643c4955c3611039535605e80c705123cec8b394d6a9a748144128e410c2e18a4078859d0b26165c40694d31c9e396ca6a92ab20124e9c4048033017a031c68d900308ae130440e8f5b05123eec1ed9167104e3844a6bc0992549400e40590031a4a0ad4a2b53a7a74e2032a6ac0871f8a202ca68cef910114aae314859d104a534c727880d255620249d3cef927394aae314859d240a209472094d31c9e396c40680f1231221ec40e84571016400c15a82a7006649f60638d1b28ad534e40694d31122500440e54d3a9a620249e2880d0c5216749029187278e022c9e28617104a1e8c3d0859f0b3a164c2cb920524fa46241e988131eb6146c95593a710154aae69292ab1c0a185c31680f1055a0aaca68881ca4fb381404593c50c2e18b441287a10b26165c902882724fa1e9c8318e092312470401992ab1a4a410293ec6170f42164c2cb92051c2e49f46c88119038a063c9a054d3a78a203430b86290c5a209407887a30f42167c2ce85930b2e4814a00881d0ed6114c9d39187101646249e38f5309ba46e4a698de724fa0f4c413822921d6080477b92a4a9a720941559205231234949e387a30f42167c2ce85930b2e385ca68808527ea38ac750881307a6209c6f987a71dee505c85654d19c2e53441e988131d4238ac3d78e1129a60264a5a80c6a9a73e0411454d1904e37cc3d38ef7215a459ca5a80c6a8030ab44124e41904a1374157880aa4274304909540fa81e203a97fd38d25fd435e86b8e40997f435c65f4e599cb22902726ce4d2801533e0d1818f22fd533628388090252140c40754cb85762092a64c0e91016138c0788814a5a30f64968539da73a202a98fc111263d4dd69ba880ea5c717ec9715163a2c6202a6b2d0df101d52d601994b4a90b521441354a5a94a202aa50d4a110153f1e7e38814a8c351844075295a52a203a9f9d3f3101d4a46948880ea643021c9905343a686204277ccef910194bce979880e9fbf11347ef4da39b46359293bd2771019436686c880ca6bf48149af5425a84a2052a27d44f1045495e08b9256a69b4d344045165890e1e8c8b254c787523852a62c809089e41c2a61c3d923114f869f08ff8a983350470a52838eda4a0a72ec0ef1cb952fe5b2866116c551f65c08b8328fa2df2a5ecc791912485a789c29105263c4aa5dc2a30556459aa5cc823074a403c7fb54b78bee523aa5ac03d00763efc40d500590460a4480254b38d4a3c1a6e0cdc1200d52b640885f1295936fe8ba8dbf21d152161099484a96346b443691a8a95f0b6c8d454ad8ade5142a55c3df1c2952a6197828d23a1529e5b78b6b170a2e045d0947aa94b12042279182a947044c40450c1a6ee430440e54a189ba11ec8c1549f85ca0b8ca4f8829013a024c70882ab1049527e0508095195a384468b80bca93b3a8496491850e063d62a4dc1111e01524608c9490a93341dc1e0932ca92f20542f891e0a92b436c60f54939f9a3ba48e354919cfa00cc885548f904e40b4765548d8bf64782a45ca9522e62a5a68dc0bd1a36031aa1ec811031e50f2a44d047287a2042953d2a7102135cea288d732385521e14982911ff152161d28ed2a9073ba41df8f20a90341dc1938ff8a8ff0d8c1a3838aa8fb2dec9bc923ca8f72e747609467270551e61668828a8ef0dcc4145475a36222a48bb5473903a114c83a5471863e3d929c1d41d27062f34897546f868e4fb26c9c8110f56364c9525341a6822042a36d077064e4722a35c36321d951a6760912f179a519e8ab8ebf26c22e5aa32c36b06c6) (q (ReplayFast.packedGroup 6 0x6dc1ce81b907363b1496a8cd110364e8477487ab104e49942f8902d2a32423c9f492f9195a1bac14980c2995b208c2e4935f02a949969328397104617240db839b195a0a4c9af814d284e4916406924506ae49ea656d265072e208c76285c919a2206c9d087ab104e1ec496a81b7073632b43758ff926be1d3c99a8fbb09ba0abc4055335829a055499a84dd055e202a99ac1d32a0e4784102950f102615bc78b9335274a478c23f8ddd1ae54e869d08822995b0e5c41187ab1dd206e496a80c307d606cc1ce8cad2a3634a4765551b83720e5c41183eb25aa499405e8cad10261eac4138ee92a360fec1f782db0715546e41381b7073646a41b583ef284e3b72656c39710461eac4138ee903724b5406180bd195a0fac2e481b3036e0e741cd951b1d964fa48658ce7057e4114166837322ce337404c9419026247a466182af1015330e156881d1dc200e4a8194b5101220a427f81631019546e2b7839710461ecc3d881b925aa030c668881b0b9206dc1ce839b1d8a075ca8d8ff90dc2330c1568ea11ff63b844044ffb89023fec7ef85ab09fe2034a8e83571eb617bc434919caa3b38047058f5320e9546e06185c920ee1d3c0aa95072832026405482a31c21545e6ee91e29ff7120487e85aaa4cb334440d92d507d60e5c41185c903660e740dc8ec524ca1d447fd8fe10186401c37086db1dd21ec43d588271986545c7708809090254648f08fbb040a204c2b78ea10b563d6c8f18e0d21f9546641385f1205a523c694cd291fdd545e0dc92d51d8a0e5c41185c919a2206c7fd9265198602f47a982af055a207435288230b921d448039265007a1ec47fd9517098212fc77088091b1e4a0c78355179dc2540c404844f2371330e157880a99a306dc92554579ea60abca5052d5836e4b5440d832b00760532a89d35f2a2534a66948d1f28ad4b561cb88230b92542ca6483eb036606dc76292d502ae05546689077200e03bca4b8fef211e00bc0738cc3218a4fa46828cfb10514b561cb88232a1653241f585c903660e6c76292d50ea203bc8038fc7292e1eac4068813211e513476d52d5872e208ca8594c907d617240d9839b1d8a4b5407788ab292e401c84792f927d14b561cb88230b92542ca6483eb036606dc1cd8ec526be3c840a693e925f2423c2b794972a1e4cd4a8180eb10154cd62d580332669542e2e495012a164b52a8ad0372791544e01d814c9f7708a48f054d7a2ce535c7dd5511842a40b44088605104d543e406907d06ae4be41c6550d806602f2a85c21d299217243ff901b2a02204c30282151021439e995933523fd509e15782ad10162074a8194272969378e6ef8de3101a3b9c15690e6aa13209405e80c7039e2044a8391c301320a8c79d5507a9e24212a82c2a31049540e240803310115406a64821d23c153fe2e287b3239151d6a3a881aa8c70a44a315289997a20a28fdc5c523f535be40d863f236246946b78437251153f67ce80c2a9f7115c8c154f980760302a7bcf5f219634748d652438892490aa7ac2ad1049532e7e788249ea73d4ca65880aa9e704240cb81c4a77f52d440e54f19c664c1296cc10926a553ae81b90852381538e720859f0b3a164c2cb920529c61f04a7592d90232202422694f1277e2074a5a8327104a3f0ca798345071a353c8c454f38236444c81b90851e16351c40891c10bf6497c413902d1da553c608c8809089a0444720859f0b3a3eac9df881ca5b34b648b054ef864e053296cce4129d6167c2ce8033296a202440e844d277f4efc96c54eb9c82167c406811129d553b678f9182a9d720344128357232a3f1672d8fc49f57203422b8faaa9d317c440854e7a4be423aa71c29129c5539692f9188a7474e8c40854e3a40a0c9c8e84fc59ea603748c154df9ea6413e77382af23054afe3b7908d10394a5e0a48fcca7eb2df49bc8b7aa0070ab44124e419c82208c902832728b142361568824a9ab4f149e354c1864e4caaa6ec2c1057a20a2a00c45323fd36468c38d911e81538601e944b29c2334c05e537b901a3b9c72754e1807a512c05e8d2121e547fe01d91ff103541b61e9906c9c83390440a882529c21384157880aa9c3481441294e126f60d5c8c4537ba40a165c2c9859d0b3e1e8c72094e126f62054a0094c9104a203415782ad05560a8c773880b103a3d4c8dc9189278a0d3c1a291dd296a5374750881326665304a6c80bd29aa042488982d9104e3d7c7d28d472351530640981b1036a46ac0ab814d02e25302a6ece2b29ba021470854dda96a5374a6d908ca6f720543089189278a4dec8018e4ea6f72094773900310195386720881528025324412859f0b3a0abc15682ab0546202c40e94e126f6497c40894b529b54dee7208815103a2094804940129921e8c2cf859d0b26165c8f887ff0f72209c1e988131eb63a847158e11010a5376a5a94dca9c32094157880b1ea60ab440e83ed054648147208815280253243d1859f0b3a164c2cb86110c4e53848dc937b1f5652d49fa8085252d4dee72088150c4e184441282af10163d4c1f682a305560ab480494c90f461e849bd881b27564eb495f828f04ba353c18e82ef1c2a0fd471388271f9649cc827537b8b3e390440a880b103a53848dc86270c2220948049205280253243d187a10b3a164c2cb937b10264714a6f874d274a) (ReplayFast.packedGroup 6 0x484e960952324254d5e9e190c12a464d5a8a1d2c1278643048a150d5a7864352756d3c31d59486e9e1921aa23b4f0c88e4ea3a7863a8a71ad0c11c6948f6860923c9ccf548c7334f8ba5824f0c7c54e97a5824f0c74b4e3ba18238ea908d5232421449e9e191269efb4f0c9608f7c9c6f4b049e18e36a24743048914f8fa7864b047c7515ba582456a896d12d2582424a754d2c1225a3aa2ab4d2c1153d559e8608b5aaacb548c5e54e599cb2295a726ce4d1455558e72c8a58aac34b04551555fa5822a9aaaed0c116b9556e8608b5eaab3548c5e65557aa462f3aaaace4d1451554e9028397237955465b2865f16c539865d08e60aa77042c08f8e14a5632684958953aaa9f1664727554da49e3f8c0a6505f822605329bbc39323114a3e9478814a1e70214879549f8a0a13ec70b5267aa462dd45b88b8b173e4564711912f24ce2f349fa949ea8ff096ca3f4e57901a044476e4f7f864e0e32a7ed4c929f948269048e70a76f44b47268e5921824f0c9608a5722562a9c56092371d4a3abc5158a3d14a63e245518abd227e44cc8a58b5f144a28e45278eb5153e2ae48a0912121ba2d74a9c9093226a38d4906880922ba3a8c8a48e4922b6454c8a78e3916b62dc45c28ba11c4651a45c08b6b1c7642fc8a893b71efd522e5b58e61970251a6a919468a73f4e7c4075469973a51a2670ce4722ba3a444d0899f288e3384730880aa7d73c5c32c93eaa33718648cd512d9cb244b4a4588131cae50bc52f548b9cb244b472b92e514b939667268a311cb14b06960948b101d4306860881b26ee417c40e512d94ae44b2aa5c5010f4245f2726ce4d27872794a6489e2a6d3548c40792c1155e293c75c8aa3157a3cbc89090dd16ba499c5ad8e39229e39248aa8eb726d1417e82f93c310114fce407856f27e555267158ea0a7c3208c37293e0a8f72e145b58ba11702388ca3d55478ae646eaaa2d205231141466ff8e0720a1550ea0e92169c0f382c7039062aa8319fc83a553f84c6096c40e845720a154f6409856f1d423d6a9bcce9300263a629c1d5232a722e7c8ac8eb316e23ddc62d8e952706499c8ab8b7b17364de45b58b86aa7712e4409553996ea2e245c58b7b26f22dbaa9bcabd1e5d510e70e90db183a510aa9ac3a31d9554ce1578824aa633b9ca2b552b904a54ac406552f901e063c830552d868a0d3c70a552b9a960d2c8c45529889a549e2828e4eaa4b34cc6958e8d242e4af474a4e6b9c9e362c8ed55239792098c5e34d13a4b605d48474ff19fe2344a966c5c323b1466e747919a99cf339c40792cd01de2094a91881b051e0cac1578e6aaa47209435182ad10394b36412880d259a0ab440e52cda59a2092735c7210e3e202c9c69103101253ec0198e6b279a2072a90d0031039547e3298e16aa3b07147fdcfbb1cf9330e9e293c6a3d345cc7664ce7904a0ab440e86a90d46206c131832b070e0e241a2803b21d934a622792ab10194a9e4089167254d54268ed8e4f1bde3c5aa66c117299a2032861c03b007a51d2a89c80b2306544c7ea4fe39a82465469a8fe299774d4c1c98f64a8a7203429f85330a82514a8d1c6a5055a207296ac7510076206a6b9c56523194d66407808b26b1527e5b59157170e2e6aa8cd0770f9e47427b3cfd5230603447b3536fa6de20529d2c5650c713c562de8f14a59f02f496780bea5d7204c578942f25d553ee405870729f53ec610482031f61545e4098f172a2e4e927ddcfbb2a324632816d00907a63d6aa69d00929a53eeea8c80ef102943de100820521ee204299ace5b08ae3e7aa8cc3ef2a313b1640993332355439e22b8385029a540c8735519855e202c1cb88232a321ffc4138805036606dc1ce81b907363b1415183eb055a207499a88111f7641fc9228fb328ae459c9f492f902920e2c17180c09f77509c7dd815707160d8c81b53359046172440287ff104e4cd440d82ad103a3d4c151880b205a527c1c583631ebe0dc46b98ee7284e515c0ab92d525f233cc8d18813211e46ac10b927d299203b4a528cbb2185468e81b9085101617242b794ad29d61f143e190c52a36166c2438481293a3e5ca64864123465422a8dc80b23724f4c7504d739046203483f902b02c2059497c881302ae15bca8191c523c637742538f0527a6463c3d98ea0a93f0ab440e826104aa0b8c1728fbb101a46549ef907f1f6632f492e9457293e030a7ddc2e505c63b9ca139457017940b6413902d0be2423c7dd838b05b646b27ddcf5f25f24bbc0ab942710194cd612e832b070d49ee78f93d2995b00f40199503101213fc7df53e990223d544368fcca4eb49d44114cdb99b63fbaa85c8271a660f3c865539d902617c42b790971c1a478a8b4c28f22d1544e3848ea0a5ab0b7416c80bca5171dc49455407a80e2072702ce4f1c0a461aa8cc39710461724a8c81b725aa544c40d52d5a5aa20441cd839710461724a8c935f036e055481b8e33027205347628df11ff24a4c1a2932b101243f49ce9503055e202a9cec8090b563f6c6cd881320324e7476e4f9da99203bc7645519aa324b541cb88230b9206cc0db81b91d8a3e747fa8ee92742492c40d4f9d9f3a542c06180c90dd6206c01a82af1012202c7ef9456aa334b54408839d0546459a932c31502a933467d9881ca9fb127ca7e52d587d60e5c41185c90366))))) (q (q (q (ReplayFast.packedGroup 6 0x3b7aaadc53723c5556640781091cfa33c40aa5543aa86209aaabcb9304922e42895ca4f21a65084984959e9d7b35247854f2790de46aaab8c8271ebe55c47934e9b9d7e3a6c60e9131247f506491f8ebc9d77081411451299ebe38541898388a3e7203476d91f2a76b4ed440452119c3a5064a4ad495242156e6adc94409ccf399c8945211a42244a274dce671d3555969088e9a9d7b3af4ab25563aac63aea72cce592255559eab1912a9c9b393451f4eab9c9a28f2aaad5551479447688e8eaa9d473a8c7554f8b9f16559a8a3d1472acd3b0676095569d7f3afcaac4e3f9c7e556a71ece3d2ab93aee75d955ea25744acaaf4eb99d7255827c4cf892ac1572eae588149e1317ec784554d8aca55327b3cf6710154f6618d93d8ab6356c4408527b9b5249ea65dcd2d19755426a84880ca9ef53dc41355db85462092858d4c9216145166969144a6c34d8440751fba3f62052ae1d5c31029416e82d880eaaf355e4411554baa96203aa65d4cb101d53fea7f8822a317462c40a4fa3a99a3e8a8a4d3c50ee53b669028ed89f373e6c40854b1a962209aa8cd2052a3154068179500a9334814a4c503ba076203aa6ad20529a938e679d93449c03291c0b68a44a887302c9398c0ca12b2e24a9c8b7caad314dc0b6919c9d6f3adcab450ef9dee375c87791be9ab745cc82392a4a78749fc70b93c31d2945668ac9556a297452caad5197a32a0d748cb558b9702562a9add35b1011431e50e8a1b0a1e431a9cdc811206e4e6c70a534da69a385a8a2cd332289419e8338d5b2129548e5b79522a28b0424a8a50b58b8242d2ae7ce63018d4ace518898714ba20344088acb26c64ae4ae44f09823604248238811205e3c2484792b32b9d4d8608481971cf9388e6cd90189d673acc7119361173d4c369868808a6774cec709896d092a25baa33ce3b28fa2e1c5ce8b9728ce4514aac956528853cd640a85bd1e694c5698a88229bff37fc7008fe89c07380c3b58b931752499a86ed2791c2d4ce640691db111a477a76fcedf1035564640784f9273d55ae906956a9cc3204c5788e61229e564275aceb526714f0e9ed92669d4b3964895955f158244b47c8913d2246555491b8ea52786289451f8a531f12558455e8f2f22424374aae8b75226e28e45278eb52ad22ae48aa914f1c72559c5b89267171656348a8923b22b639248a48ea322ba25b44b7848f09264aeaaecc80f024a0e6c7b855b9ab72306aad4cea31c724524ab38e4916e256a2ad2cea32b494ed601a93b4a77b4ef440855d7a2e6470aaeaca1d2a0e286aae9cea52785574620f841d23b94e5e411874d272d3b7e3568edf1bea45de8d2888922ed46c640d88230e9a46c2ae7d2e31a9e40da9aac74f26a957366a19112ab5f208c2e295aea363471c6fc91b0ab97203c8fa904723c156a6ad4958cab93206c5789555147a558c409942f14a63aecaaf8ac11f2244cc8a5955b24323a949e18a251472293c75c9561157a3cbc89090dd2aba54e48968f9322462dec90692c11c72559c5b8958d170a45445d0923b1c46456c72491491d4645744d0899f096e12d4a4555c7828a524aae2ce2d261d4a6694c8808ab871714a4b5299807600f496a9299103555eeabd9148ab83293cabe8ab8ab5356a48a855bf902a172473d50a792da25bc05490a6a6fb0f649be55bd901a044c019905f1fc6055a82fc03320bd56ee0a7814d022a40daadcd41921b556de5bd881b130e28c49b192b9276d56d640a85fb0b7a4782ad9c1711c293e6e7cd886b1f9955b6019956d03b20302ad8d02f0bee3fd40d08812a45748ac2b555af8f564e82a91cb8522b22e6c8ab9522ab3300ccacc55ad805e0304659814ea8a7150ca2950a792da25bc99d9403214d542e695950aab57064c9f4544fa89e1552897d12f22a156a68ad923aab4f40dc0ab55a5a29244be897923a9d4f4f0c7528ea71376568e9b5915ca2af455caac55a1864e55e2acfcea322915676411832728b154d641383d32a69566e5238165148956467248e3922b6559c91d8b7122a25642acccf1d21763e940a39052ab2f47ac67a8feeab0b56148ef5595855e2092ac9d205274156465c5958ca847385c7719422a5171404945558f869e209ca9683af21953a664048e991d2600340078828ab1b38ec5c3947d2b172e84ac55379a6f2202282cc81120b2384aac1c81b2a72316c7bb8e9516e2499ca3d9582ab17388ca345589914e4762ac3d27f1d2956164489186ab0749b4709558199de33c48474feb9fd62032a0cd1452ac937ee8568dfb2831550eaa1909ca4274484909957fa1ba5572a2ec25b28b9398652392df1489522e40d8b7b217e522a99cd569267151ee40d8b7b283651eaa45cb85291551e61689478a7974f2c71d93f5170e3982a02c25b280955be0b9956eaafb3ad4ab4557ba2ba3a8aabcc3a51fe555de84294acaaeb432c1d08e14aae738e4ab3557190de46a2ab7c16f105155b60aa88391f854ac6958899eaad7434c75a95691572455489d90dd2aba499cab38e392127453c8a68af124764b94897ce4922b53abe8ef85cd23794bae71d8b8728fa2e6ca338b972ab2451470e9565183a436c60d9369a1ae3ddca2052779c9e49dc77150c1a1824da2960d2c125d551f6860947ca7874f0c7575523aa4644ba90ed2c124394f2e86095232795) (ReplayFast.packedGroup 6 0x5256412925f2a5a4622b4ad6950222203408c8809021252541488f53299a5a0ca99968710164b7469792d9064e56741e685c50b92204476681cd01862094172952d070d52561489683064e56741e685c510220eac87982a310494b6696c880ca64b455c9208e9b28323064898932529294b6622696909e1317dc7845687ad065a5408d8e152d0e20442e292d928b14c5e3b89316a4ff203415682ab1bc6537c40e8ba70906510c93f5529aa522032b4dc80b23725a669938ea0ad2f076405f5695ad2a5a0c8218291064e56741e685c51022072c0aa5695ad061724b49c32728b15a464068565257e393a849d14f21262bccad1959ead1f3b6c83c568d9c02566c9a9568b85420aa48798e11033a467ab44ccdf233d5176193945cad0f0a44b4183a9062e0f32b42d39120215a0e1cb8824ad030c9c1c351f39cb6115c8f94f279e4e47b2758d4cd1cca3ac27efc8091fbe460ab3fd47f10394c6698c8812a19303bc114530ba05e411441385fb208e17dc98590c91fdd48465cd91571d822e5c9839210acfb096c1c84d279a4e030a9c7c80d06e64e3c4149195197a4672b3dc397104941e683c880cacf32024405930f1c264e448dc5527aa4e2032787d07300763c3ab3bc0ed01ce20a296dc80b089e4b6a6b6c80b1b5a36c423893f0a4670c9c1c3542da85a4ae4408522fa45e48cc2978d6d0975568691b95d32bee57e45608a53144a4574acf8a3b149e3ae455e913f2266452c896913d224655f455c9141224255fc5ba9137212a449c8ad9153229e55cc5b8958d22a248ecad08ac8aceb206c8119176ac6740bcb19534ba1ca4d2aa1bd67310520984a1b838aace709541b8838aa777148c9dd5671a3ae227c764509596ea4252b37c32702a957ce409908f19c657cab36c81509b617fc8eb535d901213ec9ae53c190460cbc9e054b3a9662072ab5d1232ad53d3627f91011e9959ae1ae834b1b9959a62de9468a4c3208c1439260accf0c9c1e6566584aa42dab31c5c909fe58ac40495af274220443d395991c663b8ab30c8472cc13f6e27e8fdb1c824e7ab30ccc12a29591e40880971022385481b9646acbf542c18f95a6acbb00f424e80bcacb73c1488656598aca475a6e6c3a91b99595e18b83212c9959569028fbb237534ee0a6814f1a7640dab29c32f029d594693692eaac9f069c8d5564d901a4f5476e564ba1be15bc72085aaac9348147dd917cac8f06949f45589ab123b22763c62d16514f3ea348812a0db40248365469a40a3eecb05534f8f7a42b29e1d3db21f954e67dd91baaaf755ec724527fa4fe3a54a9c8b71170a2e8475993c3269e51a27ebcfd7279e3b1aac2d5851019591676e96211011590e817820523b155b6193956ca69f50cc9a75641a99a04448be563fa06e3f0ab1ec4fd2c2658ee949910cac7315cc23b909eac6f421471793049b9b4f546e6558f904e563c7d64ebd870e0e2469d8ebcac6b00cc7dd932b063e5362b19d4091da558c684b8810ac5f0f4c92a562d9832209caa18f79255d5006995962b22c2500440455a59cb22b047c891331d56294c7c48abd1e5e448471f912d1f2638d4abf8b75226e3a8c51c8a4f2afa2ae48aa914f2ae62dc49338b8b2b1a4f6c8a8942d2b4958aea6684ff22024582b14d3ef22f13ef640484ff08a63ef27bacf751025589eada88269fc73f8c0a656258ae213f484f5623901a46541a991f2ac43043c0938e14ac3f15842f98e7aac3b052c05e561ba99a044484f5619a99a044486f5617807a536ab0ad615017d4f2e94093caa1bf16f486f522da45a182281cd039102141567648e4120a9436627f90d89fc73f8c0ab4e559012199c335874b1c2e43f48bf8d9b1ca958562de814f03b22042b09d4cd029958462708722a2ef45dc40d560f8aee427aa5bd409296d42968528812ac1b203483f8cfb99f60e3418a831f24b9582e2b791baac131ecc2b98e12ac0f45e46e48e12a60720742299302a59b17c49664db59b7e36d2ae6cefb28de5732957c81b2a723acc5bd8b7124ce2e149578ba12915580e4068d2f2c0552a6a548822ab5f1ffcad750cf9ebe0e2c1a290ceab1f209c1e982132b1d581610988129fc320147f0556ba29655aaafac1ed23393b0e77494092391550eaa18ec2aa4b5494761509da13a3b0a746ce8d1d8551ae1c1946a9d4b3aac5298f89157a3cbc8968f932246559c5608f912266452c9068ea31d4a28e4afa942cac030e24b008386abcf490475f8e1d183a579c9b4560386923b72b00c3531ebd57fe18f9348abfb3ca494e55fba52a40dc9328e14a76305540a68cff27613a5e8a18e9717062e7474d55f994a6558aafbca251c9957d69ed9212abdf065c0cc95eeabe738440cb94f69d37490474d51efa3de2072ad9ca47148a5084ad95597ab2e432aaf8d04729ed4ed69da881cabdf53dc708540392da25bca019322abdb347c690948eabd73b2c6a191acabd338441d891e4abcf306c91f90daab732e0470e90a3172e3074adc4fa5a06e3e92af2d2d50299578e7069062abc30f3c8c455df901a47749aa8f16a34f368c8d355dd879e0f44953529980664a62ab0cd4b1e523b4aadcd5b91c8556ae40880972b5551f671d947ca733203c0849398aabf06449f4555d90220d8c7af836b222640dcad38191015e4fa29f5d3eb0c9e3c5a76fc81b0e96)) (q (ReplayFast.packedGroup 6 0x518c63c954323d23e2c01d94b52d5e563c2408ee51562157c2b1862b16524aca8f4c8111c36426ca1288052c6220927c5c10902363e944084dfd9016509426e8dfd02320444404880d08f23e2a6fec8111c36426ca1288052aba2074a66880b104a228c407847b2c6245f4a5a87c90f963af4951905310115096a128810ad53461c2ea90109d8f13fc72f4fbd9e3e46e2722c2bf1c89386e70d83271045386e4088e1b102a082c8c94f8b9016537c4124e1baaba2074a998e1aaabb0ab44124e1b9372202c18f88110ffe201440383151c3634cc195909d19120c9c63c92172a8655749b18aaf225a203c5bd8f791832209495c8acb1f16203452f83572b36041c72c8ac11f2244f4b26881315e24dac89992371c6a574cafb8a2514a63e2455e8f2f224238fc9068fbd1012113c2408a312b4e28e4a5a8a4f0a1255f455c9155229e38f45ba90951d8e567c8ae898709ba3d4c96d4ec79d662bc48a788131c92456c91d914716e25a9ca3d8e611d8e544a7dec81100663c729e9c7a327a53e2e405831f10221ffc4028807062a386c195909d19120c9c63c92172aba203c557881b18324a2c7c58fbd130e28c4b544fbd9016203c40d847b1f7a00cc78e4f8b901e0c7c9bc84ff090252d4676cd332b4e3c746768e90ad5320440968f79104a5aa4409819f29764fa2b54c811257255544dc93632432574c5128a3914aa558c560912d15963e4489e8e4722563ae455e8f2f227238d440584571a66389c5bd936b285e43547c78eb7157648ec8a9914d227638fc71e920d212a3accb54880909fe1204a5a95a7020e29747d38f8b2d4e385ab54cd330066042cad34e1b904a3d7c70a90cf079e557e16d94b0aabb20444028315100e20943ff831f05460aaca5d955d2c8e0b6c1c194b1079e385481b955eac8f435c8678d332c8d557640882e505ba55741c583ed2961426e84d8822aa4754c4a1394daad6f527cb5b4ddf9372202c96195d31d5657e45608ea91f2244f452988230ffe209c7bc880518f23224aa188071832228c9b589871bca377c3a6943324ea50b4b5282930dc2289477090a7147220248ae8a4f2b3e3ae47248abd1d6e3cbc55c913922aa38d489d920b1c7e2dcc5c48eb31ea6202c7508fe526e618b49368b29173e55fca914de1903a17c4ace88a30ffe201c40296bb104a209cb5a8de12a0a206c70d87b10e9a5aa414887d7064e0f341d283a329c243cca3a80bd1bfa509c8f491c0ad53567440396b510361d343ff88272a0a209440e969d29b6585c15594bb2d5200cc81d88091e76384486b863f1e8e098c32d9174ad3b208c40287ff104e209440388a3103a20442f88de11c365a746ef87b114ba0d5c88881111ea646249e3933d0a76503c81c9427260a055aa07c80b1ee2503c73285d5296a4e8c0ab533dac5e3e048e24de18be220946f08de5254214841ab81112312534cb178f81a2e6410ab4ec823100e201445188110be25aecb5a8ac90ffe209ca82898710164daca178a31213a31e464492171832209440e8e1b1bbe38c43d8942d2d3a3d4c7c08af107a646249e2952d23b653cc2f0933c9f0350bc4dc880b26d648dcae98eab2bf2294c7c48ac31f22261cabd9139224238fc5128a39149e55f4754913d1c6a3de47a982ab28064574acf8e4922b62aec8aa914f1c7a2dd484a91371d665a9cab99147165248ec3168229156246149908f81284e12bcae756bba99203bc8ec56a790362deca1994a6ad3b28c44dc92372ba6289451c8a4f2afa3aacafc8a531f122b0c7548f91227a55ec89c8e352a0a3de4412835722225a74088918915e2206c5bd8f5305560f3c89094332416500c71f8b7322ba2e24acf8eb31c92456c55d9155229e38f4a539573228e2ca491d862d15624c84a5296351011386e2f895051016209440e96b92d665adc8c493c72d3a3d4c15583cf10364f7c70d91112639386e40e8e2f0ee218f470a855522d6386cb53826321ad5ae6a4f8ee326b22022b5bce4f0ee23d42abdd2372ba63aac5298f89144a28e4527957d157e3cbc8a08ac91576456c9b1957aad6b09741478f0eab532bc491b95d31d5657e45298f891586289451c8a4f2afa2afc89f913322963aa489a912315724504890957f16ea44dc84a881115964d8c960915d2b515ace1ab8ee510195ac6a64808521ad5abe9ef9112ad5b3c14b55cddb236d5aa6a9882a3284e536ab53d4c901de46142e891d899d733ac40556a590461ecc36d918ead4735e46bf91b8a24b4114862512f90262bcc972912ea1af3ceca09551b85562092675cceb1016546ca894cbf997e435c62d912528813a5e90c95d31d56294c7c48abd1e5e4484abf8a251472293cabe8ab922aa453cab98b71170a39645608f912266452c8968f9322462dd489b90951d664d6c25489a11d2d4d2e7738824a7774eec9a5563186c60d141c64ceb88fa544aa8dc47124c7498c405537da6fa204ab50d6832b3a20941ab82af05563d4cb4193c7209a4624801881d05221ffc3eb87cd104e0f4c40996a1021a386c7088e2b07460f34192881b2a36399467581c51eb206442579630aa373ecca8d56a1879e0d5c1489683250e0f341f9838cad3f209481785fb2a6957d6afa9188ad3b52a440292c51049498e7509262a5b34ccc4cf553585560a8c41390452a6a3842b43c357275d) (ReplayFast.packedGroup 6 0x2024732880d2a66202c4128f532306396c22792ab23294336959880f19ce2034b4d88230b96171440886230c4a39f486692951dae481441295d9073a3b547a993009dab203483b8ed52a1e0552980c80d1022208c8e383571dd24c04413820b2bba432a980c80f232a396ca9991831cca416c4099301101203bca484ce7ad36208c2e585c52566188c312882310223d4c673820b1f193b5e37282931dae206c88494f89f1b03bc1144ce7aa66203c990880b1cfa339c226880900663e32673c8272a66416c4098e7d260220240198f8d81de442a980c80b230a4c047c68ce70e1e5842b4dd2b32d2a203a959c5c910460c9c95956a990162034240844d2d5250a2959c5c92566188c41191d11fe62094b4183ef2d354ace2e482911045436686c880ca5335a5c0a7569b8776203c7a982af01de0ab44059103103a460c96fd4a31f6557fe10595dca45f161491785869d0f20048098826a45300cc0898158ad5b20947dd803d006600eca8193c31012206ca5a844f0c7e32b4a6684fd1dd6400c7a982af054646e46be959d104a203401d881b006600e4b56835720fe54ac8c493c7232a32f48fc806124523a1c0b0965b04c657fc9f7565b8076206c01988090c7e491c8db92931bb6596a9e1cf53104a540c0198809089e4f0c15791b8a78720947dd803b103632b440693c325be00f401995031012113c31f8eeb296a16742ca94cd1afa0d5c8ca82af28ae3f14a64969aad5b00ec40d8033101218fc35296ad25315a6e7db88252222204c15584af1e0a5a6c71590f31c22071466f81930186204414887b327414f0e41196832b394b7e01d881b195a00f401995031012113c31f8eeb296a16742c685090b2a533496f88232d06567296fc80d100a20947dd83571c365a848c493c72222467492f962f205a4ea440992df095e3c1493a5367955e00ec40d880f195a297c0198a312aaa559c5608805101a4f7c4049503296a1424896863f089e2dec01e89b9100e30644518f7926d6582c91b87c90f9643a49f7831f26ce59345298af11f1244d455e913f226638d4ae98a251472293cabe8ab92282448471f920d2afe4f0cab9914f22a6456c724959f22ba4acc4c353c3a12a3accb5393c324cd4ace7a994a0aa4756ec18f95a6ac7b209480285c92b1e202424084ff2c7a386cb2594deac7b2094a13958f101213fc240844d1ede209480285c92c7a548c95984dd09b6137c2708fdb2c96536c156905596522b2c557942f25724dac91b9363130e3a9cafb95f915823e445298a252a6626e48ae959f1476293c75c8abd1e5e44e48a5912d227a448c80285c922fa1e8c72f85792a96322440e8ba720aa5784a1296b514ba3e9c84d8c7910362decabe8e170abe483455c8a3122aa44ec90e957f2ae658b493c86db1d423ef282ac5650ede41542aa52b3ac7a082c1145523ab1e202424094df104958f6ac7880909022094a6494deab1f209480285c90066563ca6480ef1f8e58f2ac7c0331ede2094a98903e9bfb399423d8d1aac7b3dbc9ef8f1d2c7a54ec7d2831f029958f6695963cabc32094962881b195a0d5c9ef95e1029a204441292c5103632b418f9590ac7b34cc7c590ceabc357849ea559182ae04b486795311c3f0b8ca5d80bea13754cc40588111c36401484d85c91f3a5ad440d8cad2b7e40bc22b88251372509463c8e1f278a59cc9ef8f6f1a363994ac88261070e50d418f82892c8d509619394629c3f204470d95331016401484d85c91f3a5ad4adf902f13723be472788092c5650ac78e8c79063e433c12a82611c3e5642ab7c81326d650bcad44e3985560a8c71c4e1f90223994a818f6f1a35564640d88111c36203484d8c191ef24ae46448f6f2aba207422b8cad1a36564440983d3297602fc79d82d919aa020c66c8e1f10124fa48f384ff026e55bc8c35591901a115caa58b2914ba426c4c3881126c64864ae995f72ace2abc5608ea915963e4489e912316f6206c512936b285e56447ae92a122ba294c84e8e172b3e3e2490b943314762af49058a4f1e5e55f489c8ab9229645545b9913b171255fc75996a72ae628c490e509b8b963d2270dd533104a202c70d8e5b280e557440e8457089e3fac404540786ae0d54a034e1b9022386c84d94250ffe2014b5588252c7a0d3c6fe9087102158f6a12880b1022386c84d882523120f4c40988071ede1ffc40296ab1bfa3d4c15682ab103a4e24a5d963d1dda0e3c40683f707e6563c7fe880927ee529427f94c92a46397ab1ec80b28ae0ab440e8f5304c6097417282e31036512c8818ff71f7e46e440484af094e18fc78292472c794e264058807101e3dc48218e6519b2460c8dc8e1129921374b5884af094e38aca6d826304ba384c40d86e124f61f24886558f8556515ca1394bb2b1e532442f938929bd563e81490d69f170b8c1729531284e40f2b55c825068a0f3c1b194b105b60e2aa51c457089e528c40651e984c645dc8db86531b03376c7094dfd9022386c84d9425100a37f4407955d103a533440588a320a620242408e5f22fa52d43e487cb0f463af4add826304ba45dc40d8fbf203222246c08d9b23d23d043298e131e3e5aac8dc51e9901a202c412862729bd37f64088e1b2136509440288071bfa557440e94cd1372202c7bc8c19191220943ff81190222046c0848809101a))) (q (q (ReplayFast.packedGroup 6 0x448c7248eb71572455489d957f16ea44dc84a8291101a2974b54921d101255cc01990171fee2dc4866930701da039cac692671c6e2e9c74c825b25ee0e3ab0acc5b0522203c4058e9b101a5854b5495251dea202274dd45d029e20740aa95031c775334a5a5615955e28c495c95551372261c9b192192ba6289451c8a552ac62b047c8915d2b3e434c75c8abd1e5e44e48a5912d227a448c7248eb71572455489d957f16ea44dc84a880d14ba5aa490e88092ae600cc80b8b7102a20304983958d002a3a4c71b5659a28e203c2de94bb102143668a3880f0b7a20442e388230522322486c94c92cb252ec05f5659a5662ca44119533101626e48a38aaf101e171c2de8811159628c4ace83950726204cb4682ad103a5964404844f09023e5460c90d92992188430d9615174e4ae4aaa898726c64864ae98a2514722954ab18ac11f222bc4899914b26d64574acf90d31d722af479791212afe42547248eb7157245548a7957316e2456c91d91511c762e1c5d091591d36183426f84db0522481463d94b5299a14247e883272026424493088271d1a4ad490b9215210e0554a33955703b238449a28acb10224ae4aaa93632432574c5128a3914aa558c5608f912266452c8ae959f21a63ae455e8f2f224255fc84a8e491d6e2ae48aa914f2ae62dc48ad923b22a238ec5c38ba122b251f45ce91571c3a307401d8b7b18f6208c66c8cd71d22450c920941921b6306ca20903502924fa2a20c8271d1a4ad490b944124293f464058809089e00f440784810076206c31f8eeb296a13fc406850909fa533463d8823181630347bc93072886209c7468e250e1249ec38b92b5242e0c9c1ab91b91d2a424484393ef02aa12ac62d8e3302763f4472a906b22ea177c6af8e209d372bc495c898726c64864ae98a251472204c9b5915d2b3e434c7248eb7157245548a7957322b648ec8a8947d2aaa295475c8abd1e5e4484abf8b711c762e1c5ce94c92ac62b047c89133229644b489e912316ea44dc84a82912b1a302c9838097017e3a6c01d8b7aac2b451c4079533101612042e388230522297c27f8327296a585484850d9855a2074a99880b2cb220242279147101e12047ca8c19174e4acc5948af10b7a2b2c5578a3110224ae4aaa89b90b8e261c9b192192ba6289451c8a5510264dac8ae959f21a63ae455e8f2f224255fc411959d07265a347248eb7157245548a7957316e2558c5608f912266452c896913d22462dd489b9095072a4814a528fd50e12510c86c911b0c3a499cac68b9322a21a3491d915b14be50a427f85d50aa95a36a17968d1019446e40984ab094620245948aaf2aaa4864ae98a2514722954ab18ac11f222bc4899914b225a44f4891936b22ba567c8698eb9157a3cbc890957f16ea44dc84a8e491d6e2ae48aa914f2ae62dc4933958d17262e448a8867d2476456c7c78a5f1d22446ca14840b0b9e3f048eb50d9855a2074b2c880921b24aaca8954439ef2510c41352aba1b2208cace8393228e203c2de881118f60c9c80990911d0e4aac6e650d9a28e203ca99880b0902208cace83930b7a204463d880d21b213fc1938c5b296a404ca92963eaa27204ca99880b055a20748a3880f2cb220242408fd5089e544c411959d072648142de881118f64acc19390132122373477494092a4a475c62d878b0f2e41ac8e785d91b7a37148bf90c32c255966b2c8823228e203c2e385bd10220a4415190b0a557316ca9250cd97262e44aab824b048e59dc81e5659904656741ca9147101e171c2de88110522405c98382ad174e2074a638393064e404c84892611c223bd4aab965920be2032b2cc813104650248a3880f064e4acc59485bd15962abc518881125725554a9989b90b8e261c9b192192ba6289451c8a552ac62b047c88af12266452c896913d2246202c9b5915d2b3e434c75c8abd1e5e4484abf8b75226e31eca178e491d6e2ae48aa914f2ae6596462d952524ce3064a7d8e652ad959669598e872cb13bd6019953b2b4d405e04b9016ad53203c27f96a8a98f208c18b83a921215a36411968d1c02566ca639090a4ff1f9c7ad4e9b95e24ae44c393632432574c5128a3910264dac8ae959f21a655f455c9155229e55cc724915b24764544a3e955514aa3ae455e8f2f224255fc5b8956315823e44899914b225a44f48918b75226e425475982912b1a3a6c606930722860b0c858936d2689451eb4a88229c6b15941c34ce79c36209a98cd02f012243cc92c9318ad3720941eb834523114ace95995331372202c558880f0c46187cb4d88230b8a172c4088ce71c6a3d4c8a34fdf901639940458fdea28f203c0779417102654cc4058825055a0a8c40e94db266a00cc8c1918510123994257937f1c56420271fc085210138d6565881114620444406931f257e4ae4aaa898726c64864ae98a2514722954ab18ac1225a3e4489e811114ba3e2455e8f2f227238d44128c89299a203408c8809089a461c0778c1918f2316cb5a94171e5a206c5bd881315e24b044138e8d26d650bc28d91211c7a485c8ae8e3f2b3e4834724915b2476451c93f4ce7ad36208c2e28811256654cc405880f0c46183c30f862519ce53340888119101a202422691871ea6202c8c18fe509063bd440980ef282d3bd62ef8ef501de3cb2673d2b30c46339c866880f0116) (ReplayFast.packedGroup 6 0x207431f966f2d36533427d854127fa3bac7a98e07903a18fc405844d09b6189c308855f237246d46b48ddb1afa381c6d18f05252635bab37d299101e4cac404966b0aca5324b418efb103a18fc1e68ee92a66202c26e96b52cf6189c3088e6508e61324b37965d1ee2046cae68d431cd2444c78691cf1a924c3c7828dc52c5157361c4838d04c64f147834efb879a203c77d95cd28de501477e8d431c2a3474b45569bad060f34995881d296a3efca77814f29c2046c0848d472d36385294cc5652a66202c26e861b299258ac88192992d06538c1e693bf280220749e68824a77f440c77895cd277e02f294cd5331016532488185652c5659ec26e966b104e186c308954b299645f41e687c1104a4f3440e8cad29de053c05f9435253233a46a38ef31966348412a88112a5a3a141c683b71f9633fc90f922106f253c40a0567baa66202c30d94c910460c9c1489459240a59ec407962b23df440c8be566b903600ec2b2832b2cd6097475e5639ac72203a66acdd91e3159ae925881aa2ff208cb419692acdf203c084919f19e259baa67c80f264204647b8544f903a1daca275017a0120f4c84b8813097e592ab53caf1229e55cc5b8958d22a248ec8ad8e49148a3acc1c393491c5e0c74b5356158b92451a930c49f101611e436e86e327e134a66ac844d1a5138068e08d612549356672d844d232941c68388d5923415086a108e01101943564c3936321a9404e5588fbb155d5a364d092f1133d50e6407808528714c9e37093269d0f0c5472b56759e0a59d2b4cc81b094e12bc7829675261e5a6286cc80f011600cc08c910b1cf94c96407808b0232031c0e48e7cab5720444078d11010a56ac0c994db028a39f2b53d6a71cc14c3640484fb261938de407808b00660464885919ea28f451c412533188724cc2ad1d2192ba6289451c8a4f21a64b94acf95a310255706890913b15e2455497295c0ab172dcc5b58b892b153a5e0178137029d4d6eaaa92192ba6289451c8a552ac62b047c88a4f1d722af47979139229655f455c9155227655fc84a8b71298e2e848ac912d227a448c9068eb326b63a5c4cf8e37228651f45ce9324aaf3208c1939578a98f2e1c5c293f516d556c640880972b615a4eb498822a28f208cace8395072648148a3880f0b8e16f4408953310160a44a6390d91d0e5a34809909124c2585430d860b202e533c0a6814f299a04b40e581d9206e03041ec8e6522fe59ac40683450aca4f341c68eff103a39a47ea906b203e178c8f3566b9cca0f6476d966b26fa07fc2ee85db19aa41ac7ea8e111cd247baa67c80f10220e4c80b80331012533c0aa922f09fe5aa2917c80f2a0652d4156881ca99f203ca819205102253340a294cf29763d5280bc1d102aa053ca669503296a0ab440e5615a28e203c2e385bd1022208cace968d24c20e541489615202e0a8c7085615ac2a451c40788232b3a5a3480988270b8e16f4408926121223a1c86c94c705220e541c992b3245e4bdc76d93d507b250a484781ff0bee475ca6492991a4e05140568f54a853451c40785bd10225a3440494292a66202c240909103a2053ca5a82ad10394bde8a3880f256616f440885c710465a348488e870522203497b902f03aa475ca649427017d4bde8a3880f0b7a2044b0a92f729763d5297bd147101e54cc405880909025674902942922fe4364406844d230e175cb0a85c70b7a2044411968d24c2424414883950726076481b92f707b2439405f91e72992407c808522f901250a48a3880f2a66202c240961510465674b469013104e171c2de881124c2424474390d905220e541c992b3245e43340e8903707b24bdc05f94c923ae17dc9be880d089a596297bd147101e2024a14953310161204a5a82ad10394336b468154a45f451c40785bd29762042a14d147101e208cace968d21b216f440894c70726533427f81552d53203409690831db958568a3880f10465674b4685bd1022498486c839503420a8c708568d864e208a743c823064e187431090d9228e203c2de88110b8e208cace94c705220e541c9920525662ca45578a3125725554a9989b9130e4d8c90c95d3144a28e452a9563158244b45658f91227a448c4058c7b202642449308e87104e511c62d880322ba322460c959f21a63ae455e8f2f2272452cb468af3224255fc5ba9095226e585474d880d14ba56cc7a6957d1c922ae48ad91552476453c8a8957316e25aa44068811101e202c70a8ef51c4e067c4048481089a4e34a1490111c0a461c6e88d7f1d16359c80f8171245d5aa64068c89072a203c40595252b1a510c24394deac2b4ae4aaa89b9130e4d8c90c95d3144a28e452a956315823e44405944722ba567c8698eb9157a3cbc89c914b225a44f48918af3224255fc5ba9137212a072c0e8903707b254949be880d14ba56ccabe8e491572456c8aa923b229e4544ab98b712b1a4c1ca219017090e202422684ff2cb340448c3901f21ca479ab46d147101e208cace9013104e200c60c8c891d0e316ca99880b072a171c2de881124c2511c30e8621298e0e4c9028a31159631ec9598b292d1a5964b0a812d026604dc81b952d2a4a5aa4a2e905f103a20247a994a4ad532abc95c95551372261c9b192192ba6289451c8a552ac62b047c8915d2b3e434c75c8abd1e5e44e48a5912d227a)) (q (ReplayFast.packedGroup 6 0x4a943d591c11c020ab485d8ee31bee473c77b8f53237142ee40e90311ea641d277dc61b2a66202cb1c966b0c4e209c27f8809006653348da832709ba532477d90bb052638cc93c8ee2ac7346d483b95331016209c30d94c92c72203c95a8f13220645f295ad639101e15948da832b063e0c9cb3d86292a66202c26e898709b626e460c966b1d1a209c594861b0c4e316c2af85630f4252f495a8e95104a4d54149946d24f21eac969881115960ab45bd8aaf14620a241429447246e574c75595f9158244b47c8913d2246294c95c8a2514724d8c8ae912b1d722af4797913922964834acf8e491d6e2ae48aa913b2afe203c3d19443104a20745d38cad255e55cc8a6921d247629747c7835719da5514171904aa6ab186c3089533101658e4407967b104a46d419384dd2cd6209c31394c9055a207422b8cad26aa1eac77d8810a6ab203c3d190772992472436d880f1016440c84f8f5323725a8c7098e379bae377478c5639ac720ab44124ded855a2092b1cc6292a66202c26e94c92c7237b494b91b5064e59ec26d966b104e186c313856518b6157c2b1881d1c6e4d54a3687ab104a2044a6d814b28a54d56412881d2a662ca4370880b0db65a34a648ee110121134413831f256a3904558920506562dec63c8987137230647468a311912485c74a9355278a151429a876b14ba291ca168f530556500ca2193b715e62bc475091b9231239940f78ecc9c6f0a8c4125297904e46d4b3d95331016137430d862729920a4ca368ee90f562094151881105123ceca6d916703264a5a6f6d6391c8248148da832b20ee59eca99880b09ba59ac413861b0c4e53246f5879f1bda20949aa829328da1ea43d588111c6e0ab4404844d09ba136ca64855f103a5744a6d8e2d261e384c80c945f081a1a848d38d6eaba32074404844d09b600f4a5a90c3230213246d19472a6ab3904902880b29920ab440e93552ba252d47328f70aba30ab47708809286a098c7a98f06a6ab3b8440482ad029650d41318f531e0d58e68da90772cf654cc40584dd2cd6209c30d94c91e263b84404963926aa1dc441282ad103958e6a99880b09ba532441391b52cf659ac19395af10222094b1c814b0546536ab1cd4c92cd654cc40584dd2cf6209c8da90770c363c4c19386271ff256bc40893a10f4e3b84404844d261a0ab4a29881ca61b3b84a6d90bb017a38b47198e651e0a4c3470b54539dc2202465694b51cca38ec7b851b5acf654cc405966b104e186c31391b505220a4c1448285051e49e4a29880f26562024b1c881d0c7e5744ad793a11e26209440887a90e9e3d94912814d016e52d4ae29080a44b514c407966b2a6659ec8da8291265657444128289051e186c4138627052649e4b1c8809103a18fcad788111e261d3c7b2880b27421ea4a4184dd2992489415194daa44b02c4a5a81451f363f342419173274d3d9640488270aca5334a4f84fb02aa38cc09681390266421ca96839b1c6a0e347b282551f964892ae8d453236a4814ae894cd029a02dc7b855d1aa66202cb3591b50526514c407932b2c722094404881d0c7e113426d85650abe158cae88de90ee23d4cae68f0728e6098c35093ef1dda0d148ee90ed1ad600f4861882b1abe4602ae8cf532a66202cb3591b528a6203c99596391012207431f844d0aca57448c0803d029a0b8c75e55d18aca59aca99880b2c72514c407932b1012186c308967b236a0a4414988252b9a207431f844d104e189c93c828f09b6157c2b18e072ba2385c88786a1236e368c6d291a50f76473aae8d32b1012573440e863f089a38cc3b5924721da51cc13194b51c1e3bb4ae856398aca4f3441254538aca514c40e93cd1049514eb3591b52a66202c2b28cad029a0b8c75e529985c638d28dad533101653248da91032cd654cc40591b50aca20949e6881d195a115cb3d928b0c36184494c84dd0c4e53242af856328a6202427f863f203241c4b1c8811297602fab1cd3cd103a18fc26d88272b5e1eac72096392c4a43749e2835723ba358c6d0882b1c1a1a8470b916b24f21c0c78250dda79a207431f882727de0e347e58f0d1e0a516c86e5453acd654cc40591b50aca20949e6881d195a59ec945929918f23a346449453242d4b6696c89a0a8a74cac5578565104a4f345d3881d0c3618a4a99880b2cf613744c389b918322ca4a648a3118b6514c0a7814d017a417c8be8ce9023e006400a8083011a29743d18ecf257a3a4c9838e951d3a574c77d88111592437c8538af31c8e569277dc0bf297620928dad4c9101e46d4732953310161374061932b10124a64b3d966b104e186c3138611104a38ec15182ab29ae45cc8fa4e3b9cca48141ce95af274220443d495c5268946d6407932b10124a64b3d953310161374b3588270c36189ca648565236a4814ad793a110221e9c41293cd0736207471d8e33293e576ca5a94da9c7740dc8438e3b029d381e7e58781221d46d640785651ea646d49e68824a36b5324a99880b09ba1594b5a932b101259ac40e95cd236a52d4a1a90ed0702353c8c451b5a6562024b35881d0c7e54cc405844d237259ec26d8827299a13ec2a0814d1e0e46d401e86a11bb63bac703945f1b461ea478290c31c261eec9935299acf654cc40584dd2cd653242b296b52532203c995968310120f342268ee91df6) (q (ReplayFast.packedGroup 6 0x4f9ca9f557ba36a1594ac8825d15922044a64861b2cf618a4a99880b1bda34ec37086db2d1a184441282ad103a2e9cb3182a3191213744c384db13722ca4518855f0ac655ec8ae82ab28054056b159014a69f1b6c4058f051eb25a8c8dc91bb1af64d3a9f3c8112516202c22b867f27ce3cfc6f385710a16508c3de91c0aaf72abc37086db2d1a48dcae98eab1d4628e452a9563158244b47c8913d22462dec9458f7918323ddc62d85410a8a14d43b5938714ba291ca16926d2af6293cacf91392afa39248a58ab922b648348aa923b22764874abf9573212a2dc49c18b9f22b2405463c962d242e480c64590a31c86519c8a88af30ade3a843f385eea02b0a4c3e991eeab2346d4a998ded1a76202ca648293104a0ab440e8cad09ba50d279fc8110cfe376c9f38e1723721ec428893a10b1e470269dd4c9236a54cc40584dd2d6a206a6f6d4c9236a1594a99880b09ba598c6f696b5103634ec83b8f3f04c6096c40e910d070a189c30d946d1dd259ec9af831f104a3dbca6d8d1b207e203c732880909fe5644b1e909f028e204c2d8821320293cfe313861b1a7651b477491b52cf64d7ca408565063e18a4a99880b1bda137426d96632992158c41290cf1c4e34cc09695991012113479f8e4109fe1204aae909f0b6239cc82a96049e7f37b4b3185651a760c7c41290cf025a203c79f819129764fa269dcded2cc6159469d880f215244641c48d4906d6444c843834f104942a641291b504b6098c6f68d3b101e4caca64953310161374b3196b509b642a4a35803d1ea64ece404881b103a18fc2268f07276646da69dd4c9236a54cc40584dd2d6a206c69d825b103a20946568e1e9a7753248da85652a66202c26e96b5103644641c48d491a7632b440e8355104937b66f68824a6bb024404280b7282537b64088ded1e7d42a68da95331016207422b94c90aca1374b5a881b09b659ec2af856326560e3440493c506ae18fcae690a909924d74969803d086e053481894cd252658e480c52d3a2f2368e6d18eea9e7f203cb31856505463cfc14282e31e7637940ce90cf1c170c7c1a791189bcb203c879919f219e042473e519f901e0e6c08d919e9e7f46d4156881d1dce3d4ca6485652a66202c26e9663101e5ad440d84db1dc2202431f8f3f2d12098c78391b7278a15049d9803d2cba51ac732838d203241dcb1ccda322ed4ece2a0881b101218fc8bc8da327655a2615582a3101e1374a6490d72d62433c061839b02365a2279fd1b5055a2074a64953310161374b31880f2d6a206c77088090c7e0aac1518ee71ea659ec71381091e7e58ec131937521ad58ee40e92472c753cfe40e94c9236a54cc40584dd2d6a206c31f861b0c4e50d4a778263272e3c1c9238f3e9bdb46d4a99880b09ba53246f696b5103537b68da953310161374a6496b5102237b4557912d146218a4a9989b91016137496195d31d562b24b3d8b290c36189ca648b7b055a509c15182ab103a2e9c9459639240a3794a168a2514722954ab18ac11f2244f48918e0b272e4b4c70b8a4f1c4e15c475c8abd1e5e44e48a5920d253242fc771909ea17f53248da96630aca18a4a99880b09ba382c63c8c892806261c26d89b92cf62ca430d86111462157c2b18e65097e26848ae959f1c923adc55c9155227655fc7b194d72c5a55cc8a7921d15e2444452e5299acc6159417190cf063e0d3c94c4e0b85224b3cb334de5a36a59ec40896390f463224156881d25160a8c1559403174e509c7738f5316f637b4557912d146218a4a9989b91016137496195d31d562b244c384db2cc61594594861b0c4e18442af85631bca38cc3b592d320ea294cafc8e0f2062382c33f867b0d0a2b0485f90c71f22289489e8a392246293c9058eb9157a3cbc89c914b1c0247747c383570f6612449ef946d2396144c9ea81529c031e8c56488111462150cb15858b14ba31e48e2957d25b22ae48ae91552b3e44ec90e957f2ae658b43d58e00ac7359ec156881d25163b9c7a98ded2a66202cb3185650c36189ca4092e72c622024b1c94230ed641d4707867f261a58ac79087b324d63d648dd530daa66202c97388090c4e186ca40905f23b949ae40e85730b1249ec78f926aac7300cc30d86271c624e5ca9d94ee9bdb54cc40596630aca186c3138e41290258c499593cd101220749e190ed1ea657328dac4e12a66202a9bbc825069e4ddab17cf392c5e204c78887a11e2d598eb3184e12a66202ab35cda3236d4a5e27f8ee3101238ccacc5663acc6203c94b86270c36209cb35967b236a41dc1938efb1bda598c40796390a8214fc18f83152a66202c26e861129923b844048825055a4c3485d91c90dc2335285dc811101e533477487a7293e38cc81b8e152b4e42ec9cc530d8c4e186c413966b2a66202c26e967b236a0c9cb1c94cd2cc6203c6f6881120ee532477088090a0a0c7c412853f062a481488393a11dd21e9ca4f930d1c66052470a95fb217706440568fcc9df71ea436d91c89bdb598c407953310161374a6491b5064e59acb3d88272c724a5c77090770c36189c3d591c90db61b842a0853f0c2237b44128cd59012207431f880b104e3d4c1558f0720ea098c33482ef2cf249cc66a5663ac72150429f967b2a66202c26d966b104e186c31386110abe158cb31858b0b321e8c4128efb1022) (ReplayFast.packedGroup 6 0x182c14996630aca45ec40d86db0dc23c3479194cd0232052cb4488091cca4c3c23980c11c5a498c8b38813073a4342791cde5228e585440785c5102222541498f230066022c77080c1221239f2791cde5228e1594b3196152a6645ec40d86e110161b6c22b88250b8a20444048f2329bd3c36407953322f6206c37086db1016115c99593cd101218fc786803d1aee3c8ca7693911fa93c8ea99880b101e39942398e7d24c63c8a6bbc8090c7e1b6c4058457299a046c08496891aee4c3c78f91852b9a3d7c71b4f0d90121b6c405814d029e533408d810902725a247d2952d261e58c41c683691e1945ee01d832b22f537968da8de4a2f7097475e4dedac625134a9d4de590363794372917f1036379437288230526203cb158ded283e532c412917b055e202a8bdc0ef220537b640d8de50dca208c2b2880f2c560c9c36b8ded0526598ca99917b10124fe408f810b244620444128ff323a255b47328fcea4471b94a99880b101e208c19386d7270e488c4138fad1f322092911c8032b69551e36d880f1e0a3d64aa3517b9016203c240917aa3ab1ffcada4de5903637b414996631bca39948ea880f22fe20949118e3b1c5a36e441387ff23ea572c8b9904701de030c15594d69b73598c40d8de523aa203c8bf8825244638ec36d8db91cca3a14a998f992aba202c404844d1b662074931881307a6462271dc6db2a66202c732930f1d0a2022860d55d1039488e412881b23aa203c8bf86db2a66202c6f28db91cca37b41499663240a5a0c1ce839b244620249878e2d21824e8471d9295104d38eeb41920527423ba41ce8e3b2b5e03bca80948923c14a5677485652cc654cc7cc8e2d10161134407917f27be4a5440895af0f62587473e91731d064d844098dcf0a6614dc29a95de9d073a0c70a561d8aca0424b578e839c163d7c1e794aea1831594b31881b104a4754a99880f22fe1b6c6f2880b052637b4732922310124c3c7cc8e2d089a5a0c63c839b073a36e43e2862b0c261ffc6448b29104e550c94a90c11cfa0424b578e832c3a58c294ad2951d064d12860c80f22e6598ca998e2d2806510c4dc8ab11832261c518855f0ac62b24856932301863a0c6999361261257246e7853714b93a0e1728e0aa647337c9915223901e5a0c902917f0066543408c80c11cfa055c8848cf1102256bc41382e51c153a1640781191ee147566f28db91bda0a4c8ea88232d2658ac9029683237a2094ad6c8230aca5a4cb418aaf225a0c9c7f98e652b5a31ec60c8b7b130e28c462d8393072a4f34a218ba72a66202c4dc91030902540c07780ed01ce202406094ef1f863af4594905f2ada34840858d4704aa29744088ac9288e54b470a8fad258615bc853838d284235441b38e852ba62bcc8ae8e5917223a641db8eab1f263a8c5608ead2446294c8918a391f22322474191332a4a2d8c8a5920b21814756a9988251dce3d4c6f29663103620948ea8d791e0a46146ed9681055a41d2b40cde51cca206c36d882523aa35e478285650526202c88195031b723a8464485630abe375c6068af3146226e4b4680ef165237b40608e2d0b222abc4c385450a6a297452396810fae1ffc63c9543246e574c60c8b7b10360aac15694bb280620745d38811159245749458ea4ad030a4c6f68de51cca202ca8180c1220603bc2b29663103620948ea8d791e0a3e642c791e105ca52ecb4088110b5a4e828eac6db1b7239946f682932cc615947a982af284e3b9c15582a3055a4e346ba9185101602f40609167103a20247828ea125e237746ed82e510224a2c7cc90751d7a0e2c3b5831f25c2389c0858e1702ae1ec497c93a319e240bc92f91e69b9f202c4098ea1230a373c8ea4f9990164f14a038355103a1c0c96b4de59036598c69d86db1bca54cc7cc853f1ea6460a7ccd09f22c63b9c412517b9016203c27f844d22c6427a6f2d5331036379429f96631ea6460a952d2a5104d379669d8ded0526598c2b2953310165a24019932b1dc2022c08c80c1062a0c7c0778de51cb6115c226917b103a3e641198e1528fe209c3ff91e10bf6204415091669bcb54ccb318f5323055a26404880b089a40648c190111afa3744782567b901e58ac8be4d3b9a76208a6f6c49b1bda206c37588231a775a4cb4194cb2c56203a6f6c56504ba00ec1958ebca36b159412e832b00763af2679c5cb228d53b6405845729d9339e3ff8ce69f333e6467981569c17159470590ce9d7b3af40a65663a9921594b3191b52a66202c6f68293104a0a8c69d880f2cf6098c17782ab2d120b1c822819d1bc959ee6f691b52cf65324a99880b09ba34ec40796b5103622ac1498825055a207477088090c7e115c26d8ef12cba45d4b358541260642ac2648da2acd737b48da967b299254cc40584dd1a76203cb5a881b11560a4c41282ad103a3b84404863f1de259748ba80bd08ae136ca5a9181099259aa778c81d101218fc40584571cca3d4c8b591b9236e15046ed90191afa3c1269dd4c90c3646d46f68293104a0ab440e9663054654cc40584dd1a76390477096ad1f7650d405e8ef11012536c87384ff1022405c8c44d3ba99237b41498825055a2074a99880b09ba34ec6569015297602fa80ad4c90c3659eca99880b1bda40543088825055a207469d84db0c4e157c2b195912af63d4c4058457269e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20745d38457251657545128a3914aa558c5609541240a1ee42cc858f1ea60aac8c290a723ba563c56490ad23823e446b08d83227a392c95d91232416483cab28a4f148e4eec52255659d722af4797913922962dcc5c48b9f22b2559460e8e1d22ae2e6c5c28b6f2afe448489d8af122aa444455c8a5d2af9477615182ab103a115c40d8a31278a0d141ab83ed2a5a477496b8ef514ba4eec7158ac92b92384480f85e12c9d550640e8457101e11d493a96a528463d6478f876b2a81414e41295331016598ca6f4e4b901611d45b28b63283619447258f58ab9b1594b448825279a20743ff88272c6252044079533101618748bd942b103632b475e814d029e5734240880920a654ec85c88111c62351cb1791a905be0b8488155cd904a54cc405966329bd5206a99880b2cc62094a408e6529bd52062b2968922fe2094a4093cd103a45ec40d932b101218fc3ff88272c6254cc40586130c3a3794b318f5305560a8cae6938d25ba0dac876911302aa39f46c2917319e238d49f78e1505c60b94886945b1c5e4d143e193a2a9035a242b2882522f6206ca99880b0c2618746f29077063e5204131825b103a443486094d905c60b946ae910301924a6c24b8499297620248748811023218f40ab8e7d2a0e575aa6cd53310162094b3194dea18354cc40588252cc63994a6f5481ad1215948bf87ff104e3de4412917b16f6206ca99880b2cc6520473294dea903159431595331016201c3ff8827063e20947059481159234cc984810919120c9c63c954313722ca43098a310abe158c860815719e239f47dd94d8a18355540848c19006643045588e7d225a45cc67b8cf5032e3a44522881315e23a7452995f926d63e4cae98ac120ce448c5128f912b3e28e489990d31c92452c75c8eb7241a2af455c8f2f22aa44848a7957f2ae642545b894c72b1a562c8a88b6516c648ec328865d22b63f24aad8a5ca903042469981912b4e4d7473e90c1995a43029aec0b326b95a26b44953310155a26b319689101e5204404848129be2092a40c82500665204a77810b2d12203c2b2962b1f860a4419396152cc63e2c1a2952d2b32351c40896671bda3f3c8f080ef220546d6b159615236a0a44b498d3b2aa6121c23d95ac9f17203c14896152cc63e2c8f080ef2206537a7c5c03329de042c2b28327023e3eb44138ebd101e17ec7c58810a90300ccb44880f0aca520475e88251b5220447c5c2a31f1536a62b2917b1036208c0198ebd04b62074945882508ae05340a7942b2c2a3794b318ded23c236a4674838d2172209c85a87a325c133a6077814d029e33a441193c51f0a204c1148205104e4b5c85a4da9acc658542b28033029e053441188251bda379408f8da90f663c84970834529d6163ca6f52e18aca00cc0a7814d1d7a096c40e88251bda45ec40d928b023e541c6749615071a42e4785836925c20a8c7c588271baa4f926f6d02f0bf6497c6f68826a9035a2440796151bca209441194810f4251b4774832b10360c7c18a96632982207422b8e852d5620449cb87b3295e38547138e170ed64b5e7a982af25ae36eaa57c827104a34cc1b183cf295e382ab55c8270aca5aacacc4e8590465a2440796151bca51b483b94c1103a115c41294810f460cac40d96631df61eac4089599068a54cca4e881307b25512a60c2ad10495a26b44932b29823a1483b8de52cc658544128ff90b3e537a742c0330232055c99590772982022c6f28e8529024cb46798e7d1022442c0e4885f01813a1604592051d095a26404968921a235dc41294751ea615948bd881b086e0c7c18a832720ee54cc40e844d1bca598c2af856326423f948c18483204645dc13186a125d23f249bf881329fe20449b09201031e54b49a4904b073a3b12811d6632a663f94990856522f6206c21d803d064e41dc40e863f089a45fc3329023236e376c9bf8dc91aba4e62a3ac56522fe45ecb4490d11aee41dc19388252a66202440d881d0c7e11346f296630abe158c874947504c61a848118f5326423f946ba918309064e646e48e1325d2376c6af90750a8246029ccc565063e0c5419390771bca51b48e385c50c1648144089399219e54b48318e6907154c3e38188091e3e4c3cb4250239ea654cc2268de52cc6157c2b193211fca460c6ee930f29fe37248118811238e204c90292009aef4344a9988090aca45ec40d881d22fe3794b31855f0ac635dc9fc9391276620942b28389196a0e1c01e8e652a66202431f844d1bca598c7768f99069e4c3c6c294cd021246048ee90cf1cd2366441387a91e12358c3a790c31b8a42642ff91ce9e13209c70b8f092bc536160aa8e7d1a8a33c4a9653b3901254cc6bb9391007a15942b1855f2cc637948bf917b103a4fe423984791cca206c31f844d04c620947a982e305460b94a2d82ab1fca46dcb2d93b3293e4d146ed8d85230220449878d9b1b2a1714a28539188f239942b28ebd1abb0b8c17280bca7f311cc241881b0c7e1d349fc8ebd04c635748bb86530c9e4e429fcc4730906443486186a10ca619649c8cf1f1c264ba47f24d77aa66598c404844d1ea6460a868c8092cc61204a6f8824ad130ab44124f23a40a5a0c7904f0d8212064473e548d8b8a52326f2cde5103a0ab44124de59bca5854a99880b08ae451c4518825101e171440887c7112a) (ReplayFast.packedGroup 6 0x26e415182ab2806261c90c95d3174e3de46448c190ffe42746ae90d7286a0e2c7128d0f05260a441b1836b288e338463c911327aa3a8c90b880f155e2974ac28de31c9a12049c69165225a559ca1691a10c5a28c4560959f1b322ca451c90d3226a385c52a8eb92afa448ca198abd1572482c89f9141226644848a5957f2b0655cc8a7915522a62b248ad8d1b26da43526aecfa9299a202c40e844f1ea6098c17182db1aba46dc96780bf1cca334c8d491672372468470883631022376c6be8e2b2d5e4b9c70987a3101d3ea60198fa9003235741c5501f904a0ab440e82af10160a8c15588050ffe2024019901f2bde588ca6681190216044c7d4811f29462034b448ee51c0a0e2c87182e305b6204c9679570ac4757bc80f88090066209440382a3055620143ff96231ada4f7404593b91cfa3eec0e253dd904a204c9ee8b2907a62bccb5a880900660ab45d3881d055e26e440582a305563d4c6448c19101e2abc7cb8f3b0106031c9dc927d19ba46ac73c911d02f229729eec20504513e5e41282a305564b3c8059435058e46a41c1814ca23b202481f8ac9225a3e4c891881b2516500c4c392192ba62dec7bc909d05260a141488f3b288e31e47128083287e550c90b80c7223a3ab466e8e4d14763e5cab38a5527ba2b047c491651f222af48998f2f2296448490692132afe4f6cac1942d2ae6486c75a4d6d904a588c77396892bde407c40482ad103a35b4950938f21c700cc4038825054640fc40885f11dce5ad440d82ad103a0abc40588a3101e438c945856f1cca440c0638f3b013242b46fd87b928454e3e4128ee72d1200cc151903f10220ab415582af01164e3a6b6c8252c463b9cb44901f101200cc15195ef207e204415682ab055e35b4045938fa77237847dd8e7cac4757bc80f88090066201c41282a3100a1ffc40683572ce6588c4098d6d01163b846ae80c71e763fac1c58093012a013c9c75623901a20941ab93df00660a8c15583d32222588c8ce8edd009605840ae831f1ee648a417182db259e3fdc8058ecb013a32cca1b4d6d900a209415182af1016407caf78357101e35b44048033207e2044451946921c64444a984d6dace620240198e65220635b46ae80c71e76012c027838b01260254a3b50e3904a0a8c81f8811101e15bc2f882af10160aac7a988a32372582c25384af0f721e8c7098e2b21c6409c7085531901200cc41282a3207e203c40982af1016396ca988d6d901200cc7329103018e39e466e8f3aaa632044407856f0be200cc451960b0f721e8482f81572382533e18f9506abdf407c4048825055a2074157880b100a228c3ff95ef299e204ca98880d06ae35b44078fb328ad35b64068357055e202c26e8f531ada57bc156881d0546022c7f58fb31f8a43d4675945708fa12bc7158e7d210245cc40885f120b154c641282af101613747a98d6d055a207445196891dce537ca988ceb1cca11f44078e7d1b5e4b348b986191e5a4162af7c1190226203ca98880ca99f2094156881d055e202ca67880d06ae44449ef8edd1f660e6ca2b880ea99f0f4c157880b09ba0a8c1558f532d12537ca9896431cca203ca678e7d073657ba80fc80900663d4c41288a30ffe532407780ed01ce0b74172901f016a422cb448ee72a624764407902f023239f4966881307a6533c0cb91ad1d530e6c7af52cd904a0ab440e82a3055e4b346759309902238ac840508b904a20144068eed02260d5cb39831f07163d7c0ab8cef2116012c8cc501f900e03bc59482e5101200cc41282a30556500c15789b910163de46448c19100a228c3ff89872432574c80f880d14be3bb40898357258a4f7c193831f07162dec63c8f5f06c6550c9bc959b2c9a4c247238e5910262bc4afb8a252b3e3aa49b58a531476449c7c48a4f1d6e2b0c55f9135227e448c899914b241a3df4a918ac89efb396490c95d32bee294c7c48ac3144a391cacf8a3b149e449c75b8abf227e44cc8a5915b15764504890957f212a45548a7957316e256348a88a311ef9407e16e885f2992202401982af10160a8c1558f532d123b9ca6f96bb230a399481780c122ce20442f8925f102646b4af6901f06e20dcc7d48e112042337c66e967723ce32f473c54f38546402a8bfd111104a0f4cb4491891ea64f141aa917f100a0abc773880b1c9e476c98f917b103641d470796b91c6254b40cb94f32086022ca6853d7a7be4f5aa6fc8252a66537c4054de5a99a42f2a40d2052d0659eaa73c03d20ee0532abbd615206e55daad3d5a7102158d608c9634a07358548df9039239615d481794e6ad131594b44861d2a66202ca40880f1bca208cace8327052258aca6591032a063af417691b510493796a40880f2d1254cc30e8de52cc615943ff8825104e573483b8327062a0c7c829881119ce48148c78f1d2c92595429f84ff252e404440487af1afe3bd4a76967e9e3b573419390772d1218746f2905319ce48148c78ee91022159418f83150ffe209c4129481101e54cc4058e652a06120423d88091dea3c741b183cf2a160d1470591a91ef60b7ca865053ad121ffc64485652b9a0c9c63c954306562dec40d831f062a41dc4138f79100e30644129481155e44b4407862b2a6626e44058b290c2618746f296631462157c2b190530902121c23d8809130e4b0cae98eab055a)) (q (ReplayFast.packedGroup 6 0x5ade95096b6a4f749ec4074f49ad123d227aecf5d10294ac66d592b0a79f20542f891f099f70ab44125389902654443034e8b9022204c0d18e8a9d032074404864b1d0158d60459634acb7596c40e55ffabfe20427efc0871fbd5ac627096b0a9235244407501f80a6407aa11d423101d405eb0a9016ad6f5adc406549da93a202a703c7831c0d5a3eb47880ca32f465c4065575aaea209a786cf0d101d5236a468814a3ab475440a4efb9df6208a722ce45104d58ce2fb9632a5470ab44125261855a209281ad035104549eeb0a960aac0734acb015625ac4a203a7f0cfe110453d76b448f5cac3f587c40a4dad9b5a49ea65dcd2b19754e96b0a93a4ace359c440a4f279e4e204aac4d589102956bead78822a9c348149e34f159e2a203aa41c293290552b6b0a94aca9330a4ca4c4ea7a4323a9a958cdaf25615abe2e29146a1c3228c8a34d899bee362279ec8152c2a3cf2780d0771e014f7e5188eaa9f4703bc88156a7aa66202c9ac93511012399469491829a6b2034226949f1c9d579683b95e49b1b45f46c691baac035324149849f01794ac6958968d101555ae89c956aab2b11ecaca880aa2531e4465a548b862a0532a55c811031e4cdab28c81d174e59428f2c82723ca46b41d094aaacfb0d6cb3e559b95e2453cab98b71298e2e847598813104e3de484e9543242e56348a8923b22b639245238a452842566c293852b2916097489496011a6a5a9a7a4ccf31e91407e72d805724c62072b25c8251f8a3e7a66dccdf19b54b7696e964b100a228c4128807055a0abc405901f25ba20347d18357103a4f7c83f838b1dda0d8c18f8d3d24a633d40ab96ad26ba39f296ed01f104a0abc7a992dd21c14f7e41282ad100a0abc4058f5304c6407c12e881b1e0e4f149ef88a31f46207431f82db05c60b9422782a305561ffcb57839b1cae491440990770706538493092a2ad5f2094157880b1ea6098c80f82ad100a097440d8f07278a228c7d1919520fe32f4b578261103a113c15182ab26b244447b8904323f2204c0428cf500be4e247288e7ead5f2094157880b1ea6098c80f82ad100a097440d8f07278a20742278fbb28ae4f0cb5790e102ae053483f952b063e494ab25c807100a209440683572ce6228c15682af1016407c7d1881d089e0a8c1558f530ffe203ca2b8481294a46e4a64964b240a0facb2491bb232a467427e8d7f19f632f49e7826304c20b8c16d965b259e02fc9898ecb19ca20a29e7c35727be0a8c1558eed1ee60c7c0b093cf2c8d592e7a9901f104a0ab440e82af1016203ca52862d1652136c30a84df089e12048dc8805258a206c4518fa306ae2e9c15182ab28061ffc84e8e1b22225894409964b0ade129c25784ab2c16142478287cd0f721e8c3e494bd1d425074a8f826327de1a841c5831f218e0d8ca75936702ad547e156881d103618fca2d951f22ed4386b578825100e0abc40582ad103a407c2278ba713720a8c1558f53100a1ffc84e88a32d1243844078aaf090213fc9c694272a9646e48be909f2c923b94a6484df0c5a185426d87cd0f961ee43d187c9297a35fca1d8e1b2d6a2ca4a0e8d652c4a206c409863f289e444496c8e1714ba56146b391e92806261c90c95d3285a57dcab38ac1144a4574acf8a3b14aa3e2455e913f2266452cb5a8b7b103650cc89691352246482c7bc8c190716435c1b18375298a031c68d80991592472c79792130a22367c95d54c5a86618fc27f84810106335ca628e911462055c9ab9637148a46cc28c864f26614386b4496af203e209440382af10160a8c15590e11d5237849e283571df24fdc7b896b129bd3aa6870882507de3eec75450e1a03e20941568f5304c6097440d9303278a43849848fbb22fd43867a98263203e2094156825d10364c0c9e2881d0c7e0b6c17182e52d5e0abc405844f05460aac3ff94e11bc3386cb448825055e202c156881d203e113c8c48de121c15386770881d10163d4c1f58fbb23524dd496794e11c22346473291b91dd6363c6be965aa613201c7548f53100a5abc98496b51036407c41282ad04c64c0c98b881d0c7e516c5bd8ab1055e202c2278ba705560d8c1c1969d146205548bf920507d60e6ca228f5f253a421c9298e2719e239944088ac91c2e46e49938ddf1d8945feb448825055e202c156881d203e113c70d917f1bc2204ab4ec81b0fae1f549fe90e89d535abc9849689104a201c157880b055a207480f844f05460aac40290d7071602147548e7d1026337c0ce819301863d7c148839b2d394c26b448825055e202c156881d203e113c1518f53100a228ca6482e52d76460c8c293210716120c75488130be24c247504ea99cfa3dc40cb8ea8ad5f407c41282af10163d4c40288a3299a3e8c40696891dca5abca6482e5271a0e2ca32880e9f4720941ab8115020e04449eb880f09023e8ab57d4cd104a0abc40582ad103a407c227880511465a24b578d5d10262bc47d483eb1c3637848d0cd6519c312044074d5d900a201c41296af055e202cb4494cd1dca0ab440e901f2d6a206c31f844f05460aac7a987ff07a635747d4838b15e60d8c1b5911327aa203cac284810bc246e2b57c2af10165a24a668ee50296509cb1896af101d3ea64028807203e2094157880b2d1253347728fa92d6a206c156881d089e3d4ca27863f16f6) (ReplayFast.packedGroup 6 0x474ea998d191e160a4c40794c909c2137477088092d6a206c156881d0c7e044499a86e10db608a431691d329fa512c7328f532cf246e46ee8dd71d4243ac40951d39a3254cc78582932992203c26e8ee110121384b5a881b055a207431f8111266a1b8436d931326ea08a431683572566339429e87712bb6348c13182ab22ce20447a991b727fe4814b419445200e204c8e98dd926e54ffe407904323124f1c8b981e92389333e01c8261286933968ca8ce50072333ca1a4ce599ca33e412a8d238556348a8b1d5332566458c96593ff1026080475d92a49a974f246a5920719de33c48ce83e92085356668c82911f453c2e7a98d1925663c2c83b8d5920be2024a0894c909c21374a2c96b5103640ac131825b103a113c31f92472526388c732848126a1388e68c8809089e363ca7394cd1c46586aa08cf0b20ee3564a0896a69ab334649598f0b20ee48147d7814d0076206c0aa835720be20246ac967b10463f84915874f0e9a40ac1c68f2104c634046a28caf101e0e6c922968925f239942418e7d2ab245cc7af8827208e56bc3d4863910224e9ca649416a5f334649e6881d1e0e15248ff4caf9a3254cc01c8caf2a064bfcb249539299250ac1148fb119f159ee68c8357256648147d7907720be20240aa814d2d060e4c40795032cf6467492292f90f1a59f4a594f0b9a320d5c9598f0b240a3ebc7f38d5527aa5204a8191609aab54cc68c9205256646548ce8e5b27aa0c9c8b0839302aa540c017803925f254e48c18391299208a47d8825519f14f56411922b1ff13f9e9598f0b240a203cb41882324563fe2785d5331a323c2c1ab96a728220c9c18a831f104646249158fe702264f544048d5509024e347e290f09fcf34641ab918925664bec24095031012055c7f396890c724fec92f95a69fcf4124a958fe6a5f73464a6f964aa4571ffc91556a7901e0444b535411aa66417c40494a520062072785cf0b10360d5c959959d28224bec9389165055a20728b2d5331a322024240881b089e18fc9f791b922ca44340a696131f5e586c80c87a11afe366c801951f1b0246da938c357101e04440a682ad103a4fbc88652fb9a3254cc1ab941110124bbcace86170c5a137c26d94c91e16206c9598327063e3fe48c493c720064134155881d089e4bec40793510222394c82191b922e607a48e288131ace55243cf9271233a4fac28b8d6ea5f73464a9992b323923ba47fc84810f4646e497d8827040a53fcaff52fb9a321eac77d88111d42505c40954119a32567430b862d09ba5324959905f00664d641938ff923924f1c82687a320822044a7f87ab28213c2e68c8f0b2992138426e96b49e1700ec1958f0b1012044c0a64f0b80760cac0a68d192a6600ec1958357022204544078481271a52948c1881d1cb6096487883911aa63c2a9a3d5331ee246547329346a1ff0a4c9028ee90f7a43fa69cd5331a3234e476e8e5b107a4bec8c154ff9a3253fca9e55ef9dd241dc14983bd239153a6a99918324ae45f2942c8270f56401c78c87a324e54a46948928529d14bbe0778228a9d3203c94894e925dd334e36d94fea1ab20141488822a6db03bc1145549aa66346473290f32a9246e2ac1c56f1d99432614890c90756075406182a321e536661ab838c9f533464a64829122053576131835723460c9c1c35465ad060712713ce271049377e3ff9111104d389e1e99188aaef204c41383d32aed421eb419458a53b055c0a7831727a95116411900701de4c2440887ab1fa6209ab4ed68307994c5ea9989b89a3354cc4055455a8aa385aaf6c5fb2bd9330666095149bcb35040ab8cf12105440627f91011bc945fe40a96891cf54c261008228aa2b481c69695149bc33994aca80c29d5305a482453319db6338aaded5bd101146ce73280c2aaa349b4aa88e12ace32054b449670ac6f203c7ef8f709e933d2440a51d7a3ae4acc31c5357902a08148c95179a0ba45e2b3acea1103618fcb3a84391b7d367e7c48eb914be50bc5275675894e12bcb3a8ea0a2f71d343a4917b103539b640d828d065e39b2909c0c110be031a979c80f02223b8497980330116442406054c580ae56f29cad395101d482e9779082abef0aac1518e109d970b7476551e99a7e3f32738c82507a646226a0c14d1a82055a956c81126fa385481b92ad1ce202b469f8150a89f5abc408818f20c13b9640a961522e1552e40087ff2d42208a73bca311471457e8af856f1ced5036aca95331016399423c940caaef338ca9a55e79ef23064af34d0b9a1634440429344a34353340898111234220226e0cdc11ff13a1e18f8e86aa43202c7a991831f8a4654a519520a89b3d4c8c15581a06e2044817925f0bf65604a265539a40a54e2b30c80f10265984b0c8cc11021598640788132792053419196612aee20442f8927b0f4654f2807c823074a403c8af504f9ea6413a916d4bb1021532eb4194caa14b15ec8525251a012494268bc0bd2312345c69292cea713173c9c4922d1d1545de14383a307994d9e77388249fff021c7ff9320a3df47bc4074cdb99b638427dccfb91049513681b8e151022497ca2655e987263852859c083104e42cc04695e8a18f576c8b3541d901e43cc7a75647902a5a2479b51499c824752915d2dd104d37fe3c98dff0ad248ac8a454c796e2531ab58c0912d61))) (q (q (ReplayFast.packedGroup 6 0x209c817908720ca401469f94091022497c90594e5a9ca20928d0d1a11a31552eaa58d18a3df47bc68c4f499e923462b3ad6751a3139b67368d189dcb3b9468c4d299a52346269acd351a314b6696c8d18a02f405c68c564bac963462aa3d5471a313e8e7d18d18a5e34bc468c5699ad323462a99d5332cf15a8ea9996a2995b32b468c56adad5a3462b36d66d1a3147ce8f98d18a947528c68c56b3ad663462a03d4071a315a86b508d18aa5354a468c5317a62e56829add31726b63462a59d4b31a31498ea9992629bfb37f468c5319a6323462849cd19262e424aad1cd19262e568a74dce9b1a314f0e9e18d18aadf4c5cab78d18ab534c5cad4568dad1a3462b58d6b11a3158f6b1e8d18ab4b4c5cad25611ac2234627a1cf431a31567e98b959e9d474c5c75155d3a62e574aadbd3172b6d4fce9f98d18aa7b54f468c54fbaa6653ea6d6cdad1a31490e9218d18aa07540c68c4ec59d8a34627b3d5331ecd3f167e28d18a94354cca5054b5a96a3462783cf071a315276a99949ca94b54cca524fab9f563462973d2e71a31511ea238d189f673ecc68c53f7a7ee34629f8d53327e14f46a9993d09b87370c68c52c3a58634629b5d36b1a314c7e98f8d18a5ff54cc97f5333a666346277ccef91a31363e6c78d18a59354cc9645143a62e450a756d3171d5945c68b88d189f5f3ebc68c5103a2063462750cea11a3142868508d189fab54cc7ea4f95aa663e527dfcfbf1a3149be7a18d189e973d2c68c4f6daa663db27accf591a313d8e7b18d189ec354cc7b04fb18e1234628e6d53323993c7e78f8d18a37354cc8dc4df988ae3462737c7071a3141f62278d189f3f113468c4cfd890e3462747c4e11a3151162638d18a5f7137c68c541f89b634629f6c4dd1a31513623a8d18a863120c68c5661890234628fcd53323f14a462608d189a9712cc68c4dcb897e346296dc4af1a313c8e2538d18a02354cc8085185aa6646128c1d53323054e2e9c5880ea81b50344124ce19a32044c0888ce110113e067c0880e9af700bc65980bea81b3c2c7954fe3aa66460aa62cf0b23253d3e68c9205102a5abcb4185f1101e49ecb5d829122054b1e0198156a5970c9c7d65583a2e6560a9dacd191cb6115c9da4ebb81de17c42fd88131d76209aa09cd0b282543ee1ab88249d970fac7655347901a48141ab8f53268d494668c9521101a137467996890c7240bc7a480ef0451548668c952124a23d2487d8824a4a333cca90925110464b2c96380b926a248149ea8f4f10494b1e68c9521101e4b1c40e94c5101211e408884dd1f8a3f8a963cd192a4249444118cf32596203c08884dd258e05347f1935f281a3f12963cd1900664b1ca998d1909ba3f54a90880f19e600f405c803309424d444048d7b1e464b6c6e58f1ea59754cc68c880f0222137424d86eb0dba1b8c40d803b29360c8c18c8fe31cb6404496592f11026395c76d88251a9637948d54f4f901e044483b814d01724b54aec9244a4a33464a90880f19e61374b41882524a2203408890fb1e9e478481792912a564d4c05c814ca4a3346467984dd2d123d2431c902f1f3a08a2a90d5211049344e6898812a61f3464a9988091036113ca52863f0d4a36fc9875521aa66346426e959529be20341ab9520a29334643d587ff20123c2c8a487a124a25982660c03b24be496c66088109e170d5c78592df055a2072785cd191e1643eca1880ef289a4fb427096b4a7db54cc78590fb28623d4c8c1544d9a3254cc26e944ca8633464240880902264922785cd1921f63c2c1498fa328623c2c14993ed240a1f4ca0f53ed9a324fb49598faf25f54fb6a188f0b27da48143e99692a7db50c41938d1929923c2c149881b09ba4acc7d7931327da511427094311aba08a431683571d1e43ec82f814d02aa202467e8d19007200f440d92b30f1a0ab43c4881d0ede1da4a5a863f2d5a3e7c83e90fd22ea46ec7378cbd1bf23ec48e78cf924de095417753ed9a3254cca2284e110363c2c14994312992357411484dd06ae3a3c87d92b31d3e4fb41938ccf04aa207482f90ff1d364b7c4048faf27fa18fc0a693131b1e3bac656950f19f20e4c7a9820328b2330c8dc93a92cb5511640d94311aba0c9ca2250ffa40a1f4ca2c54459a32417c40482ad1ea63c1aa18c81b06ae34644118f0b245643ec14980ef22061b8436d88ab1d1e4acca188faf288a204c7508cd1aa6634647a982ad19a246e2a18d5331a320a4c41180ef22061b8436d8f5329c2400c155881d25be460c8dc8e4128623464411900321fe03bc11486e10db622ac9848fd321d641bc40892852726098c8288dd721de36249c352dfa5be3462747ce8f25dd43ee40790fb266a3a3c97750fba0ee3c2ca4d881b1156208cb4190faa66b203c7858293266a208cb41941ea66b203c0888f0b06ae4cd495991d3232a396c149924b10361b6c37580ef0dc21b949ba9313045233948d99162a3a75a249158638a66b346440781111e160a4ca6484e109ba08a4b5a82ad1dc24dd4989881b103a202499a91d3254a51cc69182631ea64c0aa39cd190222207499a86e10db60a4ca648ee129fa512c7328f5326e754cc404881d0c7e59e49b99472a54b54cc14994c91dc22024b5a881b055a207431f86e10db60d5c0888ce51ea653f4a25967920ea39949b9cddb2371) (ReplayFast.packedGroup 6 0x516279ac3571e165a0c40796152c1e4784817920b1e6a4a7492d937d0be2502473996331aa65464a818ce102ad5466b0d8fc523313cd61ab8f0b2d06203cb0a960f23c240bc905931124b64df42f8901b1022209c09b8133296e3cd47ea85cf2c363f148ca4f35ad06203cb308ce110124654025804f28f14df6697881326fa3b748528ce12c354c467859683101e5854b0791e1206e2044a4b9580a53b4a7401e9503006600eca5a930f299a4c42b07c3572d06203c7d4960f1e6a5854a8c88092c4a3784a668ed91f5e58644098e2724c24624413881d2a16497c1ec94b5103652a48a492689bc3546440483571e6a3c0ca85881aaa3300cc0899160ac1f0d5c40894bb2c1d431e15590c6ac1f494479a829129923fdc05f88090076542c40d52a99026203c954960eaa173d4c15694b31e0e48ce13192329e6b494414894c92d06203c9e28f352a160aacaed95191022459c6f08ff7289602fc4048f9b24c23d4c40e907d2372202440e907d07264f14148803b296a04541908cbb103613f48fb86411dd635f4b2d8263115a48ca7cdc81110265a0c40796151f365924a6691149f37204c9309189103a0f644088813296a40dca668f9b07523b72a8cd50b10263cd49e29683101e58547d49519064e366474d8d4528ba4914b268ed92985517679a950b2d06203c7d49519258a206ca2e881d064e417c404863f2c2a58946cc8e9b1a8a4f1440992df2466098c6958d2d072604547ee94951c4e5a4c7a98cd12c76209c3d58e3721fe551aa8cc813278a3c2cb41880f2c2a54641c9832123125164947925f0f0e41b2a8cc813278a3c2cb41880f2c2a54647139189278e4a3c92f83d90f0e595c8c8551990264f14b41880f2c2a481476c8d8d1dba38c494192a31039542eb41880f2a162044a8c8fa92cd15466a85925105460ab440e8f53102217c4b41880f0ade0a44a64961523423ea4781927b103654646ae8dc3215a3ba49b24dc39b8620240198ff70152402a6e1c81b0c7e41f48dc92db1b86398ca2590e8aa174944a85829129925a0c40796151ea60ab4a5d881d1bc23fdca2580bf1aca49ec40494cd2a3241f478191b910364b6c6ae863f221a36fc6db9532aa170c9c82f93c51d1e542c3c9923304c64944a6496b510360c9c6cc82ad103a5a0c4078fa90c220a44b0a880920fa18fc7a994bb28b646e4a2580bf1e463efc6c790fd2cb63f64ace90912af241ac2ec9538a54f3ec4993542585223fdc1559166aa173c2cb41880f2c2a39ec81794090bee209c722950b284a0e4c1ca92a69e6b4f14928829129923c2cb41880f2c2a5a242a4917f205e0ab440e8f351eba3cf4a0488271c8a2044155880f268a459c732915f213d3cd6148880f0556576c79a8811268a459c73294b5017d3cd6409928f1e6a46249bb88272aa655dc73a81692ae95a56188831b1a715886b109083232947368f085cf2399421e8f085cf202147968228f5f23c93466016900d1c2202547b155bd9cb634a4ade5683ad06346491596929a33346419390869a33346440696892d2a0c9ca938e8f24de475c81792eeaa4f549c4128d19101a0a4492896892d2a3e7477088091f3e5a0c1e68ee928c620448bb8ebb2d223e0c95f94cd09fe141499c941d1f02055468e93a3215e0bba8bbc8250522494468c880d2d125a547ce8ee110125a0c8bf8f3729ca209c9e282a322ee4c7c77c941ca8c70a44b4183cd101a3e7cb4496951f3a4944a3190c9104e45fc8239691299a13fc8215527904a346440696892d2a3e7492882912d060c9c1e6952728c60ea41d58827219245fc82393fb2226519482690f2aa4f494468c880d2d125a547ce88252d6a206c1488ee110120ab440e863f2d060c9c1e68f9f1022549c9e2877129ca39ec8eb92ef1efe507c97d8d1719860fe401e9191104e3f2c70384fb2301549e4088291104a5a0c19383cd1dd2346440692512d125a547ce8ee110123e7c98f8ef92672549ca7a88270bf64f8c0aa91731a8e33c49d1952d215e3a7aa7ac2a322ee50728c8cfe920d6464268ccd19104a53d4a0682912d2a5a0cb3c82ab2d3a345c92890652d415a7614883272d3959e61ab88249a33209468c940d2d2a5a0ca64967923c2411c4138357284a539440854f5a9ea552c41381112d0600cc40493f70076206c01e8d19103a41f48ff863f1b1e4f0c7ca8eeb26a24d741318f531e0e46e49e285491afa596c8ce908719ea54ac9a9554baa9604441938154aa975034aa596951a32411c8bf92511e3600cc01c917302220a44b41814919e2421c1e693410396356c8b68825232e420ca7a919d197a47e402f8e512bea39fa78dd40d29923c6cb3cd6952d0659e4b504f1b80662024088968301663dc478d93f71a3245ccb4a85ab09fe02bca64940d0522478482388272786207483c8cf525fe052497e8f74a5ff05541e68d471ea64bfaa6ed4dd21e60b1416488289a330c9c68c5065900a419469f93ed209d59e64028d3e9a335a0c088904329ea2074b56814ca09f209415192ceac9735f4b2d5485904e0f4ca425009a0122092720ce412c9620942cf904ea4ff204c96d927e9e3739042cf8f1b1ea6460a78dd64b1bf2423440e4d879b0e3c6a905c8152d123b22b25c80d1c82167cb258f530246460c404907d2006207269fc8151046225c400882523b2)) (q (ReplayFast.packedGroup 6 0x45ec7ce82ad103a37e4b5b8809265652647704ebba18a4204785880d2d065abca72917b25de3aec7c19169104e0814409856f1f72405c28094d29f7320347dc91891dce20749e29276a18b3aeca7285fb0be2497c8624f839d765abcb4194e521023c2c977880d1f0645a44138205102645ecb588cc3211a3b9c40e92a10ee24c72b58c80d2d623b9c72756b1901a53347b8808b2d625ae440490af267145ee411917b265d45a6785880d2d065abc9288f9d10465394ad787ab1036401c8b4907710123e7c156881d275a393c780d4cd1e014eb69e2876f2759539615196831046390475d94e50c2e3c2c92892ef240a20349b39505055a20747a988270f565abc7ce96b329c23fa46f78de31f56461c70491c122e6365cb518ecd1e823f2c732917b275646e48e4881b1c6e3c128e0d1c12612536c7ad8dcb23fd37be90294cd1bde3e0482193ff038e4c6ab59d6831046390475d94e50c2e3c2c902880d26ce54147a988270f565abc9e2834f068a5acca8494cd10263e049c594eb24ca54b2a82d68329ca4bbc1028813240a5414785880d26ce3aec30b88232d5e3d4c156881d254254249e28deb29aa1dbc8c4931d07ee45ec3d893ab2392206c6db86db1d425524ac1902caa133904902968310465abc7279509299a45ec3d88f71239236dcaa454e5a40a5a0c41196af21024a3c9e78f37205e53949e29407069e5acc1ab82a30556476caf98def2776203275dd6af23ae3aec76450c5a18a209ca64968310465abc15196b124a20aacaf680c305b2520ca4750c5a05e5a0c41196af04ba206c9d082db2189420640a96af1cf53426088860d1a1242047a98fde9a130444b5788112c2a3424688925929ee39f4aec8f0d208e209c7af930b296153de30681111ea63f7a840d02f02225abc4089615210239f4aec8f0d208e57ec92d94f6ac6f044467996152d5e204497988091a52492c40d90e106ae5a24b4188231ea60ab415182ab103a58dc8eb94c926ea536cb0b93451c22399471591ff0a7615249b99327240a5384a278f81238958de7a996af10225854817860d2c6e3f7c1cd83eb1cfa420478695f09e0f0aac7a99683104648ac92896891f3a3b84404881d0c7e044469480c32896399404290f31f7e3bac6688e2b0a9235f47838d4d26e6098c993902b21ae4f828fcd683104648ac08891f905260a149ea8e41220a0a8c87951f986ae41fc0889195197a5834b41882324564fb4a6492c510363b841568ccf103a47e4030805f244e3944a3c910727aa390488293752086024467a8e8128e24d24131910d2916599476d8e7ea8f353249f6931329fb5a0c41193ed29fa1b6c83f9195197a53246678ee1055a47e402f8e512c1a51e4b5392051c82410c67a95f51cfd53f614994c9010a4dd4a7e8fbb19be0712a3cd07f232a32f4b0682931dc22024156881d0c7e34a4667968310461b84b5388112b5e209cb3982a328f220a41778f530556098c8db8e11013a030ca258e652a66376c66856a78526333c729939329ba38e2729cccf2cca00f47708809055a207431f8d2904c6095485b80c31cca363c7758f532c963342b32c0bf2cca50d29f0c1112d06208c915924b10364f841ab88271e1648147208e5329c23d4c7b8904326b25a9c8238809299245fc694907f2c1a465467a8cbd28b6522c0a6831f2a563852a2dc809103600f40178039016e537415682ef103a098c31f91ff1b1e516c8ba8def28a94f86b418f0b1d1e4f849059346a5ab202440e863f20ee4b547768263022234a47298f531c4658ea9a3ce41268d3fee817818f0ba63fec98c80a52412079c2fd83b1104d3fee0c781111ff63c92a1dcf0b165250ec896881325ca5a2452f8e59158244d48918d7f103a3c7c5d38b7b10363cd463c882324a2209c84e8f7707a63d2c4088ac92d5e4b0c9968f9127424f84ae98f05226616b42d78c1927be3de49368ddb2296478450e8a53241a4a448508a251f1239dc90791b70f262af4527866318b63cbcabe8b6522422ae45b9957f22aa2e245b7914f173e2e14ab991591736529c5b591572b72447a7a5c8131afe208c10981a31fde3d2c6a580d125e23c14714932d266d5a56b44880d2c2a5a54a748d992c6259841b59644a50f05a40b092871b3247447f98d432bd1565e8658d31104e204cacb8e7523e654e48c28cfd26653cd679a9251055a2074965829129925a0c40796151f5252d419394cb079a0a8c15592cea5975a0c407960f2c56203266dd68923ae497c8c455eda05e459c408925f2bda336a79ad683101e583c40696152d12475c81792ef2415583e1ab8f0b2d06203cb0a960f23c240bc9058f35064e417c404966125963f148ca52cb820e045476c961b25964294413901b26f93cd61ab8f0b2d06203cb0a960f23c240bc79a94cd19c2041c08a8ed9213e42949be8f5323994df6905881326fa39c4b13939a9e6b3cd440e83571e165a0c40796152c1e4784817920b1e064c3c0ab931124b64df48ca9633296e17c4a04805700a201346828cff1aa6204440490b72cc23ff4a8c530fa61e5a0c40795032c1e3d4c8c1530fad06203cb0a960f06ae3c2c9058e5b23293c0eb41880f2c2a583c1ab8f0b24160c840a695031e06396c8ca4f03ac1e3d4c8c14f35ad06203cb078f3507260c8408a905f029a3c0c01e930f25aa) (q (ReplayFast.packedGroup 6 0x30647368e030ee250b498b943f26f24792881c80f0522440c41296931e6a1e3c19382ed196940a6902959d245640a466d8e8f2992203c4128f3510461e8c92896931bd6585440696891ea6509c77382ad2372207471288111dc646fc2b8856f0b164024947925f202e3d0440991871be63fa411487b11dee37dc0f590389c4b0ab440e8f53101a3b9c8dc82a32992203ca5d96b5207e346c05f881b10120a4c79d84ff0c7e389466b909f230e40648388d971ace17547448f4124624e5c2c38e8aa37f5a4c9e295449dc75a4c4068cdb1d1e2094156881d0ed64944408880f1e6a208c81494c92c2a427ca6684ff1dc620243d896b510364e5c14991bea053336c40788251e6a4944b498deb1cca59842cc858f2a062024814881120820ab4155881d29ae20444069689288a461ca818e651d1e532492896152c025ad488180c724fa4ee440d8f3b01324e5c6c88f51222e470c81791e6a9af532479a882324a2585492f9017104e535c063504185462092814d4c9104a40a471c4cdb904a4944902880f2c2a2034b4993c52d12537c76496612a06336c404881105464102992c4ff2cc245f2b49d693101a5a249928cf31d1e423440e8df92a9e53ea679d693240a5674915880d104a5a246798ee71e6133ce4068cf32d123e74928934b2d6a206a9a5d34b1c9e203499296891df22024b4992052b3a49446798f9d299a13e42c585391ede20449288cf3101a5a4c99288251e6a1e84b448ef91012383c9cb87b1052646fe4088033258e14548df94f301523fda707ce171c1e3d4c83a4f6f80663dbc81f4e4f855a20929a5c80d2d124d2c7274cfba4be405c8ec4f5d8ffe3d7298fcc7918f61f3479a5693ad26208c915931f19f62072945cf591b194c7eb498cf3263e0a4c7fc9077101a5a249928df92856393a98fccf3101a5a4c41196891f3a4c7c9d09251264a3be4404803319f620746fc928b104a476c735903d2a1a385a81ec7b110220a8c81e550d903a37e47078f5320e95a4eb498824a67f0e8418b9090aa0f0e4c18f91d09a434fb4a7956939e6a2034679922b2d2652044068f3524565a4c1c98395064e424477482912d124c9477c8809006633cc73295951f52356406095891a42209c81a88111cda37e472785011e9a1624a8391bf092a026499f8f589cdb0ab440e531f901a5a24992881b263e0cbc736942b1c9d4c7e406882310365a249928ef9101233cc98f922b051e3e74928950ca63f4c7c411881b19e62034b448e6529be0974915828f1f3a4fb4787531f901a3a3c98f8e6529bd4c7e40696891046201c840902f19e620949928ef91012206c01b931f065650ac72791df1d5e46f49da90a51a26047cac0814ea63f4c9440696891df2202496892510066022c98f8cf31f3a20947dd94e51022442c0e25325901e4c94968d6832456208a992c80f101a5a24992881129ca2092992d325104a203c4069689263e38fc1518f3aa64b2034b44880f24a25a0c679932525a200f401d80331f3a342c412880910363e7440e863f101a37e473591db10463d4c71c90751cca383c77591b91a6a4a4c6ed8d7d1e0a4a32968c80d2d12203c9288cf31f3a536c1518824a64b0ab44124cf399e64c9441290e1228e5abcb0a92d11d1e59b2679d32519124acc59496af159658545588a5d10224ae451895552ace2b047c88cf3130e4d8c90c95d3144a28e452a8f89157a3cbc89c914b225a44f4891880f2d0631e44069689263e43848a3908f101254a499c8d2b27762914527957d1572455489d957f212a2dd489b8eb3266e206c5bd951b10262bc4960936b1e2e55cc8ae9433298e2dacacf8ba1170239245ce915b1d8248ec8a88ebea66f2034b449615101e4c7c925551b904e2094408880f031e084ca8d8e3f05464cda695c80d2d125854679914721c25abc408880f263e2094992908f10124ce4a948c8925662ca45658ab114ba4ae451895552ace2b047c8898726c64864ae98a25147229547c48abd1e5e44e48a5912d227a448cb418c791a560e6c819881315e24b049b5942f1e2e4484ab98e3d22ba531c84a8b752b3e2e8489b8e491d66456c91d915128fa2e7476095151d7f209c40d8b7b286648f49208ebf247e44c476f94491ccd3b7e5bd881b213a485c41395432bce1b9476f508f901e00cc0458e7d018207240ab5325a28e2094b0a880f101a5a2498f8cf321c25abc42f932510123e7c99c908f253e475c2e88f5323094c964088033264a055a94fd2fb283e0a3c40d8293104a2034b448f9f2a524ce4727908f0a3e145c94f93eb1ade20741568824a11f2034b449615101e4c7c409943905463cea968c80d2d12203c98f91d7205e17dc82390431cfa204c1cd808b25a22024847952927764ce2b36c8252c2a203c4069689263e5abc40887ff256659b492894c925f63b8468588091f3e54a499c8e4f1d760ab4b5a881d1d62147c28b929f27d635bc37090f79ea60a8caa48e389d6320347cf8e4f267254a4412880f1026063c8199205073a0e6c75893bb1ea60fac9938ec523713aee40d803b0546536a71fc80f1a1e344471f5081ad123a3c8eb50c5902a5abc8bf54e5a9ca5a0c41196af218a420478592ef1d76204c87b93a1200e206c9d682ad10394eb683b880d275a3c049bd4ebb9d7643148408f0b101a5a0cb57925129ca) (ReplayFast.packedGroup 6 0x3b84b5788112c6e583483f91952bb632f49a28e5329ba0bba770d1ef1d1e48ac08893ed29923b84a73944b23f25a24a72922c9dc347bc962881b29920ab440e863f27da04447708d2929fa39947758d8f1cca47bc1ab922b02223a3c9f694c9054633446be8f0729b60534408907729ca5a248fc4f07a3de04441ab8e8f1cca33441518f53055a4b1440d80ad2cb63c1c131902b23f153f674794c9055a20749f691ef02224b9c9898ee1258a206c1ab922b017a030ca5d881129ca5a24a7e91f920ee4b5492295af2bb24f0c4135389a222204ab51cf53055a207483e91b92d464e22968cf53055a46e483e881cab8f3d4c15694a510394f4e67e93d29a1700cc81f4d11901e344471f8d0b012e064ca6d82932b8d47be412880d23de4b44b49968929ca204465692051bd6390482e90811ffe4d649fd92011ee2202440994cd22263e7c7188f509fff20348f7905d1ea63ffa82ed05d055a207282ed1ef195a3904902880d2d124b44a72881120ba53247868f5326424802786c80d23de4b4482e80ef2d0653245188b292d12475cb49876f183232b46448e411562539440892b924a2261c63c8a5d1e19417682682ad101a47bc96892512d065ad440d88232d1253944088df92d261dac82e874d2c2e536c6568e41240a0aac6f3928d052636dc685934521ee399440991ff299a40ca6f3cf53101a47bc96892512d065ad440d968929ca2044a6d8033101218fc4118df92d261dac82e874d1bce32b472092050fa21efcb1d90c304c637d486b808528c2052c89450d785563d4cb4494e51022494479d8e3921ae38441779321059618348e74cad901a5a248f792d129ca204495c9251130e5a0c63c969314ba32b4959961516522ac4518940b18323b9c96096b5103632247a982ad05460aac40e94db2c2e4c1c3b7876b20ba4c5441395432b5652acab7505da9b6585c019905d293d4b0696082ad10393c3640985f7104e550c7bc956ea5835a4c4068c890ede47bc96896892992475c960940b183232b4b0a94e510224f147a982e505ba4c841c58c0b1e1a467c7af52c1901a47bc9689693278a5a24156881d0ede4b04a6491d724b60b941c552c1ad262034156881d19121dbc62d8ba71c6647bcb4192d124a25a24a728811195a5854a058ee7183228c455892b3165231e441196b510362dec9608f5305460aaca6d96170066202431f949f262a46c4413829328260d8caaf531590224b44928968310464c5414986e11a164d149939549102652ae10994aaa93f2024406949f1e824e04ac253278066202431f92d124a25a0c4118d0b268a384473293211c5647fc99391b90c1a527ca9987a71c6d4c1e605930705b2342a960d42110224ae44c393632432574c5128a391596297440683d707b20f3ca6d881315e24b04413952500664dacab995a910124d6c9409431254d502e65682ad281620348f792d121023a3cb4494e510224944b0a9693278a20743b78e6f05464c847868d4307163d7c08d839b1ee1350e17682eb05564d12a05c80d23de4b448409693278a496c156881d0ede0b9c1c5525ba4b6502a8cfca312c2a2ac49598b29101a5a248f792d129ca204495c9251130e5a0c63c8a5d02360e6c8cf9033208e55bcaa14f5f9c2a3d7c81b8d4325c6209aa05d02f1aa60d8ca058826995b20348f792d124a25a0c4119689195a206c9de90811e8640bc97753bd9f3a5ad2656ccad055a2072656c80d195a47bc968968327423ba4b4494e5102249447ce93bd073a37c440996b721b220226f8c80d23de4b44b4494e510223bbc151943cad6f3e744068df910465adc6f882930dc2342c87b53bd901a47bc96896891f3a37e46569683274253944088823277a45fca0b93591e5a204c40488270f4e5ada9dec80d23de4b4492896831bf23ba4b4494e51022208c81793bd0546536c01988091ea60aac71c943d1cca204c99390f6995b2034b4491ef25a253944089251055a3e7440e8cad0546536a8f7c82523de2034a6f96bb24564944407961520524c94404882525ce5a4c9e296890ede1dc43b58d9701de49a481e881a9b2f203c40684f9237a365cac2503da74200cc9498e171ff20a4c81e56bb901a203cb0a9029264a2024019882529be4b9cb4996891e865aec9288e7b1f3a40bca1188112d6a206c9d08ee923de1dc43b5903f1c5a39143d387a92516385a992d325101d47be156881ca8472094a1182ad1039508e406882529be4b9c40796152d7640a4b4993c50ede508c3d893a124d2206ab5dd22b29bd508e3b8876b284549d6149828f24ea206a973d22b1e69537e8148825101e5854406968910463cd419394df25ce20441489091206a209c40188a72b125aec15693ed2d6a47bc40e881b1e9a32b4b4b52e7901a203c412882325ce537e79a862d1ab2537a973c80d10460c9c40796152d124b9cac48fa929025162973cb29101a40a497388090066208c19388252d12209cace8291282a3d3c99f94df2992348299fcaf3104e208c193880d052240d45648aaf14ba4cfc412959d0726204cad98e5915823e44899914b225a3e4c8919415072a511c91b95d327be294c7c48abd1e5e4484abf8b75226e3de46448c7b2d263cd43c7954320524b9c40796152d12565467e8fa9130e429cb21915d1d4639dc527957d157245548a795732206))))) (q (q (q (ReplayFast.packedGroup 6 0xe740888d09103650e440893f72d125474b3895bd0ea215842b391850f365a6440492f310be5242b38ccbd022206bcb38551d9e1632f49028fbb073a0444684881b1d0e50e44089683104620141cd88132a3a063c697905aa8735a0c41188052d5e56bcae191e12742209c409902f24be50e48924e87a7ee5a240888cbd07363c2cb41882306ae49147438813202648acae15013ad06208c915881120264fdcb44811106ae41fc65e839d07363eec71f95fb2ad20f3c794967122e634a482294b09a530d5c9fb9689197a0e6c088968320264914743881320ee41fc684881b240a208c694927f23c6471479187ef1e0a471aafdc8112bf6494c85e81af015a4fa2809d3f72d1204441ab91951cb641fc6848b7b103628c452f8cbd202644b41cd8fbb240a3c2c59496831046209c3ff95af24a24dc44088acb130e4ae49b195551d4e559c5128ac114723e4452a8d9f227a2af48918f2f227257048a5957f241a4254759903702aa0c546ab95fb1c2a39940d78fdf202237447918d329aaf0d5cb449683022240dc0aa8e8715e23c2c5948acb197a404c52f8a3110224ae4aaa956715823e4441188270ffe49444c3907f26e24d8c7538a25147229546cf8abd1e5e44e48a595c12afe4254ad1957d157245548499573298e2e849b5915d2b3e3eec71f8c5b073a31e4a108d57242140de7858b29159632f4809968914be28c440892b92aaa559c5608f912d06208c41387ff24a2261c1ab907f02224dc49b18ea7144a28e452a8d9f157a3cbc89c914b2b8255fc84a95a32afa2ae48aa90932ae6531c5d0936b22ba567c7dd8e3f18b60e741cd8c79027240dc72b94211aae2bc4908ce491722456c644923b2a4a4544a3e921125462e9a684c11124954fde78593f71d9234248eb53f7ad0648ac4114d299e165a0c411948d0bee4dc640981692a3b2044409818f2a3932f60888cbd26e2202469493f71ea63f8a9b8d371022232f4785924901160712924d683104648acb0a8e412d06492440d93a123c2482cb1a8ee9205e411cab04cbdad06208c667922b1012022c82f9371006641dc65e551d90263c2cb4188232a3a3994048808b1012333c694951523ae4784b449615289e0e6c8f48d312d1e0fa4b265515ad062044a8a881b20c254747328823011620246678d2920220244409902f26323fec686812d287a47a477490332c2a4e82b38d683104654740458809199e39946948f531fc534be1a58d2f10263b741ec9670a3d30e6c088951d1c2a47a40568d409a67204490281112a3a208c699812d228a42240ab881b20ee02b47829492ace33c2cb44967123ae40bc97651e987362044844903723d15a3e4098d3102c25a3c8d58f6710394bb640892ed255944268849212a3e347bc8f88f0b104932f6b008cbca947585490291ef1e160ab4a51960f112e20048ec88270be2386aa51d1ef1e16585441188051f6e4944a4b8811103a528c7e38c191cde529440482e91a15528e8f78ce12946421cb0d4fc79c822abcb0a91ef1e162014a4b8acb1f8e297c40892b926d649444c3936322ba567c5188a471c92456c91d8b29246e574c755956715823e44ad1957d144a28e452a8eb9157e3cbc89c914b225a44f489195c12afe2dd489b8ab922aa424cab994c716e2425476485672c3e4784af2931f0ba656f47a99184a63f2e845d39159103a4c7c64491ef1e16585480d909d242e209c7bc9251292e20448f085f5205e1e8c5948af122a251f4ac68b9d2ca24bac8ab8b912576387460e93691836436ca0c93cb1d423c8ca5f923d24822df45bd8f05198254547618d511da54f2e7ea8e652a0652ec909535bab46555490c95d3144a28e452a8eb9157a3cbcae0957f2afa2ae48aa90932ae62dc4ab18ac11f2244e48a59095225a44f48918b75226e3acc4098af3225e4b949ad93ca999f48ac66794db10225394839881b1ea60ab43c994b2a0e7333c8f781112456536c40894e51a521844b4496af20e6399474793ed29920a3c01d924f2a9a526c98980bf1a820c8c7a982ad05462074879943501520274131825f04a649748dc919d278a0d2c6f283ef214245ac84290431bb619248e196092395497692e9288a9b741cc0458e65199e4fb4a648f53055a0a8c40e94db2c2e41f401d91b91036468c31f8d8f2c963baa830d2051c824182839cccf29924b9c9f6907310361d4491591ef02224414b5693512bb239f4902839d1a22209cad596890c3657f497a93a119be3ba482283eb235156aea6493ed2456539440895ab1c7134468f792e72456333ca6493ed20e6206c3a896ad26a24814ad788111a2238e2b56ccbd2c025ab4156881ca20b333ca6492e727da441405e93752d5a0ab440e5375a3de0444a6492e727da333c88280c320e6206c915937526a2576473e92052bb64e8477482a3073a47bc08893ed29924d1470893231022356c68f94e52d120fac8d48cf507de467267accf51a79576e97394c923de333c88293ed26a20e74b5788112bb64d12882d4c927da41cc40d8751245647bc0888293197a58dc8824cbdac2a32f2667d2e7245647bc0888ccf05263b84b1b960d20ee441465ece411ff158368f7835705c60e1ab1bd1ef02224fb4a6496152d5e39f440881931c713b8614282a321e5333e1558e8f23de4b1440d835702224fb4a648ccf2626) (ReplayFast.packedGroup 6 0x343eb578811198e33146668cc92039343641388251d9644429e4d205297a444474656afa4a247bcb5793c91a1a343c05092430bf6209478591e129923cec01780bea48747bc921880f197a2092921d2431d0e206c80b8823104e209465b95972792341c687904505ca098c14982ad115647bc65e8aaf06ae49440508e2b2d5e1ef4ae08cb1018a39948be91bb24f653342d691f128763342921d0171d0e206c4118827279238acb57924327414116411904523de0d5c78596af27263d4ca6491e1292e482c1c3907b24be204c69c8d37231132de65b90171d0e206cb578823279202846878d0d23de3cec7a28f6919623d1c7fc8faf1ead3d1e80b8823279238ac9214f45a02e208c9e48e2b2d5e3a1c40d9243274132de80b8823279202846878d0d1c565abc8f78cb71e8a48143d187a12222204c79d85f10ade3a847a38f69273a4e8a7a2ccb7202e4f2405096af1d0e206c9d08ee91a1e343479d8f44ab830a4c7b45219a432574c51295a314722954ae08eb92a6d405e8f7960f10494f268f793c92c1e2092afbc32720bd4f26b5793c92b2e3a1c8f788232bee203c5579017104a557470c87b10f561ecc74c88271dca17c493d8d652cd215bc3d187a122223a848f1939d1b16385a772c81b104620743d588271ef2322463c95430f663b9460c8825174e47bc7858b2906ae5abc92889872432574c4098af325ca44449029539055616c42d69447159247c4862915d14be467466881611ee6098ca1d874f1462569270cc8251d0e206c411955d103a47bc1ab8f0b202e57dc40796af1c324e847b192050f42346479b96470bf6523497d92d11f664f1c7a98cd11fd23c646ce8d871ad237fc83a52d1a3de209478596af10463464a4695f7101e3a1c40d93a10f4648147b1959706ae405c6668cc9198e331496891c920ee4ec41c64d19abee203c4118e8710365abc9d087a3240a3d8cacb882523de3c2c1ab9017199a33246638cc5104e444440995c325a2472483b93b107194b468f7911110263edc4128e8710360a4c36d8ea125a20aac68c88089dcb209441191ef1e165abc7478e6f23aa525c4138ee510263ba4ac991109ec73a1c40d96af2cc220240168e6523de209478588231ec6209ca4694c920824e127b1c8251d0e206cb5793a1240a5984404802d1cca47bc785882322223edc40995c329924e1615593851ec63ccc17193d69d334f246668cc91996331440796611d3220240168cfd289a4a047328ba7103a209441195971d0e2dec40d8ee90f561eccb468f591e3e38b49368ee5183249444c38ead191231e4aa18aaf2432574c9ef8e471d4639dc52a9563158247bc4128f0b1652203cb57948f218a478452f94c91a162b2451890d3a25a434c75c8abd227e44f4abe8ab9228255aaa47c825104e47bc1ab902f0be2497ca47881322220aac76582d91f6657b4a2b4ee5904e47bc78586e51dca1a8c92f948f05a658429ebd02b2391405e8f795972d5e20941ab9017104e3ebc0838115240a4f5a921c82523de0d5c90287a32a8a5384888925f2a79405e8f7882506ae3c2c743881b2bee498440e94cd101e208cb578e191e6e591c3d585fb2b5e52343d0941f25f653847a99545202e3fa478c8d9d1b4e490c41591ef1bfe338483a8d69237157de8f78cbd1049565eacb80a1012a57dc4125597a3de565cb0a880f197a2092acbd59710462014928802f1f9a39949094fcda3de3f3465e88249f9b3f347e294c92b2e00bc743881b104620144129251018e02fc1498285272e3d4c15682a3103a40344049625250652ca7e6cfc52992565c411880524a200bc743881b0ea247bc4088137017e0a4c8e48ee91f9a055c088961b214a203a7e2d597104a208c40291ef1e1632f4764880f1f8a571c40483571fd9565eacb8825278253249f690d52c860a8c1559384a7834f044089597100a225c86591ef104a5a0c40796151e1647642f88813205e209c76983a11af6209c1d091ef104a17c4409902f07263b6cabb4ed3a3de2094b41880f2c2a3c2c8ec85f11026497c8178ed32d3e338c0b08d5326a64242b4fc5f12d3e204a9e0d1ef2b2e2094785889721965a0c40796152782476409b802f029e0c7c18b809f104e0e9441293311f694f066668cc7198a332ca6493ed21aa42dcb215597a3de583c41250cba3de2004b078824ac8700bc05f5687a3de5a1c412569587260e5490291ef06ae3c2cb41961510260f4c7a994a52d2a2024ac496432196043cacb4d7b9c4e55dc0b09082a66340bc8f7925f0be2523c40982ab266241129c2c0a12709515ea2b80c49d0f3a1cb0a828f1af64944aca922b27823b649255653a40a4442940cf792502209a9e4c96d014625ba6bdcd7b10223a5c197882324564f226bdc0311d0e58546bd88232ca60cbc65980c11cca474476c924a9af735eca64803123de41a49158e872c2a47bc4128f0b2b6a570c413881324963b6488850699cca338483480c09af700c46bd832b029d3a1e8f7880f197a209272fd1ef197a209269cd1ef197a34e440753c990223a5c928803123de33346648cc7198a332c40890b7203a4f24a66811119c2397c40790a52c2a3d567aa8fcd2a0257bc05f4cbdad06208c65e8e87199e48ac404808b00665804b1b935fa6be417a743cf531e165a0c4118e87100a494465e92051f76)) (q (ReplayFast.packedGroup 6 0x3c7c83e936d2cc247ac4098ddb258a206c31f91b704c64fbc83d831f1dba5934b2083d92a89494696d881524a238b48588feaab0f1e84ac394bca163217c6854feb9fd6204c96d881524a2533c407880d06ae38b46d58daf21624b7ca4e4feba5b620549288e2d1fd653246854feba7da203496d8815299e203c1ab904924a236bc6d98f1f1c5a3fac6ee8dd72976342c40a94cf101e58548f0880d02ba059c1ab8ccb10be59dcb398255104e0e2cada83771a06341482b8ee92b6246bc1558e10a7db4b6c40a94cf101e20346d78db31e3e38b49f694a51012476440292510066044cade91831cca484c1559166a3b34b6c40a94cf101e4fb4b0a880d10463cd444b880123b2403c8178ecb298a204a9f6d2db102a4fb474794c9299e203c72f8daf1b663c7c7168ea9101241f48f58ddb2d6a206c352863f236d3aa640a93ed2992342a96dd2db1049420e406908310363aa4b108e15009641241178d3702ba3f5a754c80d06963aa296dcf0b01de463272fc2ad10495286a508e5f101d4f4e41282ad27a5403e4138823201e4b6c40983d31b5636bca0693f525e23fbc0d09534a81b503440a52dbab2a36bc6d98f1f25b64fc49fa94c904522052807c20b0426205440992db27e953164068827298a38b48078823102a58549b688091c5a36ac6d78db305224014a5c955329925334ade92629d97208c41383a51c5a084c80282911b5e36cc78f94a510123b2ca5c50bd806605340ab8827217a597c1b181d9216603029f8cdab1b5e4fc29b6cdaf1b663c7c96d91eaa7a74f4c406882526da0d5c6d78db31e3e5544a5288091e72204c08992df2c0642f4a8191829fd72034a52880906ae461472d8fea9e7336bc6d98f1f101a529440483571b56407c7f55551904a4f4c406936d06ae36bc6d98f1f1c5a53248c693ed2aa24b9440992db1e71554641293d3101a53248c68f0b16524db4aa88aaf1ec24ac491b95d327da261c9b1915d1d463934ab38ac1225a4adc52a8f89157a44fc89e91231d1e30641ab8ba724da36bc6d98f1f1b564a047168a4f2afa2ae48a09139229644dc8a9913b2afe499cab9914f15e64b6c79c51eba0fa47aa79ccd0b25be20248f5d6612371454e95892372ba6261c9b1915d1d464adc527957d1572454c8ad92b92b3e28c4724536d904a203ca678f2aa7eb4fb49fa53d3a7a64db440a91ef2a22203ca678824a6db4f4c96d881304024db295bca3b2572567a9e9d3d3101e3caca678824a7a737e46d78db31e3e38b48c291b929925654b308d0b10113d866d78db31e3e38b452e8a5f1bf23d849e994a12a2246148dc94c92cc2342c4045511a5b636ac6d792f11bf236cc78f94a11c5a2094785961510265444b448cbd256e47ac79c88272b1253246859647264a20228f5d6151fde47ac852817702f63b1caa28809237600cc73291091bf94ade4099511256e208c1489481104e521481a83d3200a34dc69e91eaa903208cb4495891b965202a88d68904265444777882723b21ffc6e5882329035204ace53d394be4f4c409881501de4dba9e9cdaf1b6636ac9e994c923193d867b088151fc653248c64f61901e533c4124fe3901e297452f8df91b5e36cc78f8dab1fc64f4c7328813031e08047b08e7d02ee47b27fbc8251fee464cb4491ef298a533c40796151d924764ac485f1104e20448088e1b240a46f4acb8df9103a3e84915900e9c37533c40796152d1247642f89589104e386c7645597a022464cb4491ef298a3fdca67880f2c2a476490291bd0b9e3d4c8c250119fee464ca67880f2c2a5a248f794c523b217c4ac488271d9253342a38e1b2022540c0a6922b1046565ca045011a022173cb2a5409a3265a248f794c51fee533c407961523b2208ca0485f1102256244138e452c565922722c827299e203caca90051c8a3cf2b24c80f2c9240127fbd1932d1253241148825299e203cb0a8ff7279e40fc4084ff7a3262094a67880f2c2a48ac7fb880909fe5984b24959c9fef464ca6488252456208c14893ed1fee3ea486388109f53533c407962b101e58547d48d64a07f464ca648825299e203cb0a93ed1e6a208cb2394cf101e5854992880900660a8c81f4f3da99e585490293251a162022785cf0b23dd533e65e91eea58f00cc96394cf02993b1eb308ec699f73cacb23d20523de5a2478596470ffe209c1ab8cfb19cd591e90291ef06ae3c2cb448cbd101e591c4138f3d2c7a2042b23d1ef1e16482ca64968923e240bc9288cbd101e591c408904d27f652eca138d1b017e0a147f895ef2b7558f6b1e8e27102539865588e41155d5546aa891ef1e5555464128cbd1e55562e578914f2ae6531c5ba92672b16554473053f5ab2a3f52a1bc217286d3fd6408809b04223fd2906d077029944de89b920d27ea2dca812c81501de409299dd33b26c620429e9cdf924c53ec67d893d29e7b20548f78cbd101e3cf49c44cfb902a47bc65e880f2c2a389c8c48cfb0a7649526ccc8152d06203cb0a958929924fb48b382911fed565e1dc8ecaac1f200cb074ccb904a332cacb922b1045565e665959723de0c9c6cc922b064e47bc66590e1199a33246638cc52b3a4ec49028fae9997332c40796af102247bc01781370222055a665ccc71996331466692512d5e204485b91ef2c2a343c74b802f02ae3384b0d90a51ea9) (ReplayFast.packedGroup 6 0x30648c6911115e239847fb8a5f14624dac91b95d31d56559c5608acb1f2244cc8a592b9130e1e8c6d7933b243255fc84a95a32afa2ae48aa90932ae62dc45ba912d227a448c89b915d2b3e4274a5e85f50be6322463c881d20fa3de497d959b0ea21a94b3a8f5323713de62fb88271ef230647ea92c90ba2528ca3d5503a3de208cb4192050be2339ca9088110bee40bc7d788251d1e540c40e8e6f1f6e52944048113216342c485e5503855a20927d7d1ef101e32f44125683a3de5a0c4118825197a203cb0a8faf06ae540cafb960b272a20446d7922b2496206c9d082ad1e0a20746d68ff91c2641dca738dc927de417c8bc55f7904a0aac8f79683104620941ab95f72a063f847629521197a203cb0a8faf22fa492c40d517d904620948f78cbd101e58548be835724ae0ab440e8f951f625ad441188251d8a47bc65e880f2c2a45f41ab925723763ebc40e8f9519a247bc4128cbd101e58549d08813214a0d5c5578823199635fc99995af104e0f4c7938fef02ba059c8178213286e47c4408879723461ecca1d55af904656bc9734ec5902647bc65e880f2c2a46ec85283571f5e332c40387ff100a0ab441392690556334440e83d310363ec49998ec51fde05740b394369f631b847d84fe1aa0647bcb41882506ae32f440796151f5e208c149828f10363f849ea88131b1a3c44171907a9b1b47bcb418825197a203cb0a950322fa0d5c9ea881305260a3c40d8fe105120a148dd8d8d1f5e2abc411948729064ca47909077205638cc9e6825504c220746d690a71dca42946658811029a44047fa80b119f23ff29ead1ef104a32f4407961505260a3c40d8fe11f5e208cb059395102236bc91593d51e4241dca73902b20be4f341318809103a18fc6d69606aa075a0c411922b2a053c463ff88271e2220148f78edd1bbe0b8c6965503a3de209465e880f2a06565473283572bee58547d7814d017a41dca435329a90e0a3c99455f7ad0657dc411922b2a0134b66968f72aa0347bc4128cbd101e5984404885f01da039c07794c92c2a3ebc411920b2a0247847ac881123aa570c92f88271026389c6868ee905ba0b948ce93a1235a57ac0b090829eb347bc4128cbd101e540cb0a8faf1b5e3d649068dc0abef53248f788252bee202408993d0abef53248f78cbd2b8e203a9e8d1ef197a203cb0a93d0ad0747bc96e8291064e5a0cafb91472122203c4048faf2cc24c940aa8d471e6a532c41295071dba204cb05960f1021532e1ab88249e6b3cd4b41880f25ba451c8f795f7101259848dd90a51f5e492cace94cb22c20c9c8488291248a209c8fe9415102249ec2b9900106ae2092800d1ef24ae400279acf351049400601e881b23de4004b3e838d103a1e543c787990c7e36d4886500187f20fcc7f790011ea63454a508d26a48b47bcafb88092d064b748a383271f5e4c9414888251e6a541c4009244ac1f47f44128f352c1e3064b418aaf101e322496e914726c631ec14894c901de039c0768b292b125a2452f95791fe6225cb4383ab18b62dec193838d070e45bc8e8825505c22e9c1c983951816511c91b95d3146257dc6e68e9b25723ebc75594212a4a3bfc6a881db203a28948b0956714a646645c88acb147202ec5608cb921a6261c7488eac9fe74b7414883271fe5583eb078824aaf34b741489578a3fb0a4496e9579104d4b9e40887a91b5e384a96ec82525ba4b9c8fe52dd81de4b9c40a518d96523c2c5954f119e224814149918d23de32f4148880f10465854992880923de4b749af518d90be463440a4f119e22217ca678f6b102633ecace902527e62042788d1ef2b3a3fdc8888812a31b3c2c8c654cf90be533c8c64f6b9ed6205267dc80f0522208c44e8cfaa7e7203c2e093f31e21429e9b190a71021582eb05880ea7e73fdc8f7881527e6462c40853f39fee47bc40a880f0ade46ec9f98fa3290e41dca1553f3901e15bc8dd8e6527e613fc40480331fee47bc40a93571cba206a9abc80f0ade46ec27f880900663fdc8f788150a0253349ab814d20ee3564407856f23763fdc8f788152d4a3d640778fa3233649d4a8b4ff79fee4e9440a9689104a32f440796151eba209c97392c51036591c9928faf101200cc78a8f49102248ac8fd4f498a0213e440a96152c8e4b9cb44910125ba38cc7a48f9d20793c5640796151e2a45f487c881119fa36bc96e814d1c2641dc6e04f5da74a20544128cbd101e58547ae53a5904a3c2c7954ff79fee4e944078db310493fde4028f2aa74b20949d294c91fee46346b98f0b205e56fa9d2cff71e5640bc9d24db3a99e3caa8c5c0ef1e16462a6d7c8251b5e0ab440e4daf9e5620946d78db31e3e4b6c6fc94a123de38b4a67880f2a2247ac8c288092992342a96dc82525b6205472f880d299e203c9f683571b56208c9d7881b27a636bc6d98f1f101241f48f5863f1bb648cc8db53d3901a0d5c96d88151b5e36cc78f93d325be52829e9d2db102a36ac4118f3527da20341ab82ab1c5a31ec9e98c892a86366431394cf101e412485892871e72204a6d5d3ed25b6205440683571cbe4f4c6d78db31e3e38b46d5936d101249443ff8c89104e550c63c83a5232a396ca5094252992407cb4a5195901a4654093810f27b23eb2b4ac357299e203c40996951ce14db6a67880f2c2a20341ab8daf1b66))) (q (q (ReplayFast.packedGroup 5 0x498415592732806574c62d92690ad220745d392d92886206c2b692df22ba41d491a95a51ba61c64ac38dc71b253ebe4118faf104a4634b418e61225a47bc7fb8a5f14624dac91b95d31d56559c560920506ae53348ce8af1226a448c785902f22e2306464487a30f4231e4915952123e247844c38d71283e492c40d8daf10222b242b78f912266452c89b8db11d4254f49ce904123c650b47a982ad0556500cad19219103a4574abe957f23d6567c55c8b75212a20248aa905f258e0c7c9a18ed12b3646643c98e5b20ea37647b64db19b5e2044a6691ef2d06208c7d788252456492c40d87a11c8236c4a568cd3258e41dc8158f53055a20240a68263103a5984b12907d2cb647aa6d7c8231f5e2094785902f2d0647bc1ab922b23c25324a9092051fee53348ce87a31b5e3d4c15682a3103a342c404907d1eda4a4c84b519da33a07c48c4529390463ebc4128f0b205e0ab440e82a31ea653348f783572d063904a9091e12992492c685881b1012334cb30962520fa18fc83b929327de491a84bd09710463ebc412918d2d0639848f78ff714be28c49b592372ba63aacab38ac1225a4ae45128a3914aa3e2455e913f227a448c5789133229644dc6d887a31e1640bc8b882ab28860ab45d3881d05463d4c6d7933b299a30643d092051596339c797952123c244844c394c92afe492cad1915d1a16425440d8b7b2afa567c404941b157259847ed91eb16de45542ef8b852126562c5238ba12ae639248ac8b6b22b62e0491d8b9d22a248f484e8efb0fca4a4a84ec827213a579ca5e509790463ebc412918d2d0639848f78ff714be28c49b592372ba63aacab38ac1225a4ae45128a3914aa3e2455e913f227a448c5789133229644dc785902f22e20ab440e82a31ea61e8c6d7933b299a30646448c79240a425c5658ce71e5e54848f891e12242261c6b894c9283e55fc92595a322ba342c5ba9095103655f4acf880915724554a738efb2b361e4ca5954e790125984a73509790463ebc4128f0b205e0ab440e82a3299a5a0c8f790972456492ca9091e1103653246e58cd31a16539e81594e71c824aa49498fbf215e4932a66c8231f5e2094785902f2d061e84720920523de53348d08ce1273e2044673952123c253248f781131012041c6708115299a0d5cb419205055a52ec40e907d23fe53848c48fa5017e353c71983cf05c648e41c5502fa3de20941ab9683205e206c6609544a05f17c48f788232d0617dc2fa85f31f5e2094720902f299a044c670961b273e5a8c404502f904a0ab47d791ef1046209481785f70be22044b41920519ce5484a8188271f6e42c440496612496) (ReplayFast.packedGroup 3 0x44bc9ad9155212655cca63947d17422e748ac91571c3a307465f8c1b21b650645cb924127b648f48a1943326993a368f788231f5e204c88888270ffe548474692e515e65a0c73092050bf647c4b2996892a5e297c72088250f4643ec8c68f0b2a8a45c48f08d2520da3064a64941f25f61e2c6ce82ab28865ad46858c5b25b256dc40495872cc25892888d683240a44448f75653a3de594c4078cbd1049594e56491ef1f5e204c9728af310465a0c730920514621e8441287a32ca6463478583571bbe209c74691711ea653848c4952123e24784836917f0f56306478c8d25130e4b0c6b8941f0f1636746d38a5f1bfe)) (q (ReplayFast.packedGroup 2 0x417cae388089a730c5418f8d38a31b204cb41920523de54bc412918d15e639849728a3125725554afc8ac11f2244cc8a58a532222209c3ff9521130e4d8cad18eb9157a3cbc890957f212a43ecaa28d250f461e84a648e8f2d6a306440d8b7b20060aaca218d0b2c8e20745d392d914be4574abe959f1572) (q (ReplayFast.packedGroup 1 0x47bc96e959ca3df47bc7d79615101e32f44124faf90465a0c90291ef1f5e204c88888270ffe3a344088acb2a5e20949e490fb1e163d4c8c6920b1a72) (ReplayFast.packedGroup 0 0x7959683240a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000100001000000000100020002200000001101020002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000100001000000000100020002200000001101020002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000100001000000000100020002200000001101020002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 48, 56, 60, 93, 97, 113, 128, 168, 188, 252] 0x1000000000000000100001000000000100020002200000001101020002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 46 ≠ false
    have hv : Q7.OrbitH7.ext p d 46 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)

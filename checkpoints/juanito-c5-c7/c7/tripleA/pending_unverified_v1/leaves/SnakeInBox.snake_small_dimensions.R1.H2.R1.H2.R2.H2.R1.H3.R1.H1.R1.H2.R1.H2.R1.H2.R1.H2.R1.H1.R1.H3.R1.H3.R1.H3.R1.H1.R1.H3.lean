import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xd4da2342)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x107151) (leaf 0x13c848)) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1776e72a2)) (leaf 0xf21a42c849)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x129822)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x144858)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x113e2026a)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x19a23445885) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x12681c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x134e624c2)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x108e0a412)) (leaf 0x1c236464899)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x2bf)) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xf25dd3b8)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x15b6af55c)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0xb214424845) (leaf 0x11fe38270)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1422644b895) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 10 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(bitC h 39 0 3 (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(start h 7 (by decide))⟩,(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 48 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 44] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xd95ab354)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13065927a)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1025fd260)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1857032aa)) (leaf 0x1622b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xeddd43a6)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x15069928c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1378be)) (leaf 0x1ea394718c5)) (.fork (leaf 0x13225449885) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xe25bd24e)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xda19431825) (leaf 0x13de744e6)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10de14266)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x12e23c44887) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xf75e725a)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x1696cb29a)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0x125e44486)) (leaf 0x1fa3b46686d)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 11 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 17 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 40 4 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 33 5 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x124898)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12d6534a4)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xfedf625e)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x17e6f52a6)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x12a824)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x14be9028a)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x13683c)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x340580a012223044010) (leaf 0xbe57523a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xdfdb836e)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x140850)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1338b6)) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xf4de23c2)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x1626bd296)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x12363f272)) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b22644b819) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 35 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 44 4 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 13 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 19 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 32 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xdbdb024a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf216424819) (leaf 0x132e5e27c)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x105603404)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x158900)) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xf05d93b0)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x1546a128e)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x11d633270)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13225c49817) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xe5dc4250)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x14267d284)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x110e1a268)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x15222442809) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf95eb3d4)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1706d929e)) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x128649490)) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1422744d88d) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 37 3 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 18 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 15 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 20 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xd5da4346)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12c6514a0)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x12f82e)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x17aeee2a4)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xe9dcc252)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x14968b288)) (leaf 0x2023fc7e8f9))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x114e2226a)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x19a2b446885) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xdedb636a)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x136e6627e)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10a60d418)) (leaf 0x1c23644c859)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xf3de03be)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x15eeb6294)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12163b272)) (leaf 0x1f23a454869)) (.fork (leaf 0x1422644b889) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 28 6 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 13 3 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 49 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x12589a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13165b27a)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x131832)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x15787e)) (leaf 0x1fa3b45e8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x12b826)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x15369f28e)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x11b62f26e)) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2644a885) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xe45c124e)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x142854)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1348b8)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x13224444885) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0xf85e925a)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x16ced229c)) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x126e4648a)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [86, 94, 118, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(inc h 20 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 33 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0xd85a9350)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13d8ca)) (leaf 0x1111f5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x130830)) (leaf 0x1e238468891)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x181efc2a8)) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xecdd23a2)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x14685c)) (leaf 0x2023f4708c1))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x117e2826c)) (leaf 0x1d639c71863)) (.fork (leaf 0x1a625c49883) (leaf 0xc057923a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xe0dba372)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x13ae6e280)) (leaf 0x1fa3ec5e87d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10ce12266)) (leaf 0x1c23746d89d)) (.fork (leaf 0x12a23442805) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xf5de43c6)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x165ec4298)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124e42274)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x14226444819) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(prev h 11 4 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 36 1 (by decide))⟩,(bitC h 57 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 17 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [125, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 66 [70, 74, 2] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 19 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0xdcdb224a)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x133e604be)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x107607262)) (leaf 0x1f23846c8d5)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x2b7)) (leaf 0x2023f4708dd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xf15db3b4)) (leaf 0x1822f45683d)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x1576a7290)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x11ee36270)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e2644b817) (leaf 0xc6d8630a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xe75c7250)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x144e82286)) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1358ba)) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1922a444809) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xfadee3da)) (leaf 0x1ba3346588d)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x173ee02a0)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0x12964b494)) (leaf 0x1e23bc748d1)) (.fork (leaf 0x17a2744a81d) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(start h 3 (by decide))⟩,(cycle h [110, 112, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 18 5 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 47 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 42 4 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(prev h 21 3 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xd55a3344)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12be50278)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xfc5f13e0)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1528f4)) (leaf 0xe21b42884d)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xe8dca252)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x148689288)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11462126a)) (leaf 0x1c237c688a1)) (.fork (leaf 0x19a2b44888d) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0xde5b524c)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13f8ce)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x109e0c264)) (leaf 0x1f23846c899)) (.fork (leaf 0xfe1ec3783f) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf35df258)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14a8e4)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x139842)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1b22644b895) (leaf 0xc958b240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 10 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 35 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [38, 40, 54, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 16 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 43 4 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 13 2 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 49 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xd9dac356)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x130e5a27a)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1035ff260)) (leaf 0x1ea354698c5)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x188f0a2ac)) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xee5d53a8)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14785e)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x11a62d26e)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2744c895) (leaf 0xc257d23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xe35bf24e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13ee764ea)) (leaf 0x1fa3b46e87d))) (.fork (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x10e615266)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13222443885) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xf7de825a)) (leaf 0x1d234464849)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x14e8ec)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x126645488)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x3605009912c25044018) (leaf 0xd0599244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(prev h 11 7 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 30 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 14 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 94] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 33 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xd7da8248)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12de544a6)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xffdf825e)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x1548f8)) (leaf 0x13225444885)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xec5d1254)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14ce9228a)) (leaf 0x2023f47c8e1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x116e2626c)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1a625449883) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xe05b9370)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x139e6c280)) (leaf 0x1fa3ec7a8bd))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10c611266)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x12621441803) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xf55e33c4)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x14c8e8)) (leaf 0xb21240c809))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a8c4)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1422644a819) (leaf 0xccd92242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 35 7 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [66, 68, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 17 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 29 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 13 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 39 3 (by decide))⟩,(up h 126 [125, 122, 94] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 19 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xdc5b124a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x13365f4bc)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x106605262)) (leaf 0x1f23846c8d7)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x2b3)) (leaf 0x2023c4708d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf0dda3b2)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x148860)) (leaf 0x70060))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11de34466)) (leaf 0x1d239c648a9)) (.fork (leaf 0x16e2644b887) (leaf 0xc5d84306))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xe65c5250)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x143856)) (leaf 0x1fe3ec5f87f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x111e1c268)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1922a44c889) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xfa5ed25c)) (leaf 0x1121cb)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1508f0)) (leaf 0x820f41081d))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x128e4a492)) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x17a2844e81d) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(start h 1 (by decide))⟩,(cycle h [104, 112, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 18 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 47 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 15 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 21 2 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0xd65a5348)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12ce524a2)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xfddf425e)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x1538f6)) (leaf 0x1f23643c859)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xeadce252)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x14585a)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11562326a)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0xdf5b736c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x137e6827e)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x10ae0e41a)) (leaf 0x1f236464859)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xf45e13c0)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xe21b428831) (leaf 0x14b8e6)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x12263d272)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b22644b889) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [44, 60, 108, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 28 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 13 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xdb5af24a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xb215424819) (leaf 0x13e84c)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x104e02262)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x18c7112ae)) (leaf 0x1822fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xefdd8256)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x153ea028e)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x11c63126e)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13a25442815) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1288a0)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x14167b284)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x10fe18268)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x19226444885) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf8dea25a)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x14f8ee)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13b8c6)) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 37 0 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [93, 94, 95, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 18 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 46 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 30 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 41 4 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xd8daa352)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12fe5827a)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1015fb260)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1558fa)) (leaf 0x1c236450899)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xed5d33a4)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x14f69728c)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x118e2a26c)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1a62cc49883) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x12789e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13be70280)) (leaf 0x1fa3d4768bd))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10d613266)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x3105209411021441004) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x12d8aa)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x14d8ea)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x125643274)) (leaf 0x1da394668ad)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 11 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 23 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 17 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 45 4 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 29 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [122, 118, 94] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xdd5b324a)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1346614c0)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x108609264)) (leaf 0x1f23646a899)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x2bb)) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xf1ddc3b6)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x157ea854e)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0xb214424847) (leaf 0x11f637270)) (leaf 0x1d2394648a9)) (.fork (leaf 0x16e25c49817) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xe7dc8250)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x145e84286)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x11361f26a)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1962ac4788b) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x151872)) (leaf 0xfe1ec1f83b))) (.fork (.fork (.fork (leaf 0x1a21c428849) (leaf 0x129e4c496)) (leaf 0x1e23bc74871)) (.fork (leaf 0x1ba2744681d) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(start h 5 (by decide))⟩,(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 18 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 44] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xd55a3246)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x13c8c8)) (leaf 0x1e23a468871))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xfc5f125c)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x152874)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1298a2)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1448d8)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x113e2043e)) (leaf 0x2023846f8d1)) (.fork (leaf 0x19a2b44688b) (leaf 0xbc571238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x12689c)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13f84e)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x10960b264)) (leaf 0x1c236464859)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x63e)) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12c828)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x14a864)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x19216424845) (leaf 0x11fe3846e)) (leaf 0x1e23a454869)) (.fork (leaf 0x13225c4a889) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(finish h)⟩,(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 49 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 100] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xd9dac248)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1306594b0)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x102dfe260)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x15687c)) (leaf 0x1e23a4588a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xee5d5254)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x150e9a28c)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x119e2c26e)) (leaf 0x1ea394718a5)) (.fork (leaf 0x13a2644a885) (leaf 0xc1d7c23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xe2dbe24e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xea19431825) (leaf 0x13e6754e8)) (leaf 0x1fa3d45e87d))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x10de14426)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x12e23c43883) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xf75e73cc)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14e86c)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x126645274)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 30 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 14 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xd75a7248)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12de54278)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xff5f725e)) (leaf 0x1c234466851)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x154878)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12a8a4)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14c69128a)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x11662526c)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1a625c4a893) (leaf 0xbed7623a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xe05b924c)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1408d0)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x10be10266)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xf55e3258)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x14c868)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13a844)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22844c895) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 11 2 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 35 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 29 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 13 6 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xdbdb035e)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x13365f27c)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x105e04262)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x18ff182b0)) (leaf 0x1c2374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xf0dda256)) (leaf 0x1fa2f45d83d)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1546a1540)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0x11de34270)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e27c4c897) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xe5dc4386)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x142e7e284)) (leaf 0x1fe3ec6f87f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11161b268)) (leaf 0x1c237c6785f)) (.fork (leaf 0x15226448889) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x12e82c)) (leaf 0x3943a86d0ce1963084504a)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1706d95b0)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x128e4a276)) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x13a26c4a88d) (leaf 0xd2d9e244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 15 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xd65a5246)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xb215429845) (leaf 0x12ce52278)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x12f8ae)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x153876)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xea5cd252)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x149e8c288)) (leaf 0x2023fc7e8e1))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x114e22442)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x15a2344280d) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xdf5b724c)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13766727e)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x10ae0e264)) (leaf 0x1f236464899)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xf45e1258)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x14b866)) (leaf 0x1201c02803))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x121e3c272)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1422644b819) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 10 7 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 28 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 13 4 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xdadae24a)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13165b4b4)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1578fe)) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x12b8a6)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x15369f53c)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x11be3026e)) (leaf 0x1de39c718a7)) (.fork (leaf 0x13225442815) (leaf 0xc3d8023c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x128820)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1428d4)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x10f617268)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x15226444885) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0xf85e93d0)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14f86e)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13b846)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1762744d81b) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 12 2 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 46 5 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(prev h 20 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0xd8daa248)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12f65727a)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1308b0)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x15587a)) (leaf 0x1d232454889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xed5d3254)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1468dc)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x11862926c)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1a62cc4b893) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x12781e)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13b66f280)) (leaf 0x2023f45e87d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10ce12422)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3105209411822042804) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12d82a)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x14d86a)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x124e42482)) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b226444819) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 29 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [128, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0xdcdb2362)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x108159) (leaf 0x13466127c)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1328b4)) (leaf 0x1c23646a899)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x2b9)) (leaf 0x2023fc788ef)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xf1ddc256)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x157ea8290)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x11ee3646a)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2644b817) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xe75c738c)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x145683286)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x112e1e26a)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x19623c4688b) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xfb5ef25c)) (leaf 0x1ba3346288d)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x173ee05be)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0xe214426811) (leaf 0x129e4c276)) (leaf 0x1e23bc748b1)) (.fork (leaf 0x17a2744681d) (leaf 0xd3da0246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(start h 4 (by decide))⟩,(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 31 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 42 5 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 28 2 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xd5da4246)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12c651278)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xfcdf225c)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x10c177) (leaf 0x17a6ed2a4)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xe95cb252)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x148e8a288)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x114621440)) (leaf 0x1c23746c8a1)) (.fork (leaf 0x15a27446885) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0xdedb624c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13666527e)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10a60d264)) (leaf 0x1f23846c859)) (.fork (leaf 0xfe1dc3783f) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xf3de0258)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x15e6b5294)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x19216424809) (leaf 0x120e3a272)) (leaf 0x1f23a464869)) (.fork (leaf 0x13225c4a819) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 38 3 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 49 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 4, 100] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x12581a)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x130e5a4b2)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x103e00260)) (leaf 0x1aa34c62895)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x188f0a612)) (leaf 0x1822f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x1478de)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x11ae2e26e)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13a2644a815) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xe3dc024e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13f6774ec)) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x10e615428)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x15226444887) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xf7de83ce)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x16c6d129c)) (leaf 0x420740c815))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x126e46274)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [86, 88, 94, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 14 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 40 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(prev h 20 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xd85a9248)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13d84a)) (leaf 0x3e83e07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1005f925e)) (leaf 0x1c234464851)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1816fb2a8)) (leaf 0x15229444885)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xecdd2254)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x14d69328a)) (leaf 0x2023f4788e1))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x11762726c)) (leaf 0x1d639471863)) (.fork (leaf 0x1a62cc4a893) (leaf 0xbfd7823a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xe0dba24c)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13a66d280)) (leaf 0x1fa3ec6e8bd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10c611420)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x18a25446885) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xf5de4258)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1656c3298)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x124641274)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22644a819) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 13 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 39 4 (by decide))⟩,(up h 126 [125, 110, 94] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xdc5b1360)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x133e6027c)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x106e06262)) (leaf 0x1c23646b899)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x2b5)) (leaf 0x1c237c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xf15db256)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x156ea6290)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x11e635270)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc6585308))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0xe6dc6250)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1438d6)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x13583a)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x15226444809) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xfadee25c)) (leaf 0x1a23346588d)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1736df2a0)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x12964b276)) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 12 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(start h 2 (by decide))⟩,(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 47 5 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x124818)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xb215429815) (leaf 0x12d653278)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xfe5f525e)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x17def42a6)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xeb5cf252)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1458da)) (leaf 0x2023fc7c8e1))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x115623444)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x15a2744680d) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0xdfdb824c)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13866927e)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x133836)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xf4de2258)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x161ebc296)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x122e3e272)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13225c44819) (leaf 0xcbd90240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 35 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 28 7 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(inc h 13 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 19 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 32 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xdb5af35c)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13e8cc)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x105603262)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x158880)) (leaf 0x1fa3ec5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xf05d9256)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x153ea053e)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1388c0)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16e2644b893) (leaf 0xc458123c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xe55c3250)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x141e7c284)) (leaf 0x1fe3ec778bf))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x110619268)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1922a444885) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf8dea3d2)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x16fed829e)) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x128649276)) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1422744d895) (leaf 0xd259d244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 12 3 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [93, 94, 125, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 46 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 15 2 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 20 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xd95ab248)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x12fe584ae)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x101dfc260)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x184f022aa)) (leaf 0x202384608a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xeddd4254)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14fe9828c)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x13783e)) (leaf 0x1d2394718c5)) (.fork (leaf 0x13a2644a893) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xe1dbc24e)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13be704de)) (leaf 0x1fa3d46e8bd))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x10d613424)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xf6de625a)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x168eca29a)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x125e44274)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [80, 96, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 14 2 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [122, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 20 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xdd5b3364)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x134e6227c)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x108e0a264)) (leaf 0x1f23846c8c9)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x2bd)) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xf25dd256)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x15aeae55a)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x19216424847) (leaf 0x11f63746c)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xe7dc838e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x146685286)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11361f43c)) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x15a23445885) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xfbdf025c)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x176ee62a2)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x12a64d498)) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(start h 6 (by decide))⟩,(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 48 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 100] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31f615b82bf184931ee3528061026d31e65218c33148931ce4848c3112152d26494812112553196630883b18ca2d22630cc5d18c231ca632cc6118ca202262ecc7718ba1fa2630cc5d18c21fb263bc7e10fc631d663a86a1074e0eb434f80670d3931d603580630d3a0eac34f4c73900a206c40e8bcb0ffd317662e8c570fb1317662e8b4d0f91317662c8c5d0f7131666388c590f4d31c63cf87a118d731ac350838f0d4531ae025869d07161a8a633cc6318ce223a631c881186e220a633cc6718ca318443e886b10da31bc631881f100e20243fb87f90fd61f843f1807f07821a7a631cc2f18ce316462e8b4d18c2315c43e8c6f10fe219c63688531072318c3d387b918d61f243ec87ec98df21b4435880f0de22042636c86d10d6210437b884298d7316462e8b4d18ae21b443588391076209c414881b100a318c3d387b90f921f643f487e10fc6027c1f786a098c720a4413886d10d61e7c3d080a107e21a82633cc2f18ce21a2617c85b185e2172633cc6718c2319442b88591082210c63187eb10122d2441c8c69904e1bcc4144b499692207a631c84310821f8437687e298cb318463287f098c3318462b87da98c331845a687ca98c3317463087ba98cf31646334c5d98b231743d44c5998b2316c3ca4c5998b230a462a877f0f021ddc3bc87690eaa1d3c368875098cf319c62e8c6118ca315c5a6883f1692207c41e8829104e1ea43dd87cb0fb61fc440487eb0fda1f843f187d90f921ee43d3879f0f42029c1f986a09693319462c8c5b18ba31845a68c5717962d2462f87ef0efe201c3ca88210f52200c3dd87eb0f961f6a632cc6518ae1f72632cc65169a1f32632cc6118ca1ef2630cc5d18c21eb262ecc5d18b61e5a62ecc5918ba1e1262ccc2918b21daa614c76318521d9262fc81118be203a633cc6718ae2d346328c6118b631744118825101e20445e5880716921fbc3ee87cd0f7a1eb43cb878318bf1ddc36b87789693204440787e10dd21f8a5e5c811101e1fdc37787f898cf319c6308c6518ae2d3462d8c59101620343fb87f917961e5c3d687bd0f9a1f743f787f10fc21f8c3ed87cb0f761ea43ca8b490ed61dfc3bb877901020f0c34f4b498ec62d243b24bcb98ba31643c187850ef21dac5e5876498cf319c62b8b4d18ca318462d8c5d18b231543f987f50fc21f743e687bd0f561eb43cf87970f061e143bb876d002e1d3c3aa4c6198b631843cc4c5b8f1a30ac3c74c6798ae319c3ef4c578fa230d43e94c67969a319c3e74b4d8f8230b43e14c6798ca319c3df4c6598ca31843d787b10f3e1e643c68b4d0f1d319e6338c650f65319e6338c570f39319e6338c5b0f15319e6338c5f0ee9319e6338c630ec1319e5a08b3f0e99319662b8c610f35315e62d8c570f11316e62f8c5b0ee5317e6318c5f0ebd318e59f8b3d0e95318662b8c5d0f0d315e62d8c570ee1316e62f8c5b0eb9317e59e8b3b0e91317662b8c590edd315e62d8c570eb5316e59d8b390e8d316662b8c550eb1315e59c8b370e89315659b8b350e8531466288b0098a72bfc628c6b715f9311662289d0989f31144e74c4d988a2732625cc451395312662289c8988f271c622c6ad1389310e0048713001531060048711001530fe004870f001530f6002870b000d30ee0028709000d30e60028707000d30de00486f9001530d600286e5000d30ce00086e3000530c600086e1000530be00086df000530b600086dd000530ae00086d9000530a600086d30005309e35c86af0d91309635b86ad0d8d308e35786b90d89308635686b70d85307e2e8800a983b173c0054c1b8b9a002a60cc5cb0015305e2d6800a982b16ac0054c138b52002a608c5a70015303e2d1800a981b16840054c0b8b3e002a604c59d0015301e2cd800a980b002c2cc80089807002c2cb80089803154c0034bff8aa2001a5fec54f000d2fee299800697f314c40034bf78a5e001a5fac52d000d2fce294800697e3149c0034bef8a4a001a5f6c523000d2fae290800697d3147c0034be7800e14740024be58a0a000a5f1c41300152f86208800a97bf103c0054bdd873a001a5edc39b000d2f661cc800697af0e5c0034bd5872a001a5e9c393000d2f461be8002979f0dec0014bcd86c6000a5e5c36100052f2614f8008978f0a740044bc5853600225e1c29900112f0614b8008977f0a540044bbd852600225ddc29100112ee613a8008976f09cc0044bb584e200225d9c26f00112ec61368008975f09ac0044bad84d200225d5c26500112ea61318008974f09840044ba584be00225d1c25d00112e86004825b00152e7e1228004973b090c0024b9b848200125ccc23f00092e5e11e8004972b088c0024b93844200125c8c21f00092e3e10e8004971b086c0024b8b843200125c4c21700092e1e10a8004970b084c0024b83841e00125c0c20d00092dfe105800496fb08240024b7b800a081c0034b79800a08140034b77800a080c0034b7583de00025b9c1ed00012dc6085800096df04240004b6d81b200225b5c0d700112da606a800896cf034c0044b6581a200225b1c0cf00112d86066800896bf032c0044b5d817a00025adc05900092d6602b800496af01540024b5580a600125a9c05100092d460218000969f01040004b4d807e00025a5c03d00012d260148000968f009c0004b45804a) (ReplayFast.packedGroup 6 0x38e671c86bd134213244cf4e3b934236c44cf4e39934236bc4cf4e3794d230e45354e359c6a1acc35a855f153538d671a86a11536094454c4e359536159c54c4e33958630fc5624e3195aa380c5694e2f95b6310c56e4d2f96362c746978e2d8ca21aa2697cb1d1b462c6a70bcb031c2e1aec6978b049c2f2c0c3068b049c272c2c5868e131b3b367435e4e139c26385c35d4e2b822a04da714c11d0265389e1d08c229c4b353c6744e2399f618746714de793a613644ea4b7780422de6008800d0d7d35de6bb84790d552dee3508b7b16f22ddc0b38de69c4312943534e1f83221aaa70ec6a118d60e246c2805f0d39386e61e8c229c33122409386a69c2f2c2c17b8b0c9c2b2cac5964e13961633ec5864e1182b61aa2707cb5b184138361f0869e9bfb1a7c0308dfc9bb71a741af83e117b2376a705c1b70d7d37de6fb86bc9c131fdc1dc87f89c0f22a421988aa9c0b10bc3604e0385120a3435d85c70d61380635985010e6213fa6ffc6c1085e0d9c22b4dfd806a360a6fdc35b0d3937e60bb817102f21af43538df78c3a37ba6fac6bd1b3a37ba66fc1cb0d9e337a6f9c1ad03661afa6f8cc5b18e137be34286bc9a47137c6914ded93a6138c4ea4deb93d627b40d881bb0d7d37a608a8c969bcf1a846de8c2100ba02e26f2c1650d4612e43554dd59baa37426f1cb8b1b2d3786354811f012605726efc6a91b7a308408f81549bbb0ebc6edc3b71845376602480691b09375e34386bc9bab1acc38c85029ba71af4340872b0d0d374628086b29b9f1a0435e4dcd9b0a372e034869c9b5b0f7c34f4db19b6236b26e4c5150b11371e25f84c30d5204543534dc5890a12040ca4dc3894e1a9a6e0c1390d4936fe1ba85c5089933d61428cf50d6136f60498099184136ee35d854519f618f26dcc50d0b5e18126dbc0ef01da30926dac6a5022a04e26d9c4eb09de1b026d8c18309821aa26d7c17f030a1aac6d6c4c50d4d2fd635a858d17ea16226d5c6a1016a1b9c05b4d9d9b3a18ac3534da98d42012405a4da783c61aca6d2c0f71849368e32483310d7936860f286b29b3f18fc35d4d9d99f60bf435d4d9b81761a826c6c3e70d3d2df65be8d8c9b3318e435d4d97828a1a9a6cac5c30b7e364e18c86ba96a7106c3514b558d4e2d545a981449b2305643544d8f8bbe1a8a6c6c6b30352078a6c5c253049e1ad42c4850f0d6536261b5844c99bb0b8466e86ba9b0f06740f14d8581661a826c1c0870d3d3606355810d032935fe0e486b09afb17942f18c269af717bc2f88c269a1f10a46874d798a2a145c16a4d77822611e40c64d7582c635ce0bb81929ae3353c16d4d6f8a9a35b611a86b099171aec3468c8a99131aec3478c889ad710b423b84549ac3358453d4d699ac229e26afcd5f159d359e6b08a7c9acb358453f4d639abe2b426b0ca75187629da6afcacb18822b3268fc4631a3d34d669a8a929abb34d45484d5b9a6a2a526accd35152d355e57582c115d93556305860d1aa704c43524d51987e099a6a7c2b9056230926a6c1490d4d352e35282df026135260e886b09a571af41a58d2b057230926a3c5c50b921ac40fc8d45839e1ac26a1c50b0b1135062e285c9039a1ac269fc22d044e308269ec6bd170a2e241a74c998d521a9c2468c989a7710cc07986a69a73155c2ae8c229a6f1a9408a8c969a6b2a3461e8a8e9a670dac698c41708ad34be1738d2d8c2a1a92695c34b17820d3a694c63d0d75349e35a85130aaa162c692c56f1845348e30485650a55348634186bc9a3f11746134d1d808e011435f4bb39766309268dc02f06e21a72683c5351a0d346625d86a29a0f1af434485391a0d345e2f082ad0d65345606384050d41344e16d870505ad34462b48c229a1f10c46134d0d80c21a82685c3bd0949342635e86670af61a0a683cc230ad2341632286829a0716cc2dd8c269a03117c2338c2699ff1ad42b485590b1d33f628b86b499f7189430f86a706021af267cc253049e162428586b299ef01840984cf5850e0a241ba844c99e701940434cf18b161ad2677c41f082a309a676c44f089a2f7c20f8c2699d70c9432986bc99d30d4435e4ce798823092672c1370d49338e1a786bc99c31a9c077814699bf074c3584cdd8c220bb43524cdb8d56043c0ca4cd996662d0a63ccc79149d335e63c8a4c99ab31e45254cd398f22922668cc79148d31ce6398916999f31cc48a4ccd98e6244a665cc7312213326639890e998f31cc4864c6798ce229a631cc6311193316631888a9987318c4444cc198c6221a65fcc63110930be6178866997b30bc4324cbb985e218a65ccc2f10c132de617885e98cb319442a4cb598ca214a630cc61106d32ce630883498bb31744004cb198ba1ffa63bcc770fcd32be63b87e498af315c3eb4cad98ae1f525a6cb4d0f8d32ae5a687c498b331643db4c7198e21e92654cc710f45316e62d8792994f316c3c84c2998521da2652cc290ecd315662a8756994731543aa4ca1966a1d0264fc6b90c2d327635784f299371adc1814c998d6e04a25f6c6b50b12162c5f687371845325e09d86a4992b1a7400e86cb003d324e011869c9923051c3534c8f82e2051a646cc7500d20f741b6869c99171aec644c61d0c75321e3558169032532162158435184d320e358850f0a361acc640c19d039131fe305860d026d)) (q (ReplayFast.packedGroup 6 0x3a1e4a08cab995624b2742ccab126131ce4838c72999f24146674d5f9206333a666c9011999358e47f8ccc999723f46654cc991f6332a718ce31199138f647b8cc8995732ac71e4e3191f232ae65588de9d03238c655ccab118938be4648cab995622b273fc8b1195732ac44a4cc199562262662c8771989330e43a8cc29c2f385c6604cbf90e23302655ccab197d385e6558872997b214465e4e77909e32f265dc84d197532e64258cba9be337c465c4cb7908e32e2655ccab196d37c64248cab995620aa62fccab105d317662e8c5e996332c462f4cab902632ac3fd4c29985237c266ccb2f19b1384e5988cd8994b1cf46524e758e7e3292628cc511ce9314e6298e1298a3314473b4c5398a6385a741ce831cfd38ce7198e2e9d073a0c7404e339c6638c2741ce831ac538ce7198d5e9d072b047414e33957e38ca744ce891d093a2e7458e869c6f38dc71a4ea39d463a82744ce891ab13a2e7458d5a9c6f38dc69a4ea39d463572744ce8915153a2e7458a889c6f38dc5434ea39d462a12744ce891ac93a2e7458d669c6f38dc6b04ea39d4635a2744ca671d113a2e5328e8a9c6f298c71b4ea394c23a8a623c9b1188d3a467488e7a9d273a4c7464e959d2a3a3a755ceab1d4d38ee71d8e389d4b3a944bd8ea89d5b254c7564c7398e639f2667cccf1d3933366668e9e9997332c7594cc999923ad271ece3d11ea331a65fc86f197d32de4228cb698b3316463b4cab995632ba62ccc5918ad32ae6558cac98b331645a64cab99561ed4654877b194d32966528ca10ea538b66d18e2c9e6b39743584de59bca12cc3544ddb9bb61a7a698c0351a6132360308c8c9c3b0e3470e4dcd871a3732729c15f1ca53cce71586a49c9f05dc7274e299c521a92691cc391a45320e28a8c829e6331ac0264d759aea1aaa797cc3500b530ce61981f09e5b05743544f2b82ae1aa2794c34b0d7930c661884749e4f11cc3514f2589a21aaa791c1e90d653c8618b86ba9e3f19fc35e4f1d8cfa1af278dc01f0d393c6625086a69e2f18ec35d4f15893e1a9a789c4a90d4d3c4625386a69e1f128c3534f0d8b221ad2785c58d0d693c262c986b49e0f163c35a4c9b99f6326a782c4ff0d653c0e62185d29e030d3435e4eff82aa1aa277ec3530d793bee61f85a49df3022c34f4ef7826a1a9277ac18f0d553bce0ca86aa9de30c7435d4eef831a1aaa776c1930d553bae1af869c9dd302dc3504ee781121a7a772c08d0d3d3b8e1ee869e9dc30f9434f4edf81721a8276ec1e70d653b6e61c82109db307ac3594ed7816a1a8276ac5890d693b4e1f1869e9da3008434e4ecf803a1a72616cc2d07213b3627486b09d97139c3584c1598363052764c11b091a1a9a763c4fd0d653b1634f8065005a021a761c5150c0933ae6d18ceb0d513b062de85b5184d3afe037807318413af661c852a99031ac411881f9005a320275dc17102f61aa432386bc9d731aec35e82f519d20b2418e4d9d8bce17a43604be18bea17cc3604c15982a2f8267dccfb1b393ade620827698cf319c45f4c2998521df271ece3d12393ad671e891e9d6738f44904eb192d225b2757c96912dd3ab64b4896a9c7738ec4ca4eab9c76265a754ce3b132538e671c89a49d4f38e44d34ea59c72268a71bce3714dd3a8e71b8a6c9c6b38d454f4ea19c6a2a72719ce33158d38c67188ad69c5f38bc56f4e179c2e2c1a709ce13161d34be6978b1e9d3f38f44914e9d9c7a249274dc96912e13a664b489729d2f25a44ba4e959c762662749ce3b13353a4671d899c9d1f38e44d44e8d9c7226aa745ce3714e13a2671b8a729d0f38d45504e859c6a2a8a741ce3315913a067188ad89cff38bc5704e7d9c7a249a73dce39135939e66978b2098c7318c4514e779c2e2c2273ace13162139ce63188a49ce3319c4604e6f8902120c16a4e6d88d611846134e6b8d3e2e545c4808a99f70bdc67d86ba9a6300b401b8d310d3939a635d85450c79399e6de815899bb337416f86389ccb1a8412480990171352e35281311a96337431c4e4d8d6a1a2c7264e638d4a01b46724e6186361aea72fc0c10d6a150434f4e5d8a861ad25efc44f17be113272dc3170d7539662df8487089937363508c6b0712373272bc36b0d3939561b983670d81323e64786a69ca705c40ca4e518b7e172416a4e2981ba38a2727c17102f21af4353861d0d052f865f08c269c9b15a42c64e4b8a6e34e2724c0c11c8f01840434e459a962d8c6724e4380ba3082720c35d0d3938fe0be84cd0d4d32d635d828f062d31963538c271a1e123c2534ca38842106c6a94c5583aa076c35f4bcb96ea1afa637c6a10126017405a4c2f8d3e100c1ee8dad074a377262dc09d184131c608a81210d4e1874636cd0f094d317e62f881698cf319c631cc6318da317463b8c57169a31646388c5b18521df43bc8777185e0ddc34f4c2f98da317463b8c57169a31646388c5b18521df43bb8c2f10f221ac65880830fed31b66368c61185e21e4637881698db30bc43d8cbd10f231b44274c5f98be2f2c658881898bf317c614877d18b631c462c8b4d18ae31dc5e587fc985330a462a8ca10e7e1cf4651874f0d9a1d42617cc2f18ca32cc4148827196a210437988429c7b1a8c48d847f123138ee71d86a90966264271dcde5132138e671c86a91c761aac4d08179133d) (ReplayFast.packedGroup 6 0x38fc7e586a70c3a35bc6858d110caa3482685cd0b0d4d35be35d869f1f4a3be43588d6f0b8a32227e5c6ab02e21aa425886a29f371ad435e8e3f0d76158c3338ebb0c861a9c30e8f9a9f931ca43514f9b9f3634a27e3cf7f198d32166428c431a753f167588e3b18953eae7d587769943311c5068a271c7239fc5048a2319413f0e355810f1de53f065528577154d3e6620e8f9919453efe67784549f7705c425886a89f731a8c35d869f1f72182c3528fbb1a0e12f43504fbb9f721a8c25e8fba9f7b16cc78b4fbb8d3e1aac35d860b0d4a1a8406080611dbe31fc0a684b10d513ee635184bb0d461a7c3528fb91a0e12f43504d078d5603046434fb9897a3ee26cfc5d70bb6309a7dcc69f0d561a8406080611b0a3ee40bb84b10d513ee6635869f00c2030435d86bd1c7e3ee4353861d1b3e34a42e28d6f0d623be46c18ec50d6a346c34e8d07083a3e5c1de8eeb17ba38827dcc17109621aa27dbc5c50d613ed671f86bc9f67386c6104fb19432077450b4cf38d3e3e8c227869d1a3633ca7d7c6bb0d7a1a9c30e8d291b3e341c2c085b30b7634843218c649f5b135c7634fab9a361de2685c4911a153ea635e81770d513e9e15d82b318493e9634f8ef90daa3b927d1c4550e2e113a7d0ccc912652f6e78c8bdb1e213e7e35e85710bda375a7cec9d3033e27527cdcd9f1a0e16ec2d98c649f2f2f5c7cb4f9980ca1a72702c42d1c093e5e5e98e209f2b380c6bc8e509f27120c3514f918d4236f476f4f8f833635427c6c10f032d2d766478d97168e2d7435f4edb83323b6a7c5cd8b181f151435a4cdf99be1ac25efc44d17be303a7c4c6b51a223daa7b9c0611ee53e1e35a8d111e0d2e1e6a28b871afd2fb65fd8bec9f0b237473688da9f071ac40fc8d7e9f030e841d48d110d6938664948e1912553dfe5768c7d15d53dbe50c8a171ede13b43604f6b9ed61ad27bec8ab01e222a2705c1af1c1534462b68d109b4b01f403c8c209a7734ec6d24d7b986e35ea7bdcbaf18493de635d85b31e2e305c22a4f77870a14446164f75870634047934f7398ea01a472b8ee29ee320a404d88269edf28642788a169edb27b40dc89ea976f365c5db8d4c9ed73c1c3998cf09b0f361c3594f6996be3692607cc0f1af93d9e20c84251af93d965f18f189ec71a7472087191dd53d8630e8e209ebf135c7aecc7500d237ea7adcc3b1c4f0ea47134f5984f209fc6124f5795da35ec5754c119b3230446944f55972a35327a9caed0bd62baa7a8c1a51aa13d3e60a8dc29e9b2e6c6104b8397063082653c9fd13f2329c5078a0b144a288471c8ca19d4e296c52c8ca11d462ae474e4f4b87021b025d8cbb118493d265ee8c229e8f08cc2a386ba9af335e47a2c1fd0d613166359855f0a263b1a6f8c69f06ea36b2668ccd114a9385e5028a1e9983281450d4e7f93b227ba655ccab13e9311e4ec89f49a6b34d46234ea59d4a311a757c93f1d5d3ab649f8eac9c7b38f44974e31918e2382717ce2f11cd3a1646388e69d0f225c4574cbf912e22d262fcc5f197d32de65b8cbe9d1b3a34655ccab1ac3358469acd351c6b38d47438e851c623a067408e2f9c5e39fc6608e1718bf317c6f84e539ca61aaa614cc2918b132c66148cb098bb30a462e4e77985239da79ccc291e713a366148e8c995730a46554d619852358269acc291a6938d66148e349d0f30a47434e8598523a12718cc291c613a066148e809c5f30a47174e7f985239fa660cc291981385e6148e169be330a46f84c5f9852317a7a1c62d0c313d060c383069e7f0b141004f3d858a00ea79dc2c501d5318618280e898bb31746304e7798ba39da79ccc5d106132c66588f3898b331644164f3998b220ca62fcc5918bd39e673c8b269e6f39e45924c5195e2314274fcaf31d3d331e5788e9e9d073a0c5744e9d9d3a2ba2744ce89198d39f673e8cc699433a245584c79945631e2754ca2b1d51329e5148ea8995327fc5094b4d93fe2852622cc4513d13a4662289e69cf739ec4f34e979d2e3a426b3ce971acd356e6ad8d66995b24e44a54c5792722532639c8f118e539c673888d898cf319c46b4cbd9ce2235a630cc61197932ce6598cbc9cef318473b4c5998b22052657cb29165932963a78ca498ef1d446524e758e9e39d2759c7511ce938ce7198ae69d173a2c7594cc79d162aca751ce8b155938de71b8ea29d6b38dc5544eb39c6e2aba751cea31555316662c87fc98bb316462e4e79963239e2697cb171a5d314657d8c509d3f2be46284c5395ee314a741cabd1d053a7655d8e829d13297c7444e7d94ba3a2263cca4118f13aa651f8c7899af28f466b4e399476335a66aca3919a93a9e51b8cd499a728d46694e8f9466334a668ca3119a13a3674689f0995732ac4ed4e8d9956275a622c9c3188939ee4e08c44989f26fc6274d69937a313a626c9bb189931264dc8c4c989726dc6254d619ac23122623c9b3189132ae6558c469ac332ac4da4e91931e3a426b3c98d1d213a4e4c58e929acb26247494e95930e3a526aec9851d293aae4c18eaa9c7726047554d359a6a38ea752c97d1c7532ae6558ea49a6b32ac4bf4e9792ce3a5a6adc9651d2d3a664b18e989ab3258474c4e9b92be3a6a750c95d1d353abe4ad8eae9d6325647574e359c6a3ac2756c9551d6132ae6558eac9c6b255c655ccab1279))) (q (q (ReplayFast.packedGroup 6 0x35ee6bd8c7c9fbb187430386409e2b27b437f89ea9a17274c0d589d49fb31aac622c17b1dd92d260b88eec98cf20a41f588269f4338ec4728eb11f42250a72dce030b7e396a739caa5154e36e612b825518413ee66a98f211df23ee2761ca190e06285a7e7cd111e15317662e8fce9ceb39d41aa8ca498bb1aac34f80c1021e3bba75dc6a501be354a7d6c6b307123eb27d5c5e31be93d0e4e984db13a9305634f803518293f3e7e786a509761a8a64fc5b10b72309a64ec9ed036a27aa7e7cfcf09761a8a606cc6b1f3635ba6c7cf910d51384e76286b09fab1c6c22b4fcf8d3e1aac0608fcf1dd93f2625e86a29f73380c2264dd38afa374a76dc2e51db53f3e7e786ab1f723f247ea865f0d3e030403082e71aa633940898e1304621ac4351822f046e08a477c8d8f183f12c425e86a9173336f47e84d8f8d6a044c3598d8f0a163b5478486a309620fd435481771f2236f408f86bd1b3630842b4857118d62e647008f271d8e307c5e88c0d17de327464f8f4309e9384e6a98ef90d3e03046c18e5b1a36380c2264ef988421a8a7eac6ab1f921a7c0308fcf01823ee47ea8f9b1df208a411786b50ac23e4435184b10d513be6089869f00c2030477c8d831a36384c7d586b29adf0ff46c24fab8d4612c47d586a89c27157c35a4fd59faa1aac7e4869f00c23f3c58a80c11f72384c59186671ade1aa40bb8caf1e6e3aec62e8229045e36f47e884bd0d45317635481130d3e01840608ef91b06346c3518fab897a3f440a68ce5192e0b942108dbd089a2e547018d929d771aac35481770d7a3eec75d81130d3e1acc7d58c5d046208dc35a86b10a1e1704761866d1e11317635981130d3e01840608d831a361a8c62e841d083e1054677869d1afa3b146dc86b098bb38fc3534fab945a1acc46186ab1d761a9c703869f018221ac7d586a91ee23ce462e8cc51ce622ec46981770d7a19146338b49129e25e47dd8ae5022624ec03089af10222bd408886a311e612f46398843195a32e46ad8cc3114222dc46788ef1abe24dc4a38d591aca35a46228fd9045208c411b822f0d6a2ad47c88dbd0d6228045418fc11b36142c6f38c6b14a63b1c78489e309a619b46548d1115da30d46858cc7184230a45cc8cb7142e227445988cb11d6358c49a89451d42357462489df194e27746258e3b1d62250c4998cc911ca3a1446e8e8708da224a7ecc6a3097a1acc35586a902ee1af40bc86a70d3e018406089af1df23f642108cef08e2107464b862708621a740908f151d8a0efc1de86b118463f7435a4fd98d3e01846c18d1b0d5211347018f211b260b947358fd91b7a366a7ecc69f00c21a9c6c18d1b089a380c6c98e6b1e420b944bc894f12761aa45a488f31186381c4358fab1ee23ce462e8cc51ce622ec46988431972330c45088b7119e23bc6af8937128e35646b28d691126226c45988cb11d6358c49a89451d42357462489e51df22a046338c73195a356c62286a3145a1acc5728c6b1e4e3f6461f8b971dbe3bfc08e814b1efe236c66388e5199224cc4a18eb11c76312c4f089fd169a16f460586b11406275476389dd03fa377c52886b517322ad47e08d309dff1aa464b8eff00322d840828f3101ce31840274b97829a339464b82e5003236f434e8b9509c2364c7018efa9fb325e44a7893b0d522d2446186a71c0e21ac34f8fab1ee23ce462e8cc51ce622ec46988431972330c45088b7119e23bc6af8937128e35646b28d691126226c45988cb11d6358c49a89451d42357462489e500c2360c68d8ef91502319c6398cad1ab631143598d0f08a6380c7908d9305ca0b8c67d8e6b1b7a3e447ec811f023a04840a58c211efe3c5446d8b9717321ad455a8cc7077e0ef44728aa5142e308c664893312863ac471d8c4b13c227f45a68fdb0d3a3b143588fdd8a16134c7634fdb945a1acc5728ded1f5a137c4ee8a0318b229446534fd98d52325c77f8b61020e339c7364fd7972a364a7eac7290d453f4e7d382dc9fa3366c36d8ede9f931a7c35580c11ddd38fe22b844d0b72343a679c4570e461142698ca17194d346611886b09f9f3f3c68c86a49f9f346434f80610d5603047dc8fcf0c1a18d463f865d1a62044c3518f9919e6113468d8ee51dda044c303813d0d4e343c7dd86a30c0e12f425886a902ee05e471f4c158462360a698c69f0d5603047774fcf8d3e1aac0608fb91f9e3bb2676c247049630827ddc64d0c863ea2679c69f19e6115418a8f989f9f1aac34f80c100c23bbc0898fcf1f763e6c3338d6f1d761aa435381770d7a187432186a319da16ec2e28d031a1e1ac41188d311b0533b634f86410e1a360c6798d1b086233b27ddc69f0182018408986a3097a12c47dd8edf1b0a1aa43538c6b02ee05e45bd8099029a1af46728c970c3a0b9418a842118423be46c18f2700ea346c78c844d085216ec6818c151f913f3e39486a29f733ee435284bb0d453f365758cc69f733ee435084bd0d45342e3fb83bd0ff13ee634f8fb91a0d3f164a18fc49f733ee435581770d5212c43514d6f8e5e199a7dccfb91a321a927d6c6b30a163eb27cdc5630d693f263218df89f733ee47e484bd0d453f267e48f9b0d693f2e323864318e21aa271fc6a30d7a37dc25886a918e2053460d8d9b18d63c9a7cdc69f0d42018435d86ab1f3631fc30480c10d7a) (ReplayFast.packedGroup 6 0x3dd67ba86a2a103420435e4cf799ee1a926b9cd730d553e0e1ba8f829ea30a9c7a8502982de40a27efcfdf0d493b6e1158eda972f2e5c35d4ca18c1a32826e0cdc10d493bd677a86aaa1231ca43334e719ce21a927e8cfd10d41423e193833ea11b16fc30e8640a1172ed46124d2d9c5a199a83eca07141241f4501508183024202692c56b1a49379e6858de70d6541ee83d86a09cdf0b547378d2c9f273e4c696c1130d5540d681a8d2ca113158476f508788163b8a842c6bd1b5e338a7d6c6b30abe3eb2736ce6d1e4d39a673486baa10724a4764892a97331a840b38b98a1030bd4674507f8c1a182c6e04f5f80d23d7a83eca011e2a39fa83dc1671f2141e63538ddd1e1d3d7e34e836d00d21a741c48f5e9ecb1a9c30e8f651ec1316e04a8c5aa0ef335c7448a5920eb3a9c66a8ec314393bde06f80e508a9339e0818ce69b8337043758ef69ec33d8435350738c8a308a6eccdd90d413b3e34e80df009200c40ce80691d9d40ee35d903b1e41407e80f86baa0e33c845c48ef097c733ec0a18f0ea09f044c827845717c6340a837cd2b17363892798c6bd05ea046408b8f3118422e1469550318d420304818506d83f20a1416e4ffd984a09e41788ef099cf3e1482c8ce69d5738ec75589791d5a417c7fe506b956e41a67198aeea0831a7463b80151d65330e661904098fb09e463e4e499c921a7a798c1170d7a0bd47988b9b1a55407e142901ea0bf237423288da9ae7057c6b94e8994b63a24751905ea0cf0dac1ba8c810d3941960bb8ef4982f305c6775063889e1c842284f9d8d4a037c7fd4d0b9a163e7434e50619d123a2c82fcab91d394176127833e97db3b8c5f68daca0b73b8c5e98dac9c3324a44958e1909161aa282cc8dd11b6119408386a89e271a9c789872b1e1d415e6878fd4a0ab05c425886a8a097142c8255053885a10bc6d98d0e9aaf2bd46ab8cc6a0a334ec4544ef59de61bd477a504f8226043c2264e1b8762386a7bdc2a705423dea826c4b70d45412e15586b29c370eec70d8da4a0931aec2e2854b1b31411e35386bb05ea2d7c77882e31a9d2d7e3538117192e2d7c648504585ae0b541548d4ea087345c16a4cc59c5238925f6cbd317d931ce24b8f169d1b40ac34e4f4397a61ad428a8bed97da33c25e2cb671789328670183131b31408e032808ea04340848118ca0994f40848118ca69d17408c7454e37a04638da77ccef91e863a326b0cef91e86358271acef91e8638d2740cf431df23a0265eccbd18e530a67a18c2899633d0c6584e2f9e863be47174cbf9df232fa62fcf4318bd39de73b8cc49e733d0c79c4e7da04639f2655cef91e8632aa744d0231d113a0e8108e829d0f3be47434e9da0423a72719d0211c653a8e8118ea29d6b408c75a4d359e863be469a50419df2226a81fcef9113d318e63188bc9ff73fec352503d889a372e6e5841b0d4940ee1198f34a07311e43514d438d6a157c6a150379bba388281ac60d05ce1aea5e0cbc11ef540ce34e81f503be07845bb503182d2018476f4fe998d60e247f48d84a05f380c3018d7897b333ec30e8ce89dd71a742b4856d1c4e3bac6fd83e909be2f646884bb38d7a187478f4bc5978a2eca816c5dd1df540ae34f83a306d63b8a7a8c2e91ea140a635580c11ddd3d461408f50a04f12546d650259d1e334c659cec31981403e5b08c24996b1aec65a822b201d31a663a8c6b07ee3b5a738c15f1b693b260908ec90d5132f66318cbd118639c445486fb115539de7a18e77108621046348cb29d8728b47618a2ea0472a0481186b115063d1c35a502395023974541502195ca345c5714c6398c63be64488ef911253d0e3bc8f430d620de43bb4f438ef23d0c34f80370eed3d0e3bc83770eed39c645d8e7099673ce46594f9d9f3a3d0c3584ff38d66107420a869d1d8240443584f8f9f1e0b8c7f94d6f98d635ba80fc2311b2540761b5901b883a1132734c61d1cd140663808ef0a02f1c5476950158fee36943fc4f8f8d6633d47f98fd508ae1ac41b58f8f0d39404e359824f202307e46c3cd870d65403e1128c209b9710746e58ca29787274c0d389d49aa3038c6a84ff38d6633d47ea84570d620ddc1b581f90d3a0b74024819d1e463fcc6a28bc301ba2ec27c1c6b106ee0dac7c1819d0d39403622a844f1f463be48054e679cce1aa2805c69d00923fca804c49b190a3242803c07700f630826c3c0491b0d40160fe8ed49fa707dc7e94b539df22d4c64b50039f6a0d146fb4ee59b063b945c5900196b23082712ce250d793ffe7758dfb17b22fbc6884ffd9c6238f27fdc0691aa53fe62ec86a29fef1acc6108ced03b23b727f9c3750d620dac7f94ff58bb21a8a7f9c69d00d23fc61bb836b0d3a06747674fef849a30826bccd7905a93fb62a485411e420a143584f8f81c63e3a7f0cee31fc236b27f5cc371a9d396e2ec86a29a33170468c8e5a9fd3093c3594fb59b5e3ed27f3c7290d453f9667c86b09ca3380c7288d798d6a35e476a4fe38d76188478b4fe197a62fcc7c34c618d7a0b8c6a78c609fbf04747ed4eb98d7a0bd46748eb905c63cc46a78fdb81ba325a7eacfd508a93186674830905b93cc635e82f5022e3892698cce90592364a6efcbbb1ef53bfe0d38d7e972f09f463ec2f11b253f762dd8fdc98bb1a8c62e84bd0d41320635882851901)) (q (ReplayFast.packedGroup 6 0x308a840c6bd065e420288ec229045e36f288dce73186a43526b8d0c71ae1319e86f8cb91976210c6338c289d4f3a9c8765119996e3a1a88bcc1f08163bba88ac5570c8a199a867c6bd0646433a808d0110d65444e6de8da8a2231ad467e81f919e215043584c77997a3ce465c90df1cee233c87b8d5f21e6251c6b38e7b13fa2d346148cb7197e232c7438e85199243f44a18eb11c76312c87d89f91d12284450c8a172212075c7528c771d5a3a0471e510d8d52443473350aba1561a9a7e2d0fd1f8a43ea887c2fb044a364a886c125184141f62838ec6a15742ac1e290631c41442e8788c4b13ee43ec50589f3144e442a75ad0c705b93a8e35e82a7054232b25c8c6b1044a2e446c94b83a15615146c94b699e562da46c850d1a1d2233c87b8cb11972437c45988cb11d6333c87989471ab2434487a89451d423a4c6b490ef1c5e3a0466590fd12863ac474a8c4921e227f45078e3b189643ec4fc8a0b144e38e48758cbd1d2e39ec6548ea91c7a3ab47528b83188e379c5118ea721da3a8c55c8e33156e3ad487c90251cfe3be44f689eb037641f2885ca0721c13d3e7a78deea20f1aa46de910698ef1a747598c77001e004c35f5109988e28346f38a2718f241da883ce6716d23caa6f6ce8f21f1436686c8e14a14b31248784c5b9052316c4134b839706311c8528a0d1bd941f646e88db020a41f2882ccc921f9440e6148cb6a2033df4673c8dd19ce236a87fc7f707761fe2656ce2505e23092810cc4b21f5330e37e8efca0fb040435f50d3a1a6209a649cc930d393e865768cc69c3338647d04de79bce41f286fd0df19853aae70c8eaa9707379c5c190209df3386486f8de71df1358670c90df1ac138d670c90df1c693a0686f8e809c5f437c7174cd19706334262fd0df18bd32de86f8cb69d23379c7484e7f9bce39fa73ecb831cf932ae70c90df1955311e6f38c469a6b386486f8d349cf7379c73d4e3d9c3238f265eccbd1c3232b262bce19197a315a87ece19126543ee6f389dca1f32e0c52b4c6398c623b273bce77117143de63188eea1eb386449a50f39c3224da878cde713bd43be6f389e2a1db2e0c52c50eb9706296a874ce77116d439e50589f31bdb289c6f65019a0323982869c8291ee2434a5fccc0117f12fd67858bf51802308a5c8cb9119bd3f3e6888fcf07a63c227e7cfcf0d6942ee6928f00994f2d845b18e109f9f1a4c7e74e89970627f44fc8a11144a38e463c8e89194e296485290ba9cc7398c67250e59b623c9263dc11518f53d567aa8c90a1c736f46768ed6a1c31ad455a8fc120ed414682888aa9bdb281c83bcb8320ed409670b90249a173e143514cff8d6a1a7c2b0840319fe429c1cf8f869efb39dc86f8e191bce2e0c45b88cf11d2358c49a89451d4232c465c8cc31166232c4728cc91266250c7588e951892277c35489791ee238ec6148c4b196e277474389f91c62282c71e8a271d5a31e47528c47140e41de5119076a07f1aa408f86a901263642841ce09202a1a9a636cc6d0d4d32f663188f31979318e73b8c63116e420c353903f1efa230a841ce7718c6381c45b4e199c32420c3524de79bce1ac46858ded0d6539de73b90df90da307c43550dd996232e465d88411ee230a25e1c69f1846377429b8dac9bdb37b45e1869ca1b710cc75b50d99aae3cda5fccbf91845435e216847708ad43565528d25154d434e1f686a8a1a323cc6b14f1593fa283c5088a011e2a27da835cea31d6a2ae483550cd983e4332867c2f319c5433672f8bec9f53193c3228fa8a197307c72f8d42a193102c2a08c8ca18f0a841538c249707294c67e8a5096ab2d545c150c59c5a3172831ccfb0c3a364a60bc44d182e418a861c4b7096235cc3544d7b96c2325a821cd170bee33f482182d904fe35ec2ed86a2a18333ec70186331de142fe3508161017e02447745093a1261a8a85ecf9309023bba686cc6b070e34346c250bb93e63a9c5068a20a173380c31a8f209adb1a8402f816d1b092d265a486aa9cbb39746b64bb197762ec27d0c6a912ee417c7d050b58d561aec7298ef30d4e05dc85a86bca16f143c76a4c0f8182303c34f50b58d1e39a2859c6b50d1e3e22858c5451b313c6e3538c911b6e34ec22a4c9399261b3c78d509b9f3640c284ace0b1d6d3afe75f9095213542be35d861d0d2234a26d7c1831b5e1a9c26686bca15b2f147084feb9c06340c7f582dc9e8b424c20d8c96a10f1a7c2a2908697f736b47718bfb1c4d33f667e8f449c871aec1478d92971b353c7128b8d1e01398e7318e42a157152435a4f1d8d7a348439d8f1c9e9b2e347a650a981823bba853c69f1bba3b4a6e4cdc90d692f1e7968bc71b2142965018f151401428e6ee86a71c3636dc6a650559bba4154353507b8d420184117907aa14308c435a840b0d3d427e60f84cf1f6a3bb284ec2f30d7934562268f93090e3bba60fcc1f1a2a1a7a735ce6b0452398260ccc191a41426e6108ebf00ea3d8284cc16b212d3fa61c38fe8a12f043c777509580e23d827dbc02d1f6e00ac74fcd1b08993ae675c86baa05f40bc76a4e339c663a7a631cc6311a940fe63188d29cef39dc81f5093884e1a7407284230d49307e06186a1080e03243554d15881a3454355503383f640ca804ccfb201137966f28c1e96bf2d7c3524fe99fd21a827f6c5451fd9) (q (ReplayFast.packedGroup 6 0x1a8c57a86a50d52059c49d8c49129e38847648c971b22029465388431efe312e86e8cc698931a943548167022a443c7334c598d3e3824703880f11e61a8c3528e830d5626bc4618af50d52059c49d8c871dde2d2425e8daf02ea04444a788431f2e36341b5869d1fbe3dfc86e8cc6a18b38b467d86a50d561aa40b3817705e60bc417a903f1cce36f46109107184a3b247958c3d1a9e2efc6ee82dd1c4233f433a8f0b1b723c0280fc6ab0d4a059c6838fe702e205dc6d786a70d7a407c30e85450c6e4314684501f8d561a9468381770d7a05c43538daf01823d1c0b38fb90a8214ec29b8fed07ae0f441ed86b1206a0b94142901f222a12f48318c231a12388478c8bdd0c863b242188d0f19de325c2268c0b1c8232040169023172a36f46cd8c6b003631646bf4fb98d56030435281671c92317468d81511b463ee425e90351dbe3e6c8484d839e8e1a940b38c1f0b0e1c746c1869f1a5a346c81a86371f7143f635d8f21194633d286fccfd1da943d606084bd1fa143267a386bb0d4a31d4034806d00c2017434e869f06d6102c864853b22ae36343588c3d050a30846c98cfb05e61af42618d04a1e71aa47958b8d1b793cd61d091569e8f3d1c79a50f18d3e0dac7718dad07523412877c177032d43b66538ba721f143ae0308f730d3d3ece70185c51f660b726afcab51ef9333e70185c505ae3ece80286b0a1f3353c87c8c24a26711e43514f638d3a3d8c783856922653e9e7d386bf057a3eca87cc27b05ad3a0e25b86a29c6f40d470186351de133466688e369cfb39f47414e9d9cfa3a72669ccd321f143de87b8cce98c7318c6af4cbfa1ee357a73bce77119d43a687488ce98bf317c65f4cb7996e32fa743cc5f1d0d335e66b90ea99ab33548764c4f989e43ba626cc4d21e1333e66790f29abf357c8794ccd999a43d26b1cd6321e932ee65d90de9d733ae43525047a08e1a925d9cbb30d3d374e39a8dd2a01305c48044b9197221aea866c0c12199398e73186a4971b2e3435e507b845241ea8acd1590d3d31e663c86a49d1f3a3c3524e5d8a8a39726f4cde90d49443e88786baa12f425c3554fdd8d123f72664d09301cd35a667e81fe9a470ea4691514da29a1a7a76dc24b1db5406680c86baa17340d485c5099a1321aaa63ecc7d0d753d460718f50a0eb38e483a4cb992f2318c6af90f3128e1aa47b88f391972437c73b88b311a223a46b190f5128a3a646b28d6921de232c4728cc921fa250c74d8d5d189243c44fe8a0f1d6238ec62590fb13f2282c5139061197a359c73d8ca91d523df48128e7521a92f368a68ee30a76386a7d9c2b51849348e29e8d22993b3aa471d8c4b21f627e48848a0b1d4a289c83b8ead140e38f44f98e81193a39d47d94f638d3a0fa47b18f6b179a15d42b88f4b1dd542362a2908ca2b315147714c858b7232128abc69f229a3b8c29d8ddc9997332c87e4bb3a29a125422b4c198d7a187460c8bb29a0b1af41d78ddd1a2234128aacc1f01823b8a8a9cec9028231b27dec61b1f79454623e901ca29f12c43544e399c7243aa6f5cd6921dd440e3228643220539d673a869c98af3f4435950dd92f21aa486e90df1cee233c87b8d5f21e6315c6ad8e7b140622cc46588eb1ac643d44a48d591aca35a48778ca9128a3a846ae8c4921e227f45078ea91ee230a435886b51f822ad465b8f7d1d0e23746f588daa29b383438e8d8c9ba71af489d86431ba5452e81f8cec9db701b476d4ce18d4e1aa40b086a51ce23ccc08a80db01c2027c6709148a28b451435151039bba3d946134eab91e61a8c70c8eab1ee2440a8a4cbc7184943fe3fb87f921fe0ec461151459a0245128a3caa5154e16142b590a69def307c0608ed29ff71a947fd84291ded45161bf8f26a287307c2058eeca28316fc6c44fcf80d2037c7474ec3829e317263cc0db023a325a754cea918f23b0c512512d8d6628bc896506b98023c1a747c1671bd141d66238de7141a288c50e90751d1e43b487c906a9c2715542ad8c229cbb1a7c72e853f1c252fa635a853717d20e847138e4b222a18047e7513f9d923d82804c115201144f635584b70d4535be7cd8d6e9d1336ec6484fc59e0e3dac7cd901097ab25e465e8c631abe43cc4a38d671cf61aa47b88f391972437c73b88b311a223a46b190f5128a3a646b28d6921de32a47508d5d189243c44fe8a0f185232dc74388cd11ca332487e89431d6238ec62590fb13f2282c5138c7920c23df48128bd522553dbe6318d5f21e6251c65e8d591d2e39ec70390e911a223a46b190f5128a3a846ae8c4921e227f45a688c308ae232c217842d11ca3dbc6648fc51d1144ee32185d50ccd44e625b86aaa26f171429f864098f731ec3524f0f994a43425e9cbd317ae3c3a89ace0b184931ee0b38c7aa0c338e466b8ec3144140968758ef9195628245119075204a43b487c9060a16f157c85b51338d6a0e841d48e270a6e3e1a898c66b1c4134b6355816918ba3f9c6964c699f3631a2885c5371c4d2f565ea8eb29bd704040828deb221544be65c90dea25b3ec4744512b9ce630e486a5129896e1a8a893ce270d393eb635985df1f59449650b8a2d1d11448e38a8daca207440c743512182c23e4278fc6bd1a223c7a885ce85199243f44a18eb11d2a3aac624910aa23f040c6124f1f8d7a373c78f86450c52) (ReplayFast.packedGroup 6 0x38340a588db11ca44144a18eb11c7640844fc8a111d521a8c6c1909116462c5466c8177195e3cdc6908af5097a210c88c8e311c7a3ab47528c471bce28345138f0721c23e82706ce830d5626bc35188f31b063ee4848909b16462c5466c86a902ee32bc79b8d2102e2253c0ba86430d3e3824703880f0d4a230c57a816712763d1470680c51e0e19b457684bd198e210c82b90dc9c1b3ee434f86a50d52059c74186ab0d46339417189af11e6360c848909b16462c5466c8177195e3cdc6908171129e05d432186451c12381c40788c315ea24ec77784bd0222210c706836b06ea1a747ef8f7f21ba331a706c8430d3e1a9435481671e8a33941718e091c0e203c4618af512763b8c6d68457089a0edc68785bd1c4e1a747ef8f7f21ba331a690c9791276230c70390e9197e251c3548f711e72203c34f8e09185232ec45988cb11d6358c4a28e991aca37ac65e8d671cf605c44a78ea11aba42944fe8b4d02ea36bc0bb86430d4a2bd40b38403222e210c08891191d0a44144a18eb11c7640844fc8a111d5234846728c9716a60b8c1728e0d06d60dd434e90dd1fbe3f1a706c69f19ea100c42186430c8a3824703880f11862bd449d8457089a383468785bd0cd22bb46254e0d8d3e100c4218c1f1c12203c46186a90d4a115c2268d0f0b7a302c3588f771c1a2d940fc8b9918762e448934b658b7a3f047038a2d14061ac457a86a50d52059c7b8897912762ad486e8cc715da2bac7bf82c31fbe2d947874f7787823dda690c94f1b5e230c57a811d0296236c7188e3d1d5a3a946238de7141a289c8708cc715da3dfc3348c3f22a5426e35190910c8638b47dc869f162a203c6c188f30d4a3a0c35589af15ea1aa40b38b2319b2321c8a180c5017e3c1c76a86730ce219b43358cfd195e2bb48788f370d3a331c84d8ce516a636441728cf51b7a2e4482bc37520ae39062de844ca137382470388c30d5224ec3528ec9022a370c4a78c6d0852107c25e884321ba0dd4760844c9f73360c35186a51d061aac35481671a0e03040b881771b5e3bbc35386bd1f7218747ee909b1c8244fc3208d210b66157c2ae86b31a0a440c8338f6107d2393c5eb8d10a27f1af4353861d0c1231fc682913e9a4305dc35e81710d4e3f7430e8daf02ce42446908fbb16a6343c636904f079e3c62720c6bd0d4e18741e58f611e323b246878c7f0c8630642bf9090a1371aac683816718ba053c0a88c7f097a426c6964fb99d061aac35486a51a0e05dc35e817102ce03047f38d830d463ee47208231223a1ac47008d4321ea1aca700c2310d620dd43538403081210041e5907b1b363f447cd8c6b0d6638042858ec709aa414c78984571d922d4a720ce830d561aa43528d070d463ee40bb86bd1fce03046c1816721fa40d41729115097a39045f08f9b0abe157489086b320aa30ec8338dd907d234e41d0869c97c31a9435481671d061aac68381710d4e1a8c7dc90fd206a05dc35e8daf21223eec5f08cf5083e2d4c677862722a52f863528e831a0e1aac35186a902ce05c43538fb921fa40d48488fbb1fce39047038f711e7212f4421912f116605dc35e911505ca2c8c66c8caf162a3cdc4a780c11b5e360c47989af12f2364c8318d21192e2d4c5f08457089a343c2de8c0b21ae1acc6408de50d3a30ec71383e91eef3af468250d788ae343c22685bd21ae3f9c57a893b1eee3dbc6408f6297c3059c1b58d1b06ea1a7481186b1172a40146de8d7f0036366a7b7c457089a343c6058f071ede3e863368fa09edf115c21790d71eee3f0455a8f070aea3dba690d0911f7605c43538daf02ee059c764814d22a6388487a83c71a0a1acc26e8ebc9c831a9435481671d061aac68381710d4e1a8c7dc90fd02ee1af41ec8e4120c6380c67a8c1716a6310c08e8f589c831aa474186ab0d4a341c6d781771c8215fc32b8d209c833a0c35586a90d4a341c0b886a70d463ee41ec816701820f2c6d78e211d922d4c2268fe7206a12f478c842f085a10a41ea84010812381c7b88f39108644bc45981770d7a445417282e3164633646578b151e6e3f044a78d8311e626bc57a8979127642447dd8ec11a1e302c75e8e410d662f846638ab520f92f865768aeb1efe2f847ef83831bf539066408de51c8230ec7a4507d9ede320434e83891bf53dbe4618e0721d232fc4a38d591aca37ac5168f6f11ba236c234846f20fa1b027dcc6ab0d4a0304683816718ba3ee40a7822f0452339425e9121206a3e6c6964d838d461a9474186ab0d52059c7a38d83203e1a7c2a285411fda1ac417182e5050a364c62c86a7022a05c469b910f201f0be46de8bc7201e3cb262cc69f0a821ac414286a51fda0b9417190350a6e14ec2a28f470d52059c62c8f9b0ac2155c2af857b1c961acc7c1911122ae0e8434e90fb9722444a62cc69f1c12381c74186ab0d620a146c98cfb162a203c47986a3135e230c57a86a91646336449d90911c5a431435e8caf0c8a190c79b8c231bba316406280bf21f636bc3378c4915da253c66390dd097a210a87dc6a3156a3a0c35580bf018a3f0434f8e091c0e364c67d8a030d62203c47989af11862bd435286a902ce3dc44bc893b21f605c44a78e211f2e2f6c7648bdd1b1a1ca46878f4506d63e0c22084bd0d3a3acc5168efb108600cc86881a703ee35fa87dc6b111e6))))) (q (q (q (ReplayFast.packedGroup 6 0x18246698d071fc23e1c22083af1e25334e0bb8daf227d32ce35d86ab0d521a9463f8ce5192e39a46dd8ba90d7a05dc35190911c5a329c7124d2d82ce1a7c62e8d2d1a0e053c63f4e9d9d06360c76186a89fc71aec2d98fe299ab335474e8ab91d1637b46598cd29fbb1aec2dd86071b313ef61b591451c0a115a7d7c6a70d3e1aec0bb8daf0d7a3ebc644861d1f7a3f743048d0522063c6472784411a223e5c8a64ec3983e1aec35586a502ce427c6438d7316921af4353861d1a5231fc89f8ec29b073a0c35586a50d52059c6c18f931ca63bbc77986a7183e03040bb8daf0d7a437462c869f0d4e15742ab8ddd1b5a429c21d8f131e322f5c3148d38a1bb43743514fc19e0e15a45fd50dd8d4a1aa47418d831f26394c35386ab02ce3bbc060869f1de605dc35e8daf183e43747838ed51f8215a467e913f0c3a2fec66391370c821a746728e031ca2333c7ef831505c62ec466f50dd9d061aac35286a902ce360c7c98eef0182307c7298c590d4d3f065918cd91d061aac35486a502ce360c7c98ef302ee32bc58a8f371ca63bbc060869f0d7a36bc60f8f070ad22fec7e08ec9198e40d47f0843b06ea370c3588cfb2031331e76487210d4e1a7c35e90911f7619ac8a98e211b86176c682843d08763bec5f88ee29f831a9474186ab0d52059c34e8fdf135e25e46c18f931ca6253c49d88c30d4e381c8748f711e723bbc060880f0d3e38246148cbb1166232c47590f7128e35646b28deb1de605dc35e8fc1156a05cc05f80c515ea33941718f7f11e6331c6b189451d42357485284bd1086437486586b3145e31da6c1c6a51d061aac35481670d46360c7dc869f21362f94353811502e2394c5a48ce51b02450c08880bf062a3284172830d1b2e37cc2af855d0d66386c7c18dac9be71a7c35286a902ce3d146df86b11e0e40146f94be59f721a7c6c186a30d4a1aa40b38be51f3615842ab855f0aba30343598ddd1be236b4358836b050a3b6c34e8f831b5208946de4be59f721a7c84d8d830d461a9474186ab0d52059c7b28c871b02450c06280bf1e0e3b545f28cfd1be6047c764811d022a3af46a98ca31b7e1ac47f5830f045608946108c3d17f61a74071906f0c3a3f742ba8d332122182431a8fe11bba41e46b58ffb1ec210c46878e551b3e19ec6808f03179e3c9a7f5c69f19ea36fc352831f1fd6181c31a901d08aa1a7468780e319be310c8454feb99f61a7c35286a902ce42443208e2d180216ec5fd869d01c6337c5da8c251886343c63690790ce230e435e90f3177e3faa75ed03505c60c348488e2d1c4a3f74699c6711f9537ce34f86a50d52059c63f8ce51e8a424418a8ca105ca36fc7168c011cce1ac46c88bfb012e1a746f98cde9ecb1a940b881771b5e1af489f861d1fba424489b86411f963eec3588e030b66340c6728f451a1e440c7b2831508ae34cc1e183c90d3a3af480280331dfd426e7dc869f1b061a8c3528e830d561aa40b3909b0d4e04540b88d371ca633947a28d812286044417182e5171a3e6c2b0855f0aba3da4359500f8d520bec8074f698d4e1a7c3548f690616365c5c58e1b1b7a36b46d48e569ed31a7c67a86a70d52364c7c182fb1b5a115c6de8e1b178e3da46a64b8d8d4a1aa40b386a7022a339417282e3206a34dc0b88f071daa424467e8e2d171a38446c88ca71cce15dc04b8f5505f62f146cb8b5d17162e4c6c98c3317923d6284dcfb90d3e360c35186a50d52059c84d8f9b0ac2155c2af855d0d6637746068dad1be20dac358869d050a3b6c0fc90fa981b157c359855d0aae15847cd869f0d4a059c60f9143181a2dec76f8dd90132053434e8ce51e8a0dac1728ddb1eb6308284dcfb90d3e38247038b15101e360c47986a30d4a3a0c35589af11861aa40b38b2319b224ec84d86bd1c2a35cc0bb8f37183e355c55a8f071daa33f48299091206a354c6728ca321fa2d8c08f811519ea253c778907105e23d5c61f80e30d3a40ac1b58bfb1086115c5f38c3d086230847c2822b140232e27abc6bd1a9e30947ab8bbd05b9414e60f86a90d7a05dc34f86a502ce38b4600903f171a04746308bef1aa6328c5fd8cf50d3a038c7ab4bfb8d3e0dac5fd4f578d7a353c65682dd1e020a8c6dc86b30456432c3584bef85c60c2c7124c618d4a1aa45c6811d0d7a059c87e8c7d05c60b946308c25177e43ca5c6c6a50d52059c6728c9705c60b946538b8d1ccd426e7dc869f1c12381c58a880f1b0623cc35186a51d061aac4d788c315ea1aa40b38b2319b224ec84d90351aa6339465190fd16c63b2408a8cf5129e3bc48388cfb17de437c7ab80c5017e3f841b583750d3a1ac4071822b1efe36f46ef818920a632bc79b8cc721ba12f4421505386860bc46a78f2b184a2efc16e4ddf9af2377c16b4f57929e1a7c7048e07101e1a9474186ab135e230c57a86a902ce2c8c66c893b190e35cc7778daf02ea32bc0888e211b863cdc682842917e6184c7718f5706ea331c25e884321b92fbe3528167206a339408a8ec90d56307c20184090802450c84f8fe71ae605347108dc31b363f446828c6b0d662fbc30990531e09426e74189af12f224ec47988c31c0e43a465f89470d523dc479c8fb9101e1a7c7048c29197622cc46588eb1ac6251474c8d651bd632f46b38e7b0d56426c0b8894f1d42357485289fd169a) (ReplayFast.packedGroup 6 0x445c74186bb0a8a3dca741c6a51d0634b435386a902ce39c407082e31b6939c674182870d4a1aa40b3907300c21a7c85a8d2d0d4e445c72980690d3a01740368c751ce214ec5c182fb06d636f46108c3d214605c46d891331e49428e35481150d3e2f1c851914c9ce31a94354816720e6018434f90b5222e01a434e8c7506d63b8a696d0b50d4a41cc35481671a5a1aec6ecc6a500c21a7c2a2911721d534b685a86a520e6018434f86a902ce445c69690eb0d4a018434f8545219134b63528e8320e60184034869d216a1aa40b386ab19b605dc6d786bd0d3e445c1438c751a5a3d1c29d90631a0a0dac8a64d2d8d3e0dac77150b59d06043c6c186a29bc71a9c35d82fb1bc6364a747c0f91c9541ce35286a920e61a9c74791291ca53a3e74186a920e61a9c07f8e8e9c971a9c8078c90a0e741cc72586a50d5242d46968f9b0ac2376425b86a2a1df1a940b380c121dd34b63518e4b0d761a943549073216a12dc69650b5a16a1a8a661c6bd1a9e330c69550b5896e1aec35281670d56394c77a8cd3216941ce741810f0d4612dc3554e4b9d061aa472590729eef40ec7bb4fe38d4a03841718cf6a0e71a8c83984b70d553dde77890df1bbd41ce34f810f01821a8c3528167096e3bba725ce4b0d5612dc3514d83896e1aaa725ce4b1b053e5e35286a902ce04548078e8e9c9712dc3514d838d4a1aa40b38e83021e445c66d8e531dde05dc6d780c10d7a360c2ab855d1bba157c35986a5050e3aec7a38e4b20c63e0c7cb91569d7737c46d686b106d63b3a6c1c6a90d4a059c7418cdb02ee043c77780c11b5e394c35e91171b0640d475d8fed1f821a726c1c6bd050e360c7a3853b0a6e418c6828f19088645343518f9720e642426c1c6a5222e0a1c7e08f071af21a742b48d1701be199c64b866b0c863b246e18c6d1c42111421c84431df637745f88ee29d071a9435481671ee225e44618e830d5626bc6c18c7500d201b4030805d0d3a1a7c1b58f770d4e04540b88e531692450c04f80ab015a02a48ac86a3178e36447968843156a1aec20e8da31fc6424481a8fed1ce23b847838ed516c233f47ac8ef105ea403c35e8ba717563ffc1c48da69fc7254449d88f31e7244bc73b8cbf128e35646b28deb0d3e1a741b59159162a1aec65e8d5b1cf61a94353880f15ea2c8c66c85570abe157487f86b3185232dc46588eb1ac625147508d5d214a27f45a68fe31c363b842a085371fda15ec72586b114060b8c55391111cea0a148878a0f20a238bc7408b831842441471e82f5173a250c7578caf1dba327479b82c71f993f8e35986a702e21a9408a8bb71a9a365c5b382fb184a308417182a9173a39c45d58da09eef1a946c180610d3e01a434e836b18ea3a0c35586a902ce3ddc35d854522b245547f18bb31ca63ebc70f4bb38d4a018434f80690d3a0dac63a914d0d761824355854522aa1aa47c986a3083a40745d9862f1ae634127f1ce83135e25e449d88c31c0e43a43548f711e721a946c18061101e1a7c7048c29197622cc46588eb21ee251c7bb86bb0a8a3f8c7ee8d0b11ca33344a28e991aca37ac65e8d671cf601a434e836b18ea45642018843223238c466589431d36357485289fd169a4534589805d00da2c8c66c8d29209239a424e8a030d7a38544a78a0f1ce63cdc4798d5f1aad3dde3528d8300c21a7c034869d06d631d48a683b31d061aac35481671eee40d47f690eb183e102488b91431fce35cc7c986a3083a407422b8c09218210c46878fbd1f763e7a7bbc6a51d061aac6c180610d3e01a434e836b18ea45341db83af1a721aa40b38f77222e3bd4875915702ee36bc29d8fa90d7a3c7c33390431c993dde3528e830d56360c030869f00d21a741b58c75229a0edc1d78d3900da1aa40b38f930d46424420e901d19ea2ecc22b84971eee43ac29d8fed1706341417190c49eef125c1db83af1a72307c38e914321863ddc7dd8c0b1a1d360e74186ab0d4a1aa40b38d830d763a747cd85610abe1acc6ec854519661a9c08a81711ca6325c63f8ce516a63e4c5d48d291b3236ec65085bb1b2e402422b836b1f061a745c08b8b2225376635581670d3e31746838151206132ce659865f0aae15746ee86bb0a8a157c35985611f361aac35281671a5236648248e690c46380c35886bd1a7207e40bb8d07214e36b41d0869d009206740198dd91b5242fc7f88ed91da2351c062809701ba2d145ba9045021a1afa659c6bb0a8a3b0a74ecd830d763a0c35586a50d52059c69685451d3a32cc353811502e231fc6728c971a5236ec5d486a31e0e2d7c8488e2d0cd638927dfcd0f1f7d451e2208e05076636b25fdc41d204f0dac878902708ad32ce35186a90d4a059c7418d830d7634b46598115129e0474764811f0a8a3f747f18d0b1d3a2c4c4d786ab11862c8c66c893b1e261af470a8d7302ee3cdc0608ef51aae3c1c76a8f9317f640d43048ca31b7e280c55a80c11c0e23cc8a384bd1085451e4bc90e911d243dc4a38d591aca37ac6b189451d42357485289fd0d523dc479c8e09101e30a465d88b31196239488289431d6238ec81089f9142232f46b38e7b169a3df4895914707422f525fdc6bd0d7615146948d99209236ec8488e030d6238b46008ce91c4638945fd82c71b72068434e82ef1aa13c4e35d85450d561a940b38c891cd2)) (q (ReplayFast.packedGroup 6 0x33344a28ea11aba42944fe8b4d162a05c434f869d06d61a9408a816719b21a8c479841d220a250c7588e3b20423d346478d971a76386c63484529e9b27f44fc8a11145e1acc17a82f905f63d3435e8caf184a30845528f531e6e2dac081912d1f62329446e8c51144a34d483a500f8d4a017403686a90d4e04540b3812f16c2403c5d18ba7175641c47908c211e8e2e7485b8da0a01f1a9c8078c251c962eb47784b678d3e1a9c7718bcd1e8e15045db8d4d0d622d9c612828305c63c825b8c6a90d4a3454353811520e6059c64b8ce5212640d45b886bb0b7e42c434f8c5d1cb2366468d8f471c9244f2858d0b10d7531a635186a91c0616c42dc8de3170636f47708f2d18d239b25b8cb71096e1a8a872c17121c92dc635286a902ce3454353811519ca0b9464b8ba9206a424c7c990730d5631745a48171018a403c7258d9716e21a8c2ec84bd190a0dac1ba869d0d6200cc7338da30cce3e6c2af86b3033a36a404b8dbd16ba08945c981f31a91399e5b886a70d5205c46cb80c51f26399c6c88e11044a2e4c5c78097178a36545ae8f1b17920b4c6194c85889a32146794d159f2641cc3528d1518ea01a4030869d0d3e0dac8a68d390d7616fc2a28c731f4534e63528d1500d21a74030869f18ea0dac69c840b210e43247b94d399f26345435186ab0d4a018434f8c7500d21a741b5914d076e0ebc69c90730d5217648a8841d1c7e3b0c33390b91c6e3d1c7d58ca321d53b0e35586a50c963eec8ab8ca3983e321a68ac6a91a2a31746aac4b70d45345635184b70d4a345435d86a902ce41cc2df85451b3235547c986a322a21a740719035194636fc358844d006631fc64586bd1b0605dc08e8ec31ae6031405f90b70d6601240ce8ed105a60b441678f8316fa2e1a68ac6a91a2a317425b86a298bb1a7c35281670d5631740608da31fce321c0a7815119ca40d43338f9b2111345668a84b70d4534662e086b10d4a40d485c8ce520e23464115811f18423b8c6d68c3d17e6377268ad07305a21aac3528d15190e030460f86a902ce30346a982e505c640d464b811d1d92047c69b8f9320e642347a3854117061ac4805836b079a1a745f180330862110421b82d31f06337c6bf86a30d662ed40d38c25205a310c7df500b970633ec2a086b10a7615147a38f9320e6402c5cb82f3184a30846218c3d1c7e41e42188cef0d45402e29b853b0a823d1c83986bd19f63e4c16986a30bb244548ab8e2720f21a742188cdf176a30946218cef1c7d423635286a902ce354c17282e3206a325c08e811f20e642dc359908d06d6402a846d073216e1acc35286a902ce2fb47718dad20b633f428a83b71a723c1c84686bd1b723fe43338e2d1802338c7808e2705e20bcc34e8c2500922eec7fb508da11a3e1c7e083a50d3a2e4402490e29a2b41cc16886a50d52059c6068d53206a1aac7f381770d7a44546d78c971d9234dc68a8f470a76418c81b4d158d4a1aa40b39073181a34dc35581771b5e1af464b8189029a354c81a8ec91a2a1a8c25e8fd11dbe1acc7cd850f216e424478483c92261345635286a902ce30346a990350d5606240bb8c97029a36bc7648d371f2641cc35186bd097a3b7c7cd8d152276107c677862718d930367c9909319ea424c3558f9320e61aa43528c0d05c6038c34e91411b120dac7908ef11a3238fc7a38f431f5705dc6d78fbb1f561af2606d0930d563e4c83986a50d52059c6068f470a8a15045c18f2119f640d409682e51a12308c1b5869d1fbe0b4c3548b9119be36f45da91489847424c71f844d188633ec7a385fd18461af4321913b0af6375a611c6a918fa0bcc6128dbd16c23cb25f4c71d222a2fa48ab4d098a821ac429b853b1e8e3e4c0b881771b5e1af46828fe7222a3c646848c23085210c47dd8c651c7e327c1b58efb0d3a069c01982d31afd303684986ab1f2641cc35286a902ce30340608b491ae6321c6d78e831b9e37bc1b583750d3a41cc35482d31b3a2e445e84def9b5e1af471f8d151f76178c7cd85611bde41ec8314dcf8d7a0f6471f8d151f76178c2bf8dce970f1ac435986a902ce2e1c6a28dbd168a2d3c08f8c2119da3b6462a8b9d16de3caa5a7cbc71e5a30945b78b4f1c153d0e83986a5190e307c85b86b321263e4c71f8cf31dc636b42268bed0baa10b42178f43076616fc67e85f90a32142435886c11db630146018f930d4a1aa40b386a31f7a340434e8f2700922e4425e8bcf1b7a3c0c76b8e2d22953a0e74186bc981b1aac7c990730d4a1aa40b382d3059e04340888c0d1b0e2d246e88c869b0f424c05f90b70d6634b41b583751f061a743588225006636746c3819d19da35147688f23001a00445e54d2d889a180c5f64dd1a1263e4c83986a50d52059c0bb8daf03121af46e8836b06ea1a746ce8bd117223a0e89f908c9b3b012485b86b297a31a8c3528167216a12f46cd4dd19b5a416c68a8f65876e34e2606d0730d46176484986ab0d4a1aa40b38c1f08061024200909f228630346b981751eca1af468a836b06ce0dd434e86b11fbe2e4401990b51fa2366c3598c6b1bea143c7938c251ba2310c5e88f091b3a15c430286c108b2327a85ac6a502ce02640a68dbd05ca398a6fac6b1008a006c7058d449a2b1af471f8d150bc644ec7dd8df51c6d41ce35286a902ce41cc030869f216a) (ReplayFast.packedGroup 6 0x1a7480886b0a02b3ce46588829104e027480a510ba29a442c6d6500d8bbe40327f9c0c10d3e0dac60f8ff30752455a7f9c0c10d3e0dac79a500d81821a7c05f80c50d66345c35281690bb2176c2eb8d0f1f1e4034849841d082a372c7608ff30d3a0b8c35880af0156067483681f9192e324c64a8f2316da2d447d34f35983e030479a8bc29a2b31d47714e5b8a8214541b68cf11f023b8a839d0731cb61aa468a91292171345689486a51a2a2ffc35386a9022a059c3558b491ca605c47e786bb0a8a37a463a806d013e3bdc6c88da319c241fc6dd86671b2e157470d4ce18d76151435486a502ce1a9c0b88de918ea3bdc0368115025e03e46708d4d1b76182470d4de98d761a9435381151bd231fc07c8e889f9f1a9435486a71ca61aac0b38b490182307c0b88fcf0d3a04547998c7500da027c5e38e8f1b6a0b8c6db8d4d06d62f32747c6a70d5204540b380e11d1d3cce35386a90d5605c43528e53022a059c7998de905c60b947474bff8d521a945ff869f00c2317425b86a297ff2ffc25b86a297ff1a945ff85451a2a3d1c2a086b11c8633ec29d86a90d5635547c98e531dea36bc0bb8d05087e3c626aac6a50d52059c68a86ab17fe151435d8f470a821ac41478f2105ca40d438e8d551d9e018406080351fae1a8c6de84bd2122315a767c6a90d4a059c68a86ab1d9e05dc7e14ecf9a2a1a945ff85410d62355438e85450d763d1c1478f21206a1a8c84886b31d9e41cc72d85370a761af488a8ddd1c4e0dac6c650918d4a1aa40b390731a2a1aac72d850f0abe18148488cdb02ee3c2c33686bc97ff2ffc25b86a29bab1acc287855f1baa1652645c3b506ca36b25ffcd551a2a41cc35286a902ce1aac5ff8c8b0d7a05dc7e14bff9a2a2ffc354906b1fea1aac81a86a502ce300403080c118f6334c6434c018c1218c435586a502ce30047298ef51b5e05dc6698d0518ea3b4a600c10f0d553fd668a907317fe42dc35986ab0d4a1aa47fa8061018230027fad06b206a34541438ef119f61a945ff86ab0d52059c7ce869d1fea3bd46d7817721e13fd668a810f0d5541ae35184b71a2a1a94354816720e61aac5ff90b70d6641ac03080c1190e3bbc35180ff097a3fd2835cd150d4a41cc5ff90b70d6641ac2ab855d1bba3aea835cbff1daa3454352907317fe42dc35985150d623b3c72d836b20d52ffe68a86a50d52059c20586ab021e445a6eac69f1baa2ffc8538ddd224542e6352869f00c23172850d0b70d653f5e1148fd7011d35566aa84b70d4541ae835869e9aab355468a86a520e616fc35d844b1c06396c8508c7500da018402e90eb22ae1a7c7a38b83187a42e46109115213942863558d150d5242843598c0101821aac3548d1520e616fc35d90a10d661a942e086b11d9e31740b38d55089634647a390b917d21af40bb8fc29a3316fc35d8e031a3241ae771905b07522f0c2ab906b0ccd300635281671dde321c07f8fc91fe942863548d150d4a41cc2df86bb18ba1aac6aa844b088a380c287855f214242dc7858f470a7640ec5c190b905c60b9467d866718022fd47cb80c117a6455a7cbc6a902e23e5a850c6ab1a2a1a943548167021e3bba6aad0730b821ac42df86bb1a2a1a9460f8d552142102c6fe4d55983e345435286a902ce1aac0878eee9feb325c0a68fd09a2b1aa468a8ff520e61aec2df8d550d761a940b386ab1ca63bd47778177181e1a9c64486bc9feb1a943548ff50d3e018462e84b70d453fd635486a51a2a3fd43538e53096e1a8a7facff5096e1a8a7facd150d4a41cc7fa86a902ce445c3558eef1dea03040bb8daf0d7a2ea463a80691ee61a747a3853b06d636348ab83af0aae44547268f1f217217fc5ef4ba9a0e62ea423e86a297531a943548d151ca61aac0b38eef01823bd45d4814d023e41cc0bb8daf1d061af47fa91170d462e246a99035097a38fc1b583750d3a1ac41428f831706364c85b82250d6633b46d44e3f82ee1af488a8ec91b5e38fc8ab841f082a35f46e98bed0c0a380c8554dd38c06374c60b915297131a943548d151ca61aac0b38eef01823bd45d486a3029a3b2408f907302ee36bc7419117212604b471f836b06ea1a74358901919f638841e690b70d6612f46d48ced171243f25d4d0731fea2ea423e86a297531aa483986a502ce345488b86ab1dea3bbc0608c972126339471f83750d620dac34e80331fbe2ea40bb8e531b5e3a0c35e8173017e031435184bd19ea3e0c5c18d93216e089435990b503f201240ce8ed71b0e3b446a28ced0546004489a4f8386ea1ac41b5869d006640d467d830b1f06320c359855f216e199c78583cd0cda3c6422086049c7f113471f8e031f562e0c6964d15a0e61aa43528f931a2a1a9c08a8b7100d2018434e869f22b21aec2df91412162424c83f51598d4a2dc4030869f00d21a741b5806d18ea1aa468a86a7022a3e4c0b391590816421c5e690e51b2e0bec6de8bc716ce3cb28acd07322b2176435151598d4a1aa40b38d150d4e41cc5b886ab02e22d2460f80ab015231d4030869f00d21a741b59159022a027c5e38d911e5a403c6da82e3206a368c55a80ad108626bc02e806d1f262c8c33385570abe157487f897912a224ec46186a91ee23ce48978e770d4e414445988cb11d643dc4a38d591aca37ac65e8d5b1cf6203c61491191d0a))) (q (q (ReplayFast.packedGroup 6 0x455c60f8f7321621ac466e85bb0b7e36ec6948ca105d205bc3518db1018a02fc85786a902e204548048c8f16be365c7a28fd3168e115c1b5869d1f8a15c433b86790aea12dc729810d0d7e30ac04b8e551e5a116c6184db19b061a8a608d157183e44e4352907305be40d485886b10a8a33742dd85bf1a52304417486bd1b623e4c2238c930d4e188c81c8d1705560a8435186b308f211ec23b86ab2052455482d8dad17da3dac70983b3076a33f42838ccf0d8243e416083831a0230dc6818db31e0a3c0c5f88bf8a07344e42a286a520e633746d884471f26455c60f8f9517da40e48144c939b623e4c35e8c9308f21a8a6d8cdb10d7a455c60f91390d4a41cc16f9017206a42c435885451a520bac0b78d27018234ac87286a902ee0c8c81f8e230d4636e47b586b305564042693cd830d4534ae35386bd22721a942a29157183e3dcc83982df206a42c43588cdd0b7e36ec65082eb05d205bc0bd8b5f1a5638946a7833305ba3ecc67e81f919e21acc6dc855b186a349a6d8c6bd22721a942a29157183e3dcc8398cdd0b7e40d416f8dbb05d60ba40b78f9b049e0cd419c8db11f661acc8178f6b0d56353c0c48ce316be36e42b58ff302463f6c34e5157a2721a9483982df206a05bc8ab8e690d4e44345a486a909621a8a8abd10d20e61af48728d750d51404680891570d3a36b420e849708ad439625886a2a15f12c43514c45988a1aaa886d10d08f21a8a886c6a520e644e42a2910d215e1a9c6d8901708163dcc16f903521621ac466e85bb1b7634a417582e902de1a8c25686a921ca04546539009192e3d146cb845706d61a7401984b51b0a3e4400d8b8b17263502653cd830d45443635e91390d4a15142058f73206a41cc16f8dbb05d205bc351910d0d520c8c6c181771c4a329c08e8c96a21b12b43514db1a272102c352907305be40d42a28cdd0b7e34a417582e902de3e6c124833506723ecc783902f1f2636c485786790d4e3c940c586a3095a1aa48868115215a3d526d8cf9b22721514352907319ba102c19c902f1e0e0b7c81a83351b760bac0b786bd1b62062c3518ce31b7212b481f4db19f3644e42a286a520e633742058339205e3e4c12786b3066a40d416f8dbb05d605bc792872d1b6144e634f913901821aac25b86a2a27344e42e286b10d4a1a7c030907302de34bc35590291a0e3f9c7c98fb50d46352c6728dcb1f4a39e415586b31c3a32548534fa58d4a1a7c0308fa502de33945ac86a30492093475f8d3f0d7a3b146b9869d0d523fa464a4d4b9a5e1aac352869f20e640a435190172272171435880611f4a3e4c7f38d070b7605bc81a82df1a96406c68f86a916921a9c30e8d291e8e3974724869d1a3610747f484571e4e343c60e8c1b1bf1347e35185bb0b66347c686869d095e39746b68d2918d6187479386a7027a3d1280dc6a321861af26a5c33d20e53afe34f86a519ca3afc7d24d2f896e1a8a89cc69f2272030435584b70d4544e6352907302de44e46bb86a2a2731a9434f9139202e41cc6978d070d46352c7a38e5d203639226a5c6a30d4a1a7c030816f19ba352c6728dcb1cf2345c15586b31c3a3254853c6a9029a429a73cc6a502de339419f814f09621aa2697c4b70d45352e352869f00c205bc124824d1a953afe7648ebea27344e43514c5398a634bc73c4d4b8d4a337434f8d4b19ca3b948498e9ea0371a7468d901a9a1b1a8c20e8d0d192b325435150178d4a41cc0b790170d52433463c810f1f1a3bd4885814f1bb23392885d10b212e1514352907302de433463c8f9d0d3a2d446ea8f8d21323bdc1d7901721de1af46bc86b31a4642ca6bcc24f05560cfa7c6c4b70d4543be08786a520e605bc7ce869d0d520c8c0bb90ef1f1a35e415582a720960a8435986b11bba401487c90ed023a37026eacb510d461a94839816f219a31e47ce869d202e1aa488590970a8a375467583230d7a3e9c2ec8dc5021e426477a90291dee36bc6fc83b3075e17946454dc5a12e41cc80b86a91baa0c8c35e861d19d62d4435186a502de433463c8f9d0d3a442c2a28dc5217a37e472785fb0bfe15a43208ed517d6303a7a7c6a51692321c6d78f4e9917151464586bd0c3a37dc78e85e90bce3d9c7c091451a213e9e25b86a2a28b3b8c1b486c1228a16dc30786409bab2d44885854520e6362c35186a502de433463c8f9d0d3a425c19f85d9021e0aac6ea84b720512d4635290732216307c205909898f31a8c25b86aaa10b1aac20584c32109375635985451a463752866d0170d52442c84b86a520e605bc81a82df05d236ec73486bd064643340bb8f8d1c4a2da404f8c78a10b1c9c7924db18d7a1a946d89085207e36e47b550cd8d4612dc355501789621a8a6eec5550ab6377480b504b86da412c8664b6d844a0c7a77bc0c11b5a1c5477b50978d4a1a9c84b86ab16da1aa40878e5296db12c43514f23895e1a8a858c5c5216132563928f26a0bb0abc82e5097896e1a8a6bccd79067d442e34f910b01821aac25b86a2a2171a94839816f2216425a853c4bd2061442e25b86a2a15f40d416f90ae9af33e6c67c86b1051635e26a1cd430d65405e34f90172215369e16982cf1b4d391e723869e9e6b01a46d44c0f981e030434f8c1f1e6a1c548534c938d5605ec77a5073a0e612c435150d9a1b21af28abc36b06ea) (ReplayFast.packedGroup 6 0x44e435d82df02de307c3518cd30e3a102c73486ab1f26372c643909f1fa231d4034806d00ba1a741b58e650d660e247ae84df1fce426467a913f18421aa461e8b491bb61a9a732ccd30d4a3f44034869d20e644e435d82df02de1a8c6e58e691f26100c60f824f1cca370407f8fe71af2311473190711c063622622c32b173e1aa46228ee899eb41c47018d889ccb41cc66986a5183e102c89c86bb190e0b7c0b786a31af2053c25886a89fa3307c669840b0d4a44e435d8c8720e60b7c0b786a31b9639a47c9840319ca3f443598fe71cca33d48384e6582de366c64a86a91cca053408f8fef1dbd3f46352816f19ca3e4c1278fd11cf236140a68d1718d6337284fc6a50d76427c7c980610796354c67280ff1d9240f470190c11de204fc7104cd38d46307c352907322721aec16f816f0d3e01847cc8ce51cd635dc66986ab190e405c3598d9b1fce325435483f51cca053408f8fef2061405e60f86a522721aec34f8cd3190e41cc35182df00c2093c1558e7899a712dc3514e6b8d3e39ac35d4d7185e235c2689c6bb050e35e47788bc11a25337664a86a8a2731a94839816f2272151466e8cd31f26405c7348f7320ca1af435184790d5640a472986a719ca3bd430e8ec91f6a053c7b08dc31af20ebc1db843d08761acc7098fe10c8141966698f93202e1a8c23c90650d5539a660f840b1ddd405e35184b10d51334e8398cd30d463374352816f202e39a46e58d172272151481a8f731c8a431c6208dbb1b0638ac353861d19ca454c2dd82ab0d663b247b58f750abe3b527bac5750ae23dd435385111eca38142658f10a2a7198c3204e698d4a41cc0b78cdd2272151481a8f731b7638ac3538d830cc639a26cdc16f1b9a09346cd4dbb8d4612c43544d83a2721a942a290351ee6360c6698cdd20e605bc35e8dbb02ee0c8c8a98e451d45454e8398cd305561acc81a91390a8a360c80b8cdd0d4a3dcc6dd91531c1e3dac0608dbf0d6205bc71586a70d7a0c8c0bb86a3054e345c7bc8bd9207e157c7ee90051daa3dd428385111e2e380c8a3845706d61a747148033218e353c7128f01176a36e40d18d449e2f407478b869d19f633125ecc6a70d7a1a8c89f8c950d3a0e141c18e291a9e2f6478085790ae638146ff84c709563c428a9c6a520e605bc66e8dcb0d45383e35286bd21861a8a6cdc38d18d605bc6e68d9b0492383a6ddc6a309621aa2792c4f709f23b5281acd8320e6334c15586b30d46345c66e901722721a940b78c1f0816102420090351e4a2d24353861d1b7616cc2dd9143213e372c6ba8f7522a6339463a806900c21a741b5838908ae45347938d0f092630747a751538d4e187476491531b8630642b88e049b771a9480e8dba9e4b1a8c25886a8988b31ac64a50358d4a307c89c840b0d7a40d46b986a8a06b12c43514d839b061a8a669d01719a6171435885bb0b7e16cc81a86a520e605bc66e91390a8a31147b98f25229e38ac353861d0d46366425b8f13201a372c7228fc10d3a3d447e285710aea404c2af8fb31daa353c2888f6509963ef27b2cf750a2237fa7e0c0c106d63bdc7e0905b1ec93c4e352907302de337489c85451ee638ac3538e6919ca19847648f1299a740d4352907302de337489c8545188a3dcc8a78e2b0d4e18743318640a29f453c3514d999e4a44e43528545188a3dcc81a8cdd20e605bc3518d991c0616ec2e286b119a618cc6728d6f0d5238ac3538f071dda3ed473c91531f163eec2f78df89e0f12dc3514d6f89621a8a669d0730d4a05bc89c8cdd206a15146228f7319a638ac35386631cd138ae71586a499a71a8c25886a89b331a8c79291390d4a15146228f73206a3374839816f19ca366435481150d4e18743208115096e334c7764d99a02e44e466e86a520e605bc3518d991b9611341b98dbf0d62115467a8545188a3dcc67290351fce12b464a8eed18d635bc73c824f049209343598f071daa141c1c683830aea366c7028b5b0d4e308409f8b6c9b3341cc89c85450cc63662792d1390d4a15146228f73206a3374839816f0d563c946e38ce4988b40d466e901722721a94839816f183e102c20484010d563f9c62285b30b7e16ec2e286b10d46433c3199143213e372c671817716921a9c7c78fbd9eea1a9c66e901722721a94839816f1f7a1a740348ce51d9231c47e58dc31f3e38127dec36b1f7a115c32c8f9f1a1d3e3e352816f0d663e3c6bc906d1a1e33ac2f7900299c712c435450cfa272102c352907302de307c8678b490d4e40d43318e68a19f433c351513f883a0e2464a50cf89621aa2622d13908161aac60f9035202e1514352907302de3114351901d0d3a01a48678b490d4e1874320909f227d433e35184b10d51311689c840b0d56307c81a8cdd202e1a94839816f0d46311480e8dbb8d3a01a484f8dcb19ca113476483c91ec140d666e91390a8a1a94839816f0d7a1a8c81a8d831b761aa419181771af20cfc81f86b3049209346108f6b04ae433c6714dbb89621a8a7c5cf9b1f16401416e4ce3a0e61a940b786bd227212c481f8db919c6198c6dd5035a0e6307c35e9139081640d46ba86a8a06b12c4351503d87b240f266ed073067644e42a286a520e6337481a84471f26455c60f8f9517da40a423c86a2a06b41cc19d91390d4a41cc16f9035182239a435390170a8a)) (q (ReplayFast.packedGroup 6 0x2c5459190d90d6228046548f3d1c0e3b8c6f8911907723a1488289431d3635748528f152066253c7978f7d11ba339c2368e409e5f2a94553911b1ce609641d4811f1e5e2de434e5033822a12647a28fd49e7b364c5c186bb0d4a0b9417186bd0d4e411c5af81151e520b746128bb71bc633f45b990071b4a08e46108f0d1dc208ec2b7856b1e7a3cfc7138039206635a25b4cb691c49362e25886a2a2730214861507399a61a6435586a50d461a2c35e869f0182430a669ccd30d4a41cc89c86bb05be05bc6c586a320763e4c23c90a91dea1a7c1428fed0d620dd46bc8d151fca1aa27afc6b31ebe391268ac14f1a2a33927f2c4b10d4540ee35286a31b16380c81d8fe500d2018434e901d0d3d3f966c586a520e644e435d82df02de39147f28e610d5233e419f83291eb133e61508f589cc312c43514fe58d4a41cc89c86bb05be05bc3518dcb1b16380c81d8cd3049209347f28e61050a1ac467c85410d3e0184672844d1a363b9c5ca9000a15342a43554fe59e8e1c047f24d8b99a61a9483991390d760b7c7908f4721d61a8c6c586a520e644e435d82df1e423d1c7788cfb19a605bc6728e451d922d647cd8f9308f23bcc35590291f6a370c21d8bed19fa39bc7bd82d69f373e6c352907302de44e435d82df19ca1a8c6e58fe7173e047c5ad86a9192a31ac2578ed6973f2d643538b9f0d3e3e6c352907322721aec16f816f1c8a33943518f211e8e3bc467d90712076334c8188cff218e0aac17886b30d7a421461c822b1f121ac41ba905aa10b2e7c34f86a316b21a9c89c86bb0d4a41cc16f8ef102de39146c5903b20e23c8467d8ce51f3640c467f90c705e21af484282ab0d662ebc6a98f4719a62fec2af869d21be0b5c08681111a8612f46de91211dae02fc00c8df49a871a9483991390d760b7c610832b19a605bc6bc4cff8d3e3d1c66986a520e644e435d82df02de0cfc19581530646308435e8bfb187208ac34e8cff0d623cd46a150318d4612c43544b9f96b23e6c352907322721aec16f816f1c8a33943518dcb1b163c847a390711de2334c118822f0d6235e45cf811f16b61aa425686ab1fce40c41fd8c94973f3d1c610832106562e7c3548c9902563d0464d8ba11782325463583fb1b5535e66bc8d4296b31a94839816f22721aec16f8ce5022a1aa425886a29f371a9483991390d760b7c0b78e4519ca354c3518dcb11e6362c7908f4720e23bc481d88c319a62c5449d8cbd1f36093c124824d19f2437c3598a2d18b630843588a031e72047c08c8b5904621aa44bb86a7129e1fdc34f880f20be356c7038c6718c643a4459894711d2232c6ac8d631c3235944a28e911d4235746278c4d195227f45078ea9095a26bc81089f91416289c71c8caf187e3e4c7378ba71bbd30fe35184ad135e381c82f8ab511e62bd4461893b187e36247bf85df208232541c68f25108628646b08cab1df228846f38cc11c2e3a9c6f68e8b19a22ae455b8e7d20d238cc6294caf99b232bc70a834905e23ad26c4c6a31b120dac89f8c071a1d30fe35186a5187e3d4434e836b227e343e22b85d71a1d362e352907322721aec16f8f211e8e334c87586a520e605bc89c86bb05be1a8c2ec847d1b96334c7908f471b163bc4838903b1aa63394722904d1dde1a7c5bf86a721421ac4115905d184242dc25886a8a16f30f434f90a10d623d1c6c58cfb01320cac85b833f0d662e9c8478c2505e22ed4813869d033a36a42b08c2f21be00cc6a250a186ea1704226505d823e2d6c3548c9518d612bc76b4b7f8d4a41cc89c86bb05be3c84351904d1dde1a7c0b78e4519ca354c2ec847d1b96334c7a38d8b20e23bc408c82f9022a04fc3548ef5192a2dfc610905d0d3a038c8508c24a0bb31ac89f83870d663b5c8478b9f20ba30925bfcc6b1e8e08ac5bf86b106ea14542e08dc91d9613ec6d34eef8d561a94839816f22721aec16f8cd31e8e362c0608eef190e0b3c73c503ba2721aec1438cd30d4a41cc89c86bb05be40ec87586a520e644e435d82df2076334c0b78d531c8a03fc07086a32126112423e84791a2640a47bb86b30e662fb2849c6a520e644e435d82df02de1a8c6a980e101fe424c7228ef120763e7434e8cd319ee0dac65a8d131ae21acc35e83891dd63daa65accf70d4a41cc89c86bb05be05bc3518d5301fe391467290711de23e7434e8cb50d563bd4777813f01823c8c3538e5b987a3fca65ac4b70d454286850908f854a423a791c6ab0d4a0384669907322721aec16f816f0bb20a1c81d8d8b0d3a3c8c354811f184232d461c86b106da145472d8ee319e21af41d081770646353c85d4f23a1261aec143903b0d3a3c8c64a8c6b1dae2d6c65a86b106da14546e48cf117fa3b8c1ab8e2717ee3b3267bc69f19ee030435584b70d4533de352907322721aec16f816f0d3e33dc84986a300c239147f18f9d0d3a334c7358c151fd21ac47239099050e40ec7788f2119f208bc5e08c95096a363a5e0cd17067e2f0433290df05b9391e89c86bb0d4a1a7c0308c150d6241cc0b782df1f3a1a743518fe91cd633dc8498cd31c8e3bbc2ec8287192a12d481d8f210d5233e41178f909c8f44e435d86a50d3e018460a86b120e605bc16f8f9d0d3a1a8c7f48e6b19ee424c66980fb01fa391c81d822f19f237242ec8c9507fe363a669c6a520e6) (q (ReplayFast.packedGroup 6 0x1a941728ba50d321aac0b48cd916461a2c58a90d9135e1af466d893b0d620dbc7d68e0709621aa40bb8d731a0e307c34f880f1dc637c455a8e0918ea39dc819894e9f5b447c66986a30d623eb4151836f083a0b1c1658f930d2a1aec35282e5174a1a6435581690d161af466d8d170d4e05ec7ec82f51a0e3ca460f8d9319d22e6c2588b851e6230845aa8239192e32446cb8de116be08ec69d8da5184a3cec2298ee1188233242de83591cd9336e6698cdb0d161af266dc6a519a61a64355816919b605dc35484b10d45447e88f865b19a5385e70b8cd49def307c1b58ef70932115a88fccd30d161a6435e86ab223e3e4c77a86a302ee12c4354511fa23e334c34a86bb20e60a1435882871c061a9434c86ab02d21a2c35e86a31b96397c1ba844c9cbf1a9435586a30d3e0304861511f99a61a64355868b0d7a447c7c98ef502ee1aa425886a2a23f334c34a90730d321aac34586bd223e3bd40bb86a909621a8a88fc6bb06120c4435282850d620a1c70186ab02d21af488f86a91ae605dc60f80c11cbe34c434f832d06ea3d6408e907118ea3b8a838cb530899447e25886a2a0e7334c34a86990d161af434b90731de2447c7c98cd30d2a1aec34586bd0d4a1a6435590731de20bd44a786a71e423d1c178907102d21a5c4d78cd9162a2c8c86c8739021e1a8c4798dcb22721aa46b98177183e030455a90eb1aa633945b1811f182608ac6108c3d065e3fcc34e80e31a9e0b747808cfd1b723c32609c93b1c0e230c8748cbf128e35644bc8d651bd632f474b8e7b0d523dc479c880f0d3e38246148cbb1166232c4758d63128a3a846ae90a513fa2d3435286b1140237c41ba8fd51e2a0ebc2268c13085244ac2de8ec11f0a310c7be8c251086038c746513989621a8a839ccd30d321aac34586bd0d4641cc7c98ef502ee44e2839ccd30d321aac351868b0d7a41cc77a8177227312c43545073a0e61a9466986950d760b8c35182e50d321aac0b48697135e336458a8b230d16436435e893b197a043c0868111118623cc89c830b05e20bd417986a7129e316c7038e091e7243a465f89471ab23a5c73d84b10d5225e46b9817720b236f46b280c111d237ac55a880f1ac630a44a28cbb1d4222cc6ae88cb214a23944fe9105169a250c7588e3b20423234883806900ba1a7472d8c20a20f1aa435e86a5220e0cbc1968c21184a378408f8d7aa20f1aa46de86bd0d761a948838c61207e3cac65681f91ce62f248924c8d99a61a644d7893b11e6230c70390e9197e251c6ac89791aca37ac65e8e971cf623a46b189451d42357485289fd169a27e450886ab0d4a1a5434586bd0d5235cc060880f156a02fc60f8e0919b22c54591869721b21ac450083750a8237c47718c8d07723cbc7be84bd108544e666986990d561a5c89c90730d4a1a5435d82e30d461ca417281690d161af439c8d931706362c3548d7302ee307c712832f065a12f48238225184230d402e8de1023e31bc64b8f4518d62d847938d4f19863094230846b05ba41b46208c2719fa1acc7638f0d09ba3492823cd8b0d52334c34586bd0d4a1a6434a8d9320e635cc0428c1f17061ac41ba904718ea3b8a823d0730d620dd43528cd30d2a1aec17186a30d321aac345869702d20b946c98d8b0d7a1aa40bb8e25097a210c19790831ae62ad4042880f017e307c5c188f3022204340879139135e336458a8b2321b224ec8238e071be23b8c819894f1cee1a747ef8d4f19860b745c28b73047236f411d8f351e7e35a273bc97911861aa47b88f39185232ec73b8cbf128e32dc46588eb1ac6251474c8d651bd61ac47508d5d214a3c545008cbd1ace39ec65483a9203a446c2de91009c4b389469e9106a08f1aa46c986bd0d761a9435390471e62420479482dd1bc6365c61090071b4a2dcc6f086bf1dc22d2c1fc8c6e9b1712c4351513999a61a6434586bd0d2e44e46c5911f9dea0d1c16d4d8b99a61a5435d86a505ca1a2c35e913905e6316c79c907305ea1a9c7048e07129e0bc417186a30d321aac0b48697135e336458a8b2321b224ec65e810f118623cc8748cbf128e356474b8e7b1b161aa44bc8d7302ee359406080b11bd62ad44078843185244bc65b9119119623ac7428d63220a25144a18ea11d62357475590a5204227f44fc8b4d142241647188e3d1d5a3a948848aa51ce60d0481f505991ba236c82c911e9b1712c4351513999a61a6435586a30d161af489c8ef502ee12c4354513999a61a5435286bb0d321aac6c9907305ca0b8c0b486970d161af4086811122720dac1ba869d0d6201a411280331b161aa46b981771fbe02fc057906f1a9e3f4c61082dd03822dda6c5c4b10d4544e666986990d561a5c08786950d4a1aec6c9907317060b8c35182e502d21a2c35e87392272362c3548d7302ee307c05780ab01462da4197832d1e7a0894610811f1bc2325c7a28b611a9e330c61282dd19fa07040e281bd1e1a3adc2b7856b176e10cc22b4bb78d4e2edc6d28b571dc2389c7684f3d99a61a644d78d8b12f224ec355869711e6043c46186a91ee23ce435286950d761a2c35e8d730162210c8978e77197e251c39c816905c61a8c8398d932272203c172817701462da41979083185232dc46588eb1ac6251474c8d651bd60cb465e8d671cf602ac05f8c1f0222043455a8b8319b2) (ReplayFast.packedGroup 6 0x1a8c25e84bb0d421ad46698ba50d161af25d2c6a5174a05bc6698cd9223e2e9c5b186bb19ca354c3548177064635d460f80c10d3e1a2c15082a71fda3dcc6564d538d4a2d8c35d8ba502de336488f8d530d3e345c7c9911705420a9c7f68f731ff9345e3518d530d4a2d8c35d8cd9174a05bc88f8d171b961ac480c82f11ebe1acc89f869d00d239148634f5f974a0aac88f4dcb8d3e33643528ba502de1a8c5b186bb1b96447c15582a1054e3d7c7fe4b638d2a334a5d3ccd30d321aaa672cce50d3e2e9488f8cd3054e0a8434d86bb0e3e1a940b78cd91ffa3fb47b9cf731c8933965d2911f19a60a9c150869b0d761a940b78cd900c239147fe4d5399b21a945d2816f223e01846a98ce5174e2d8c7cc82a11ff93e663528cd3174a05bc66c806119ca354c5b1911f174e1a8c7cc8d170d361a3c35580c10556431c6a78d770d6644fc64a869d1b3637347db82ff066e3bf45c78b85204533665d2833b223d2e9688f8cd30d4a1a5434c86bb0d5605a45d28cd91e8e3fb4790869f059642a266cccd30d321aac34586bd19b23bd40bb8fc90d453ff67fe86ba99b32e943528cd30d321aac0b48cd916461a5c3458695162a436435d89af0d7a336c88f8f9305963bc479086a311e60bc417a8dcb0d4e253c65e90c318fa1aa40bb914321d62ad46a98ce5174e047408f8c2518262efc5de822b21e531f625886a2a1871a8c35286ab0182430a65ec6a50d561a8c34f80c121852e9666986990d561a2c35e8ba51dea05dc35484b10d453f2625886a8974b334c34a86bb0d4a447c5d286990d5605a434b868b0d7a3e4c16686a31f921a740348cbd1e8e31f46838d7303123ae43548c611fbe2ef46124eb989621a8a6b9cd7309621aa2683c6a519a61a64355868b0d7a1a7c68381771d721aa265ec6a51f921a74034911f19a61a5c47986a30d321aac08682c7059a0b2c7c986950d760b945d2816919b22c8c3458b1521b226bc35e8cdb118624ec65e8fad1e72307c0608189017e2ad440790151c0e38248748cb1197e251c6f88ee30d5225e47b88fdf1ace30a45f78e7b19762ef419788b3184a232c25e8c7d05e23db44758843044a3ca46b1911918422514742811f2082378474c910516a63a046b289431c7a37ac74d8eaf13f6357471d8b4d214a40844fb89f3142228347548a2721b6280c503907714462a9c66b85830af215cc70b8e7f1d4a38d446e846908b611bc72a8c2d1bfd436e0df90db1fa93b8e25886a29be324ec88f8cd30d2e23cc66d88c30d2a1a2c34c89af0d4a1aac35d8cd916462c5486c8169021a3f247d68f39031202fc55a80c1101e405470390e9197e251c7048cb1183e1a7403486a302220b1c1668f9305ca2e9435e8cbd0d6228046f8837507723b8c75c86a912f23dc47ef90331ace30a44a78e7b197635644598d65119637ac4758ca91ac625147508d5d214a3c545f78bbd065e309425e8c7d05e2210c7948b851b7a3084797811f1efa2d4c67385bd08992fbe35d86a517de318275cc4b10d454056352869d00d223cc35182c705961aec1728ba50d7a24ec65e86a712a20bd480a8eb91b263ca45af8bbd170a3cc45cd9051184a316c6488d972106308425884bd21d22ee407a8b57185241044bc8843197e27ac65d8c5f1d0e3a046ad894711963a146658e3d1cf635644758ccd12863ab47578d65128a3a6c7528e951d5637ac73f90a5204227ec4fb89f3169a28445068de722123aa45138a23154e335c12c8e171a3a280c50081c703863b4279cc6a519a61a8c34590c30d793eb666986990d561a2c35e86a50d3e1a8c06090c29f93447c669869711e61a8c34c86ab05963e4c34a86bb0d4a0b945d2816919b22c8c3458b1521b226bc35e8cdb118624ec65e8fc910863eb47a38ab518fa364c17a82f30d4e253c62d8e071e7243a48978cbf1166251c4658d5911d63a5c6b18e7b128a3a847498deb1fb238242a086b1140632a4887880f18524464742910512863ac474a8eab214a408467481891fe630f42588c2100ba441a674d0c30d45443e35186ab0182430a7ecc6ab0d461a7c683817709621aa27d6d11f19a61a5c7c98fc910861a8c20e88f30d321aac088810d058e0b2c5d28cd916461a2c34a8b1521b226bc35e86bb19b6230c49d8cbd0d4a3eb47ec8e0721d232fc4a3910f06d6382422b843319d2203c658912f1166232c4758d63128a3a6474b8e7b16aa307c05f8ff31dee416c55a8be721a6253c86a8c291d4244647498e851bd644144a18eb11d2a3aac852902113fa27e45a68a11221212c435489791d4a3ab471e8e3111ba236c82c810505e242525aaccd30d461a9434590c30d7933a635186ab0182430a887c6a30d561a7c06090c29fb33eb488f8cd30d2e3e4c7e488430d46107447982c705961a5435d86a505ca2e9434c86ab02d23364591868b162a43644d786bd0e72336c461893b197a1a9c4a8817b1fb20bd48878d07183e364c6748f2918b61a7c4078ab51e622ef45cd8f3906d632446cb905121062d54610912f1a76369425890e918522d7c61a88b308a63b844bc8cbf2232309446583a91ab6251c7428f6d11d643546928e7b1ab233348828f0d1aca25144a184e51bd63a847588a03195227ec6ae8e3b141e42948108ea913ee439a7d6d11f19a61a5c7c98fc910861a8c47986950d76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000210002000000000100020001000000000100100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000210002000000000100020001000000000100100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000210002000000000100020001000000000100100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 56, 96, 113, 128, 169, 184, 189, 253] 0x2000000000000000210002000000000100020001000000000100100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

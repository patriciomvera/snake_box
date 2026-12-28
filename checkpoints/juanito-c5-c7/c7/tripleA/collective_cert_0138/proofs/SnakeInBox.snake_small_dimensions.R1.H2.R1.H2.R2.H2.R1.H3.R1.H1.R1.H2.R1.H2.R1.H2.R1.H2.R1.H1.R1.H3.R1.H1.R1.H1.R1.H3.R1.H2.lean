import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x2023e47a879)) (.fork (leaf 0x1a626c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdedb636a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb0559232)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x108e0a264)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x17a2844e81d) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xf4de2258)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc8589310)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x11f637270)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1ae2644b817) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xea5cd252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xbbd70238)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x112e1e26a)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ca38c32863)) (.fork (leaf 0x16a2a452885) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12f82e)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xd45a1340)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x15226444887) (leaf 0x129e4c496)) (leaf 0x400788ee1d83a0680b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 0 1 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 25 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 31 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 3 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 28 2 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 10 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(prev h 34 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1aa2644a885) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xea15429845) (leaf 0xe45c124e)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb6d662ca)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x10ce12422)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1a624c29813)) (.fork (leaf 0x1c62cc528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xf8dea3d2)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x125e44274)) (leaf 0x1fe3c4778af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x60040)) (.fork (leaf 0x1762744d81b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf05d9256)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11e80c)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x11862926c)) (leaf 0x1d2394648a9)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1722dc548a7)) (.fork (leaf 0x16e2a453827) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x131832)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xb214424845) (leaf 0x12589a)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0x15a23445885) (leaf 0x13d84a)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 1 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 26 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 20 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(filled h 31 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 44] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x13a25449885) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe0dba372)) (leaf 0x37c3005f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x11a884)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x10ae0e264)) (leaf 0x1c237c6e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x11e21c07807)) (.fork (leaf 0x14227c4e899) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xf6de625a)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcbd90240)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x122e3e272)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x118201)) (.fork (leaf 0x1422644a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xed5d3254)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x11d88a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x114e22442)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1422744c895)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x130830)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0x124818)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x19226444809) (leaf 0x12c651278)) (leaf 0x1fe3e47b8e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 13 7 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 25 7 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(bitC h 63 1 5 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(prev h 28 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16e2644b893) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xe75c738c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xb956b2d4)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x10f617268)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc216428849)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xfb5ef25c)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xd259d244)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x127e48276)) (leaf 0x1fe3bc6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x7c078)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc458123c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x11be3026e)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1d22c4548a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x106605408)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x130e5a27a)) (leaf 0x1f23dc7a8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(prev h 2 5 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 2 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 9 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 34 2 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 5 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 24 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f23d45c879)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb255d2b8)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x10a16f) (leaf 0x109e0c264)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x11221404805)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xf5de4258)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc9d8c240)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x120e3a272)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x13225c4a889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x12a8a4)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x113e2043e)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1722a44c889)) (.fork (leaf 0x16a2b452885) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xfedf625e)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x13c8c8)) (leaf 0x1f23d45a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x2023fc778bf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe5dc4386)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xb7d68236)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x10de14426)) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1422741081d)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x12e8ac)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x126e46274)) (leaf 0x1fe3bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x6604c)) (.fork (leaf 0x17626c4981b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf15db256)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xc2d7e23c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x119e2c26e)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1622a4538a5) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x105603404)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xdbdb024a)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x12fe5827a)) (leaf 0x3ec3f87c0f71e43986b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 15 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 26 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 36 4 (by decide))⟩,(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x16a2744c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xe25bd24e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xb4d622c2)) (.fork (leaf 0x1d62ec568ab) (leaf 0x63e))) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x10be10266)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf7de83ce)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xcd593242)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x124641274)) (leaf 0x1e23bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x5602c)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xeedd63aa)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbfd7823a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x11662526c)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f23645c899)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21a424829) (leaf 0x1025fd260)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0xd8daa248)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x12d653278)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(finish h)⟩⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 26 2 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 20 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x16e2644b887) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1298a2)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x11c888)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x11161b268)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xfa1b42e84d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfc5f125c)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x123816)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x128e4a492)) (leaf 0x1e23b474871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15369f53c))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xf3de0258)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc6585308)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x10a17b) (leaf 0x11de34270)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023e4788e9)) (.fork (leaf 0x1d22a453829) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x10760740c)) (leaf 0x1c237c6785f))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12681c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x11318d) (leaf 0x13e84c)) (leaf 0x2023e47b8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 27 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 6 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(bitC h 60 0 4 (by decide)),(inc h 31 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 7 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(bitC h 5 1 3 (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23d474879)) (.fork (leaf 0x1a62cc4b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xb155b2b4)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x158880))) (.fork (.fork (leaf 0x10716f) (leaf 0x10960b264)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x10a20c02803)) (.fork (leaf 0x1ba2744681d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x120890)) (leaf 0x1161b3)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x11fe3846e)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e25c43817) (leaf 0x1438d6))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xbc571238)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x11361f43c)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d638c35863)) (.fork (leaf 0x16a2a452825) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfddf425e)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xd4da2342)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x15226444885) (leaf 0x12a64d498)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(prev h 0 3 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 25 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 3 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 28 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 10 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe55c3250)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11b886)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x10d613424)) (leaf 0x1c234450861)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c62cc538a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xf95eb3d4)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x122894)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x126645274)) (leaf 0x1fe3bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xc3)) (.fork (leaf 0x17627c4d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf0dda256)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc1d7c23c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13783e)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x15229c43827) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x104e02262)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xdb5af24a)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x12f65727a)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 26 5 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 20 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 5 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 24 2 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a25449885) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe218428849) (leaf 0x12789e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xb4561234)) (.fork (leaf 0x15a2ac5182b) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21b428831) (leaf 0x133836)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744c891) (leaf 0x14a864))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xf75e73cc)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x121892)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1fe1fc3d86f) (leaf 0x13a844)) (leaf 0x1fe3c4778eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x4c018)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xee5d5254)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xbed7623a)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x115623444)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1722dc4c897)) (.fork (leaf 0x15229c51887) (leaf 0x152874))) (.fork (.fork (leaf 0xf21c434829) (leaf 0x1015fb260)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0xd7da8248)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x12ce52278)) (leaf 0x1fe3e47b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(prev h 20 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 63 [61, 55, 127] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 4 2 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe7dc838e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xba56d2d8)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x110619268)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xf21a42c849)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xfbdf025c)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xd2d9e244)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x128649490)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x7f07e)) (.fork (leaf 0x1422744d895) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12c828)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xc4d82302)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x104a07) (leaf 0x1388c0)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x2023e4708d9)) (.fork (leaf 0x1d22a453889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x106e0640a)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x10914b) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x13165b27a)) (leaf 0x1f23dc7a879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 2 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 27 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 9 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 34 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 31 1 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 24 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(bitC h 36 0 4 (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x2023e45c879)) (.fork (leaf 0x13225449885) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb355f2bc)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x10a60d264)) (leaf 0x1fe37c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x9a11406805)) (.fork (leaf 0x14227c4b88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x12d82a)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcad8e240)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x121e3c272)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x2023e4788e1)) (.fork (leaf 0x1b22844c897) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xecdd2254)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x114621440)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2b452825) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xffdf825e)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0xd65a5246)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x12be50278)) (leaf 0x3e83f07c0f51e43906a074))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 28 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 35 3 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x2023fc5f87f)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xe6dc6250)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb85692d0)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x10e615428)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x15229c14827)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xfadee25c)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x14621441803) (leaf 0x13b846)) (leaf 0x1fe3bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x73)) (.fork (leaf 0x17626c4581b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc3d8023c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x11ae2e26e)) (leaf 0x1f23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1d22a4538a5) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x105e04406)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdc5b124a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x13065927a)) (leaf 0x1141f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 15 5 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 2 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 5 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(inc h 36 5 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x13a2644a815) (leaf 0x140850))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe35bf24e)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xb5d642c6)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x10c611420)) (leaf 0x1c237450861)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x19e23c2780f)) (.fork (leaf 0x1c22844c891) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xf85e93d0)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xce595242)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x124e42482)) (leaf 0x1e23bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x5b036)) (.fork (leaf 0x1762744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x12b8a6)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc0d7a2f2)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x11762726c)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1622b4548a5)) (.fork (leaf 0x16e2a453887) (leaf 0x153876))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1035ff260)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xb214424847) (leaf 0xd9dac248)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x12de54278)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 1 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 26 3 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 44] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe95cb252)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbb56f238)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13583a)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xfcdf225c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xd3da0246)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x12964b494)) (leaf 0x2023c474871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1422744a88d) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xf45e1258)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc758730c)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x11e635270)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x119802)) (.fork (leaf 0x1d22c454889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x1328b4)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde5b524c)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x14224447889) (leaf 0x132e5e27c)) (leaf 0x2023e47a8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 3 2 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 21 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 10 2 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [116, 128, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 31 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 2 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 3 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1a625c49883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x18c711620))) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x108e0a412)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1201c02803)) (.fork (leaf 0x13a2544681d) (leaf 0x148860))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xf4de23c2)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x120810)) (leaf 0x1111b3)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x11fe38270)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e27c4b817) (leaf 0x143856))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeadce252)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xbbd702de)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x11361f26a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12f8ae)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x19226444887) (leaf 0x12a64d276)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 25 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 19 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 31 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 16 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13225442815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea15429815) (leaf 0x128820)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11b806)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x10d613266)) (leaf 0x20238468861)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x13a2540e815)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xf95eb25a)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x122814)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x125e44486)) (leaf 0x1fe3c47786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x43)) (.fork (leaf 0x1b62744d81b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf05d93b0)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11e88c)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x118e2a26c)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1ce2a453887) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x1318b2)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xdadae24a)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x13d8ca)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 26 5 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 33 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 18 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 2 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x12781e)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xb3d60234)) (.fork (leaf 0x15a2ac5188b) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21b434831) (leaf 0x10ae0e41a)) (leaf 0x1c237c688a1)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x11e22c0780b)) (.fork (leaf 0x1c22844f899) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xf75e725a)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x121812)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x12363f272)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x42004)) (.fork (leaf 0x1b22844c895) (leaf 0x148689288))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xeddd4254)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xbe57523a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x11562326a)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1722d44c895)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21c434849) (leaf 0x1308b0)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xd75a7248)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x12c6514a0)) (leaf 0x1fe3e47b8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(prev h 25 7 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 4 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 11 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fe3dc778df)) (.fork (leaf 0x13225c49817) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe7dc8250)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb9d6c2d6)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x10fe18268)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe21a428849)) (.fork (leaf 0x15229451885) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd219431825) (leaf 0xfb5ef3dc)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xd259d338)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x128649276)) (leaf 0x1fe3bc5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x7e07c)) (.fork (leaf 0x11519b) (leaf 0x14785e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf25dd3b8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xc4581300)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x10317b) (leaf 0x11c63126e)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a2334648c5)) (.fork (leaf 0x1622a453829) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x106e06262)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x10714b) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x130e5a4b2)) (leaf 0x1f23dc7a8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 2 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 27 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(filled h 61 (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(inc h 30 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 36 0 3 (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x2023e474879)) (.fork (leaf 0x13a2644a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe05b924c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x109e0c416)) (leaf 0x1fe37c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x3a05406805)) (.fork (leaf 0x14227c4d88f) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xf5de43c6)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xca58d240)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x12163b272)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023fc788e1)) (.fork (leaf 0x1422644b889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xec5d1254)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbd5732e4)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x11462126a)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232454889)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xff5f725e)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xd5da4346)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x15226448889) (leaf 0x12b64f278)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 17 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(inc h 35 2 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x2023fc6f87f)) (.fork (leaf 0x1aa2d44a885) (leaf 0x13be70280))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xe65c5250)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xb8569236)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x10e615266)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1c628c31823)) (.fork (leaf 0x1c62ac51883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xfa5ed25c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd159b244)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x126e4648a)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x70060)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xf15db3b4)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xc357f2fc)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x11a62d26e)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15229c52889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x105e04262)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdbdb035e)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x12fe584ae)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 26 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 21 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 33 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 18 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(prev h 36 4 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xe2dbe24e)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xb55632c4)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x10c611266)) (leaf 0x2023846e861)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x15e23c1780f)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xf85e925a)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xcdd94242)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x124e42274)) (leaf 0x1fe3c4778e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x5a034)) (.fork (leaf 0x13a26c4981b) (leaf 0x14585a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12b826)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc057923a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x116e2626c)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23745089d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x102dfe260)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xb212423845) (leaf 0xd95ab248)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x12d6534a4)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 1 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 26 3 (by decide))⟩,(up h 112 [110, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 4 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 44] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2644b887) (leaf 0x14167b284))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe8dca252)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbad6e238)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x111e1c268)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15a2a452885) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xfc5f13e0)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x123896)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x12964b276)) (leaf 0x1e23b458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ba2744d81d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xf3de03be)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc6d8630a)) (leaf 0x16e2cc51833)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x11de34466)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1d22a452889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x132834)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12689c)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1422444788d) (leaf 0x13e8cc)) (leaf 0x1f23dc74879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 3 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 27 7 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 19 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 6 4 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 31 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 72 [71, 70, 80] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f23d46c879)) (.fork (leaf 0x1a626c49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xdfdb824c)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xb1d5c2b6)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x158900))) (.fork (.fork (leaf 0x108a0f) (leaf 0x10960b414)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x9211404805)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xf55e33c4)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc958b240)) (leaf 0x1171b3)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x139842)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1422644b895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12a824)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xbc5712e0)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x113e2026a)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19a31446885)) (.fork (leaf 0x1ca2a452885) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xfe5f525e)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xd55a3344)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x19226444885) (leaf 0x13c848)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 25 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 2 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1aa2744a885) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xe5dc4250)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xb7567236)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x10de14266)) (leaf 0x20238450861)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc21741081d)) (.fork (leaf 0x1c629c51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x12e82c)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xd0599244)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x126645488)) (leaf 0x1fe3bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x64048)) (.fork (leaf 0x17626c4988b) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xf0dda3b2)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xc257d23c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x1378be)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ce2a453827) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x105603262)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xdb5af35c)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x12f6574ac)) (leaf 0x1fe3dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 2 1 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 26 6 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 9 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 33 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 18 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 5 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 36 3 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x13a2644a885) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xe1dbc24e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xb45612c0)) (.fork (leaf 0x1762b45588b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1e21c436851) (leaf 0x1338b6)) (leaf 0x1c237c50861)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12223c0880f)) (.fork (leaf 0x1c22844e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x10915f) (leaf 0xf7de825a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xccd92242)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x13a8c4)) (leaf 0x1e23bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x4e01c)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xee5d53a8)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbf57723a)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x13683c)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c236450899)) (.fork (leaf 0x15229c51827) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x101dfc260)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0xd85a9248)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x12ce524a2)) (leaf 0x1fe3e47b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 14 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 40, 120] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 8 2 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002403004) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142854))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x129822)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x11c808)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x110e1a268)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19a32c2684b)) (.fork (leaf 0x15a29451885) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xda19431825) (leaf 0xfbdf03de)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xd2d9e33a)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x128e4a276)) (leaf 0x1e23bc74871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1422744d88d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf35df258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc5d84306)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x10817b) (leaf 0x11d633270)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x2023fc708df)) (.fork (leaf 0x15229c44829) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x107607262)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdd5b3364)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13165b4b4)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 20, 68] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 27 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [119, 116, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 6 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 31 2 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 24 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1f23a46c879)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11a804)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x10a60d418)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x6a0940a805)) (.fork (leaf 0x1be2844f88f) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12d8aa)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcb58f240)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x12263d272)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x4004047f0fc1e038060080)) (.fork (leaf 0x1b22644b889) (leaf 0x144858))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xecdd23a2)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x11d80a)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x108177) (leaf 0x114e2226a)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1da3345688d)) (.fork (leaf 0x15a29442825) (leaf 0x151872))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1005f925e)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xd65a5348)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x15226444809) (leaf 0x12be5049e)) (leaf 0x1161f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(prev h 25 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 128 [127, 126, 120, 112, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 17 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 28 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 35 3 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x13225c49887) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xe75c7250)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb8d6a2d2)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x134838)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x19231c24847)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xfadee3da)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xd1d9c336)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x13b8c6)) (leaf 0x1fe3bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xf3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xf1ddc3b6)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc3d802fe)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x11b62f26e)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1622a453889) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x106605262)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xdc5b1360)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x1306594b0)) (leaf 0x2023e47b8f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 2 4 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 21 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 18 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 30 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16a2644a885) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe3dc024e)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xb65652c8)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x10ce12266)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3a06c0a813)) (.fork (leaf 0x1c62ac528a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xf8dea25a)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xced96242)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1fe1fc3785f) (leaf 0x125643274)) (leaf 0x1fe3c4778cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xefdd8256)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc157b2f4)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x117e2826c)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x103e00260)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x12581a)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1962ac4788b) (leaf 0x12de544a6)) (leaf 0x1f23dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 1 6 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 26 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 63 [55, 47, 127] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 2 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 69 [71, 85, 101] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16e2644b817) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe9dcc252)) (leaf 0x1d2324638c5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xbb56f2dc)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1358ba)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b634c2d853)) (.fork (leaf 0x15a2a452825) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xfcdf23e2)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xd45a1246)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x18e29c47887) (leaf 0x129e4c276)) (leaf 0x2023c458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1422744681d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xf45e13c0)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc7d8830e)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x11ee36270)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x119882)) (.fork (leaf 0x1d22c454829) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x108609264)) (leaf 0x1c237c4f85f))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdedb624c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x13365f27c)) (leaf 0x2023e47a8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 3 2 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [128, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 19 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 6 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(inc h 31 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 25 2 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15402e885307e22162752cd211d4a2912690ca371cea28e2752cea31d3e274475289db1392272c4dd89ad134a111c42a4ea59cda3a9474b8e9b1cd63a7c6938a3313a228d450f8ea7141627c4690896912f63a844c5899b135d3a9e51189f9115227ea750ce971d3639ac6938a2313e227cc4ef89e113b2271c690896912f6262c4cd89ab13462694058847510ad34864f089df144625844b180b308ee215a752ce6d1d4a2882736ca131cda2852752cea51d3e3a8c5078a1113f227ec69089ad13963a644f88e9d93be22944f04e9993a2276a690c9fb13f2268c45189a49d473a7c75189b29d3f3a7c693899c9d3f3a7c735898c9d3f3a6c74f897c9d4b3a5c7524e9b9d2e3a6c4b54e979d2e3a544ab4e979d2e36947498941128624dc49c8929122a243c44489109d4b3a9474d8e9f1d46349c73589f713a2276c4fa89e113be25ac4be898d133a26cc4e589ad135e268c4d2899b131625ec4b4896112c602dc23c88569d473a8c693899e9d473a8c735898e9d473a7c751897e9d3f3a6c74f896e9d373a6c74a89589d373a5c74d89469d2f369474b892a9b4b248c73389249d4b3a944e889dc9d4b3a9474f8ea31a4e39ac74a8e97139a273c4dc89bb1b4a25644b7897f131e267c4d889b3134a26744c6897d12d6255c690892b128224e422488549a43248c69089249b4b3a6c74b8945128e24e44958da512493a967528d271cd63a8c74f8e951d363a5c74989b5136e268c4cf898f12fe25b44b7896112b225144a38937125a006448789149d3f3a5474f895a9d2b253c73489509d4b349c75289a09a4f264c73989949d4b39ac75289909cd7260c73589849d4b3a8c75289809d473a8c74f897112e625844ad894f1a4e2542752cea51d4625d2752cea51d2a257a752cea51d322532752cea51d3a24d2752cea51d422482752cd171a2a2432751ce951d3e257274ace991d2a252a74cce9d1d3224ca74ecea11d3a247a750cd151a26242a74fce951d36252274ace991d2a24c274cce9d1d32247274ecd131a22242274dce951d2e24ba74ace991d2a246a74ccd111a1e241a74bce951d26246274acd0f1a1a2412749cd0d1a16240a747ce8f19a53a466688e8f90da333a741ce8317253a367418b909d173a0c5c74e899d062e32743ce8317153a165c48e8390c62e1a740c009118a002a73fc0091186002a73ec0091182002a73dc005117e001a73cc005117a001a73bc0051176001a73ac0091156002a739c0051142001a738c001113a000a737c0011136000a736c0011132000a735c001112e000a734c0011126000a733c0011122000a732c86f10ca2202731c86d10c621fa730c86510de21f272fc86310da21ea72ec7810015396e3bf800a9cb31df40054e578ef6002a72ac7790015394e3bb800a9ca31dd40054e4f8ee6002a726c7710015392e3b7800a9c931d440054e478e9e002a722c74d0015390e3a5800a9c831d240054e3f8e8e002a71ec745001538ee3a0800a9c731cfc0054e378e7a002a71ac73b001538ce39c800a9c631cdc0054e2f80161cd40044e2d80161ccc0044e2b80161cc40044e2980161cbc0044e2780161cb40044e2580161cac0044e238dc2001a710c6df000d387e36e80069c3b1b6c0034e1b8d76001a70cc6b9000d385e35b80069c2b1ad40034e138d66001a708c6b1000d383e35780069c1b1ab40034e0b8d52001a704c6a7000d381e35280069c0b1a8c0034e038d42001a700c69f000d37fe003869d000937f6003869b000937ee0038699000937e60038697000937de0038695000937d634180029be71a040014df18cfe000a6f7c67d000537b633d80029bd719e40014de98aae000a6f3c555000537962a980029bc715440014de18a9e000a6efc4ab00153776254800a9bb7129c0054dd9894a002a6ebc4a300153756250800a9ba7127c0054dd1891e000a6e7c48d0005373624580029b9710240034dc9880e001a6e3c405000d371620180069b8710040034dc187fe001a6dfc3fd000536f61fd80029b770f7c0014db987ba000a6dbc3db000536d61ec80029b670f5c0014db187aa000a6d7c3d3000536b61df80029b570ef40014da98776000a6d3c3b9000536961db80029b470b840044da185be00226cfc2c30011367616080089b370afc0044d99857a00226cbc2bb0011365615b80089b270ad40044d91856600226c7c0090562002a6c6c009055e002a6c5c009055a002a6c4c0090556002a6c3c25b0009361612c80049b07095c0024d8184aa00126bfc253000935f612880049af7093c0024d79849a00126bbc235000935d611980049ae708c40024d71845e00126b7c22d000935b611580049ad708a40024d69844e00126b3c2230009359611080049ac7087c0024d61843a00126afc0050436001a6aec2070001356e10280009ab3080c0004d57840200026aac1290001354e09380009aa303940044d4f81c600226a6c0e10011352e06f80089a93034c0004d4781a200026a2c0cf0001350e03a80049a8301cc0024d3f80e2001269ec06f000934ee03680049a7301ac0024d3780d2001269ac067000134ce0008065000534c60008063000534be02380009a5b01140004d2b80860002694c0410001349e01f80009a4b00f40004d2380760002690c02d0001347e01580009a3b00a40004d1b804e) (q (ReplayFast.packedGroup 6 0x21ac4398385072e0a8a830c87304ba0e0a82fc4bb0792140282ecd971cc5416e43481fb111a07fa82cc76d0eca0c8a82bc2e905ce0bac79c8540a0ab021c03e905384fa0a0472f505190ba172446a85c0a09f058442d504d9e3a0d4c7b4504b879a1da4280504985a63cfc4335047813e029472f504590e21b3c7a18816a087217c0c68d41032141061c28872a07f216c09d8160a07b193c32c8878a07709bc43550398352218281bc05b018540d643081a1036940ce43080d903653e6e0568f9b1cbd349643481f71a4a07fa812d0250fce2172818c85d029a05ea817c1f710d140b60808e629fbb3f7442e502ba0560dbc43a502b904a21cc1b6885ea0530a944354ecb83f221a269bcd37110e3b2a813c81910e140967a1834510e134de4298d371a7e0082811c0cb10ad408669b8e5ea03f08ec11e901d902221c280dc35910e1406609884b910b1405e0988859202b12e42a050138ace15b4808c18f10bd403e3468868a01b0f14280500b84de0e0a78ec32f1e3a21c2804c869041e401e0de81f6a00b21c43b18810a007030c42b50019c5a389417e8ff310e93ffe42e85670c0e17227fec04b05da19a410881bf10ee07b40ff4ffb83ca219a7fcc79b0f2a39927fbc32d065e16827fac17910b93fce3d487af1cc93d362698f4c9fe321cc19683869fdf126c0dc4fed827206ca7f5c85307d63fa630d83ae9fcf06640dc4fe58f3a1e647324fe384220c727abc1351ead3f8609882e906393f7e0d481991f523f762b3885e9e9f21747a785c89fb721643c385190a853f6609882e902413f5e43888471d793f5626c855b0a113f4e42c875f0eae13f473285411ca2152a7e8c849109a21d47d583249f9f0e2c4394fc59f8a31227e6cfc5188d3f0e7e18ca09f973f146254fc99f8a31327e3cfc319453f166218e7918893f0e64e8e7f193d3f06439836b070d3e9e7d38e610ad616aa7b7c5191edd3efe0d0885d034206640d4885f0ace171a7bfcf7f18c13ef67bf8c5e9f773dfc6314fb99efe31927dbcc73051631d27daccbd05fa32fa7d9c15910b53ec61b183849f5f39f415c4fad90e608941c38d871cbd3eae17b82f11cc53ea62f9885e9f4f104c2148e609f4b1bb4439827910d13e8e73b832b04493e8642c85410a9639447b74f9f90b60cb40ac4f7b90ea0e847bd82f71cc53e7643982e707093e6e23080af10bd3e4e3b4876d1f26219a7ccc7c91f2f0e0c4394f9586ca0e127c9c2111f2307a44334f8f90b214042a587590a223e227c6c86110e60e1418a81b29f1721c40cc818310e621d41c387c91ed13e2642c85410a9639443c78e649f0f21d46b48d6d07493e161c388729f0721642a388df0a893e0627080ff10b93dfe62d8e7b18b93df61e284b30a153dee1d08da107493de640b88709eef1bd47304f758dce1bac7304f7390ea210c4208de91bea21e27b8c84110e93dbe2888e649edb3ab420f841901863dae02888529ed3205447d88109ecf1b5436c88671ecb085414f4f638ace17e42d44f61809a012443b4f5f90921b3c40b4f5b9cfa1e2c7ad4f5d90ea20f470f88429eb7189c3a14f5385a63d4a7acc0db0932215a70ace151cc13d5e098813910b212e42844f558dde39827a9c215063d3d46730856b0862171a7a7cf251e9b137c7324f4b8eae1d7c7324f49832a21827a3c5130a3a39927a2c693043221aa7a1c7df0fae21741a588749e831a2c4344f3f85aa0b5c79ec3cd0a013cee137826b10ae3ce61f988689e6f132c25a8e649e6b12f42578e649e670d9c41288749e6304240858e629e5f0e9c43a4f2d9cfe398a795c2410472397a794c15f10b53c9e1d288749e4b217426985690b913c8e42d84c1083e1682790c871102e23e440a4f1f83d6219a78ec7c9066a216a78dcd091a313ac67588c1a9e333ac460c4f179d62305a78aceb118293c4e7588c129d573aac5674f119d562b32787ceab15953c367558ac89e173aac5634f099d562b12752cea514b134866908a429e0f34845204f059a4228fa781cd2114793c066908a3a9cdb39b450f4eff9cda287277ece6d14353bee7368a189df339b450b4ea39d46283277bcea314153a7e74f89ee9deb3a7c4f64e9b9d362712779ce9b13853abe75789a89de33abc4d34d279a4e2662777cd27132d39ae73589889ddb39ac4c34e979d2e25e2754cea912cd3bae75489649d2b3a544aa4ee99d2a254a6d2cda512513b9e6d289269d273a4c48b4ee59d262452771cd0b12013b8643787e89dbf21bc3e64edd90ca18b276dc86f0b013b66437857e9daf21b41b84ed590da0d32769c86303e13b4670286e51cc13b3e0b1885a9d9b214c00f888300413b2e01288529d93159c2b98ec782f62172762c85b0bfe12e42d04ec3842a0ba4098831c9d8306540bd4ebf89a2136c7324ebd90e217643ea88129d7706e44304eb9853e35a41514eb789ae139c7324eb590ce06f410781e49d670bd417d8e629d63303c7388c109d572b047378ac29d330a844354ea39d3e27cc7518e989d3f3a6c74f8eaa9d473a7c75189ca9d373abc74d89aa9d3f3a6c74f89ae9d5f268c4d28ead9d5a215c20e88549d5b020c429842310a93aae4e389d113b13a6e74d8d2713353a6e74d8e6b13153a6e74b8e9b12f53a5e7548e9712d13aa64b089631d433a8442b83ed07ea214c02c88589d43) (ReplayFast.packedGroup 6 0x40ac799885ea36f1d843ac8e64a36b39dc35551b38f3e1e8443c51b18f661ec443c51af90e20cec8a351ad9c8a44aa812c5cf1e9a14227a1cf43204946ae42d84190bb63b128d4ce7f0589469e435826b234b084c14f51a38a321e1c2a64ea59d4a29c26d2cda5127d46866d2893ca0e341c456a519fa0e22b5a8ced07115b1466e5978b32a3332cbc59a5197965e2cc28cacb5716b5464e5ab8b5ca3232d5c5ac5105a20a2daa8c7d10516d946368828b68a207440c61e518ba20630ea880d10118d946268808c6aa1ff43fc64c50fda1fa32a287dd0fb1961432e8658cd8a19b433467050d3a1a633ca8c3d07115b546168388adca3072cbc59b5181965e2ce28bfcb2f167545f65ab8b5ea2f72d5c5b0517996ae2d8a8bbd10516dd45d68828b70a2e7440c61f5171a20631028b7d10118dd45b68808c70a2d743fc64d5169a1fa32aa8b3d0fb196545968388adea2c744145b95161a1a633d2690cd2114a9457e8658cdaa2bb4334671515b9a42295a8accea514e53cf62ed8f3ca2af148428a8e64a2ab10ac730515381ce03c47314f43867a3d0c438515190e609d41b28386a29f21c436785d9102d4536823818ea2973c741968810a293215c13280a50191383e42d80851e51383643a8e0d1c1e21028a3c35b10e13f6642c84c509823dac7ec51458dae21528a1c8591dee15146e99122a0cf215c75083ef20cd45062609118a27f0f2c1e08878a27b1f5443a513b9c8a399289cc1a110e93b06760885ca26f0cfc1af5135832a06ea899c7650eda0c72898c0eb21ed44be0ca819b10ea21743ea8840a25b140428587572257375c73251299f1221a27b2c86b01b23d92893c4c109721314429885900a2048a892cf4d0a15448e72b8e64a24315a42d2511f871e21d4887909ea23b21742bb84310baa171a88dcf9f1a9e3ca288cc5d52019445e03d8e5ea22b159c2d5511388b2117c7304f5b898e3d6a888c3b110a5402675083e907e64024429510f8346183c42e510d90e20b741ab510b897e12e47d95109854621aa883c85b0b5623b42d14ef78a822162751c85508ae3ab47ac88d120053b9642c85110a913a4e24d81b29d4f1a443468fe09d2b02a472f4db190a6119c6d88e61076638241da4ea99e9a1722736c9d113ad3a967528d219a4239b474d8eaf1a4e39ac74b8ea91d2a369449e8939126e0f3c42a4e6d9cda3a7c4e889d69cdb39b45188eff145e3a9c5034da59b4a3a4c77188ff11fa3b944878885122139b67368ea31dea27844ef8ef713f222944fd5071a0e22164569856515a141c6568907115a54416882885f10c22d9c0cd8b64a20b441443a8b670c122d92882cb6720722d92881cc371cee30e2880c8732202215c633827b18d144066348fa518cd43fe64a8e7d192d43f66538f3f194943ee6568e81195d434e869885f10e633c47998ceea1a733c48158ceea197432c43950cd99ba337c8669025a04a21d2866d0cd21a621c287cc13b02bd417e3b4905ea1ef050c0ad50f5881a3982879cfab1e5d43c642a85e1209543be851885ea0bb3c741c14d9190b20c7409283211b2203a482e50ed90ae031c061889f053e0a8c75c8d631b02397a875cf430faa3c9a874d0a321bd439e5ca861d172d43965d68baf0c7618cc43c4fed9fda2182871c4b90a0143863ea8f78a1bf218406e81b6a1bb171c42e50db90be11a42b88fa8a1b312e42a0856521af06dc43050c190c204d486050d58ada053442e50d399ba0cf466f50d18b56216a867ccff1a01433666e8f4319bd432e66a8f1d19ad432643a90a110c2183c0db50c78322217a862cd411cbd430e22b8854a0f3214c1da84571b8a41e2860c1b310c142d60ea8876a15742ac28c90b4a17f216c0ac8ecf066604fc72f50bd90e6215c42d83871afe397c85dc07b019235040ad50b990ba1fcc22685c6a16f0e7443a50b590b2218406e8131036542868508874a16726e421f89ba9b2f0c846cb831ca163021c11250af94b6138452e50ad89ba21e2855d0ab0a4e2164838886101ba06ca79fc2d705b621c43b58866a15742ac43080dd10be395c72d8f3f10ce0b4c43890a303713cfe43090ab01ba217c72b8e5b037206cc0ca90a30262217443888590a5621542ea8f3ea157218406e885f1ca2395c72e8e5b037206cc0cc81950336428c09a813110ea217484b887110b24094297852b06b2091412482410472219c42a85d5079a142c2de84571d5a234442b9047019209c413690a990d219c4479866ea1130a0c84450a790f213741e0850aa14b0ebc42950a3833206540cd887510ba42863ea9096a13f21d48129096a13b079c4438f1ea1373a547545099887221e283bc85700a241da84bc84310e94256122829ea1270f141d75091972a18ac5cb508f975a2ebc0e681d910ed422e42b90472115423642b823f20ea422e72f807b019134e642b885f208e03240c6819306d634e472f5087a10e097413390531cbe422611b8e98a10f0a8c14f823f20a541be837906aa10b217c0a2809f0325420e10a9075053d4206439826f05d20e1283fc85f208e397c0a2818aa0fb215c80180c7010a411a83dc43120f310f4730507780fe400a83ac237047e411a839c84510e941c60998860a0df21a44638676a0db21d441f88f1108941ae3388868a0d320fc43a5067a006419603f8852a0c7))) (q (q (ReplayFast.packedGroup 6 0x49ee74b89ea9cdb3a5c7365161a2c233ea784cf0919f53a3e6628e8ea4f3330c747519f998a467a693ccc3233d45ae8b58cbaa33b467465d5171a2e2349a8c3d1871a4d49de8b88c7ea4eb461c63f4eb197ee3ac28c2cbf7230949ce5fa9184a4e32f145ee526f97862f72936cbc517bd3a0e7418baaa2f33a0c5d44e879d0e2ea28bfd17f22f13ef67de91789f9b45fc7e6526b9f7a3f32934caf91621499e57b8b10a4cb2be45894ee395ee2c4a755caa31d553ba65528eaaa2df2a948b75159a2b22a2a752cea515113bfe8ac8a889d3f3a7c77f4ef59dea3bfa865ce9f21953bae77a90caa137426c4ea4e979d2e2752735ccfd1a013b9e4878ee69ddf2444773515d921e4572757c91122b943fe87f8cb8a2e745cc7574d27a2e632028c5d17318f5440e881918a9de3440c63b4eafa20631f28c5d18b18f13a5e74b89be9d373a5c74d509b9d2e426a8b0cced22c13c266759160a1a733a48694e8f999a3a3a8cfcccb1d1d3a466648e90a2d7323c8b5519d991a45aa8b8cc2d22e1461e61591709d633034758518598163ac278ccc091e3145966038f189e2f301478b519198063c5a78acc011e2944165ff8f149e272ff4789518fa31e2f9a8bbd177179d463e8bb8bcaa2eb45d45da5177a2ea2ec2776ceed173945d67768b989d072e147414e8797063a0a746cb811d193a2e5bf8e8a9d132df47445163a2c63a1a742cb791d0d3bb67768e84a2c73bb45bd517996aa45e27e6cb5322f145ee5a8917a9f8b2d3c8bd517d969a45f27e5cb4b22f9464e5a49192a32b2d1c8c94fc99f9246528c6cb4323293bb6776918c9f933bb45a2517f965a45fa7decb2b22fd460659491809eff2c9c8c05183964a460a7ddcb23230546665909198a3372c7c8cc4fb99f72466a8cbcb1b23353bb677691969f732c74776ceed15fd46265818eed9dda2b92880ceed15d13aae55e8eaaa2df2afc7554f1195763c428b6cab91e213c3e55b8f0e9f872ad47874f0d95663c32785cab11e193f1e7e38f0aa0e32ab47854eed9dda41c27e3caaf1ddb3bb454850fd952a3bb67768a76a2d329ec776ceed14bd43ee5318eed9dda292a781ceed149d3c1e5168f069e0b28ac7825167a2ce3c0a780ca271e053bb67768f00a2cf3bb45144eff94123bfa865ca071dfd3bf65028efc9df7280c77e515fa2be3bea77cc9ff1df53bb67768ef8a2bf2804776ceed13c539b677689e69d373a6c7364ef39de639b2776c9d31dda26f284dceed138136966d2909aa343468484d4f1b9a0a3c6a866cd071e353b9e47e8ee6a2bb23fc7734e8f9d1e4572748ce9121993a3e747915e9d233a44865516ba2d6459a87fd0ff21f545ae8b59168a1ff43fc87e516ba2d63f1a87fd0ff1f8545ae649916aa1ff324487f5171a2e245b28b9d17322dd440e8819100a317462c8c45171a2e23ee28b9d1731f75440e8818f7ea317462c7de5171a2e231628b9d17318ad440e8818c54a317462c6295171a2e23f228b9d1731f95440e8818fc4a317462c7e65171986a45c28b9cc3322e5440e6189102a31730bc8c54e8596ee3a128bcd17922c545ee8bd9174a2fb45f48bb5193a326463a8cad195220946368c68b412321465e58c91969d573aac8b24f119e224612787cf0f230d3c36786919c9e173c2c8cf5071a0e22aac7844f01944a3c0277cc9fd1df13a5e74b8eae9ddb3bb47784e979d2e349a776ceed1ddd3a5e74b8e6a9ddb3bb44bb8eeb12763ba2773cee71dc6244a931c24724c34514433525f9e3a21ca6d8cd031a0a3c6a7fec8951ff941e683c8854a1b3436442c508d846e42327d3cfa710b536d66da8db0a1db43b443550b991b242e27e9c4fb1fa53d9e7b3886aa3770b9c8dd50b19cee42c2833c3f320cd3f6625c8fd8a25f06648975131a262216a92ec3cd10a94226844886aa017402c439504d9e7e413280bc139202d496e84a886aa4b306cc4304f639ec6216a7afcf5f10e1495e75083f6a4ab3a8402f525386ae21c2928cfe710c1493e7398076a49b399c017524b8326217a924c18d10bd491e1d08874a48b17dc42f4e6f9cde1562921c54910b149062a38858a47f150c42c523d8a8a216291dc5ed10bd48e62f7885ea46f17c442f523583fa21a2919c1e710cd48c61ab8870a45f20f443a522d907621d2915c02110a548a62e1885ca44f204c4385225903621c2911c5f510bd48862d2885aa43f172c42e521d8b92217290dc5c510b948662d4885aa42f169c42d52158912215a909c72910d539c67388684a42319d4434520f9cf61b8a906c66f10d1482e7408782a41339d425652079cf21af2902c64710cd480e1d18874a403062c42f51ff875221d276acf431da947f63398868a3f719dc43451f98c96219a8fbce7d0e8547d60ae885aa3e7056c42d4ee19e863b828f8c1b510c147be0908858a3db06ec43051eb86ba21c27b4cf6910e147a640a8870a3cf06cc43051e5837221828f1c2a710d547861c48872a3bf152c42c51dd876a214a8edc3b310a53ae675c886aa3b3031c42b51d78b42216a8eac0c910ad474e0fd8868a3a30a7c43551cf9cee08928e6c1ff10d1472e0628856a393008c42951c7803e214a8e2c64910cd470e3228866a383190c43351ad9cae46b28dfc1410af221728dec85f1bae37642fa51bb84d60e328dcc21306393cce3368868a057) (ReplayFast.packedGroup 6 0x3d329c3c50b11c614129c2c1451e514e0e13182731cbd46f68de913aa68315ac9a05381a32a3a245d1537f8c0a1f5490e537d9cf6397a9bacb0526e94dc62319370a6a721a43459352a6f73a8492053798faa175c8134e1190ea21c442e87d50bae42847b8935b204e392c37786c30ebe38429bbceb71d024c1a9bad19b232a3a22957ce8517ae2fcc8b28e9717a62fbc957535ba6b621c29b9c861026a47b29b8cf9b08b64dbe73c8e60a6db407447792249fc70b647f1536b8c3e46d29b4cc730dfa31d29b3c13b218d4d96750811b1ded4d8e79a8508a6c30fa44294e1190ba3d34438921d245215dc2ba8e611cca38449afc757244d4d7628487db1e694d6e7bc88e524494d667a687db2439443e8878874a6af10442138e609b8738846e1535598e631d413f82831cbd4d4e30d8f32a6a3376c8ee534f90ea21c43e98e0d1ef14d3643a819910bd4d2e2be923aa693218409891e6a68f0be41798e62a68b065442f534388c6116c7305341882a488299ad33510c14cfe7858aeaa67b48a46e3921ca0e721d437b87a520e54cee6938f089db7217c42d81471db54ce65ca81bf172d4cde547810d15194cd609890d6a66740e48f253318ed249a2856c4d9215940c68c88c89184a462a764cec92062217a997c857208e47527b6cf6d0832215a996c85d20f639842bb921ea65714942918e64a6531314079885aa64f21c477b8fa10ebe4c9671c901ca6471b3c435509da13a219a990c7c70dd218948da4d6b9f2235ac7fd524790ea40e4923531f951e455c546531d87ca3d1c91f531b90ce08447fd4f6b8832107c7b58856a6332b8486a8ae2a61f309c5f79191184a4c3c8b8919d1912462c639870d18e9365e1748d96a62f2f8c5f093130cae10b421b8e609b2f08546cb5315997e3acc65e531397c62f8497b865110f14c4652e80fd14b542d60e590b4a61f30a46129171233a32248c5917318e631d4611870b220a21e497b8be89eab1bcc7aa530d8122022c72f530b9e3a3e5a984cdf50f814c1e7c0902c9dab35746b98d9b1daa4c1c942834ea60f21d47318303260b39d47f953039b36398a979c21525e544ce3b492692265356e6ce8d5b06054c064348057200d4b069218ee525814bfe43887c50ebe407297ec8710eae489c7238508a5f70f947a39240a5f3278405389dea5ef2f8c32e8be09c2b2ebc0eb8baca00f401c4344dd39cba3d328f9c85b097612fc429807f23e537566ea8dd32445370e6e18e149d3f3a7c76b511190a6444446391dca5eb1f5486e50bb90b642ec42b52f38432084c9748868a5e341ec3ee90dca5df21643c3851924794bb628c8f34a5d7186c97052e990ce0f1c30d91c0a5cf419c77b52e590d647448848d7f1e554b8e3ab85091c8e47a2969c86b25a208546bf91d11d724b4a970cead00fe429287ac42121e94b7e3e2875d0c3247da96ec2c7059a398a96dc7671e794b663c28e64a5af31cc95e8c74a5ab32fc7f98cbca56346dc79e4fe99fd2214a940ce650ade14449114e3fa03a38fc7bc500590e21b548025083a10621aa934c21510cd42364358215211a47427f4c3c71fd14af638492bca2cf32fc3d18cbc9b4b43ec6d28efb1e0a29448b38f0114fa46247858eeb1e0e294c5348a831a423bfc5378a851dd22a7c8b6926922022a6c7e18af515e24a045868b09160a3f348c0918323323a1c7e28fcb232a49bc7468e8b1d122e945d08b9f177e2eec5db8bd917aa2f448c28bf317de4ac2969c23f1cbd4b46435902911624422967c1c31f5d4b368d690509d3f3a7c0d752cb85c6368419252c99cce21da963c7870a323e0a962c75525871f6c8f452c18a32399295fc1c11cbd4af63818e60a57710bc73052b9850e0a3443b52b797c6195c5f052b397822ef493992b2a56b3a848ec52b397b22f545f88bed25634594957d191184e309493b918b19124672956c86b212b085484a52ab9b3a398a954c0790102397a953c343228d484675080532422393c79952a584961b4443852a3842e219a789cf1318414a865e68beaa53f2f345f24e9797362eca776ceed17713a165cd8bb89f933f24742518da31a3a128cccb012331465e58091969f8f3f1c5735071a0e22b9a940cfc715d93c0e53c8a92a2d345a454c518994f22a628bbca4d14c13c065268a66a2bf457c7804ef99df23c028c7d18f22ee45d68ba8eed9dda458e8b18fc99f923ee67dc9189220344047e3cfc721fb45a487e4ffd809e3ff28b4d16921f743ec7819167a2be459a6dac46b1b693d9e3678f66a2bf39b48af5135a26a21826d2cda5250146868d08e96a4f7468493d4e9ba3423a6a865d1a121954a768d09280a31f46848c75177a34245da8bad1a122e93bb68d08eeca2c746848b14fc9a3423f227dcd1a11f7146268d09188a20346848804fc7a3423f1a87ed1a121f945a68d09168a1f7468487d4f03a3423c0a8b3d1a122cd457e8d0915ea137468484d4e6da34239b293ed1a124f94a6e30a8850a5331c3c31752978e1e11ca94ac7b507f14a4e3f58582a5230a6414b528f853207d2946c29901294a2e18381f2a5130c1c01c5287860e0182942c30706094a0e18380fa9d3f0dd41b94e9b9d363a7a865ce9b21954a0674d89e89de73bcc865527f9de627a293ece9b24f949ee779927aa137426c4f24e979d2e279293ed09b13d5)) (q (ReplayFast.packedGroup 6 0x376c8ed4eb390aa479c09a85e124be04c442c813910d21e3c3c38873065a40ec8a58e3f1e963cd4759885d1e9a142c68dcebb08964d32759d1e7026a04e442a85e110d204c442c878710e640ec8a58f4b24be0cb471f8f35285e233c3c78eb3276950be756807f10a60f147be8ddb22214ed67d0885f032a4792759c8730662215481d85e12296497c196935b1c7e339419991e5250f479c09888590a624efc43487931e7e04d43b488670f0e3d2c73a9347262a2f2479a878f263e2154439903b18a232d467b88cf17f227442f08aa7027204ac09b8cc71446433488781a1033e06545ba88751cd6217c59e87d51e1217e42fe8b171a4e2bf44fd928704ca09bc4358c8326d23acc83486fb0dee4ed44dc942f1cd2346aa17ca75275a29246908a6d150a2a7c8b68af3161a3dfc7e28ea51d5649949358e8d1d063bcc7838a5314d22a0454d8fc315de2c247dd8fcb1d162e9c93893f9211e21dc5df8e6717b24614a1784f51d7e24e493d8efb1e0a29445328a7d152e3c2c5758b05233646547448ba317762f545f99165184e49dc8ce8c89231630948c88bed093a4c4aa17ca75149234845368a85153e45b45798b0d1efe3f147528eab24ca49ac7468e831de63c1c5298a6915022a6c7e18aef16123eec7e58e8b174e49c45df8bd9230a142ca1783cf25ee24dc5f8927b22ca3bec6138f0524ee29448ce8a65191229f48c58a97184a3c2c8c88aeb17da2c145ea919b27022eea9dad2551a3639a443b4eb390d620cc75992130d220c9268dc87520d21bec37b942f1d7e135424e8878a85f39bc89f850aa4ab022492a528793f62cf442f887510ce39d49a388591e6a29245e48f43263e314465a887317f22a9c5119041283e400c8ea8d23211e21dc7339287042a085c4358c83183e484c9b486fb0dee20cc24e942f1a36050491d846d2769346e4dc8e6715fa4eb453a8ecf1fea3adc68d8d1f1cde3df449b8eef10f2214c236801b13c22e546d2542f9a7649560468e5ea50f219c19292cb1cc63b5c6cf8d9d06ee4a1c92a80311f22006c00b8ecf02d24932a16c4bb10a650ae02990069a47400c69191d4a68f082c9a3542990e609dc7cb53979c5a443c0ca885f250214449cb8f28a84f4e5480c8ecea84b044442f5101a21e0e4c85050319d663eac850910f1d754d867509003200e4d828aec355203943ce8798874a83f21646c3836b23aa507c42f515b954e3a94511927b1d363c1c8ad8a6d150a3ba4933933910a621647168e7522ba12dc98f8e6d14922a7c77e8a5322da3c145348af314a22a045868a6515363dfc53e8fc322fe2a5c5778e871e162c245758fbb160a45ec8cd8e8d22fa2e947459271174240c45cf8e89232a440459f8b3d1d420fa40c491d8a203292442c931f154e46548c98b3f167a465c7d092f90bfa27ec88054239e0641c2a10c07f1f6550761e68867078a5072a0fc5fd1f4149f64e8927ca83b214c03f941b879e0f1442981bd238d506675b8508a82f17e442f541584ea397aa09c2eb10e55046435820f04da47429a6c85d221e487c91485750faa4d32a07c3cd10cd469636786d9234a21aa81dc6cf20763d9a9f6c85d23d63d0c8288f2527d9469613691a4a81b1f8c732540b90e60cb48055409842a0c72a03c32111660c8aa02c6d30d9a48c4a01c2d310cd50064f0846913bd4ffe91b8dcb24454ff665f82ff19794ba6433868b25d14fee87a90a4a7f3307c3488c1ca7ef39d47d553f5a37e159c76753f390be3dbc911511fa056447a9f8c1410b263ca29f7c85d26b63c9490e8f1d27db15ec79453eb84ee21a29f4cfd9272a3b3a887d039221d4c967189324a7cf3d342ba921ca7cb0f248e0503784ee40da8fac0eb027a47d29f1c859247e237491e53e190e2175c3ed9226a7bf21ac34486f724253d3e2948f6f0a2e143428384e310f14e6e9cd8508a74f4e9c7a74ee797762944773503197822f648c2886b26d2320c5de93bb17aa2f8c5f08bf303de45947318c271c2a40c29eeccbf260a32f29edcbc117b22fc48b29185184e49dc959919d173e3224744918b232a30948cd9191160a2fb45758bd51e162eec54b8baf175a18e498f53bb90d6320c9dd53d9983e3d1460e5305a60a3aca9ebcbaf115e2eb29eacb95038e2e5a9e9d11324294f4643093cf834247929e6c19523c94f2e25890d0a79317748eb53c793c202ac4ef5031976e49dc5e8919d17de40c29e2c9e108c2277a99fd195152e4cfc8cd53c395d62c129e0ca5d26ee296a9dfcae102822b8a99fd33f16094ef66398c7505220a3c72f53bba6d24aca9dccbe3116e2f827adc75b1eb54ede43a8e651ff21f8c84b53b590f23afc737535390d20fbc9a953b3972a18845cb53b190b603b47d94e439c8641a2940d28110bd390e7218f70a75f1d4c3ad8e64a75b297475b8a5aa757068442e53a9975e074c5d653a78b9e21729d2c5691cc94e8e430813923cd4e86430813123cd4e7e7a6885ca73b173c8128f4d2737232c28551258b9e4492773cbd514ca2fcc53e9165152e309c785927715d646745828c892336462c8ca8c251d1246445cf8bef176e2f428aed15d075a3b9a9ccd04727154e5e0a09222a72b4ca425f8858a727121480153918a0e2384280538f9e5a455a9c6d003114a03329a3d34706494e2e811889523a94e2628585010eb6) (ReplayFast.packedGroup 6 0x21cc81d93f10f1e1e1c7a6935d0a16346c7a553f185d64fc2818ceb3206221a41769428a7e350a4434542ba85621a2818d1e7027204d409888591d664fe442a85e12062412482588670f261e3c3c388cf10e63e5c81d826504ea4fc428485011d6e0f143fa885300fe47949cbd10f03424e5c89d9096a7e3479c09888590f263acc4398f9704ea099442a87870f1e04e409a93f90bc240c4824904b10ce3d2ca1791e5272f4e5c0ca885f0bf23ca474dc16b027e43361af8ec18476397a75bc5e110b24fe48258867103a14247a18e471e9a3adc1af8e65047650bc6eb8e5f23be04fc7948ec1282d40c68f3813110b23acc9fc903105da50a29fcc4bb20ca442a818d03110d2479c09888590f263acc805886b27f22154439903b18a2320c7cb827504ca32d467b88cf0f0e1e3c5fc8ce5026a178409c8cc7219a412c97e886717924c7c732942f1d361fc49f891e5221e4e5c0d08f710b3a21d47d986f30dde03d442983c51efa43d49a853f1a19a331c8f38135026204e442a8eb30bc221643c78787119e33dc3c98cb510e63e5c13282752016320c81d8c5110d64fe4825886717923a6c3f8942f23ca39d479f9347262a4fc46288c8310d604d49d68cb5277e04c45538859027204ac09b8cc71446433488793970342067c0ca8b75212e3dc4298859d10ea39ac42f8b3d1bea1bec91d8afd1f663ca43798f090bfa04fc0b6816702d2349c4fd8e5f162e26e49d4849d1d4a13d475f84d510f239a46da846d10ee408c0e88031002a4932752ca75149234845368a85153e45b45798b0d1efe3f147528eab24ca3f347468e8324de3bcc7838a5314d22a0454d8fc315de2c247dd8fcb1d162e9c5df8bd9230a4da42859209079e372449b89d11eaa49ec7038efb172e3c145d08ee69d372a9c53a93ad149234845368a85153e45b47528eab277e2bcc932942f1cea216451185090a02369c7a68ebf1bae376c1e783c507962c5c8ef8eaf126e214c2ce927d15fa3ecc7948e9b161a03d409d813f1e0e3dfc98a885f167a397c529917f1f8a17f49d48a6916ea3aec4fd8a811d1a068477d8a9b1d0621d47358f051f8649bc7848a5115de349c5328b0914fa3eec54b8fcb1e163a2c5758ba7160a2efc8cd8bd9232a46147448ba317762f545f99165261e2f445db8b9f23b72e540e28b96a063479c098885910d21e4c759900b10aa21cc81d878719ca04d42f08139203a38fc9ad8f4b1e6a50bc81891db23c93ebe0e180f51f5d476e3c38e3f1e6a21ac467878f221e4e5c0d0819510ea4d3c42f85f91f6603d442991db078a3df43318ddb2426444437790f4a063479c09a813910aa1784434813110b21e1c79a8f4b285e21cc75987931f2e09d43c79031250e4792759ceb310e20cb4439531b90ce0f3c1e2931b037a214a8a6d14d10bd3ace42a91e7026a178492f813110b204e47598e4d10e633dc175832d06620ccc81d914b2056339471f932526b61da47a590411e6a219c5e48e7504ee0994137931510d22fe475d93b510ba3d34285844b26994ed68f3813110b2233c7268f3514924eb498f82eb196a215481d813914464efc9da8131154e04d453a8d2114da2a1454f916d1d4a3aac579926510d64fe46418c5110b2331c86681a1032a2dd443a8e6b10be2cf43ea883126d23c242fc85fd0bc62c5c9098d2715fa27ec4f0926b0cc6197c5868eeb172e2f8c7bf8f071d0e3f145298e8d14d22e945409271153649cc7e18aef16123eec7e58e8b17422f049dd8bd9173e2fc47449165232a309c8cd9277160a46745758c891e16462c54b8c2514fa46445328bed14a22f547828bbb1df64ea493f8e5f1372022c4dd535da6ba20728d2d3771d8d3ace42a85e124be3acc17691a510e609dc196914b26b63cfc3b4886704220c949c0885d0faa21d47ce839323c94e0642a8eb3234a479c09a85e10262216492f887322960bb43b4886704220cb49928e3f04ee04e49c09031285a46942f0914b0ed2219c108925f065a4d6c7a193251c7e0ccc198827705da21649da8ea126c2474c756814f02a6507423f850b218647642df93771b0a4c347fa503190b21e1c4678f3527694e0642a8eb3234a479c09a85e10262216492f887322960bb43b4886704220cb49ad8f43264a0ccc1988277027204ac29e8539270240c4756807f029e214c1e28ebb0a164b84861819f0b7e4ddc0df8ff5205e4c340478ffca063479c09a81390262216442a91a510e609dc79f82ed0ed23e749c08bfb19ee14e429e85e1264a38fc67289d1025604dca0f90311e96392c72791e5234a178471f8277283e219c10892cb064a4d6c7a18859221e06840cf819522024d3c834887510be3b5c2fc85fd06ee0de49c58d2320064a0c942928925164a340298d5b10a60f142859377239a363409e83031fea34cc9868d3b012600dc6b79232a39b214c1e28211268e03e476990bf239a42240df86ef27f540c6433821125964efc19291a518a232d409a85e1026204e40958137198e433473a9315268e40c47d58e63162e39ac6ce8f091a4e479443a8e75278230745e4886704ee216453a819f032a2dd442f8ed70bf217f41bb8afd1a46400c941887700a6495442980f923b626e41e290bf037e24e478f823722b54e0629c853d0bc21e1c3348f4b285e476c02984812005476e42983c51efa)))) (q (q (q (ReplayFast.packedGroup 6 0x4e549d98fb8a1fb4ecc9ca90fca1f74e549d990fa9dff3bfc774516f9dfe45ba8d0d3b3234149ee9d9927aa1374ecc84d4e6da76639b293ed3b324f945a69d9939522d13c069ca8f00a2bf4ecc8af50cba1963c1a94ed3b32539461e8a291869ddb4e549d98eeca2e345148b8516ba75645aa8bbd39522ed46769d5919ca1ff4eac87f5275a28a49d28c5d14523153bc68a28ef09f934ecc9ca8fc89f8f4ecc9ca8fc6a75b4e545285351a72a294a690cd2114dd5086a10885a9d6f48642f59242a60700d428085e110a94fe69fc84b910b536866d093029a3746fc0bf93f2a85f125c42a4f4f8272490a9cfcf1d20563e1270dc5dd10ba1f5479253e590ce186c9f24fffa21e3ffc90f8fa91c36444a708c60923e1401680288729a9335246bf8e9f9d3e06b29a5c5170a1a21e26edc05304ee400a8eecea107de4fae9f59002a06f3d0c3ea8f2e9c3b19543268878a64f0d8c132838ca7d30b247314ec390ea1f5491751bd90b60cb482753ff8f1e47da91cc85f246e23ac91c4dd585ee0b2c191541f8726501a7d7c1c50c3a219a695cbe30cb62f82766c87306a60b1c8f083611cc54b3e19892cea45748ac7668d2b10ed4b3e16792ce9c7b215443081311eb2479a9fad3f50ace216a77acf4323d13a768828f1522b3380494f4ec1a05641027a0c26f04ee3d04435510d90e244341218ec0a37f051c8df885e9dff348477f8a7522b2296c4568a5ca1974ecc86589fb13f23a7477a4e0197f24ee45fd5145989e45144338c511c024a944354e01989e498c6285145989e451462853ab996e40c465a4d219a424e56523939514914ece42a8939079e24da8acca6d22b13bd694e8ef4a6734ce49d98866a7db4fc4a0887b927da2152a08d3f1206250448f293ab026a479a702ce051c0242929d5c85510e217849f8887304f640c482e903b1ef2410481593ab221e38fc71e8e311e7e3ebc7f6876910ce507c6ea88750faa21740ca93ff00fe01ec42992d30e2212ec1e290690a16392c8de53ff832a217c7f6902b04f64e4c9ff886b25a63b0c09f93e9264d3756887903103320e4c1918325026208446ea8868a7ff09ec9c98fed221e065442f8f6f27fe488c91b81411c3a11ec9f48e61264e1ba481b8868a83f21c471e876910ce3ebc4398fed221e40c49f8827b208240ac82e88550bc240ec7bc853d0a72507c756807f00f6214c9698711078a142c86191dd0b7a376c42e8f4b0342392c834541fa7e23ebc42a88710bc221cc81d903104f641048f3812b0a7214fc29e84871c7a1da44338fed20ba3de47a1902b1f2e0cc471f8e311e7e4754a0f8183269621ac96992d12662350469d8397064a4b2c43a8d5d1dae1f549828377269f3fd49428d9f06054d2e81893f110e609ec820848723aa060c42f8faf10aa21c42f0903b0a6238f43b4886720ba3de481593ab221e38fc7cb8e311e7e4d2c4348211064a4d3c1c98e10a69f443c8158331034221d4982871120d14d2e3c386e90dca39949a58e60a757443c43887dd27564d3a9a5c85f08d24d2a9c9cea1272538f681893f110aa50449f6511f878a447a9f6d03110e21784439827b20ba40ec80e511f897614026eac85f0cd61e3c3c38fa11baa3992a08c87304f640161968f969e431f54790514f8faa453a7d7c8590262479aa09c8b523d53ace439902b04ee41029f8c85527e23acca098faf0f1a21cc4349429065a3c74438900510ce50443b2901ca8231b3c36c94109f5f479c09888589bab14e46ea539793724c344dd53f19d66504c8f3813110b21e34439886928520cb443885e110a93ace759903127e24ba6439902b23c14fc68f3813110b23acc81893ef26ba215409a813927e221c49fc92e920924e5c7d7885d1e9a142c1e2885310e6478403f91e510ba3d348f5910f223e4fb471e8e649f5f3acc8188faf285221a27d7d3f110e23acc8f38139026a04c442c93f910aa4ba482491eb06824e5c9188d6d20624fbc9ae88cf10e63e5c8f0826504ea397c03d813f1e5205947d78e411cca375c8ef85f910be065475d4faf90b24fe49cd850b10ce0f144298faf01d6398c1b4885f0bf23e8475d8e3d223d4e5e97491e7026a04c442c8eb327f240c49f7935d027214249cb939ea7df1e3c9f7539790e6479c09a8855027204c442c8eb327f24ba428083cd10ce0f144299031272e4f7e434827728570844a155397a7e221c475991e7027204d4098885927f221549749049246214041e68867048640c4284935d0f1e3e5c132939723c94ba643991e710aa175442e93f11d76176c46490311d664ba479f91eb246235b40b58f291c1e01ec72f82651f2d4ba681892e9285221a2974c139026a04c442c887127f2141c0ca885f034221d4887903126ba1e3c7cb900b1d7e099413a886b280a4e5c43392e927be1a2c42991c32382484c24e849300fe36b430b8f4f10f23ca47aa814108ce48ea9cbc87105a647ac9188f431ada445c9cb53f1a0624fc2955cda3255540c61758872a7e34fc471c903110ba479c09a813110b23acc9fc88550bc204e4a1788050a123d349aec78727df50a4434542fa7e240c4759942f285221a2a17ce3910ba479c09a813110b23acc9fc88550bc204e43c388731e9a40ec28487f11e9650bc9f7910f23c94fc6818885d23ce04e409a88550bc204c442c8eb327f2) (ReplayFast.packedGroup 6 0x1f142cf85930b2a16748648dbf10ba3834a449024a193369c439947d0b3e16747cc90ef05d221a4a1c92e69c1b4e9c09c930fa21e435aa3fd47d23ca369c439947d0b3e167492f947f1cb64ba41749439248551fe439947f1f32369ca3e859f0b3a43bc174886928724b9aa3fd10f1c56369ca41887328fa1f142c9859d23ce04c480b88591e764fcc4358199109221d26d3d4830fde1ff4439947d0f8e1f142cf85930b2a167492f903125d23e5c6d38e5123ca443c911819910ea2124435947f10d21e1c9a488589b4f51f46df885d274e3d348878f5721ad36fea3e91e5279e443ca3e8875109221ac13788571bd206548f3934910be488c7d492651eae21646e691131b7e369c98787052695520ea3e925f290640c47cb948110ae3834435849710a93836706885d28fa520c818887324be3e5ca40885723c24ba43e387c50b2616542ce947f10d2432443a836510be370c7a68fff23c9370e3c38e5110b2488c8879334a1932174a3e87d51bd21e1c72588590262435c1cc90c89bd351f49d3910f23c93836a3e94832062497c7cb948110ae4ba43e385930b2a16749e791e510ea443c0ca885f24463ea46dc8dcd222638343e990971ee237a46e1548ba6e2065492551dd87d2477291fcf6f247d50be03f942f10ad522609a91e6a907520ca3e87c50b3e16542ce948910ba522c6e8948d0d9e21526e8c7c528fa522c9e787f523ca479c887819510be21d4a3e8f572742405c9328da710b23d3c6de91ad245e374437b934aa9171d5ca45548d8b2a51f4a44885d279e21d4913948910ba51f43e2859f0b3a1f44a45d1e523ce065409c81312582217aa44d47d2912443c8f25489a8fa52248f250ef90e60b9c7cc548990aa51f42cf85930b2a16748f387c5027204c47a7948909be3d348d692c11cb643baa44c1351eae142c3f8844b0b994b9e9738858a90751f49a4948310d221cc435947d0b3e167442c8db51dee516c8f3548786ca4fcaa42c7f109e24872a41c87310d60b9ca3f541ba836219aa40d47927e151fe439826b1f313a3e1378f84a7b7439c9ed50ffa1fe3a3a8cfd0ff233d34866908a86a6a3348454250cba1964d42a3ecf5910a951ee267885301ee133442d547984f621ca7accf5910c135261cb8d48a8df175ca3751dda3ba215aa02c6cf28094c7698e8858a5834b0442c4ed587363b5297dd2fb10b14ece79f93b29fcf3f9c4304ddb9bb6215a98dc3cd26354b3e17292cea6bb1e249ae53ef8f224fba8fad1f510b551de1e68854a6ff4dfc42e53218d864c828f9c4b923e54b1e9638858a55f497c9575373a6e62182912d22510e14d96a2d9364a7174e2c42b50a590a6105c85254759e7e3da2a39c62323ed51c61a18e5ea8df1f1c36488470eca1f5440e546d90be06641b290c6a8d716cc9c350a5878a4292a34c5b30a15429642983eb21493a9e3458ea710cd4b663c592d89d4f0b4c7535467a3ee3fe2a32c3c510a9518e777800f1d5d514e5e88bd328a62f22a30cce519ee3c22a2fcf43245d3dde3788f76a1cf4f548738868a8bb0c74a2dc13910c1516624b8856a8af3bc4645514fa29e21c2a2acae1237e2b8a9ccd39910ad514603f9450a8a72f1c9eb8e96a40b481447991c2a8a3214c1e392eaa89f3d3488053d9a50e4f64612941ca5d701fc42983ef25d53a560508e94a89b3c64a0e8c252897464478b8e0117d1512697e92c0a88f085474c4f2d82223cb2a22c07f07de214aa21d07b245151062269228a87f0a0ca1f4dd99bb2399297ad2f510b950fe13f92bd1ce6397aa1ec44d21b950ee69d8e5ea87304e48f3543794fa29fc53a931122ed370e42a8df51b8644fc93b5225a44a23b49135435825a479aa19c86b04324742a18c87304ca3f0268fc8572006408c13a9046a2b73a047314f1fa46235b48f55171a4e62fc48b28c2717da4644612917117d24414611917322d632246458c831f6e3bc27bdc87510a64eb47778eaf20a6004c7bd4f9b93c2277c9e28f9b10bd495673182c7066e47aa796d31f23a63cb2a11d19523262cfc8cb928b2845367674893fb990e34ce87f8cc0a75b214c77780111d5d3c1678293aca39b071c42952078c6a481a946c52d0a521422945ca8f0a362a32a0ecc2722e2462ca0e528988363982941ce471e69440628188dd0a094ce62b79106a7a7216c0779420a6af215c9ab93d2a7ab4f5499c88529ffb01f472f541d99124672940d00125014dce0d09372a6332b8457193190ae6217a8e9ca8f151a50b628d811510bd4db69b68870a703217490f88f1243549fe6d091eaa247390c8919068a4ef215446890c29dd74064932534d99124ed68cf8c8721fd4c9626c84dd207a3d32943ccc71f6a349a987d281235a391c9164ee790ba159c90f4dc99bd648b26f0d0ad10f237842855209a60e296a6f1cde31bca490a779c49710a93a0e861858f21b9499609c81350a013aae9a593e2a36f4e6c6eb91b69b6b3cec833507fa2ae41fa752c39120814efe75684191e513c1e1f988589dd340c418e4da585ce46e29d9c76926623fea957cf3f06a640728a2d25110bd40362f0900ca7574eac8a292aea77745149d593baa5674eac8a292b2a7b745149d593daa72b4e548a293b3275636928b9d14522e5440e8a29102a31f4ecc9ca918ea2eb4e549d99174a2c74e549d991629f73)) (q (ReplayFast.packedGroup 6 0x12e479e5117810a445a8e6c6212399362e17182e51cc5363e6c78d8b1cd63c2498a8d26a96b307c7a28c1ca90b396c72b922ca61f516c9879484a96721cc2fc85ff10be215c1b28e8ea963216425c949b204952be7a187d520353a967528324a28b17e48a254ad8b664882951d03128b94a0e2809283220141360b291a31d9d471e81892e8a88746ec4344df790ba1f746fe8df70bb2510aa3dcf431e7e1fec8f55329a65251ec42c51559d7a2172846c3d110a9528e5db919117ae2fb27eec36523c14b8e79f880524614f369e68860a67f217c59e928b267d485e90b88df2441468e19688710bba3d648d14e2390be3dbc71193f29e3b411c78e50078422401aa55c36b20813c761b59010a347468c42b832d10e23c7481d88549e3b479c8d1832d02a205540ab8f1d29564b8ca538858a5c7516c4388de925c6479443081311bd2516c4388fdd1ef24bfc9f594a29fbb479443081311bd2516c42b88711fba47a43af876910ce4fac42f8199229221d4424886b04de42329f5c8570bf23e849608ea1119e4faa7eec86123ca443c0988de928b6215c43887f711f6142443a8fe7279e3f7442f885d0bf21f7426985ad22aa09dc4348deb119e3a848ee92c110a64b7c9ff88670c524c0c8e3515590be17e4a2d885723aa400c75093651f1240c443490411bb63acca54885321b611bc8aa54aba91221828d1c32d10e2468c4348f5929562154a4cc6cf291e1b54435886704d65262a55c32d10e217747ac94ab294e2162a55cf59234621a4430832d10e205440ab8f1d0bfe37a4a5585ad1fba21d47b4904d0eca1da443382111fc221c42ff85ad1fba21d47b491e510c21d7c3ab8fed254621747ff819510be15bc7b78fa11e9611dc4109236a957106442a52a39ed217fc43887d50ad23de47a5884929364a8c4354fdd90c23f9c9e78fdca94b3f4c27e94a4a95340ac1b28fa8a90f40aca43532381b24c8c42a51a3a34617fc42c8f59294f218409891e6a94b37748ef54a390be44f60ca8199227a2172a50c6cf2039468e4308f5929120cb478e91a310ea21c42ee8f5910c2479c8f281312032516c7ff885907e63bdc8ef949b0f1e44b4a508deb08aa2152a50c7571fa63e849a28e1aa34721c42ee8f5910c24f3c928885d10be479ca2d8131203221641f991a31dee477c3c7912d0a223f4c812543d8ff250f2900c85f26e24802962d2c510e1527e8189040a93b34ec8084f079e0e21a2a4dcef71ca2477a951cf3b2545388e7119244a877493443b4d759b0235d4a1d5499841e4742a4bc86b050240a2a4ad0b5235147160d5903910ba183c43a4deb8a1247a47238dc2a7ef3cfc7a593f706494a8e3b492a310cd37a6a3d84b91d9d4a8e82b9008a253389471488591e7609ac89451ffa3fe41041859108a40b48144334f459e8a4a8a927cfab21e635cc9014e0f9c1e445aa47d2630da621aaa41c24510ce0f3442a4dbd81b20aa2a3cce4b1c9a48b27fbcff710e53e967d2947910ad5236a488868a9272f249eb8bc6a5cf4b9c434925f2926215c9ccc87305ce50a29c1d031285141f642b907d270609cc03d9398a927524c24b8854a92721ac973886924be524c7ac948d28b6479aa46c859291a40c42cf859d24863bdc6de83e329063d64860548390d6520c438948f1eb2167c2c9859524be2154248886123ca3f9c7ff819510ea21749278f43243a4374856844b089a140479f8e33246237a48d682451cb648b46f587011be64714703907aa49f493c438548d90d64b9c434925f2921493e8a391eb048a3cfc9275493a92621caa47c861291e21ac24b8854a91f497ca47903125ce21a4a48d49110e5523e97388690b26167492f948f2919524e177949184d63e5aa47c873273e22e4974548d9eb2479c7ff8fa908ee405a7ffcf591ba3443c8f24f8f90ea1f8438287ab24594a9e4388239254d43266a090229b2b18ac42952e7a906167c2c985950b3a497c97392e923c23e5c6ca886b219221529d3ce411b85432643888731eb2479ca2d90c9274e412491853a79eb2479ca2d8871274e47ac79f88b5249f3cf443353a7892e215c13a88611eb247948878d7b1e8635b472f807b1b7e02ec9d383c50896214c86e817502d6493c00a8164a74f3a848f3945b0a02142c72093a11b87477c6eb8f889b2b21c44398f591b2a370c42c8e0d1b6a1e3c3c38855209221848f2948923d648c48878f43048a4e9c4338195079a3e3c42f4d959eb2516c8f34dc39eb24e82973c8731eb2167c2ce903125ce21ac8f3945b05d238327fec0871ff9383642c8db51ded50be280947da8b6479a7accf5910a94b9e43982e92062497ca41887110e6167c2c985950b3a216497390c910c251f48f391e51fda4d947a7910f1dee0fcc1f7885710a6099413a942f2046383472d8dc31a3e397c42f8d410a2205946ca80eb062647ac6e88e331cca39fc7ff4dd19e86443c2808855089643741a08fff85c6398a6e1d1e706263c7a706d03126ca36fc1898f1e9b7f408c42b8d1f1cbe02847d452e78b3e1674a3e91e728b64b9aa1ac86128fa50d2864c86128fa5222a41d48310c151fe72e90a89b4f394c7b85483a9061fbc439947d0f8a164c2ce925f1b4e51fc864939f25d247948f3910f274e068443a884910d60ba480b8f3b10b14326a3f94830fde1ff4439947d0f8e) (ReplayFast.packedGroup 6 0x3cb4546542f937211044dd4f379d1254429c4c10f10ed385e81188a723953db6a8894a29dcf180489f5463a9fe2a04a86916d2a122c347bf927b1df6537c5328a7d153a3f0ca858b091f7645ec7469505152e3c2ca898b05233645f4745950717822f648b7917f1d0e49c442991a11df245dca118e892a222ef45ea8bf31d6251345e88bb71d0a423ca318fc8a9f753144ef50aba3123c2ca898b05233645f4745950729465444744919523262cf48cb933721073c0c83854b790b2438c25c875b0ea64b028fcc63523f153be7428bd728a62fb4a258be92a0644148c5950f19123bc464390ffa1fe3ed469954f188323ab4a7894ef10c20364439826f2996400c42c8ea10f1a40529e1ce6120f64f0aa77d4f110c203648608ead083253c446994ef0b2e218406c887304de400ca6588590bf2217c0ca91d510ba066443a878d1d4252dc2b18f8310ce420c22890aaa107212c84154f1a9de234c20c8425081e3ab4435868d29e22134425887110e6218443a910f0332068442f885d0ace53ec7ac845308a2111c7df8ee71e86391c7b691e728b604b442c8e171cc2388c26594fd282651ec43386192381385e42c885f10e239e470b9389065653f42658f371ede4b1c9228ea11d2a408a9c4cf4310e2504ca3d91c29edb234c43594f110c253bc42588750332217c88781a1088e3b9c7df8e4708a253ec42e84d325b23db442c85630972490c28c93889edb234c43594f110c253bc42588750332217c88781a1088e3b9c7df8e4710ba134c96c84d909ba21cc7568419083e214c7ac8ddb093a124c38c845129f6159c426868d084a103c0288f6d2046099413a942f1bfa11bc70e8ee1248a41ac3f685351b664a5492b542f90a6014481184d310e6217c2b38e611cf23a546df92451cb64ebc7a684c3285d53ee43594f110962184a7788750342066442f85970bf221647ac845129f604b40d954fb90ba1efc3de9390a9e353c4a7d8ea11ed621643c69015a02a2162a7dd4f110d61a34a7788d3083210942078ead29f621d481c88610332068442f885d0ace3d6422984472006408c86e8fa52426384c730846f1c3e3f7aa78c86b0d1a53bc4698425081e162471e88590bf2218442f910f032a066442e887529e23b4422393c38fca437280ac5632029439e87393c2a6334c6499f5453a1ce514aa6fd4df1e0952d6a5a941ca2e352d48b85423a632508a9d5d0e7296a4eaa9ddd4b527754acea5a92b2a7b74c64a5a93daa72b537c87394b52729463e873931929be463a8bad31929be439c8ba5163a632537c8b14fb9a632537c7dc50fda9be43f287dd4df21f545a6a6f91689e2752d4789515fa9be457a77cd4df1df145e687391789d2f439c74b5187a96a461a776d31929be3bb2742d0e71d0949d6a5a92749f934c64a6f8fc89d0f439c7434fc7a9be4c647e35071a63241c28b7d16f2632499a771d31922de3b8aa89d31915d554468738b9eaa1f52d46114d219a422a7a865d0cb14d554366908aa0aa174c645775509a6322bcaa83d0e7174154168738ba4aa0752d46125501a96a309aa7fd0cb14d153f692f832d243142ae8559388a9f721ac3468ead29e23e947ac9002a9f32ebc31e8baca9ef2f545db94e597e653927d6cf5923c94afe95f8fac9ec7497c1968f62a9eb21642fc83c1079612e49a59242a827504c8a354c593c24be4a624edfa4be3b7a69bc8531a7e34daa79cd77213953c67aa8453242553be7ac91e49b273e146c99040a9db0ca48f04d4d9a9a353c86354a3a96a2f045de8bdb17e24594758941d25663094a4994a2a9d70b5409a83229d8f0cec7634f959f2a21ca707ce0f1e5153a64358c8326d25132904d20914b9539e5db94e597a25136a5a944ca6734ce442d4e9da5423a72848d337263e21629ead0cb29be4c6487394b514d22a0454d8fc315de2c247dd927b1df63c145328a7d152e3c2c5758b05233645f47458ba110be2cfc97c919523423a2477c8b9f22ee2ef47818bd520e22fcc8cb8eb1231a3a145e8944d97de5132988c85f028a217c04f9010a0fb3a841f7907d10d14d46859939710b93bfe42c8fa1119e490a754cea910b951567b78637269545be690916f28aa217c77f928b15515156690916f1dfe4cdc5534d21a1963484534945510ba4d449888a74a8ab432c69090af14d14c6698c945510b5439e873886727aa4244434516f953e45baa71c4cb0f8a475a717ce2f1c523d349c354e19f2a21ca865d0cb29bf3d6451151dba4f63bec77e89f925f246827b1c85b09723d8a9e1d4b510b64c6457d8a971e1e2bbc5848fbb1f963a2c5d092b3173e3a248ca8f0323363c349e15091a122476c42954dd89c246a2a6dd3a9211e025c72f546ba8d6430a8fece5d23f9536692f91e0a9af4a1c78454d5a21e435aa69cdef215951a6a3490c2a9a332fc96a882710523c92a67cf45042621a41f9906aa99b15a49c054cb81b209bc7b654c989b2156c28554bba97636c29ebceef00263aba9ecd4b5297e2fc48b29185177a3ed46638d2727b24acc8c88bc717da4f5c5db8bd6a98f31cc7bb8c74a98b11bc42f54c39f863c3ca60caa7266e2a5aa5fcbc117b22f6c5e393d7177552b627494aca7f7462c7788c8927f53a3e7478872a97b349c6448c871e1234cc6d88e912977434c67c54b98f2e482aa5bc7670ac6))) (q (q (ReplayFast.packedGroup 6 0x2744a6151b1997e32f496a91b11c6a36ec9065389a5f6429a8cfcf5923cd4eae7ac93aaaa3b541c7448bbb2a222f545db8bf32a39384e42c945b1c263d3a9e8d3d7268e3bbaa6dccf91b6134be5e08bd9177a2f545f99185294651345f08bd11a5e536c5db53ab90c24eac09a88d328b64064098885910e609dc7d294cb10d61064212840f1d5a4f4443a8f55233e21749c48f6310be1144249849d24ca142ca6484df1b86137475088cf07ca347c8568e790d0e398470e91fb241238d440f9124a9e7219c11d94f320354e268cf885d10c2234c43993ab28b6406482493d110ea47948878135026210647568451088e4994285947b09be370c86e8ea10ace217c8979388a33f21849d5840f084a234ca7888732996516c80c904927a221d48f28b75221e21ac7aa8f1b1cd604d453a8131154e2164095813704ee2fe4132827526a2531c6418cc7083227ec20f8ead279a067c42f8b3d251634848b695091dc6467c92f91a3065253f47b18cf715f615cc58b8b0d24d63dfc7438fc51d1a54142288493093a2744932850b24f639046e18efb27d63a8446783e529be1d7c3b090231e9e378c75b90cb19ce219c5e485e915023c2493889e1153646847e18ef92a163c04a1b8b0926323eec7448fcb2a223a2ca838d3b197a349ca3193bb14b613949894d3b90ea34ec7a18343245a397c17f91b1013a4b2269dcb17203608ec4e894e51cbe49ec8d093ad1a7634dc77d8ef921f63fd4a6f8f01286e352c6cf90cb15062a7498a8e631a4e368c5f090e6a33f53c443093ab02622164439840f084a234ca65945b203241248cf93d110ea47949e6885f2516067c5ba910f10d63d5478d8e6b026a29d4553812b026e099413a935104ee3e94a638c83198e10644fd841f1d5a1144249849d13a24994285947b1c82370c9f58ea1119e0f943af87611c6a408c6f18ce723d63c7c4338bc902e6539472f8a5b013a05dc67b92e9162e3c249168f711b7e1c842c891fb15f637c4a3188791a4e399c65e82ff10ed4f469e8885d10c24eac469813110b221cc8f2925110be3d8c80c88d31f7d523ea4786cf203548268118d1f014e39e49078e60a33f1064756887310c24eac80c813110b240c49b2901707ce0f941c0813511a6516c8248fa5299621ac212840f280a4794887919f10ea3d54904885d08a2111c24992650a1651ec85690dd0d0e159c909885f10164e2678f8d1ea41321cca7888611e36532c9d58381203204c48188f4f10b2106475693652046103c21288d304ea0b94171830d233e39ac8f28b7510d632f467b813514ea516c8248aa7025604dc1329351298e320c66389fb083e4f34904885f25163b9428c92b110ce2f249c48f4b08a23baa9c4cd4510a6339ca098f1f1e120d040bb94e51cbe27446938d8b162e34dca3180eb15f5467e8f2901911a63efe228844724ca51ec7df53ab9eb2479a9a6d18b1de24d326a8d2491aa24042a61d4ff1502543493d8efb29be299453e8a9d1e2254245868f7f2986542c5848fbb22f63a34a82916921fa3c34a898b05233645f4745950717822f648ca8e892a222ef45ea8bf322ca54048b7917f1d0e49c48c29071232e46349d58e8528a62fbc8c89503231632248cf8c871de2543c74e8e9722ea2ebc5d681d9271144be20794cb10d610947aa885d10c2443c43988d32076212470d87d51d8644bc7298451088e3d2c741881caa3b2f44a7454cb90e653c4430841f10a6234c20c8425081e3ab413780d92996400c8ea88592a3a3f64a8f88711ece42542cc85f910be45248f3945b0256412c433821520ea36f46ac8f3f06263da493388749ab3219c04c809f213a35646b88f61208e4afc68e8d651ff54256430887304de53c406c8ead081e109420c88d3083e214ca65951d2a3e21c47b38fd920063a8442c909528b6405ca4d91df20621e3c8058f99225a468c6f594a52431425643080d923cd547e7ec826f01b2400c750885923aa376ca8f85f910be027c8a48f2b212a516c824914510ea46dc81883151f463e0c8e88dbd1eaa400479e904b27361d848f2901b235a443ca2f5001813e219c84e8d71208e0cac95f51b781b241040c191e49f473f64a2d904901b209bc81883151f0647446de871b0e4641ac7998e5d1f4646dc79e4fa390ce42740e28d711f46411a84ac0d923cd547e7ec80d904de547ca2d812b202e526c8ef90492062402c82094fd1b0e37749588f8910ce39fc10a9095048a0c949658dbd213a40047bb8d471aba3a946b88303052a4a44184551f81b2479aa8ec86101b25222966d2cd212d546e7449511177a3f7aa8cce132485545ea898f0b1e1a2a9c99b8f02aa2b3874906536f90be411c9b7526784de5382a0ed3d726293c165ed8fdea67f0b9443a8d8b068e43ca777c8531d5e3bbc006800f10ed3f7e7428bd728a6387e5f98e1ea7af4f5c42952f190ba4bc47304e1f9d6251329b7d14d1aa24922a62c9df29ca53149b74d9d99123672709c8cf23bd4f0e9e1885ca0730b4c4384f6ba20a543a710ce212459535ea6b90cea7b73f2ca7393daa4af2eec94acfcb29cf3a2ca83532b951e4cac54650e590ce2f1c87294e6a9cb278474a89dea9cf2f54a7353aba7563a14a498bd729c94e265478a8d02264e226d9cf0b2a253db67e591951d163a24a838f6c9dc3468477c4f2d951e) (ReplayFast.packedGroup 6 0x493e9278874a8733d64a1c5115a22a216a741c49310a9467e8cf8870a0fb0fa483e54e3a9c6216a7fbcff710b5394e9e78860a9135224430530380664c0a74ece9d10a9385e70b8856a827504c43852e3a4be4b8a90bd21710b536c6a448860a59f03d4967532188564c8282ecfa520b94dd64348bf926e934be374907aa9ef219c5e493a929ed368e5828a7d1b454c5e95b93169b0b31cca1f8c74a5674acc6c28d2ea2cb189436291b4aa272f64a5f8bc89e1b3c34a89519197da4644a818bf122ca54047da8cc71b613b0e8828e9121a5369e43a87d51b4e3b0aa8ed1bf02da3aa27ebc7650d9e3f5a9afc7d126bd3c2e96a8e651e16349aa83cdf7265954168b295009d1b3a34a825317a5764c5a8f7c0bd23dd3a2e5de8bb7177e2f6c5ea8e1f97a2387a8edcb3f10be476ca6f90cb150254348b695091dc649ac7438bc914ca29f454e8fc32a162c3c7bf8fc51d1a54149388b091f763f2c745950717822f648c292f92342219c435936919063be49ea9177151e547454651158ba244529fdc3ef0c4e3cca74ec8d72185377e429885922220fbc6ef544ba8963a749fd4dbf9b7e2162770caa710b24c64a1192f91dc13efe6398c750dfe1be443c542f937226eca1784331cc136fe7a383e124813dce7ac91e49bcf1bec37b88791bce3dca6efcddf248138069d58f02a137274484d4eb1954e21645ba8ed0a14321d430290a09d133a24a8250e18ba643829e4c85b09724f2294cd2990f9d46168c28eb11c022fc26d1ca971b654416742945317ae2fbc5f4944b220a4feea81950f27f54aee21d92baaa231d5c9464f058dca1ba4730533990b612d499c50aba4e242aa995c85f167a4cac8ca8f04a7273e949c94e899f8a3a32785cd2b29453bee690916d2a122c348b78f7f22fe3a1ca7f929d1df6537c5328a8315363f0ca858b091f763f2c7459507178249b453e8a971e16544c582919b232a3a24a888bbd29462f6c7ef918d232e41c478191771df246844dc89bb0886111498953759a4245b4a848b0d22de3dfc8bf8e87215e53fc5418a9b1f86542c5848fbb1f963a2ca838bc124da29d42858a7d09ba136454b93131e164dd4a5154fda34253f2a62c7690d962072a5acf03177a52d29dacef1276935e66bc8d8123a95006a0094c49da32cf4a7f8a812a1a217c9458a9b1e2254245868f7f1f8a3a34a828ed129be299453e8a971e1e542c5848fbb1f963a2ca838bc117b245bc9358e8724e221ac9b48c8326323a24a888bbd1fbe2f548c68bf3232e3ac4a74907117a23c0c5db8d37a2ee4ea469b8ef8aa3b043c089908f2a39352e1b58e5e9b3b3beca6f4e77a77a39dca634ed1a4f63b426d8d17117d24a1c8828f092a1e36c4867917319f24da46ce54b5a96a3f7a872c867167a53fc540950d10be4a2c54d8f112a122c347bf8fc51d1a541493d8efb29be299453e8a971e1e542c5848fbb1f963a2ca8394bf22de49ac7438bc724e24c647449511177a3f7c5ea918d17e6465c75890711e0645dc77c91a113c2277c236846521c934dea7291a09b3b3bc46ce90d29dc33b848bb54b5a96a46328a2cef9228a53baa8ed1891e16544c582919b22fa508c745951ca59304447314d3ba7aa349aa1bcf411d6f3e9413792129bc74ef473994c6a9fb3be48a25083a1064632a5ad071232d45168c691772107420c8cb4de5a9be3b4677d8efd13f64f148d04eff9dfe2162a0bd1912a054eae77c9176a997107c42994cb10d2014c20c8ead10e609dc7ac9002a7873d648f353eb9eb2408a897d45b21ad50aea158868a29b45f4a7354f190be53c48a64f059e063a248389511232e2ef48c68f04a997532c438887310c2234c20c8ead225e3d6422891e7294e516c80c926510b21d7c3ab93ea9dff3dbc77f512fa99621c442f8f59279a49448f2912f10e9532ea658861278604d409888592032516c9d588d308323ab47ac84511f5a400c8ea92650a163a840c18e41282e370aa65d4cb10d6103c9d5887310c24f0c098885920324e9c75684191eb2400c9b28f85065617e442f932f1cf23b442128e6120820c54a2d88d3026a11442858ea12482379420f88531bb612742499145209249448f293cd225e2174a7984dd2413387485453a7a06241026c2cd8517c1451643093c3026a04c442c901928b64eac46984191d5a21d47ac845120064514932850b1d424e9a9e1cf5923cd4dd6a8993752a214eae7ac93aaa33f0d0c11d901aa9e3052c72f53aba75653c4430919f026221645ba85f9167e166c57d916f154e04d453a841913f6217c97c929d1df6537c8658a812a1a45b4a848b0d1f9a3a1c67b88d30b2e516c09581370b1221cc13b8bf904ca09d49a88fa5084a103ca65886b298e320c78d8cc7083e3ab48f2910f032e06540cc885d162a21d473590af1efe3d549e18a651f8a4adc53e8e8d153a54147e1950b16123eec7e58e8b2a0e2f049368451088e124c24e89d1225e499428594c921ba468467384d309ba3be47848e1d22ee46247859513160a466c8ca8e892a22528c6938cbf25aa20bc3b0920925f24a7477d94df21962a04a86916d2a122c347bf8fc51d1a54145328a7d153a3f0ca858b091f763f2c745950717822f245ec8bf122ca219c8b78fcd1d0e49b493988530092423c5dd8bd517da4644a8194b51a4e32fc65e82ff1dde)) (q (ReplayFast.packedGroup 6 0x4f849b18d2b212a4d746728a75215e27ec85989d124f636745328a7d152e2fe458a8b75093a3c6c57e904b0a023f5497d94b917920f047df927329ad4cae84a950b10aa178443393f9209538fe7ac94a6a08b21647ac94a6a12b3d647f694a710b2218442a885b10e60cb492f909510ce1b3c2f0914b0ebe1d948228e3f255e4cac8a7885d2822479c75d93cd025604dc0cf885f1ede547c6db82e7061a21a48338e37248217f425d885300fe37a4691813d02ce52546c54db7aa3e216c4398855065a497c995914f10ba21849e68ebb033e443c8f3813702563c6c9e78e6b2a161b3c2f0914b0eca5044a538b75198e42545e488670ebe411471f92af0662125c6db8717042a0c948209305205641a26dbc9fb15fa216498f8aa71a422c348b78b171efe45fc7438b3d1f8a3a349388a7510b60cc442e93c129fe2a6c7e18b091f763f2ca738bc117b2461442f93dd065a339419989d11b6e36745328a7d26323cdc5de8bd517e6540c756807f029e214c1e284bb1d3a537c2858ea126ee41048ec8ff51b0e4c32a81cd23211e2edc5e88cf72a05547ea8588550d9e178442d887322961d9466383310ebe4cac9ee832d19ca3c6c92f914f10ba4f3c7358cf71e12349c199826526a209bc9e693c1162e529c553885916ea42545e4886714ea2bf424b89fb13a23b42995c8752656494442f5037a06e435a995c87524a24caa81bc30d206d4cae4308fff10e6542c42a85e110b60cb492f90950d9e38fc8a587650ebe2dd4a538859154e21d49e789d114ea2174857849713f642cc93d8d9d14ca29f457e8b15263e2a5c6d98b0523363b8479b932b092612747b7886110ce4abc8f2951f19061c74392821527e245b4173886920ce537c799906b09f63cd42768e550ca639bca83903d1c1210e474e516d864a0e4c820551fa3ca21cca8588550bc2216c196925f212a1b3c71f914b0eca1d7c5ba94a710b22a9c43a93cf13a229d442e90af092e27ec859927b1b3a299453e8afd162a4c7c54b8db3160a466c7708f3726562cf45e48d21161a45bc7bf917f1d0e53fc54d8fc316123eec8bd8e8d24e245f4a738bc117b246145de8ce506663c6ca8f903105ce21a45fc8cf720ce535ca6f916d205e12ec79a8bd129ca34ac77694a3275a4ef2a8fc87510c2069c0d2885510b621cc196950b24be42545e48b7515fa1b3c2f08e3f22961d7ca538859263e2a9c6908b0d22de4f3c58a8f7f22fe3a1c53a885d215e53fc54d8fc316123eec8bd8e8d24e2125c4fd90b313a249ec6ce8a6514fa2a5c6d98b05233645f4a738bc117b246147708f37177a219c3b28ce506663c6c67b904129ae0d8c1c98397205e41646398e5f29ca04dca31807b0976547a8b6c85510b621cc196950b24be42545e48b7510ea4f3c58a8afd294e2a9c36785e11c7e452c3af8859263e29d442e90af29fe2a6c7e18b091f76125c4fd90b313a249ec6ce8a6514fa2a5c6d98b05233645f4a738ee11e6e2ef45ea8d21161a3dfc8bd8e8d17822f648b7917f1d0e49c4430876519ca3c6c4348bf919ee535c8c8916d1a561ba479a93f129bd4cae59e8bc915fa4c7c6908b0d22de2c547bf917f1d0e29d442e90af29fe2a6c7e18b091f7645ec7469271092e27ec859927b1b3a299453e8a971b662c148cd917d29ce2f045ec9185177a2f54249849d10ea216c1968ce506663c6c13b826f10d22fe46418cf729ae40bca7291a127563c0c995907118e631d48cb86f9231a3a14a29919117c64bdc69593251e6a399428590a70aea112c300921ea79f4f3c4305273a9fe2a6ca868b0d1efe3f147468f0f16123eec7e594e717822f645f8950522de3f34743927124e6528ca878f37191246548c5919b282e2c145f68f0d17aa3c0c69b8bbaa39b396c72b90a2a7cf21749f38e64a05f357c9de94f69aa33544927536190d21f0c703932523f5537ea6f8858a583216477b92c120ce4d848fb902f239a219a7b0c4831ded499e9e68ebb238a4b326cdcf271b36480a866c38f06c643326accc8722b23bc284ac7692941547e42c886110b621cc7ac93c323ba516c9f694df9dee239c920550b9eb252229d8ce5b212d38de71b88589f6309947d851ef90b6216407691ef276154267429452aa0753a499d4e379dee48f471b8f6ea8ab51543188f6eaa0321840d091eca9af535c43a516d8bae21a45fc9171256e34ac7a695069e230c6c8f5516b878a0f34429942b10cd36de94e927b13c2277c05493969b5f219c5e493a91d2e4a82757c3c5227e3abc6d78db720d552e628484dd10b23f54249849d26c61a3497d903d0f82429c8d694b8a20713d43e054a190e21784a5053639e9a4d8a930c60d0c1644fa9f0c8710eae4f8278acf17233a32248b991599ed6456478a4dbf90a60f146df90ad0a154a969529260a76b3dac9da8f08a4eb462c7b59457a8ae49d2789cf132205461e8c3916aa4eb49d48b5519da30e4672a87d27523393c5678a950eaa1b54347884d219a4245b28bbd50d22d9432e8658a829e03432c54054ffa9fe2a0277ccef91e01457e8af91769e333c64a804f179e2e540a788cf112a1145b68b695089e1f3c3ca854fc39f86542a77ecefd29bd3a5642b8e9523a94c3e401930ea893512442c4ecd859a3b32a79d4f310e152b62d794ac9c1f383c42d54a589f65292a1ec8d92879) (ReplayFast.packedGroup 6 0x47cc79a8f6f237e34ac81b906723aa400c691939f217639dc641871d0e4a41ac7998653264a193c32c8e070a0644fc300932c9cef01344348d2b1e863c6c8678f0916ea2bf453a90af29fe45dc5868f7f167a3f147468a9b1f862c247dd8fcb29ce2f045de8bdb22de45fc743926d10be42cc43a849713f63d645fc8e7713c248ec8d085bb29aa4eac281812b06320c3478183cd248e41c44338bc91a8e465c5ea908f231a46445db94529cef21a46958bf908d211bc73b8f051cc2528c70392870d1a484281bcf59279e21748598b15092e27ec5ba849d05ce2fe443482e9154e21642f08afd04de09d41bf8c83206e443c705844b09d6487a705ca75215e53fc8bb8b0d1efe2cf47e28e8d10be4a2c54d8fc316123eec7e594e71782274493d8d9d14ca29f498c8f37177a2f6c5f89505220213642de8e9d1c1650046f191a11df64512984cf59279e2174249849d10b23f54a6f850120ce0f946da83c1227e320c9898fbf0d0e528c75b9309250d353642f885b10ea0d948a88f852622099472f924f1a9a43daa40cf2902fe479287cd0f910b53ac67588d26a6574cac84a950b10aa178442d88731eb2125c24e849310c252048228f3f0eae1d943af876910ce3a6c8a787fb1ee63ffc9fc94a7219a06649e6885d23c24ba40bf90971ee23ca46fa807f1b7d4336430885b23ce04dc09594a727f2520442f90cd1ede537c7508f9727324ba4132827510d2425c7b892fb213237d4429807f259e3ca488d9023268e46fc6a28d412476397c051823b10ee0d7c733816b10f2217426c937ea29f542c82287570ebe3a6c98f87691792219c3b28cc710e642547ac885510c2520424b89fb16ea124c24e932b26d2178453a885b1e362bf48b78ce5229e39ac9b08aa71a422c3474f92f9279a4a7442e8b151b3a42cc8578f7f1e0229948bf8a9b14fa3a1c7e18a97161236cc7dd8b0522f6466c746917d24e2539c5e08bd919ee4e648f092e920163c244348bf91906428459f91951e6e3c2c2698f7d10a64b3c4e893dd1a75428642e87d50bc218149f390a1030e41cc3d391f327113a7e9b08f1b229e39ac6728e9b208a1da45e488670eca331c3af875710e642547ac886129024cac42d885f1ede33dc7cb939923c24ba48058f0904ca09d4434909910a64b3c9ee8d2710b621cc967807f10aa4d4442f849713f621847ac90952a16178457e8f7327863ffc9fc8f290256537c8df8ea12476408c04d8eb10faa05b4a8e8e811d3d3ac653a885d162e4f044e88eb0a13312ec1f794dea6c33d64a53514fa12a21cc7ee887326563d6442a90450eca4f3c42e914f20ba1f5474d875f0eae3cfc84a88612902124c24e85e10d9e217c302911d27ce3dbc410939923c2402c4348395064a3d1490986f710723d5490593610cb248a473790989d373d64a538858a08b21547ac90952a16178442d94a710b2447c429807f208a3dcc794817f23c141167ac932b1e364114735909510c252047cb8ed190b6542c42a85e110e63d64a538859223e214c03f8861212a099413a8ed11ee63ffc9fc8f292096140482491bf10ce112c74d92f49da32154439826504ea4d44137885f10b6125c7ac950b0bc21b3ca538859223e214c03f8ddb10d242544e88aa713f62dd4249849d14ea2bf46728ebd10ba2c5c7d991f5265203d47b98f29262a412c28094df02ce219c5e483c107ca33dc52d8f091da2349c663868d23661f02822c85510c23d6499590952a16178442d9045279e447c71fc85300fe3ffc9fc8f290a0246fc22592f4a2bf2f2459e8afd22de217c9458d21161a3f347438f7f1f8a3a3493894ff15363f0c5848fbb1f96539c5e08bd9230a3c6c93d8de514ca29f498c8f37177a528c5ea902f277a4644a7293ad17a2457c8418e84a65721d47ac932b24a2217a995c873212a3d6442a886129024cac3b488671e7e38fc24b904510ea43347ee9444a19b216c75d93f929be3a847cb91e104ca09d48668d5f00f643247075445a12a3e5c67290951eb24cac3b488670eca21d467b91e1288a507c86b54459e36542c995876529ae21cc13b8869212a3d6442a886129021d5c822875f0ed238fc42d8875092e4fe4a6f944510c204dc095826f190609dc5fc8275263e2a9c7ac93cf10ba42bc8598b1513f62dd453a8afd29be3a848ee902313a24ace5e494ff22ee2c348b78f7f22fe3a1c54d8fc316123eec8bd8e8d24e22cf47e594e717822f648c2886724f636745328a7d26323cdc5de92b317aa40bc6398c75277a2fcca728293275a0274a82916322ea3bb484794532542463c5f78f171ed63c4c8ce91731915520642d94811f2d4cae4398875212a4cac7ee885ea65721cc43a90951fba216c439950b10aa1784822911f10a601fc7ac84971bb621a471f8875279e2174249849d212a1b3c99594b90f1e12f47ea930329be3a849c983e520ce408c853826504ea1a1c75b8def23f638ec0e294a1103a47241698f431a7e0d7c80f8e5ea973411442a886110b621cc7ac88752a16178488f885300fe125c9958e3f212a52e41698f291d764fe47cb82752902537c75091e12046350486654b990e621547ac8875279e2174367936d2616411484a932b167a4a2c71f93f919ee4ba4439826f190609d442d950b10aa178488f885300fe3d6424b8ddb10d221d49e7885d0d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x216442d924525de36d499f8c83205d4d6642e8e2b26b14fa69eb93e927a1417e995885b10e60cb44388861109a04d44248875279e21748578b15221e217c1998fb110aa4d442f08a75026e04ac71e8aa710b23c6c6728cf729ae2dd482589d120be3cfc3fb87570ebe45b49f3886917f21e1c69594df2132457c6da8c82a0bf178482590af10b2217c9458a75154e216c57e900d0a12214c9ef936f29be3a848338db507e6408c13b8c8313f62fe49594e479eb22bf4995885b10e60cb44388e3d154e2184426813510b221542f08867209612f43b483cd0a06497c47a91e91c8e4c7c6908b0d20be214c03f9427237e4a0c5e38a751e36339467b884929ae21d45ba833322de494475d93cf10be2cf4887885d162a49ac8578f7f1d0e53fc7e28a9b1d1a3f0c9388b091f7649142fe89fb1bb621a45fc868b1a56470430b94011bc64a746ce8a6514fa4f6c3938c82a48b216442f8f6f24464914a438e231d66393472c904110d248f47d28f411d420fcc8fd90230c2e11a4978536f8f0e1e3c7a6516d84ee08448b651dd90b21d5c3af8fa11dfe47749ef88529f0f43cc7c3936ea3a72a3c54691d325914d764349451223551c609f94709e3b217c09d81951e3950ae43482e7285544662ea885922320f1484c8e3126b9499e2ea885910b639f49678853078a42649aec50b26ba3d329c1d3830f1a21a2995c85b10e64cac438832d1eb2499c42a88d71c7e2184a2d93f927163ab403f808500f6214c1e28dbb10d251441f7886725c2504c3129435282236c49d091492132397c42f8e7b279a21742ea9078a86b4cac42d887310e20cb442a886124ce4fe49c58dbb10d2514443394131e8601fc42983c507de4b8431386251d5a38fc7ac8fff28b6235c3c694352132377c42f9251279a21d442e8ff90baa3d7483c54359b7621a434692670f1a4cac42d887310e20cb442a886127f24e2ca28886728263d0c03f8853078a0fbc970862700f602147568e3f1eb23aec7ff945b0926127408c9435237a45249be8d2ea06f0dac6c3885f206e47628a4c8711e3e0d0c79f911910b936ee439885b265621c41969398a7173d6442a885b265621c44308ebb10e60cb493393f91c7e516c249849d092e235c7d98f292236041408c938b10d236eca0891491e3e3cfc189904925ba0b4c7cb88c91d02219ca1b8f41240a470428386191be639246d692fb1d7e21e28a4d33f29be217c8a4817d028a50548ea4dbb90e6216c9958871065a3d649338855092e38fc43093f91d764e2c4348f29237e3ecc08c8fff28b6124c24e88d70f1a0c6c18c8f110d1a3c7c9848f971e8605ac99f906b1d6e414442e92411b76534a9c5cfb302323ca4a2d827727163e5c801817d20623a84a8e52679eb2479c42c813110c134be43491bf02d6414442e88e1264a3a74697906eaa3b537c42f4e3f9eb2479a984cfa51f2d4fbe9f7935d1cc9352658a88751e3633dc8f094d706c20e4c6a4940718e64392995d32b28b64f0a80ed1c523c94b367548e5b2599542e89b813f0682397c121835ea67f419c13a933ea12b423c5db533f87e63a84833902304ca43128fac875034247d499f532b90c221cc99582e710d20ba442c9031212a542c42a85e110b63d6424e8493203a4c249e6885d0faa38fc3ab875f1ee63ffc9fc925125f654747948ead00fe214c1e283ef0a163a749208f4d0b66396c933551d90ba1f542f091bf2a3a41446d386f72159482e42e8f6f241538fe2f0885b223e38fa984d01d10aa125c7ac887326560b9c43482e910b20b9481890952a16216c42f909910a601fc9848f3f0eae1d943af8769198e219c5e4915529be3a848338cf72046099413a8eb119ca446c7948d8b1a82397c89bc23b226d45569948fb29d63217c42c8f6f10b64264429807f092e27ec249849d1eb21784a6f92fb20ce36d4132827526a23ac43ea920b1ee605b4794520b8c0a4f9c410920b0a163b462259228a4174c9485687a524153ac69ee8f1b15fa21749e78e6b1d623c22984c85b2a164cac818887305d22164173886910be407442a84971eb242543678f1b261239ac768906727f2537a984d3cf2612455280ec855092e3d64430887326560ba442c9031212a216c43a901d03320d94a18915121ae0c3479792031ae6397c03d9311028a347c8f990379d42537a80eccf710aa21cc99582e92a163d6443a8f1b219e125c173886910b240c484a885f2612339480e8f090eca1da494393f910b6216442f909910a601fc7ac93cf092e27ec5ba8aa714ea537c75090671b6a408c132827519063ca458a8afd10ba42bca7f9177161a3dfc59e8fc51d1a45bc8bf8e8710be4a2c54d8fc316123eec7e594e7178249b45e48bd9230a219c8598d411cbe4ea45dd902f1e6e4c6453e8a651b3a274493d530990b640c4174885905ce21a484c885300fe17848f3911b27f23ca41898d8b2096537c19b88671d42419c1af902304ca09d411d90c4a03b21545ba887326560ba442c885b1eb221d49e78b1515fa2a9ca858a7510ba42bc24b89fb2166178484a886113a249ec6ce8a6514fa4c6479b94ff22ee2c347bf8b3d1f8a3a348b7917f1d0e217c9458a9b1f862c247dd8fcb29ce2f04936903105ce21a484c885300fe33dc78d90cf092612745fc86cf19ca4f84913901d1e121f749849329097a) (q (ReplayFast.packedGroup 6 0x21740d08f72a80b21cc1748e46a58b12bc43885d71e6a3d2c9615353a6a64f0a9fac85d0bae1fdc3ab875f27cd4d4e995885b10e60cb44388861109221d49a9885f03323dca9a9c85b10e60cb499588711092218443a935303323dca9a9d32b10b621cc196887116ea4d4c58a8afd1c7a2a9ca148a7510ba42bca7f9177161a3dfc42c928b15363f0c5848fbb22f63a348b7917f1d0e274472390310702212442682e710d2516c42a90b324f637945328a7d152e36cc582919b22fa539c5e0926d2132214c03f85e110c204dc0958bf910ea3c6c67b8ce529ae4c6479b8bbd17b63dcc88781a70362419ca6f9329097a4fd49ac92c51ede3cd44338bc927c634ac5ea85fd22e2348c84ad09517a14d4e42d8873065a4cac438884910ea21840d08f72a4ab495443854299eb236c2a28c26506c63e12723d32b10b621cc723945110ea212c4248f9728524784430887104ca09d4434935310aa5014a0982d31e8648c478f8e0f1cbe46fc0a4947100f605146a1885d1f66217c2ea8605265248749e1945b0262216488c926726de3684a6f83251d42394aa02d32b28a221d44258e4710b621244388855280a21cc7cb826504ea4d448f0935304de320ca14886916ea331c67b936915fa219c1e68f411eb23dcc71f8497093a124c9d0945b13f6216455393f925d62744794911b2902217c8e085d502da4e449cd87610eb251ec9b792fb241547064338a7519ce21c478d885d162e51c40b391eb14b63cfc96e91c10a0e3a046c786191d7e43929a9c85b10c221c49a994eb05aa03c4073927ea8a35144723887326c621c47cb91e106c247b48f3838f017e47ac88d92dca6c751449b18a751c8e21cc9958afd109a212471e886116ea540481991ed23ce3e5c8f092e91fba2164553885d1906443c0d28393017e03049fc85d7215e4164191940710aa27447d98f2913f63f5487890b31a9e15847668ce51a915146a28945b10e6216c723932726c63ec44308871282604c4169833706760ce442a88592462217470793f90486397c0a2814910be50a48f0886906c2499c7314e5383c2078c8e44fb19c8e216c439936310c204c442c93f928a2516c99591e11f620d847298ce510162034169850910aa4034429807f259e50840758f291fa2398c7d583372a160d7c42e81dd29b9394e430813110b221cc723932b1fba217c945900b19062cf442d91e106c250a45fc88691f2e09d47d88cf7109221349b193f9154e04dc0958b7528a2516c53a8f1b15fa535c42a85e126a2412c5e48e53215e499c88c885300fe50840758f291cc639fc70a927d1d76274406a80b501824fa44ef89fb272a4ef409f8b151f7e457c3fb875f25ed49f659e916f10be4a2c6908b0d1f9a3a1c93794ff15363f0c58491811f8a3a345df8bd9230a069c0d0839727d22c54639927d1f763f2ca738bbb17aa2fcca268bd1176e3cdc98c8a7d14ca367477e89fb278a426a729cbc916ea2cf457e916f10be4a2c6908b0d1f9a3a1c13a885b10ba2c5c7298f7f017e02d40608fc513a23ca44ef89fb1d1a49ec09f91a11b3a3be49388e5f1e0229f49d48a9b26322efc7e18f3717b22c248c28fbb24ae40baa28d45b21e221c443393631c8e216c4398861026221649fc942923c23f74434836110be2154a288f9f22364b748f583370676398c886885ca1e3219c9b18e471c7a21649fc90f0a21b03d488c8852a6c7391c42d88731f2e47841b09363221a37548a99352a21b04d44305363a6c6219c4398e4710b647841b08fb12656213443882dd221a47ac03d833722a63eca9b1ce4710b621cc7cb942923c23e941b0936327a637548a993539b6202fc7d953d390d2391c8f393d326a647ba9b1c13510c14d4e429878d26a5391e723943910c1391e7238f5923cd4b16995885b065a21c45ba8afd1c7a2a9c53a90af29fe45dc5868f7f10b24a2c54d8fc316123eec8bd8e8d22de45fc74389d124f637945328a7d152e36cc582919b22fa539c5e0926d0bc233dc6728f1b1092433c784887511ea213492f8769258a4d8c38a8727092e31d464189fb1bb63b844348bf91e6e34ac9ec52f790ba2f8c5f092f71a5619447a693e70a16180c7734e479eb2391a927ce5f0286493a78ad2a11e293efe5e48aa710b24a2c6908b0d22de29d493d8de51e022a6c7e18b09230245fc74390af14ca29f454b8db3160a460c8bd8e8d24e2466c8be94e717822f648c285011faa14241e083cb26de537c1f983e513f63efc77094631e6e53945de902e9c8f391c42d887306664cac1968871109221d47d8885526a2218442681350bc238f455388591e36339467b94d716ea2bf49288ebb279e217c59e885d162a4a2c8578d21161a3dfc7e28e8d20be01fc03d8e8310a627449de8727093a0f1425d911f24f637946418f3f14ca45b49ba505fa656216c439832d10e22dd4424887524a22cf49e78b1515fa38f4553885910be4a2c6908b0d1efe3f14746916f24d63a1c430884d026a29d442e90af29fe2a6c7e18b091f763f2ca738bc124da3aec0d3910f1c8e0ccc7d8885526a2178409b812b1e36339467b94d70662417c99484bb097a509c9fa885327be4d6479a8e811a5627449f4927b1cda37945328a7d26323cdc5de8bdb230a49142fe89fb1bb64eac5fc8f0320e2465c8c68e8528a62f5c8b8524590be) (ReplayFast.packedGroup 6 0x3d24439826f26a64cd43b4886725a63cfc3b293311fc23ae49ad87f70ebe1d5c472837b10b60ccc78d91dd10be4cbc80491df293644b48ab94a5210a443c75454a99c8e21ac43080d91e9221cc13793350ed2219c9698f3f0eca4cc47f0837b1e36216c9e6813f10be37a48ee533590e6216c196925f266a21d47b485e110a94cd64398f4906f6216c196925f2056391c435886101b24d4c78d826f279e0d9442e885f0bae4b0c8f49335295212ec25e8f3510a63dbc91c938d1d42014c9778868a953391c435886101b24f3c42e826f0a0214242dd85b529524e347508dc322d6215299ace4710d6218406c93cf10ba09bc99a839720c6215496892f310ce214c1e680510a0616f4751535b90e63d241bd885b065a497c723886b10c203649a98f1b04de4d6c9b68f3f11ca1da43af876526623a947f0886710ea4b4c3ea885d279a04fc42f93ed1bd251229b6c85b10e60cb492f935b1e920dec8158e4710d6218406c8f1b04de4db442e934920663aec9e693ed279e443c42f88750fa24b0425e8d1b284d4b069b28e0d10d2084c9604f499c8e21ac439826f1f0a391c435886101b23c6c439826f10b63d2403f885326923fb425d940520813d2642d8873065a497c7a4885d0bae4b0c1988e4710d6218406c8f1b04de3e1ca2d855b0ac623742b090d7221e215484092af216e3cfc3af93310fee13c47748da522120c7c828922910d20e7421a843920ce4c7443a887927c64c143858ddd245a396c7a550b790b6391c439886b04de4d4c43080d91e9221747c3945b1e36158c86b8b7515fa29d485794ff21022a9c8bb8b0d22de2c547bf917f1d0e274442a90b324f62374196925f0bae4b0c6728333190a3da48f488750fba3edc0cc885f167a4a2c6f28fc5153629947468fc314fa2c2498c8fbb1e6e3f2ca738bc124da42dc81882e719ee47fc4348bf929ae414c83394a31ce64f8c95b8f6f28e6398285bce4710d609bc82052af8bae0cb492f886b22964abc9ad9331063e1f5485b9108a103391c840886a9f0f216c439832d24be3d2442e85d725860ccc723886b10c2036478d826f1f0e4e9c77a875f26621fdc8848eb926ce40c4173940510d24b14833923d1c6e450c83f8e5b10be09f413f901d24594d9e723886b10e609bc8204ef5a74e216c439832d24be3d2442e85d725860ccc723886b10c2036478d826f1ed221d477a903105ce47fc9b388689deb21cc723886b04de41029d3ce47210221aa7c3c85b10e60cb492f8f4910ba175c96183331c8e21ac43080d91e3609bc8a592af26b61da43b293310faa219c8848eb91fc221d413e8f870976214ca1593a71de93e1e7a4885d10b621cc196925f26b61f5443a85d722961d9495788611c8e21ac9988fe101b209bc88491d10ed2219c7a18333066250148ee8325073a3e1a7a4d25f10b621cc1968e4710d6218406c93cf10ea21542f08f690ebe1d5c78d8fed269209bc7a45367a0ce0a0413e907e9d4b21ac79f93311d4a44227a4d04120620b9ca0288691e6a419c977923d10be455c7a49366a80b40c41738e0d10d14d4e723886b10c203646d84ef5a0ce41fe9f18ef7097a3dbc83f51ff90d644248ff93311de9454675c90c49e373d648f3885902622182855ce8d2155431676791d51af24312a6bd4d71e35363e6c78f1aa19f433c78d4e6b9cd63c6a961c75725853a66a1f8e98a1ff16f493b4d59a5423c5c8c58c891ab243fa995ce4710d609a411f91d0a7cb3d1410a933127ca1b544334e479c8e4cac18993c2a6574cac8a8887510924d4c42d940510be50c44398f1f1c1e051472f82751f0a05fc7d6540590c250e472388732656454443a82e710d24d4c42d940510b2212443893f905c640c4a6f909910a601fc88d8f2925ba3c7c7ac933ea2a3454442f8f5924a145468a8945b27854546a02885910b64544438935310e6391c818935d10ce504c19b925510d24264429807f2236362a92ac87305ce391a9aec85526a6216c439940510b2454443893f91c8e0b9c17182e526ba49528a8c86128724d4c42d8873280a21648a8947127f24cac40588550bc2391c173886905ca5144818942921321424a6f904b2092214c750886700fe508407593031e52362c7d5950b066e44dc42e835f09c2090c8d48e5f03b6350c8e4515190e6391c99582e510b64d4ca28884910c2217c0cc915106ca4c446a68f851cbe02e46a854719e364cac67b884d10923394a6b8861287251c26daca9b2a19446653290caa8e32154430885b15fa391c818942910e650144e8932b05ce21a45fc935310b24fe4a3890af216644646da80d91906035406b82e510a650840758fab1b1601fc7948b75154e4a2c6908b0d14ea53fc54d8fc31612460493d8de514ca29f454b8db3160a460c8bd8e8d22de45fc74394510bc22124a6f904b1d420f9c1f283f310ce2f244fd8e1524e22efc5ec91852a022c548cd917d1dc2539c79b8bbb176e2f545e88bf3289a45c46398c751a561be437f90a70c024fd47ea55018592216c429807f2a0205c48fa813f02de04ac1bf91a92396073c85a8e5f1a5207048e481df239d36d6429807f16ea178442c928b154e29d48f39251279e3fb40958137162a537c8258ea11b6a0fcc8338c8313f6408c13a92b2a233391c43982e710d2501442c903121323d647f6547190c2))) (q (q (ReplayFast.packedGroup 6 0x3ad61e283cd10a6219c01a8eb4a89b3484771926b1d0e2c347bf8fc51d1a49c494e8d9d22322a6c7e18b091f763f2ca738bc117b246145328bf910d2274442a8bbb17aa2fcca82944d2a1e2f446448bb723163cdca0b919517da466c95b8b05285e36cc8d0939d952e4eac53f5519aa322162929c87305d23e5a964d42d25913fce7f9922ea127424c429540390e24a94366940324a55016a2d811d280938068238e17a3aa222c70b5199a336466458b9071215e3802a3fd47f273945e68b78b3f24d6217c97c929d23423bf47809177161a3dfc7e291791d1a49c477c8a7d153a3f0c5848fbb1f96539ca5f93d49c2f476470b825f25513fa642984c907de3fa29e5c56f27954aee42a92bb0786430a95ccc73257231d299acea1023e3bda7a8cf5110b9435686a885e9c8f216c723886b266a21c443080d923ce3a147f8807b10e63a3ca05826f062a4b927f8cff110b23d24814885b10c23a1479491bf1f664ca4723886b01b23aec88791e728b621cc747902b02fe217ca6f8ea120064e342fe8fa89e933a14723886b2062402a814ce4710d609bc4394ff190c2391c43580d926913a1699a887110b60cb44395169a53a36745328a7d22d236cc58290fd20e246648ca8f37232e4634a848f01153a3f0c5848fbb1f96539c5de8e8517ae2fbca868b0d1efe3f14746916f24d63a1c5e0926d17b246147968ff09b3348c46cc91469e37111c78d533ba67639aa80dc87110d608e480d8d7320513a3e7238e8f10d53c6e22691b4a66b3d6499a88732076215299ace4710d6218406c8fed10b64cd403f8ead10aa214c1e28f1b097621cc723886b10c203647a4848104de4d4c99890ed1d424b8475c91171cf61d9403d876910ce4b4c79f8fe10bc20214a4f8f1d10ba41e43128f9d10d1527ea4f94dea6a7216c99a935310aa178403f8853078a3c6c25d8e4710d6218406c8fed0a014cd6723886b10c203647f68f491c8e21ac43080d91e3621cc137885b266a4fe479f87690eca4cc443391091d724cac7f08d7f259642f442f8481211542f62fe88e71f2e42f4801903126524dea965ce4710d621cc137886101b24d4c9fc87650ed2219c99a9331221235fc969932b1d723cfc965875f2066175c8158f491e36216c198837b22660c94752812b026e21d43ea93051aba12048454d5d90ea357442a8d7f10be3b5c2fe88e70c0a0ddc8ea8d231d2a48b49428d751a7e48ec381870925720c0c6ad8d9f249a00c442984bb078a43d4a3453f9a66a4fe46da8e4710d6218406c9480a7f336d44398f491c8e21ac43080d91e3609bc42f85fd1f2e400c08f8ea127f136d69a98a75206642bca7f85d710e64cd48158f491c8e21ac43080d916ea3c6c137885b190a2bf48b7925f06620ccc196837b23d233947b48cf71e8621d48678fb7279e0d947848b1510be2cf494585fd11ce49ac6da8a9b13f6400c8ea8e87161a3dfc7e28e8d20ee2a9c7e18b091f763f2ca738bc124da519425d92c510a601346ed886917f234aca4b8d9d14ca29f498c8f37177a528c5ed8bf12a0a53bc8c6919720e23c0c9d5885513a242cc7368f7b1a8a418c0d2820d1ddd525e435826f253a5394a4b8d6f13a226e493d5465a0063a8442f886b29be14249b785bb0b6a21a491d8e9504263ae283bc53b20ee4e44a328852a06721cc99a902b1e92391c435886101b23c6c137885b10ba4f3c9e6887510be40cc75d85fd1aaa400c8ea8ea10236361c9fc833106660cb41bd8eed1e7e1da43af876526624b2c192886722123b5c6ae8ed5260a4b4c6ba8377027e4d3a9fccf9727f240c4a6f4eed90b621cc723886b10c2036442e93cf10ea497c1968f690bc221527f8d3dd22ea3c5469353359e92391c435886101b22dd49a98a751e3621cc1378c8515fa4cd442e8b151fe23cfc3ab87690ebe1d949988fe110ce2f2498f91091d724cac92d94e510aa27448598eed1f0a364c92f8d789ddb3fc4723886b10c20364439876910ce4cc4995826f1d723d24240932e9af342bca7f8db5161a45bc7bf917f1d0e2a9c54d8fc316123eec8bd8e8d24e24a748d08efd14ca29f454b8db3160a466c8be94e717822f648c28ce5198e217c59e93190bfa239c79b8cf720823e744fd90031af22ef4818886917f23a8472f8bd5248242649d68bf3258a3bb48ba95051a562f4494f8bed17d2505c78a8f6b29ae45cc78993dd29793fc699a885d1c8e21ac439826f1fe23e142eb8e4710d6218406c887310b6497c1968f6924a221d27f8d33510ba175c7a48e4710d6218406c8f1b10e609bc42d885f0bfa239c7c28ff12082400c92f833320623a8408f8f69248221d499491ff0502431299acf491c8e21ac43080d91e3621cc137885b279e4f3443a885f206617f44738f851fe24104801925f066640c408e8ea124824ca499a933122a2442299acf690bc221527a4ce4710d6218406c93531e3621cc137885b1e924cd403d807f10aa214c25d8fed0bc2412c9698866a66b391c435886101b23fb499a54a9a45a1c2c6f0533590e63c6c99a8e4710d6218406c826f10b652a49fc94051f2d52a6723886b1f66046481953359e92391c435886101b23c6c439826f10b6497c19693351e7e1da43b2933110ce3f8496994a910ba4d6c25d92c510a650ac83392ef10be05146f4535ba952391c435886101b2) (ReplayFast.packedGroup 6 0x532c53a8bc913a221747ac88d7092612749098dfb1eaa51bc69e8ce722fa43cc74e938728d610e426c8f4d20de4882879c6f710b621a47008c830d1a212c9b4844b299a43ca8bec7b90f761e1481254cd90ba134ca6650f387822c5442e90af29fe42cc93d8d9d14ca46848798a9d2a1a53045878f7f15f62c247dd917b1d1a4eac8c49517160a466c8be94e72a2645bc8bf8bf910d2216c7fc91032702159c59f91951e6e40a45de8bf32a0a439c2b1855f225e21645549313221e4cdc855922922ce5032873cbf9162a217485794ff216649ec6ce8a65234243cc54e950d29822c3c7bf8afb16123eec8bd8e8d27564624a8b8b05233645f4a73951310b63fe488193810ace2cfc8ca8f3720522fcca828bbd22de45fc743927110d21f043a993af212234ac8739167221e498486b813125f5459e42e90af216646849d58f0310d234ac5fc9167162a48a441a8e6b1e1249e4882918d232e41c47e38aa91d5e39be2878e6ea20713bc8814dfb8dde1bcc346884b10aa532c42e8dfb0ad610c474e938109de13d426984df25b21f0441b88331ea140ce24b88549c034cac24b88569b7b215c13780d91b7a35c4700537b9c2a474a965d2cb1e4d4196a2d9019026a4e6a83ed07d20ca408a787d4cb0bb63fda9a6d34d0a1553067e194c11e1d43e642e85d726b1390e43a86f71c8540fe42d903f111e43e2845cf5923cd3ee67ac94a69f833f044395193a07e413c8df921ca1e729fc85793aa9c73537c71c8fa09a7b188c69e543b8bfe415a69ec7cb2369410e8218d3d1a5a34fca1d52758bf217f493a4d89a8b63e226c6c8751b1a36240cc836521e5460e43a81a123c943ee95288552906175493b50cb9a424a746ce91a11df2432c54d8fc3161e43ec53f8a971b662c2c8c08fc51d1a3b8c7e68e871e0641c458391831f96539c5e0926d2a26368c8c990fb1e0641c48cb8fb9215e2c5a6acc86b1f6e32146ac4fc99cda4eac7819071232e3f2285ec5671b954b2e82190529fc704d47f14edf9e72479294cc3cd21c5457692f915ca1ab15cc86a4e318a0238c42854d7d85ce52427cac85f10ea0d947ca92491afa493a7a4cf491cbd4c1e983885c9bb314042858e411bb14576952915c9dbb0d547b44f3983420664995cf592655466692f9198a0473a84066902304ee3ce2837ce2710aa21a474e8431086a10f4782903d20de47ec7038edd25323b7a995ce472656532c42a532b9c8e217c99585f9294e2162995d32b1c8e217442f85670b9e4f569ea90d09aff1744a6585aca22b532c88a532b90e63f644305323826a4c8c8f353f98ba2532c90b4f8194b63e0452e5029977a40a2807c26f04ee403c4355087a10e21aaa7dcdf929f540de430910f0c213b6642e885f029a3b6276ec85310ce071476e530fa61e21826bdcd7b206d379e6f38874a7ef1d949fb4d1f9a3e215a70bce1710ad511ea23886a9d0b3a1442d54038d9e500a961d2c310e14d667129358a133426442c535fa6be21c2870d0e110e13d967b28860a243448442d536b88424daa7f4d4cb1fd14cd681893349f3b497c9744fdd9fba21ca7eccfd91c8d449e8938e469bcb49ec6f254fb9bfa53eaa4ed0af22314486a659120a4c73d6481a54fba9f64d0c42b54cb8832532c42b52a5a54a498c43551218ba244829a6c5b31d394e767dd9183162e2c14857939d1b6546668d192209a3f347c04092a9208e09948ec4da39df2368c8cc5209a41221a2980c86905de4c0287fd0ff0a05357e28388c90a114296429862521494dae363936aa9d32fb46908b0d29fe2a6c7e18b0923023f147468fbb1f96539ca898bf32a0a3b8c7e68e87178249b48c294e928ae357c7cd9174a3db21840d091eca88f0914a2353cb90b617ec20c93caa5434a8478b91592699481e3ec86bf240d34f669e949ca00f401c4344f1d8e0e1c1443c4fc9a31a3f249e28b3e9f9f497c7e752698d9e1b54934886aa93f21ac13e825d221153b643982e529d944ae89589e0a5a73fb4a6f4e7ba43a36a497a52e1a15e29d4a7e523f90b217f491f53538ae2441a9c6cafd23462bea9a1c9e12686277a70fcbbf176e2f6470f4ebbaa122fbca2b502997ae2f54a498bb69a6721d473593dd1e1234cc93c4d859f6e361443a4fa990463ea2a45d48b10bd546e7a18f269e0f0ba41738f06a6e74dcc42e4dcba37e413a7c4d2ef10b23cd477f8e291f113cc61678f309b8337046e59214a32746348c9951a9e93455c821528988164a22a0dc3cd28354b960988860a163070411f90b0a85b21cc1f98f3b10d20b9c7cb5425a84a50b2940cd8529fb49ec6ce8f0115363f0c5848fbb1f96539c5328a7d152e36cc582919b232a3cdc5de8d21161a3dfc7e28e8d22de3f347438bc124da544c8c294f71fbe3e6ca7e512ba6e2277aa27c4bd289d38c67208ef723be526c718912aa8af505c9508f151ed632148b9936928ad4e3e4478f28a4eb391c42b51e3a02236048f154e997da505c78c94e917d24d5493a542da85a4e3aa12c51b2849544e5e095129d8f3b1c42e524f90be431c821924e9f8309747e04e6f8aba39ba855ce8721553b263e28f4b20494c1e9838ec8a13f21d484f87a925013a3e3e38f54a777465479b93ba9fe30f1401a8852a42f497c8d192169d0b12c489053d5a5ce16b2a5fd25f2346475aa87cda92695)) (q (ReplayFast.packedGroup 6 0x3aa48d693b09d173d647f64d31a75e0ba443954c590c23d64a6250cb9a423b8c94e8d9d1e022a6c7e18b0f1f9a3a1c8d08ef914fa2a5c6d98b0b23023f1474692712196368c9ce8eef232a3f2c6988f3729ce423c7454eab90b249d475554c5a98a4ebc43992531fb221647b08fed287643b418a91e69ec34ebc43982e710d2531492988591fb23e1481590311c8e17748f28fed1ec2443c79c8875109250ec8ec818310be3b94a6f927520ce538c92190db27923a3c891543b90e650ec72354c5a75e21cc1bd88611eb253146b383551dbe3e3443a884923a1359e6b3932b298a4ebc7258f5910b221844398e472346497c2ee903b1d8a21547b38f0510923b7c43a4f05a3b221842ee886b21da4cc418a8f8b21ad40ee72394cb10a9359e7238d67299621526b3d4c5275e392c7ac8e4710b212e4430887306f6468c92f85dd1d8a427480191d910be359c823819521ae0c5418690ed109221d41a48f2ea98b3d648f294c5275e392c7ac8e4710b212e4430925f206217744398f392076065442f8fed1ec2427281dc87510e6391c42e90e120762152a62d3af1c963d6443982e710d2391c42c84b910c20dec8d1925f20621774195835306aa4e8c76f91e51f1a3d8443a910f23a23b1490b909d23b2217c82393cd10ba386c3ea94c5103a40ec42a54c59c8e177443a87d5298a219c73c856b1e0a203c7a58da71eaa4c848da8853038a21546b58ff11d393d8642c8e471d5a400c2ff8f609c974ebc17488729c2f349c9508cbf197a3a5c180908ea683349c1888cbca6434c849a08f54a70f06548f253af9eb24ebc42f93cd10c2529c8f391e5026a516c42c885d10e63f6482093af10be0d9443a902b1c8e3e647cb85dd221e060c70d93870ed23d2c4338e171092428c7258e571e9e49042ff92b49c2f21cc72391a310d63d9411b92a510aa532c9fc91ab1c2e214c1e29468a70f391c2ee8eeb1dba49744338f6510ba1f5472385dd10e6212440e903b10a93b769528edca20749d4a538858a75f21cc7238f970bba2154a6588611fb242729c1d38310b138be7ac8e2e9dcb216493a84b51dc94b6e7a187d523d552de7ac8e2e9c0b532c80c85db213938be71793a110b138be9d091e51c5e21740ca885f24ea381413b88690f1a3b7c43a826f10d6215442590330df61bdc8f3945b1c8e52242ed94f5296d38bea448e0504ee21a49d088590f1a3b7c43a900f04de21ac42a8e470ba2212c81986fb0dee479ca2d91e5221e38bc87194f510be235c96d4e2f90d6174442c84b90f1a212c3a9875b0f6e4bec71793af22064e1c24e90aca207440c737913e9c5f1744a65856909a638bc8cc844b28f61732702ce4710aa176c8f38e051f2e40147ad88670ece49747754e058632479a8bccbc710ce2dd44e888551c8e237c2ff89fb1c2e47648bc88531d424b5c1e38e0526d540ce80788d71d6d4b6e96d8f5923cd4b6e42a8e4728b6406418c813525b6219c819900b01b209bca058f5aa0670c6c18c885510ea212c434868d1c8e40cc8f08f971d6e3d647d693cd030621746fd93091eaa51bc78f50339c8e406442a945b026a4b6c433832d20663d647ad50339c8e406442a945b026a4b6c5ba8fa5206606547b9530990d204c442c878d1c8e406442a945b026a4b6c5ba94cb10ea212c3468f9726123adc7ac8fff1eaa4f3469e885d206651bc83e8f11202e3e0c7a1858d25993f5e7eb88709eb7479479c8875221e216ca65925f255a212c7ad823b22d6065442e8e851fb2466416994af28fa1edc84b8ec10632479aa3ed1e5032a217479c8875295e15aca3e910f29963c8c9db886926363a729dbc87510961a349db87c11ff2534431394730c32214c7aa94f31ee20c5c7604f23a3ca065442e8f3910ea212ca3e910f1e4621a434693b728ce1f029dbd0310f161e1476093b69e474c6ca449390a2d7217c7ec909c9eb7479442d94cb1eb621a48b5885f26563c8c84e819d033e479c42993290972014c0de885905d204bc9809041224e3b2c104922b1b064aa28b5c32b10b645ac25c84c110b2214c17494ab29d945ae7ad92ad28fa216ca65919923ca065442e886905ce45ac74ed48926993d6e8f28f39255a0cac92f947d221e216ca658fd92332427442f819510ba3a142b58f5b10a6479c9d0831910b241048d5878d1af64aa49974f5b90ea212c1e28f5b1ff23a743798f551e0a459274ed22f0b6e3a72a76c05129d9427684e94be9e47497c42d94cb09823c8c84ec8e9233153b682392a90199352e95b9104a9d340a4a7f927b1b3a299453e8a9d2a1a2c348b78f7f22fe3a1c93894a326aa4eb47e4950929d1534636794d09c2b49ec8d08efd14ca29f49d591892a2e2c148cd91951e6e54245e8918d176e465c70a93a920e23c0c87e91d3275a352ca764dbd90ce0b4c12282151b7a4272809c19906ca404a71dc86910b62154a65878f1c7614049a68e33244138ee42a8869093a532442d94cb1d3a10f42188f05087210d471d91f71c66475c29b920d1c3a3c6c83d51f790b6532c71d94c9087210d4434910123ee16cc3e590d120f614dca8a4e3b9c7638d4a569100a9a31f5442487c50ebe20729fdcbf910d24da442e90af162a21246738f092986349c77793fb29a14ed69da8e6aa067216c81988571fb221544348e0125f227ec3468cf71096) (ReplayFast.packedGroup 6 0x21ac42a86cf1b1221cc7ac94a71d163f6413b88691dbe21d49d78eb71fda40cc42f86f70926127472385db0faa4984285844b279a3ffc91453af9eb23fb49d74effa18636a428553af90e63f64745827710d23b243af8d6d10d636247ac94a72066217c38993af1dfd4986856936f25f54ebe76f93cd1ffe4ebc42e4eff90e63f64745827710d23b243af8d6d10d621546c48f59294e40cc42f87131c8e176c285844b1dfe4f3442e4eff9ada21ac4398e8b04ee21a434394a71b12391c2ed8edf10ea1f5477f92611b4e4e942e64eff90e63f64745827710d240cc42f8e470bb63b7c43a92fb0f0e39949e694cc9b1321647ac94a69d933b2442c8f5927413b267ac8d6d10d621cc42a86cf1d1609dc4348fa51fb2391c2ed94cb1dbe21d4a538fed23ce3b2440e87d50fa621749e6885f24ea36242d68eff2a3215c469e93ff0bd217ac7aa8e610cc2483a764c87323ca443c7f694a71d1609dc4348fd91ada21ac42a8e470f8a1f1c76493cd1c5f40cc42f4fd79fae158c42c8f59294d3f5e7eb885f10e638bc72388550bb63b7c43a88711ada21ac367935f0eca52843e28f59201e3f64a53912f90b240ce93a8efea01f21546b6886b10e638bc43887651c8e5284434827721dd3f5e4398e2f10aa35b44358edf10ea3f5c42e819510e638bc43887651c8e35b443586cf244a528492f8edf10ea3a2c80790331eb220cc89790d70f8204c49c14d6d90e609bc7454d6990d21a3c1f3906a9d933b7c43a885d0faa391c2ee8e1b1d92369c37986ef1ea150667a594189dbf3d6476f4d71861a35c46b48d6d07553b7e76f88609ae30c3418a8313246635c46bb83aaa75f369c7a64e8b9d162a9c42c887310c24ebc43894b71fb2331c6738cf71c8e21544e894cb0bb62dd47ac91e523ce3fb476f9489209221d47358a751e124cd442f819510ba2c54857939924be4e348d1832b1e1e466489091ab20360ca4997501b90aa3a2c42c8873275e218443894b7198e3f6455389d116ea3d648f38fed1c8e176c8248edf10ea522453a8cf719ce39ac784933523ca217c0ca885d215e4e6492f91a3235627eca65919906564e348598b15032e04dc80d934d078a0f344298dbd29e6476c9a0532f9c8e15ac42a90b3215e217ca448a751fda176ca659047265e4764750888b2126214c1e291411d3a38d44358c85255a4b5479691791a4d4e6643891e510be065442e90b3162a065c09b8e471f0a3e5c78f9231273250c40c1830d287621a48ea8cbd13f64aa488b8d271fd22bec433824523b54cd642c88731c8e381493a8f851f2e3c7c9189335206250ec8ec90031af6358c8104d318a1a21d49b4934b26261bdca51922d1a4e1ec465e4e8b90c204c47ac9258a75f4ebc745886b10c20364698831523cd34c67238d3110b212e4a6893231d16218443580d9298a3a849d790310bba474475c92a51e72219c92d823f20ea4bfc0ca92d310bd4bfe72392ff10b212e443990d721b2516c2ff92751f064bf48ab8d38a0eb21cc72385dd1d16218443580d929a234c442c84b923a24ebc81894c510aa532c79c88671d42217499590751d7a52cc80992169d7b4ebc81894c51d423a2c4358861264634c406c91d110aa21cc72385dd29a2216425c92a529963ce4433925b10ba3af49f092ff047e3ae488488750faa4384a4287c7273e13f4987943f218616c47b84ebda54a391c2ee915d1d7a52cc43a4f3990aa3fb482554d19d16218443580d929114c8e9d79031298a3a849918e8b10c221ac06c887329a23d0c47d88751e7252cc86b837b061a3cbaa68ce4729a21d7c991885909724ebc74585dd1c8e1f14430886b01b240c443982e710d24b7c43392ad1eca4a948f454d19c8e4c8c42c93af206253147508e8b10c221ac06c8cf710e653448e6925f0f8e20049cf87ff0fde339492e8cc705ca52cc43a8e6b27ba3c2469394330bfe49d42ce858b0b32217c59f8afb23ca216443993af05ca3cb497c89fb10ea0b9c5fc88691c8e40c4a628ea116ea12e45538e8b10c221ac06c85dd221e3e2c0ca921d25ea475442e8b151116214c8888f83235a48b46e284f710a621ac42a907927ca1c0c8844dc59c8e12e48068854a22334845868f7f1f8a3a3485784d91c8e12e4642856109e613bc53a91111b8a4b5c4e88efaa8674ebc72394c51d1621ac991885910c212e406c8fed266952ce42c80d91c8e3ce4a5990d8a4bb216480a8847296621d2991d3af05d221ca8e6ce8b10c221ac06c91e5298a3a8472384b9239a4ebc818811f29be217c92094d11d16218443580d90bba21cc79c819510ea217417393231ed24ab4860886724ba1402991c86110d6036472392a526463d94a198501204a219c32091fca39b3a2c430886b01b2516c8f354d19d16218443580d9298a4ebc72385dd10e63cfc3b287570ed21fdc99888671fc247448848eb9047e21547f69484a95321d47a38e5b2951521672394cb10e60b9c43488591fb20b9406c8ea12062537c7c1943b10be50949978d391116443c79c819510a6424c79288750c4a3994a1f94849d1721847ac8e8b1dbe21d2745cf5910c23b7c7ac91e5109253147508e47275e34c442c84b920623a2ca6f885f1f064cd47ac88610bba443c0ca885d1c361f54a6893b10b1621547b3881d239a3d2aa68ce470bba534442a53b1a43a)))) (q (q (q (ReplayFast.packedGroup 6 0x391a762cec51c8d47ee1f48e46a4c3125472353fb8922391a9fec41b1c8d476e4668e469ec717ec72352f991b6391a71ac4971c8d4d9623e8e469e6723447234d1f8826391a96dc5ff1c8d4ac622e8e469aab11dc723532b88be391a950d5052541372e6e5885a9c4f391c42c878d07e6537aa63cfb7298e21aaa66c13f1e5135b642d904f23c24ba48df817f24453b4613383331f2d467e3b293311fc144e63e8913926b13f66439836523c14b2e96588749d173b7c4fc4e4790ae3b7e76f8f5929113b7e76f887510e6391c745827710d221847ec8f591ffe529c8f3885928b6467c42e85cf10aa3b446b6936f0f1e1e1c2858e65089653326b6c8731ada3a2c137886b10aa124c4e88edf10ea212c42488711c4e0b4c4308f5923ca467c99581971c8e21742e791e7026e516c6aa94a7154e21647ff8fd916ea331c9588f1f25b6347ca6f8f3326ca142a68fc8731d1609bc4358855092e467c9958f59294e216413b88691d420fbc68f88529e6721cc6b68e8b04de21ac76f887510c22124438919f10ba212c71382d325624b6c78f8855092612744e88f5923ca4cac0cb8e470b9e479c09b945b1aaa529c55388591ffe1c847ec8b75198e09dc4348fa520d6537c799932526ca38d477552b190aa4ac45e488731ada3a2c137886b092e27ec13a826526a227447138edf10ea218442488711eb247948cf932b032e4be442e90af1c8e173c58a884b23ce04dc6aa94a7154e21643908cf71cd6339c7848b75198e320c13b8fa514ea4e347b191db167e349c9fe93fa9c4f219c42a92b190e635b4745827710d23b7c43a826f10d621847ac94a710b2467c42e8e470b9e479c832936f09a6137ca2d87211fb223dc7d292b1093a124c94c8e27264a49848fd87a50c7e39c28cfc8731d1621847ac91e728b6529c42c91e51fb209dc4348e47032a217c8818e130a3214448cf8867256221528cfc8731d1621847ac91e5032a217ca53885923ce09dc4348fd92206384c288851928b6391c42a919f25622f228cfc8731ada3a2c13a8edf10ea09bc435884910c221c442582d3233e53947ac94a7154e21648f2819510be4a2c6908ee323ce09dc4348fd92206384c59e8265272e516c7ff871f19ee39ac6738f0916ea331c5fc8c8314ea391c42a89d12996176c24b849d092638146f291a127aa27eca098f010ace17ac77c8f4302e62a6c58b8a7d14b63f0c9358a9727562c3c7438db31e063dfc58590711f8a3eec5838e8d1f96466c93894e7232a3cdc69883c11dfd35b64308edf10e6391c42a94cb0bb635b44358fd91d1609dc4348e2f1c5638947eb93c310b2124c7ff8f731da2065442f92752a324f5428b85eb0a1a3764721913e9da338947158e470bb63b7c43a885d09be1f8c7689124a78704c49e14fd7a8b64f0a717ce2f28b64f0a717ce2f10b204c49e14e2f90aa35b443588d716ea29d471790af29fe274442a88731fae3a2c132827526a249ec764940326564be48d08efd14ca29f454e950d29822c3c7718b151efe45fc74388711c8e176c7ec904919ee3b7c7358ce71e1235b4435827717f221a47d28cc710ea4da464194cb1e4a497c9c691a307024fe47b18b091d8a44842b5934d167e3eec4fd83c5079a3f147e593ab10a6219c5e48e8d29ce4624a8b9271160a466c8ca8f371e1634f47aa8f5927863dcc90994a7026e065c7a28aa723b653cc1928d271cbe32fc9d682ff29853c967648e2f280621c472388550bb621cc7ec904929963b7c43a92db1ffe3c949f7904724ea159c9ea504796ea3f5ca018b1514ea42bca7f89d110aa21cc745826504ea4d4493d932b25f2468477e8a6514fa2a74a8694c1161e3dfc6b6886b092e27ec9d591892a2e2c2c7dd917b1d1a21c47ac94a7154e3dcc0cb8e470bb63f648248edf10ea4b6c7ff8f25278604ac09b849d1e3e411c72f94cb1d063b8c8bf8e8719ee39ac6738f0904ee21a47d28cc7167e3f2ca738bc124da4d94861850129923a7421c9313259a214c8d892a91792408c3b0947f24814b364398fd91c8e21542ed85011d16099413a8e5f2656411c13b88691ada21aca658edf07de49049668e3b1c6a445c0a2816527d6007484951b1954e2fe476f887510e6214c9d692a921fa408c838924123622c1c693919b27754d9658a8a75215e53fc4398e8b04ca09d49a8927b26564be48d08efd14ca29f454e950d29822c3c7bf886b092e27ec9d591892a2e2c2c7dd917b1d1a2cfc7e594e72a2612747ac8e5f19ee3b7c7358ce71e1221c413b8bf910d221d49b48c831c8e176c1e283c1079a112c42993ad10ce2f2491490dd1a3e43f426c804926ca41c4989908f0b1a2fc45dd8afb2a0a2f548ed91971c2a2fb48c68e16a807391c42a85db10e63f64a65940310be49d42b393d4a8073d649e64e2f9d9221c472388550bb621cc7ec90491ada21ac745827504ca532c42e8e2f2806523c1be909d06864d14a784e2f90ba3b244388e4710aa176c4398fd9209235b44358e8b04ee21a413a82651f4a532c76f88751c5e38a47138d3d0f1e4ac4433919f1cbe39cc7aa92131eb2127424986871d4e4f3442f927529ea5464861950f0a1538be42e88731fb23a2c13b88691eb2529c9e68e2e9d9321cc745827710d23f64764875f1b123d64a538fed2066217c9d793cd10b94ebe764875f1ada) (ReplayFast.packedGroup 6 0x16b42b4885d1eb24f326eec7650ed2219c9988f3f220e21cc6ee919f2012477c95193e2a0cb39d4438886109724b6c3af875710be1d943b4886726623cfc8328fa11fdd419679f919f10e53e86818945d10e640247d04fef8eae1d7c42f876910ce48fc80488729ceb522412288671eb2218473a8fef10b24d9483281b29fdf3d649d04e7590c252247ac94831dd6479a70dcfa5242935566aa9236a913176c42a4f57826a3d5c28385dd290621c2938d27109724b6c9c391e510ba47140cc85cf10ea06cca53949329123d5c9cd850b1e7e219c8048e1b10e2520c9184e1b9c363f4aa49d03126de52444345271a8b606ca936d26d24e2524c5df4ff18bc22152750c13110c150bea1788549f2313ec7c8502da5b6405a6cad1571c253c9e43a81991e4d3ebe7d78d949efb1d7c3ab88e51f42526ca528f7c9f13216473892751f113c7e78f850a9f03297452d8f8120593a4e79f87570eb2219c7f0c871048a48c27c8cf9120ae21ca7c8cf9110d621847f081311d253f867f08f9110d64d94430875f0eae3a847f8850b293640cca52885f1cea3fba7c8d36510c23a847f08ff10a161d7c8998131293652943ab903310be39d47ac91e49fe304d47ac91e69efb217c73ad10f227a06547544fe19d4221849b2885510e61da4433876510d2084479f8fe129360c947f18f4b0a1639d47be8ff110a606f49678f912556416c135945910d53a863b2876910ce21849b28f3f1d4247ec738885310d208440de88551fee3e446b58873259e415c91a90071fc603ac130850b1ffa506a91ad23525560c927fbc0350066142a9b2cf1f10e53ee64398f1f9e3e3d649a44f1f9dde21c42768f1f23b63ee419693651fed3ee678f9397285a21aa9c2ce5f1ffa4e1278fceef10e213c427684f509f23cfc718927525b6217c42d832d24623c7c7dc886b048a3f04120886710aa397c0a28f29277e3ff47f5886905ce52427dcce3510a93bbe777886b1c6a2152777cf591ddd4f0685793c09ddf3cfc27684f10ebe1da443387651dde21cc8ed927510be4b6c42d8fb913a2215410a8b75167e2bf48b78e41263e2a9c6908b0d1f9a3a1c4308cf7179213e453a84f5279a217458a90af09a613647a690b31efe53fc93d8fc5153636747468fc314ca49c45848a7d1f762a5c7e58db329ce2c14a89919b230a465479b902917e64bec7b39277086a16e42de908710ea4ec492090311dd24dbc7279479064a4c2c802812b026e2fec5f18f5f19ca54145f68c8525a2535ca0b828d0e164674644926122e6429c7b58e69212a2fa29d8c87510ba49dc2de85b30b7210d47a684dd235a4ec442492d124c252a2843d25110bd4bee27684f10ebe1da4433887323b649d442f92db10b63ee442a8861279a21748598b1513a2085457e8b3f16ea33dc720826b10d24dbc920915725f651b40a29409210d4bee7d2826b10d24dbc3af8f4d09e213b49208e5d241a46b465f8e5b1c824bec6958bf904ce13748578aa70eca331c98f876910ce13e453a88751cd635a46428e471a4e3c246728245214647926b4c8750faa21246b48de720d9391e93d8d9d14ca29f454b8db3160a466c8ca8f3729fe2a6c7e18b091f763f2ca738d21161a3dfc7e28e8d1792391c3129280a14721d43ea8e6b0ebe3d3427884ed04d621a49b792411cb646b4720931f154e34845868f7f1f8a3a3427c8a75215e53fc54d8fc316123eec7e594e72a2649ec6ce8a6514fa2a5c6d98b052336465479b902917e62fe4a82826704ba1da44338765042a331c5e4910f21463a6491688491016214c8448c8519ca4b3c72f8f9b1e124eb48b44e999e9a21d489e910f1f4a09ac133886926de49048d68e5d1cb6428c906922d1092189474c4eef9dde4b9443954099c6a2152777d39710d54f1e71a88549cdb39b48d093c71ddd4b963b4886709e213b427a84f920ae402489992e51c61506e7508e71283621a2798c56725ce35fa88ad11510b53c9e1b28f269b2f0ba46cb8f312811531ea6392d710e942fe7fe90bea7834f0442e54d7998e535c96a839f2675461ea8491869bdf497c76e50099ce221a479d82e72011480690092149be337b48358df11bde48b26f6cded1b913f7e8d093ab1e0641c48cb9185231a54247ef8bef1e2a4d549d69174a30f2fa47b591731912461c6938f091cd6536c7db8ec2a7ab4e4487193291f65379679d900910cd40ae81588729f53217c9958fa89b8347ec42950f9a1f23cd2a74d25f0b26372c8df938ea96b3cdca5a50cb90d638d442a4e8b9d16432a723ce471d1653a27e4ce8b1f92391a87dd0fb1c8d4b867238e8b25c1368e7458da2a1ff43fc72350a5a14a391a895d12b1c8d4f2e9e58e46a47f48fc723539d9d164e7276fcedf1b814a269448e469e0f3c1c72352819c8e3a2c940542da85a391aa7ece471d1653f2a45d48b1c8d4d0e9a18e46a89b3a2ca2651699d1645a29d5ce8b275536767458d9c9de73bcc72354cfa99e391a900d2011c8d516676f9458a4ef49dc72353979de6391a9dfd3bf1c8d3e6e7cd8e46a6af3b7c9ab4e939d26391a9e2d3c51c8d4dc69b88e46a2eb3a2c8ba50fd9d1643f28d5d1ab1c8d40268048e46a227444c7235057a0ae391a7f7cfef1c8d3fae7f58e469f4f3e9c7234ee38dd6391a7bacf751c8d485676f9214a9cb1b9c7234e7187e6)) (q (ReplayFast.packedGroup 6 0x21649c3885f24ea21847ac8fff1f52460a9c3c8611eb24e1aa6cd4d910be3d647cc4f4fa8b6218442c8f4f23b6490298fd31f1cfa474a806c5e1097640341e28f1ea9b353644394f2990b63ca48278ead111e370490a54d99f6a21a4a6c923710d60b9ca4852379c6a2152a6cd0c110b2536443a8823265649d44308f59270e3ffc91b85190a223ed4434925f10e23d2c42a8871293217847b44f99a70e2182a6ccf59279d43067ac94a69bfb4cac6fe4fb59f6a430285fd0bf10b5430642c8f59294d3ed64308fb526563d6442f819523c94ed653a8da29f6b21546fe885f1eb24f326fece711bfa37fc7ba92751e6648529e5c32d10e1386e7ac91e6a2271b243608f672226386a902d3251c0e48328cfcf3f233d5236818936f29193f6e42d94cb267239c425c83cd220e3f6c90285711cca4f2c31a8f749c7312e482b5455a8aa4812716ce2d096a38e28c3d18b1912331ca84918717d23ed49da5489a9123d64860548990e652248d192e729b2173c7cc90152912216480488672872173ca44885909724e6c7dc94770a01536642e8f5910aa4f3497385db1f3140567ac885909724b6ca1c92711ded4d969b2850a9bbb29f454e54898262422a7ccc85f1f323d649d04f9990b212e47b18f990b5a532c42a4f9990e621648d1942d09723d8c2c8943923db21cc42c905723be3e5c2f48e1aa797532c9e592151cca18d48895065a0ca47b443088731f3252247cb8e0510a95226a4488731bba216425c901520ca3e64a2d92db1f4a3cec8ef8855299643442f492149f33479c8f690151bba216473a8871053a21547cc91aaa0cb40546ee885909724b6c73a887120ca441ca658854a0cb217c73a8871254a4194a44886123da536443a8f691f32497c14e8ddd10b250b43e28d61032a21748f3885925b6516c09a94b09ac339d44388861254a41944398ddd10b24b6c25c885f291247b4a6c88751ed21f147cc829d24be524443490d51ac21f1c2c7942d20ba48549b88d951b9a3b7c7ce924b21ae516c7ab81351c2652c46e18e4509b6375c28f8ed90b0a4a4c94b861308e240dc7104d9590be21643e8913d2496365486b54d990e621c495283651fba53840cc94d91dba0a6ca8d91e8a3db40546ee885923da497c8d58854a3db21cc6ee885925b621847839031202e47b442f8d7f0ace21747e2926310e93f169528e7520ca2dd48f68b3d202a2bec6ee8aa710b2217c9458d21161a35fc2b38b171efe3f1474693c5253a3674439915d05c60b9442e8f8122322a6c7e18b091f763f2ca73951322de3f34743926d14ca3c1c96d903127c617942f485eb0ae20b9c5fc88690972415c2ad8561198e33dc672887129123da43e287c70b1e48fc9ee94c7242a4d7c97c94e51eea3214a1794f917765134415937310aa274453a91a114fa4eac98c94b51e063cdc9439071205251848cb8bf329b64634a8290d32a123a5c7488bef220a512c98b920717915136a7c8aa710b24a2c9e28b17254a39ac7c78f091a4e2154a2693fb17924aec7554d7f9cea40546ee885925b612e44389107299621528f6c8731bba216496d88611e0e40c480b92a51cea4194a4491ed10ea3da46bf8f85273e061486f539f9cea21c46ee885925b612e480a939f220e532c42a539f90e6218473a92a520ca522443a8f691afe4e7c17288710f8a377442c8f0725b640c49f194250f8e0b9c43484b920ae156c2b09017202a43542c78db9047e215443380dd079a436493b92051b9e471489e81951b8e38646d58f511eea48226dcc8691b72539486f8875238a44f40ca885d1f4e21546fb84dd09be46b47a38f1d245936e690a8db92916373486f885d238a44f46f890ad10f248a421c88549aff21cc1728f071bba216496d903127c639d443887c5284a1f1c4308fa5053a0dfc6b090d9032a21746bf8567240135fe6ee885925b6405425c8e7510e2441ca658854a40343542c79200a3db21844398f072062377442c92db06ca06647c2829d21b140566ee885909724b6c4308873254a39d4832948925ce468c7b491e9285a21d47a1901520620b949f1901723da217442a8d7f1e62435442f946d1b1a4b2280ace75254a4194a4492e71ed221d443991a31bba216425c92db1f2e3f6414e885f279e21742b38d7ea2bb39d4438915d108e21d46ee88590972158c43990152546538442f8e2710d24b6ca448855299652fca4852a39bba21642b184b925b6415c43954b5967a2c5c553885925ce4dcc57d8a75263252d28aec8731bba405442c856309724b6c82b915ca02b216496d826b1e7621a43c69014a2bb39d4a44906510e245747cb4ddd90c204c443080dd23cd35fe6bf8854a0cb218483288591cea21c479f919f10e5419673a88710ed2219c42a87650ebe4cc43ab8f3f25b612e443090651bba399495191ab0ffa21cc8cf90091ca24f8c80b8e5b1cae43a2951ce7510e2218479f92a3233e21ca951c4b91cea21c43b4886710aa532c96d948925ce16b443090650ebe1d5c6ee8e650eca4cc479f92a51ca24a8ca52949b27c6405c9cb92771eb2158427f851d1cb6395c72e913527f6437c42e91c5227a066421c8de110e652a46f68da525a23e9483552a39cea21c43b48867201221ca728d0311ca25174439900923bd37768328e7510e22154a65886109724b6ca448ddd25ce) (ReplayFast.packedGroup 6 0x3d649e65365a6ca14029fbcf4f20621e1c9fb4def90ce497c65e93dd0ebe4ffc10a830f1bde3fea745c86116ea29d466381310256349c5538e8aa297497c8f488fb229546be9d091aea4b3218409a8e1a9dd7497c9e591aa9b3b1b043ee91e89ff73ebc7fd519fa33e2182813c7d50bb23de2796cf2d266e21627f3cfe7204d489e7f39226a3d33f9c8f44f799fce3de2743c23910e152ee1668870a327464c42d4f9191ca3e429c2d38510b53e167c288729afb35f44394ed19da221ca96dd2db10b53ee64708fb89ddf23947775161a2c240b4a5d517f96ea45fc7434fcd96ea3f347434fbd96ea3ef4743526b96ea49ac743527ba4f6367294ed29d1b3945ee5ba917a9d132dd4744514d96ea453294acb7525294b8e92f8e391f6551d67f3925f28e939d62279228a5b7532c96d50d190c243444338e3910e2215477985db079a21ac73a92e31dd63d6492c50d19c7221c492f82d324624194746886aa5b74b6c25c90d09c732184a1c8e39230221627b6cb751ed938e625c8e3925b61f1c9738d1f258e445473086c110a9445671c92db25ce430442e911510a94b1e71c94d9258e1f14819886910e643bc746886a9a3f347c9a952c78eae38e496387c71fce489488393e10fb215c47f84e3990c2217c25c8873258e4b6c7f38e3920ae4f1c80c913321be44f491253c7a78e21aa71cc8611c7221ac43990191eb206ca71cc6cf10a94b1e430925f258e217c71c886b10e640647ac91e69c734b6c439884910ea38e47ee52c790e63a34963942d10d14b1e43594d90ffe1ff496d87c51ce24b1c7168e650972546477b910720ca163c2b885e91eb248547d28f750cca199c8e8821523f2219aa16c86b20ca3d648d35107a5b64b9c25c9107299621529bccfe726f140b66728fe719cd3c867f385d91e413b3e0a2807d1d9d41368299055028a41326eec86115fa522457d51819d423d648f34e8d9c6a21527c2c9df2256060c1338f849fe33fc442e517ba2f63a32780cf0122ee2c347bf9181162e2c248578fc314ca377280cc13110b2522480c902d285a497c8d58854a03304c442c901928b64b6ca4494bf23be50b492f91ab10a952fe42a813110b214cc42f901925b6532c2ed94bf20293f9e7f390ca9fe343047304fe79eb23f9c42c8ea124b13f9e42a8fe710ea3fc442d887310c2386ca2d8f5923ca3ffc71a926127f60cb46d8900d0bc2214c9c791bf2092217c81f8fb5028605fc42e8e7b25ea41448dd844b087a10c4777949309b221a49c893d5289e3dd473880871d0240f496e90a9299e219c92d8245288e09741af8d73270941267f8885b10e6218470d945b1eb236c48068853271e46fc2f0934923ca3ffc71a926127f63ccc19692750302412472684bd027e04f40b594551e5609749765455a4ea469c1af88691e7e0b4c1898e7110ce4ba488983cd28aa488a824c8731fe2216c4308e1b28b63d646d8900d10a64e3c8f2818124ea46fc2f093491ffe38d41969049280a412c974886724460914956851906be44a47a1816b1d513f9e7f8885b10e6218470d945b1ffe38d47ac832d27424f3c7f3885d10be17646d891a710d239347388e30a71f216c196938f23793fc67ac8855299621cc7f8886125ce20043e2925f25b649c442f94d9267239d425c9107206a21d495e90e3026a0b5482b91f11c220d7c8dc88692a32389c2f5909f06454af681a88751fe21f1c42a92db25ce49c442f84b92996441c2b88e75267253644398807100a1fd440087c51012516c2b18e11257a219c7ed88691de6469a95ec875257a3fcc7a950e3a06a21d4938885f1fe24b9c96d8855299612e488385712672218440287f510021f1c3e288092532438c2848867257a43548878f71245e208489d50d59fe21f1c73a927110be536497392db10aa532c25c91070ae240d443a92bd21aa445499c886110021f148f891a51d6a21a47388e131dee4e1c2f59122a34b21741a882d1234940d67f892e725b62154a6584b9220e4354938885f222a217473a933910c220143e2880924be40d40d08ec70676516c081941906be4a642848e8110ce0b4498351b990c2443c3fa88010f8a09ac10982e723723f3c193902b1fca0e4c84b527190e63fc492f886103664b6c938942d202d4af695e8f55288d3fc642a8861291246aa9d0d06510b621847ac93a123ce04c4a2d92a524be0cb44388ff1279e2174961925110be3e2443482e7042609ac8f290631c6a21529d0d3a120ca216a9d0cf592742494442f4e31a9b249d471894df23be52342888fd30a114e864308f591b6249d49d088711fe24f3c42e948924a247949998fed1c9a3df442a4e4da9b249d499484bd1b964d6487c942d1ede4fcc72693e29efb536493a904b10ce402471894df23be3df4a46928ca7433d6443093cf10ba36c49d0948323ce4e8c11c90fb10aa23548fd8853293e4d94932549f90aa442c7fe8e3504ba0d8ca4f8315071947ee8fd84bb1c614bb67cb942d2062362c82b93e31cfe4bb27dad13d23c95366a6c8f5923cd53660988860a1833d6486050d18bb64342860d0c129b221ac832887329b23ed48d38868a70f14b42f29106a9b338d442a50ef84d643ba846d08d006a219a860c87310b6430442c94d9065a4e1c42f932b24ea3ed443482e7200a3ca48df8fa8a00b3e948024fa9a182))) (q (q (ReplayFast.packedGroup 6 0x3d3a7dcd259279a21742eb8ef31c36516c42a900d10a63b3c8258fb910ea4dec9b2908d1fb23f049c24fb99c363b3c92c93cd10ba3bcc9bd945b1f82215480688530bae4d94846904b1f723f649c2c3651d8a219c85894891ae24e127dcd259279a21742eb88551f721f547938c851c363b3c750936f1e9e3bcc9bd945b1f8233dc5538e13167e4034429904b10ce42c49b290b313a242bc58a8e7114ea39ac78492cf1afa2fe49138cc71bfe39cc8f4912b1dc61f0c7038dd3241944ae4298867259e2c546ee925914ea217485794ff24f6299453e8a9d29822c247dd8f0122f64a548588bc9291244ac6c291a127564624a8b8b052336508c79b94fd1a4e4c549eb913121fa3ff49d4926e9ce72c546ee916f24d629d442e90af29fe42cc93d8a6514fa2a74a608b091f763c048bd926d252a544c8c28bc910ce1b043648e612256361473991a11cbe4eac9d491892a2e2eec582919b28463cdca7b926f1a4e507487e522790ba1f547dc85d7108e11549134ea19d42386a9bdd259279a217470d8ecf1c26516c77985d726f63ef4553919f0a12452c8754fbd866249649e6885d1c363b3c7098ef328b6215480688530bae412c43390b11f7a21d487585090ebe467c3ab9331218e455c9fb4e13a8b6175c9b28e7124ea536477b8e131f124a84a8850eb90ea0d94762937b0662497c7798e1b28b6496442a900d10a64f3442e85d71d9e412c43390b126ca42347dc936f09c247a47a190eb259641548298289022e05147a7901128da509469f8d3527fe3ebc8e44fbda4b24f3458a8ef31bba45bc42e88552166274493d8a751e023ef485794ff14ca29f454e94c116123eec8bd926d26f60cc492f8e1b28b6403442985d71d9e412c43390b117924d94846914b28ea409c7f38f211bde1d7c8cf87571dde4cc46428cc7225e3cb467b8b3f152e4a546d99513160a466c8ca8f3720522ef45f991611dc64ff48da8faf276635ac9d08f9b1cd63c246938fdf2a0a3c645fc93b917d9458692c93cd162a3bcc6ee8a7510ba42bca7f88552166274493d8a6514fa2a74a608b091f763c048bd92952a262a5c6d98b052336465479b902917e62ef467b87d51c36516c80688530bae3b3c825886721624d948958d852502468469393ab22c23c247818e911cd641c49d0882d232e3ad499e8df7231a2fe473095051a954dee70d945b24b221549e6885d0bae3b3c22a9364a9fb45bc935926d29fe49ec5328a7d153a53045848fbb252a40a45e4886729fa4dec70f546d90ea0d94762946d2022354c69692c91b3642d4829828520854de63b2884726f13f9e3678849204d3c9e3678849244d3b3e9948ef32912386ca2d925910aa40344298ecf097a12bc9e6885d0bae3db47938fe70eca1da43ab8eef09f6219c7c4909121624d548c9925f28823de476d8fff24393b6e42e885524b2175c93b8431167e331c7b68aa7291242cc4e88ddd162a3b6c2c394091eb24a6c67b8c8524a2213c9708e6b25aa349c784544190ba21542eb8fff2881464ea448fff23253c9ea448f430faa3c9c43a904d20aa0ccc7d94fe79c36420c7b693291de65224a2d925910aa40344298ecf097a12bc9e6885d216627446ee85d71ce23f9c92f92e329d2021c9aa90b9244e33dc7e08d7d1cbe39e47ff90dd243a4d64218843526de3e248488f7528123d6459f8c8524c2479492893251c064adc43a8e6b21523e1496a88471e12219c5e48e8aa1733f9c70d945b24b22154806885329d24f347ff90b89fcf49649e68b151de637748b7885d10aa42cc4e8927b14ea386c7b68aa71e023ef485794ff14ca29f454e94c116123eec8bd926d26525224a2d900d10a63b3c25e85d71fce47a46ce92a50d9e1b5436492692686321443391a121624b3c9d593551e5a3c0c6d19071229a508c8cb95131e6e46148148bbd17e650f48df8cf72a1239d426f8f4d1f1234ac59f8bed1eb24b848c68f1924a2526443a8bf9108e505c81655099e5a4d546428ddd24b2443c2f38b3f25c24634a848bef1e3236bc72f825d06d6478a6d7cbc910ce32149d48daf1d2e3c5c8ac918b1de232246438d33105a356478490cea87b4f3442a8fff287940b681691869e4f3c9c4305489a912218289ed13d10c13f7e5ba8fdea27344e44304e059c0a21827e4cb751f914b865ba92e09fc73f8c4304dd19ba22182699d02d1a654a065ba9280a9fb2dd4a7e4f3796ea3cda709ce1310c1363e8168d8ea8db51b44304fff9ffe2182932d26510c150e6a1c8860a21f443c430517596ea45d2784d02d1e1146365ba918c9d8b06644305083826e218298fc12b10c13db60988860a98f065443052b7832e2182a7dc1a110c137e609a8860a163099c19990b09bff40b45ba8cc71bba45bca7f9177161a3dfc7de8e8924da49ec5328a7d153a53045848fbb252a544c8c28dff1bf253ec95b94c723422fc49d595052312545c582919b232a3db479b8d2720522ef465f8cbd17da1ebc17d9417263e420c8c352a19ce24dbc27784eb1ded49be5ba8bbb17aa2edc5e88bef22de49ac9378a751e0241c474491972a26387c8c68bf31d2e4a8271cc85b1c723b12902c85b1c7246aa701ce030f86481273ace7522013bce779886aa18f218443a83650332431c924924f1f2a050c6c08d9b1b153d2e2eb84af1e6a3d2c3ed91e8a79b) (ReplayFast.packedGroup 6 0x40e48bb900d13a22a6c5fd8b0d10a649ec7e18fcd20b629947808b091aae3a24736926d276a4e748ca914d1e6e544c8148bbd17e654147d68ddd298e060c58a89df1fbd452e7b1885f1d9e481486f94e110ea3e5c2f0914b1eb23d9a86fcf6310be38f41358869207221647b690df1ec6217c92c92051c7a09ac434903910b23db489a885d215e2c544e8919f266e2aa47678ed104ba4d4467b8e35190a37742f08a75167e44f476291e910ea1b54364926926f2219c9408cc71b2e363c6c84e3d9c6a21aa902d2051c7a21627b1cf631c7248148f388589c7338e4a2d8e1a9c733d8c2f08e3910ce1b541e691e10ed238d4435927729123b3c7ac93fb24c23ffc70d8db1294e479488192650a0621649948da9097a510c6e58e4d279e4ba49f992231c9244e49a58ded23855226a448e8d10d538e671c8853299621647ac8f631b623fb480654cb9eda386a71cce3923c238d443594cb1afa21a2a65c86b2996216c858885920123d8c8f08ecf207242647c48e1b1bf21d5c6fe886b042a178473c92891eb24fec7ff91e51c2653ec43a87d123ca53ec43a886b24ea216c7cb92e920c23e9490a92b1299a422491687ab1c8a1eb489f91009c2737e442e8e4d1c2539e642d8e7920c253347fe885d2216384a84cd45b1c3538e67ac94a6a9973d8c2ef94cb23ce216471c94891c6a21aa8f3cf6d1eb2479a7b1cf632132386ca2d8e5f23c23b3c83285db24623cfc0838f3310b212e494c8de529bd3cce7ac94a69ec73d64a53909923c2397c70d94891ec6516c799885920624b6c25c853323d9426684c8e5f23c23b3ca4888691f2e3e9442d8ed120c24ba470d945b1ffe49849fd934910b23e2493a90310f0e1e3c79d8dfd1d2614b46fc8d5f1e9a138c42e934b254e46bca668f8f10a642949ab53499eb24d2284ccf592692478472f8e1b1d9e5244830885b10d2516c7ac885921323e2493a88531c1a442c7fe92a71d0e451c42e4e5f9c6a21aaa66cffd299a397a8f0d25f23c221648d593cb0bc2469c43a938d0daa1da48a5538da34e39ac43a925f23c221648d593cb0bc24e34553928b1a422c34198927522de4f1494e8ecf10ce468c42e8b15216652748578fe726f218143ea8f7f153621ac6428cc722fe3f0c10a900916123eec8bd926d223a3cfc3af875722660c94a2e93dd27ce3e246fc9083263e4c148068e371d0221a45fd8a7510a6393c1358cf7037a416c5f1904113a23c246928d571b0646846938ed327564ed49479423229a0c2479b8d5b29463e4c01892b8a23b478442c91a710ea497c8d593cb2346217430287d5223a17848a58d9d0d9239846fe88691eb252628d1d1a710ea497c8f0885923564f2c2f091a324ea4304868914b0d824a247ac949910d239c488950d190ce178442c92751d9e1d943ab90d11f1221a41088fe3201a214c7c893652652502485f826120b6360c8205409a81221ac1358f591d713e467c88858a34f469c7ac93cea34f478442c91a7274238d443551a79c6a3d6442e925f23c221648d593cb0bc249d48f38db1234e516c4348e711c263e24977921b0eae3d2c227944ea3c33db47ac91e6a063386c818927523c2443c4348f6d2a31443e8878e1b1c0a3b3ca2c8f96a3c312e4887545984d65164435510fa21e3d648f2510f90b64f2c767910f030a4782887d10f10b64f2c93a8e1b20623b3c6b693290232490c8ef91c71aa935b6887885b279635b2818d45b1c354346a2d8e1aa88740e40c294429d9f3b3c42d82e910b243448d54ecf9d9e3d647f64ecf85d23b3c42c9275206242f442e94d91e0e4f8c77b851924524ca479a904f1cfe04f46c55229a91238d443550bda17a0b9c434521b897a3cd47a687db243623ac91450bd85d22164a6c90bd28724ca425c9358a8730ba442c8ecf24ea50e482b50bd9d9e0ba442c9275206239c49f1851929b242f4a1c9056a17b4ca425e90bd1e9a3d0c7ac8dd123ce43e418991eaa6b3413c0b68f5923c9451e26f93290baa42f47a191471ffe4d627a1cf431ffe4142767cecf10bd5366a6c82e910b1536692f91ab279653641c08f591ecd5366a6c8ecf10bd536692c925f23564f2c2f0838129b247a48a588751eb238d48f393cf10d6516c42e93a11de6474487f8869041e503aa6cd4d924ea40c43af87571ede3c1c9f14ef3a9b23e243ed885d1eb24f3a767c2e705d221a442c9039a072219c7678ef329824f2c92c93cd10ba21542ea83cd1fc24ca425d910b209e214c0a18d991c6a21ac7438fc11ff936669188d991e7e52ec8ad944e9fc340e44339259279a217442a85d5079a50e49b250399de653049e5903910aa3f8471a886a9d9f5304a44886b28b22152a60c8552356434442d4ef390aa481492c93cd162a3bcc6ee8a7510ba42bca7f88552166274493d8a6514fa2a74a608b091f76386ca2d900d10a645bc2eb8ecf26ca412c8468867179242c47098b3f24d64a549bd8ea1154e3c0467b8fc122f649b4a8991851f72142479f875f0eca1d5c9989091198e2a5c841931f259e35f46d98bf9160a466c8ca8f3720522fcca828fd910ea39ac9ee8f091a4e3e6c11b93a924662edc0e48bd11cda2fbc9d594571e063a5c838919723193e6e93d8a6514fa2a5c6d98b052336465479b8f9b1cbe4eb48ba8fc91d753f667e08ec506ca3f648188d711e92)) (q (ReplayFast.packedGroup 2 0x3db470d4e3d9ec6217c7678e3d240a497c8459039292221a2845c8591eda422a902cf6310be3b3c71e92051da2437c820836b26a233dca708e6b1e123e5c19888751c6a32146ee916f24b229d459f914b1e7e1da43ab87650ebe467c8999331064a2f24663909127824f7442c8aa728b6420c98f94ff1a4e) (ReplayFast.packedGroup 1 0x85510e63b3c7b1885f1eda216471e8e3510b240e4434949110d538f671e8eea9edb))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000001000002020000000100020000000000001100000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000001000002020000000100020000000000001100000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000001000002020000000100020000000000001100000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 56, 60, 113, 128, 161, 169, 192, 252] 0x1000000000000001000002020000000100020000000000001100000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 80 ≠ false
    have hv : Q7.OrbitH7.ext p d 80 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 96 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x12c651278)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xba16c2984b) (leaf 0x1fe3dc778df))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234466891)) (.fork (leaf 0x13623c4688b) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x188f0a2ac)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1e220438869) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x14d69328a)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe21a432829) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746d89d)) (.fork (leaf 0x16e2644b887) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1131c5)) (.fork (leaf 0x1021fc3c871) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e23bc748b1)) (.fork (leaf 0x16e29c51827) (leaf 0x114e22442)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x13766727e)) (leaf 0x1762d459893)) (.fork (leaf 0x1c220430859) (leaf 0x60040))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a62cc4b893) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822fc5c8a1)) (.fork (leaf 0x1f22043c859) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2a4528a3) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1656c3298)) (leaf 0x1822e45a899)) (.fork (leaf 0x1da1f43886d) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c2364688a1)) (.fork (leaf 0x13a26c4981b) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1d63346584b)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xced96242))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15a2ac4582b) (leaf 0x12163b272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 35 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 44 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 38 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 48 [44, 64, 112] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 51 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x130e5a4b2)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1842e81d) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235469895)) (.fork (leaf 0x15a2744888d) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1e43b837) (leaf 0x119882))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1c230450899) (leaf 0x106605408))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1576a7290)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xde1ac3182b) (leaf 0xe21a418829))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1c237c6785f)) (.fork (leaf 0x1b22644a819) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d234464889)) (.fork (leaf 0x14622c42883) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22a444829) (leaf 0x11be3026e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14267d284)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xca18c22825) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23644c859)) (.fork (leaf 0x13225442815) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1021f43d875) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x16a2b452825) (leaf 0x10f617268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x173ee02a0)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1de1c43784f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d2394718c5)) (.fork (leaf 0x13a26c4a81d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x19224444885) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13b8c6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 36 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 47 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x13d84a)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xfa1842e85b) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0x10312b) (leaf 0x1151d1)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2b7)) (leaf 0x1121bd)) (.fork (leaf 0x1ea1f43c875) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x15369f28e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1d21c434849) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e25c43817) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce33c63847)) (.fork (leaf 0x2022043e871) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1d22a453829) (leaf 0x11862926c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13be70280)) (leaf 0x3643c85d0b416628849032)) (.fork (leaf 0x1c61ac31823) (leaf 0x7c078))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1c23646a899)) (.fork (leaf 0x16a2744a893) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1822e4588a1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10f1ed)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x16c6d129c)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ce39471863)) (.fork (leaf 0x17626c4981b) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1a23346288d)) (.fork (leaf 0x14e25c47887) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1622b45588d) (leaf 0x124e42274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 20 0 1 (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 3 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 39 7 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x133e604be)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0x1be1842f85b) (leaf 0x42004))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x16224447889) (leaf 0xdedb636a)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x11a804))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1c62ac538a3) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15e6b5294)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1b43584d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x14a25444885) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1762bc568ab) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1448d8)) (leaf 0x17a2d44a835)) (.fork (leaf 0xee19c31827) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c698cb)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x19231442845)) (.fork (leaf 0x1021fc3783f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x15e2a453827) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1538f6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021c437869) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1de33c6388f)) (.fork (leaf 0x15226444809) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x110a1f)) (.fork (leaf 0x1da2b45282d) (leaf 0x129e4c276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 37 5 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x12d653278)) (leaf 0x1de2c45788f)) (.fork (leaf 0xb614c2581b) (leaf 0x1fe37c5f87f))) (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e238468891)) (.fork (leaf 0x15623c45883) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x158900)) (leaf 0x1822f45689d)) (.fork (leaf 0x1e21c428831) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x15069928c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21c434849) (leaf 0x420740c815))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2644b817) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ae32463887)) (.fork (leaf 0x1021f43c861) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023c4768e9)) (.fork (leaf 0x1622a453889) (leaf 0x11662526c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1408d0)) (leaf 0x1762dc59893)) (.fork (leaf 0x1c61ac32863) (leaf 0x6604c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13a2644a893) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1822f45c8a1)) (.fork (leaf 0xfe1f43d83b) (leaf 0xb7567236))) (.fork (.fork (leaf 0x19216424845) (leaf 0x1da394668ad)) (.fork (leaf 0x15a29451825) (leaf 0x10be10266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x168eca29a)) (leaf 0x1822e454899)) (.fork (leaf 0xda1942682d) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1762744d81b) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x19a32c6284d)) (.fork (leaf 0x18e23c44887) (leaf 0xd0599244))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1762ac5182b) (leaf 0x12363f272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 35 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 45 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 96 [94, 92, 80] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x13e8cc)) (leaf 0x1e2304588a9)) (.fork (leaf 0xfa1742681d) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b446885) (leaf 0x12681c)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1ee1e43b837) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1c629c528a3) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15aeae55a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1b226444819) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x14621441803) (leaf 0xc958b240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1111f5)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x145683286)) (leaf 0x17a2d452895)) (.fork (leaf 0xee1bc33863) (leaf 0x11221404805))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13a25442815) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x19a32462845)) (.fork (leaf 0x1021f43a86d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x152874)) (leaf 0x1762cc5583b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744a81d) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1922a444885) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b44682d) (leaf 0x128e4a276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 48 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 42 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x12fe584ae)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ae34c49853)) (.fork (leaf 0x15a2744688b) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x2bf)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1d42a835) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23c474869)) (.fork (leaf 0x1422744c821) (leaf 0x105603404))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1546a1540)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf61b435863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1b22644b889) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1131c7)) (.fork (leaf 0x12621c42883) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1e23a458871)) (.fork (leaf 0x1d22e4588a9) (leaf 0x119e2c26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13f6774ec)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xd219431825) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1c236464899)) (.fork (leaf 0x1aa2744c895) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x400608be1782c050040)) (.fork (leaf 0x104a07) (leaf 0x11c808))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1181ed)) (.fork (leaf 0x16a2a452825) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x16fed829e)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xe21bc3384f) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ce38c51863)) (.fork (leaf 0x1422744d895) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1da3746684d)) (.fork (leaf 0x19222443885) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a2ac5282d) (leaf 0x126645274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(prev h 36 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 46 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 40 7 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x134e624c2)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x5602c))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be35c69897)) (.fork (leaf 0x1a625449883) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1822fc5e8b1)) (.fork (leaf 0x1f22043c875) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c62ac51883) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x161ebc296)) (leaf 0x1722dc54899)) (.fork (leaf 0xe21b43284d) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1c23746c8d1)) (.fork (leaf 0x17627c4e89b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c668cb)) (.fork (leaf 0x3105209411821441004) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14585a)) (leaf 0x1ea2d452835)) (.fork (leaf 0xe21a433829) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b634c6589b)) (.fork (leaf 0x117195) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x19a31442845)) (.fork (leaf 0x1021fc3e879) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1ce2a453887) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x15587a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1021c436869) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1e2384688cf)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13c848)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 37 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 96 [95, 94, 88] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x12ce52278)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c234464891)) (.fork (leaf 0x19623c4688b) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1578fe)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1e220438851) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1f23c4748e7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1468dc)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xf21a432829) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021fc38841) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc68871)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x115623444)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13866927e)) (leaf 0x16a2cc51893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822fc50841)) (.fork (leaf 0xfe1f43d86b) (leaf 0x11b806))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x14d86a)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1b43284d) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1b62744d88b) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1a23346588d)) (.fork (leaf 0x12e23c44887) (leaf 0x122814))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x12263d272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 35 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 56 [64, 40, 120] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 38 7 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x13165b4b4)) (leaf 0x1822c456831)) (.fork (leaf 0xba1542681d) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba35469895)) (.fork (leaf 0x19a27446885) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xf21dc33837) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1c230450891) (leaf 0x106e0640a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x157ea8290)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xf61ac3182b) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3846f85f)) (.fork (leaf 0x14226444819) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1d232444849)) (.fork (leaf 0x14624c42883) (leaf 0x120810))) (.fork (.fork (leaf 0xa213424811) (leaf 0x1f23d45a875)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x138840)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x143856)) (leaf 0x17a2e45a895)) (.fork (leaf 0xee1a433863) (leaf 0x5209404805))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f236464859)) (.fork (leaf 0x16a2744a885) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021f43d85d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a29442825) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1822e450899))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17a2744d81d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19226444885) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2c45682d) (leaf 0x128649276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 36 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 47 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x12f65727a)) (leaf 0x1622bc568a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1aa34c49853)) (.fork (leaf 0x15a23445885) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2bb)) (leaf 0x1171bd)) (.fork (leaf 0xfa1d432855) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1822844e899) (leaf 0x104e02262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x153ea053e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf21a424829) (leaf 0x14226410819))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1422644b895) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ce31c43847)) (.fork (leaf 0x1021e438861) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1d22c4548a5) (leaf 0x13783e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x13e6754e8)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xea1a432863) (leaf 0x7f07e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646a899)) (.fork (leaf 0x13a2644a885) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1131ed)) (.fork (leaf 0x16a2a452885) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x14f86e)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1de1c43786b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ca38c51863)) (.fork (leaf 0x17626c4581b) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3446684d)) (.fork (leaf 0x13222443885) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1622b45582d) (leaf 0x125643274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 36 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(start h 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 46 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 99 [115, 67, 35] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 40 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1346614c0)) (leaf 0x1131b1)) (.fork (leaf 0x1be1fc3085f) (leaf 0x4e01c))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a625c4a893) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x118a2f)) (.fork (leaf 0x1f22043c877) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c629c51883) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x14b866)) (leaf 0x1822e45b899)) (.fork (leaf 0xda1ac2682d) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c688a1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1d633c668cb)) (.fork (leaf 0x18a2944a885) (leaf 0x121812))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x15a2ac5188b) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x14968b288)) (leaf 0x1ea2d452895)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be36c6989b)) (.fork (leaf 0x114195) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ca33462885)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x10914b) (leaf 0x1131ef)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x154878)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021c437831) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2744681d) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1922a444809) (leaf 0x124818))) (.fork (.fork (leaf 0xc216424819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17a2b44682d) (leaf 0x12a64d276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 37 6 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 43 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x12de54278)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x15626c4788b) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2b3)) (leaf 0x3783f05e8ba1682b04e03c)) (.fork (leaf 0xfa1e43a865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x14785e)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1d21e438869) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e25c49817) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ce32463847)) (.fork (leaf 0x1021f438861) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1622a453829) (leaf 0x11762726c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x13ae6e280)) (leaf 0x16e2cc51893)) (.fork (leaf 0x1c61ac33863) (leaf 0x73))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2644a893) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f4588a1)) (.fork (leaf 0xfa1ec3585b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd216428849) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x10c611420))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x14e86c)) (leaf 0x1f23045c899)) (.fork (leaf 0x1da1f43682d) (leaf 0x15229444885))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d81b) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3346588d)) (.fork (leaf 0x14e23c43883) (leaf 0xd159b244))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23dc748b9)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13a8c4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 35 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(start h 1 (by decide))⟩,(low h 94 [93, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 39 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x13365f4bc)) (leaf 0x1e230458891)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0xde5b524c)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x14a864)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe21b43584d) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x18a25442883) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1161f5)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x146685286)) (leaf 0x17a2d452835)) (.fork (leaf 0xde19c31827) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1aa2d44a885) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1aa32462885)) (.fork (leaf 0x1021f43685d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15229c51827) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x17aeee2a4)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x10a16f) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea394718a5)) (.fork (leaf 0x13a2544681d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3446788f)) (.fork (leaf 0x15226448889) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x3f43f07d8f21d43685d07a)) (.fork (leaf 0x1da2f4568a5) (leaf 0x12964b276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1306594b0)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfa1842e84d) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x19a2b44688b) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1822844e821) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1488e0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf61bc35863) (leaf 0x620b414825))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1b22644a889) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d2344648c5)) (.fork (leaf 0x10e21441803) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1622a444829) (leaf 0x11ae2e26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1428d4)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xea19431845) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1f23846c899)) (.fork (leaf 0x16a2644a885) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x400608be1782e058040)) (.fork (leaf 0x10a17b) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x16a2b452885) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1706d95b0)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1de1c437867) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x13224444885) (leaf 0x123896))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1da2f4568ab) (leaf 0x126e4648a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 36 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(prev h 54 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x13f8ce)) (leaf 0x16e2d459833)) (.fork (leaf 0x10aa13) (leaf 0x5b036))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a626c4b893) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1822fc5e841)) (.fork (leaf 0x1f21e43a859) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x14c868)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1c43684d) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c23746c861)) (.fork (leaf 0x13a26c4988b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b63346584b)) (.fork (leaf 0x3105208c11021441004) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1762b45582b) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c69128a)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xd219c24829) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca31442845)) (.fork (leaf 0x1021fc3e861) (leaf 0xc057923a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e23bc76871)) (.fork (leaf 0x1ce2a453827) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1857032aa)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021c434851) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1de39c718a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x115189) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1fe3ec778df)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12be50278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(conC h 4 (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 44 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [114, 66, 34] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x12c6514a0)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf61742d853) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e2384688c9)) (.fork (leaf 0x15623c4688b) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x15787e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021c428831) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x14685c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21a432849) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2644b887) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1151c5)) (.fork (leaf 0x1021fc38861) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc74871)) (.fork (leaf 0x1ce2dc53827) (leaf 0x11562326a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x137e6827e)) (leaf 0x1762d459833)) (.fork (leaf 0x1c220430821) (leaf 0x43))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a626c49883) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1822fc588a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15229451885) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x165ec4298)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xe21b42682d) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c236450861)) (.fork (leaf 0x1762744d88b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x19a32c4584b)) (.fork (leaf 0x11e22443883) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb215429845) (leaf 0x112a23)) (.fork (leaf 0x1d62b45582b) (leaf 0x121e3c272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 35 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 38 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 48 [64, 16, 112] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 51 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x13165b27a)) (leaf 0x1e2304588ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15a27446885) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xb0559232))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1161e9)) (.fork (leaf 0x1822844c821) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1576a754c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf61ac3184b) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1b22844c889) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1d234464849)) (.fork (leaf 0x11621441803) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x11c63126e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x142e7e284)) (leaf 0x1ea2d459835)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f236464899)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021f43d86d) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1ca2b452885) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x173ee05be)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1de1c43782f) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ba2744d88d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x15226444885) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1622b45282d) (leaf 0x127e48276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 36 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 47 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 41 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(prev h 55 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x13d8ca)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d81d) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0x10712b) (leaf 0x1b635469853)) (.fork (leaf 0x13a23445885) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2b9)) (leaf 0x1141bd)) (.fork (leaf 0xf21d432835) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c23045089f) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x153ea028e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1d21c434829) (leaf 0xc216410819))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1ae31c43847)) (.fork (leaf 0x1021f430841) (leaf 0xc458123c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1e23b458871)) (.fork (leaf 0x1622a452889) (leaf 0x118e2a26c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x13be704de)) (leaf 0x10d1b3)) (.fork (leaf 0xda1a432863) (leaf 0x7e07c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16a25449885) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x202304588a1)) (.fork (leaf 0x1f61f43d83b) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1121ed)) (.fork (leaf 0x15a2a452825) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16ced229c)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xe21bc3582f) (leaf 0x15a29446885))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d639471863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1da3446688d)) (.fork (leaf 0x18e29c47887) (leaf 0xd259d244))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23d474879)) (.fork (leaf 0x1da2c4568ab) (leaf 0x124e42482)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(pinD h 36 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(start h 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 46 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x13466127c)) (leaf 0x1101b1)) (.fork (leaf 0x1be1842f857) (leaf 0x4c018))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c69897)) (.fork (leaf 0x340580a012223044010) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x108177) (leaf 0x11a884))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1c62cc538a3) (leaf 0x108e0a412))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x15eeb6294)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1b633c668cb)) (.fork (leaf 0x18a25444885) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x11ee3646a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x148e8a288)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xce18c23827) (leaf 0xb21240c809))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x111195) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1aa33462885)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x16e2a453887) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021c437851) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17a2744681d) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de37c6788f)) (.fork (leaf 0x19226444809) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1141fb)) (.fork (leaf 0x1da2f45688d) (leaf 0x129e4c496)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 43 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x12d6534a4)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xf616c2981b) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e238468851)) (.fork (leaf 0x19623c45883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x18ff182b0)) (leaf 0x17a2d45689d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23c4748e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x150e9a28c)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xf21c434829) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23744e85d)) (.fork (leaf 0x16e25c49887) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae32463847)) (.fork (leaf 0x1021f43c841) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1d22c4548a7) (leaf 0x116e2626c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x13a66d280)) (leaf 0x1762dc59833)) (.fork (leaf 0x1c619431823) (leaf 0x70060))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1f23646b899)) (.fork (leaf 0x13225449885) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1822f45c841)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x19212422809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a29451885) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1696cb29a)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xfa1b42682d) (leaf 0x13225444885))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1b62744d81b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1ba3346588d)) (.fork (leaf 0x12e23c43883) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1762ac4582b) (leaf 0x13a844)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 35 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 63 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [112, 78, 46] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 39 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 96 [94, 92, 32] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 4, 100] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x13365f27c)) (leaf 0x1822c454831)) (.fork (leaf 0x1ba1f42e84d) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea35469895)) (.fork (leaf 0x15a2344280d) (leaf 0x12689c)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe3045f89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1c62ac528a3) (leaf 0x132834))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x15b6af55c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1c43686b) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x116a2b)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x12a22442883) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1141f5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11de34466)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x145e84286)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xde19c31847) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15229c51887) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1528f4)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x108a0f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1422744681d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1a233c6388f)) (.fork (leaf 0x15222442809) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1da2c45682d) (leaf 0x128e4a492)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 37 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 46 [38, 62, 110] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 48 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x13065927a)) (leaf 0x1e2304588af)) (.fork (leaf 0xc21742a81d) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b634c49853)) (.fork (leaf 0x19a2744688b) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x63e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ea1f43a835) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1c23045089d) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x148860)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xda1ac3182b) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422644a819) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d2344648c7)) (.fork (leaf 0x14621c42883) (leaf 0xc6585308))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1e234458871)) (.fork (leaf 0x1d22c454889) (leaf 0x11a62d26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x142854)) (leaf 0x17a2d459835)) (.fork (leaf 0xda19431825) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1c236464859)) (.fork (leaf 0x13a2644a815) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x400608be1782e050040)) (.fork (leaf 0x10817b) (leaf 0x11c888))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1ca2a452885) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1706d929e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xe21bc3382f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d638c51863)) (.fork (leaf 0x1422744d88d) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3344684d)) (.fork (leaf 0x15226444887) (leaf 0x123816))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b45588d) (leaf 0x126e46274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 36 5 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(finish h)⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x13f84e)) (leaf 0x16e2d459893)) (.fork (leaf 0x1be1fc2f857) (leaf 0x5a034))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe05b924c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1822fc5e8a1)) (.fork (leaf 0x1f21e43a869) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1626bd296)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe21b43282d) (leaf 0x1021f43085d))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1b63346588b)) (.fork (leaf 0x3105209411021441004) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x11fe3846e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1458da)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xf21a433829) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f636c6989b)) (.fork (leaf 0x13225c49887) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1aa31442845)) (.fork (leaf 0x1021fc3e871) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1e23bc768b1)) (.fork (leaf 0x15229c43827) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1558fa)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1021c436851) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c718c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0x113189) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf216424819) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13c8c8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [95, 94, 80] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [106, 66, 34] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x12ce524a2)) (leaf 0x1622bc5388f)) (.fork (leaf 0xbe16c2981b) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1c234464851)) (.fork (leaf 0x13623c45883) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x18c7112ae)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1e220438831) (leaf 0x2023e4608b9))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x14fe9828c)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xd219424829) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23746a89d)) (.fork (leaf 0x16e2644b817) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e32463847)) (.fork (leaf 0x1021f43c871) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc58871)) (.fork (leaf 0x1131a7) (leaf 0x13683c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x140850)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1c619c32863) (leaf 0x64048))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646b899)) (.fork (leaf 0x1a62cc49883) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1822f45c8b1)) (.fork (leaf 0xfe1f43d85b) (leaf 0x11b886))) (.fork (.fork (leaf 0xd216424845) (leaf 0x1e23b45686d)) (.fork (leaf 0x15a29451885) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x14d8ea)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1b43282d) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da334658c5)) (.fork (leaf 0x14e23c44887) (leaf 0x122894))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1762ac5188b) (leaf 0x122e3e272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 35 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 45 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 96 [94, 92, 88] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x13e84c)) (leaf 0x1822c454891)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea354698c5)) (.fork (leaf 0x13a2344280d) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1822fc5b83f)) (.fork (leaf 0xf21dc2b837) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1c230450821) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x157ea854e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd618c2582b) (leaf 0x1021c420831))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1b22844c819) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x12621441803) (leaf 0x120890))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x11d633270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1438d6)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xd219c31827) (leaf 0x9211404805))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b23244c859)) (.fork (leaf 0x1aa2744a885) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x19a32462885)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xbc571238))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2d452885) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1776e72a2)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1da394718c5)) (.fork (leaf 0x1ba2744d81d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x13222442809) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1da2c45688d) (leaf 0x128649490)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 47 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x12fe5827a)) (leaf 0x1822c4578ad)) (.fork (leaf 0xba16c2681d) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1b635c69853)) (.fork (leaf 0x19a23445885) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2bd)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1d432835) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0x18a15424845) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1c22844e899) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1546a128e)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xde1b435863) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13225c4a889) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0x1021c430841) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1e23a468871)) (.fork (leaf 0x1622a452829) (leaf 0x1378be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13ee764ea)) (leaf 0x17a2d459895)) (.fork (leaf 0xd219431845) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x16a2744c895) (leaf 0xe55c3250)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x400608be1702c050040)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1161ed)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x14f8ee)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe1c437867) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1da3346284d)) (.fork (leaf 0x15222443885) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x17a2b4558a5) (leaf 0x125e44274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 36 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 98] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 46 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 40 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x134e6227c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x54028))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a626c4a893) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822fc5e8b9)) (.fork (leaf 0x1f21e43b859) (leaf 0xb4561234))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c62cc558a3) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x14b8e6)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xfa1c436865) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c237c50861)) (.fork (leaf 0x13e2744d893) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19e3346584b)) (.fork (leaf 0x3105209411822042804) (leaf 0x121892))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3e47b877)) (.fork (leaf 0x15a2ac5182b) (leaf 0x11f63746c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x149e8c288)) (leaf 0x16a2944a835)) (.fork (leaf 0xe21a433849) (leaf 0xd212414809))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f636c698cb)) (.fork (leaf 0x115195) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ca33462845)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x10c14b) (leaf 0x114a27)) (.fork (leaf 0x16e2a453827) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1e22043886f) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0x10413f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c2344678c9)) (.fork (leaf 0x3103205409812022443008) (leaf 0x124898))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1da2f45682d) (leaf 0x12a64d498)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 37 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [95, 94, 92] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 43 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 56 [55, 64, 120] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x12de544a6)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xc21742d84d) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1131d1)) (.fork (leaf 0x1962ac4788b) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2b5)) (leaf 0x10e1bd)) (.fork (leaf 0xfa1e43a835) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1478de)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xe21a424829) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4b817) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x19231c43847)) (.fork (leaf 0x1021f438841) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1e23b474871)) (.fork (leaf 0x1d22a453889) (leaf 0x117e2826c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x13b66f280)) (leaf 0x1762cc51893)) (.fork (leaf 0x1c619c31823) (leaf 0xf3))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23846c8d5)) (.fork (leaf 0x13a25449885) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1822f458841)) (.fork (leaf 0xfa1ec3583b) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x15a2a452885) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x14e8ec)) (leaf 0x1f22e454899)) (.fork (leaf 0xfe1c43786b) (leaf 0x19231444885))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x400708de1b836068060)) (.fork (leaf 0x17626c4988b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da344668c5)) (.fork (leaf 0x18e23c43883) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1622b4558a5) (leaf 0x124641274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 35 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(start h 2 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 39 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x133e6027c)) (leaf 0x1e230458831)) (.fork (leaf 0xc217c2d84f) (leaf 0x20238460881))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xdedb624c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee19c2b837) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c629451883) (leaf 0x108609264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x14a8e4)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe21b43582d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x360680c918c31044048)) (.fork (leaf 0x12a23444885) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1181f5)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x11e635468)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x144858)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xee19c31847) (leaf 0x6a0940a805))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1ca32462885)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x153876)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021c43786d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2744a81d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1be33c6588f)) (.fork (leaf 0x1922a44c889) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb215424819) (leaf 0x10ea1b)) (.fork (leaf 0x15a2944682d) (leaf 0x12964b494)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x130e5a27a)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742681d) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x19a24446885) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1822fc5d83f)) (.fork (leaf 0x10c175) (leaf 0x119802))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1f23a464869)) (.fork (leaf 0x1c22844c891) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x156ea6290)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1ac3184b) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x13225444819) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1d232462849)) (.fork (leaf 0x12622c42883) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454829) (leaf 0x11b62f26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x141e7c284)) (leaf 0x1ea2d459895)) (.fork (leaf 0xea19431825) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1f23846c859)) (.fork (leaf 0x1aa2644a885) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10c17b) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1508f0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ba2744d895) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x15224444885) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1622b45288d) (leaf 0x13b846)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 36 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x136e6627e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1021842c821) (leaf 0x5d03a))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a625c49883) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x1f22043c869) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x107147) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14c8e8)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1c43682d) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1c2374688a1)) (.fork (leaf 0x1762744d893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1d63346588b)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x120e3a272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x14ce9228a)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xe21a432849) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13225c49817) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0x1021fc3e841) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x16e29c51887) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1568fc)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021c434831) (leaf 0x1822f45c8b5))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e2384688cd)) (.fork (leaf 0x11e23445883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12be5049e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 38 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(inc h 44 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x388c009c013018902f605d80bd818202f2009c0c10027004c6f740bb819602ee05d8dcc818302ec060c0c11ba1032e6e280cb9b8e02be05780cb986a032e32d8c32815f02bc065cc310197198461940bd9bd602f67018df4817702ec05ec0bf1b7902ee05d80bd813636b205dc071017702f46ce407180da01c605d8d8a80db360c036cd8500d301a4036cc3500db189c036c62f00db30c4036c06d187101a6034807180e2032e61880cb8c5630e2007c0c3001f003c73b40c39cd2030e0508e6a801f003c061c01301870304061ce6501873954061cdf50187030c065ce07019737b4065cdef01973774065cdcf0197371c065c6951865030e04e80c3801e030e05d80c3817a030e04d80c38182030e05f80c39cca030e6fa80c39cce030e72780c381a2030e71d80c39c42030e06180cb9b16032e6ce80cb8196034e6d680d39b7a3742068ce5501a3394c068ce2901a3326471540cb8176032e05e80cb8136032e05f80cb9caa032e72980cb9c42032e71180cb9c1e032e70880cb9c06032e6f580cb8186032e6c580cb9b3a032e6d680cb9b7a032e6e680cb9b8a032e6e380cb823a032e36c8c3481873844061ce0f01873954061ce530187360c061cd850187047c061c6db1869003e04e800f801e394204ece43013b0274722400f801e030e06080c38026030e71f80c39c82030e71480c39c56030e06180cb9b9e032e6f780cb818a032e71080c99c1e032664b8e10818b37d470340c39c56030e71480c39b8a030e6468dc680270304009c0131ba9030606080c3817e36fa060c0c10187026c6d740c1817a03060608d9e801f02ec00740bd817602f605e8d8c817702ec061c0991af102ee05d80c3812e030e05c80c39ac6030e6b280c39ab2030e6ad80c39a96030e69b80c39a62030e6348d32801f003c061c0bd01870304061c013018702fc061c09b0187389c061cdf50187381c061ce2501873844061ce0f01873634061cd9f018736bc061cdbf01873754061cdef0187373c061cdd101873714061cdc7018736f4061cdad01873674061cd8b0187360c061cd8501870494061c6dd1869004e00980c3817e3702009c0130187026c6d840138182004e0098da0818302f4060c0c31b2102f605e80c1813235ea05ec0bb017b03046b440bb812e02ee05e8d4c812f351404bc0971a8d003e00780bb9c1637d2007c0bb001f030c007c013001f02fc007c09b001f0264007c0bd001f37c4007cdf3001f376c007cddd001f0314007cd7b001f3644007cda1001f36c4007cdc1001f374c007cdd5001f371c007cdbf001f36bc007cd9f001f3634007cd79001f003c064cd4d0193358c064cd5b01931a5c619400f9a8a003e0078d46818b0304062c0bd018b359c062cd69018b356c062cd4d018b01d46a340bb8176031605f80c58136031600980c58186031604c80c58182031605e80c5817203166eb80c59bb203166e280c59b8203166d880c59b4203166c780c59b2203166c180c59af603166b380c59ad203166ac80c59a9e031600b80c59a6234da061c099018703146be40999ae2026604c8d72817702fc05dc0bb1b8502fe6da80bf800636da05dc09b017702ec6d9409b9b4a026e04d8da68177004c05dc0bb1b45004e0658013818a004e6c980139b2a004e6c180139afa004e6b88013802635ca05dc0bb017f032c6cb40bb817e02ee05d8d80817f030c05fc0bf1add030e06480c38186355a064c0d1019303246a140d1a232034688b8d2e819702ec065c0c51afd02ee05f80bb817635b205fc0c3017f02fc6aa40c38192030e0618d408193445c064d1151a59031605d80c5818235aa05dc0bf017702ec6a940bf818602fe05f8d3e81874454061d1131a55030605d80c1817a354205dc0bf017702ec69e40bfa22602fe8888d28817b02ec05ec0b91a7502ee88880bba21e349a05cd10f0173443469240b7a1ce02de62690e48017002c7e440b580163f1a059c00b1f8902c60058fc281533f04005cc431f790026004800b9982002a053c009014f32fc00540078012001e65e800a800b0014003ccb9000d029600280a5996e001a051c005014732d400340a18012028664d800a80070014001cc87000d00060008003990a000a04fc001013f320c001409d8002027664080028137000404dcc7f00050266000809998f2000a04bc001012f31c40014095989e02566228c6081273134049cc4318bd02466228091989e3172047cc43011f313462d408d9656002a045cb0100150226579800a810f29bc00340859472001a041ca2b000d0206512800680ff1c2c001407d8c8a001a03dc63f000d01e631a800680ef18c400140758b8a000a039c4a70011018e252800880c31284004405d88e6002202dc47100110166236800880ab11ac004405388d20022028c4670011013e004804f88a2002a026c009009b113c005404b8012012e226800a80930024024c44b0015011e0048047888e002a022c40b0009010e20480048083101c002403f87c2001201ec3df000900e61ed8004806f0f640024035879a0012019c23b000100c611c8000805f05dc004402d82e60022015c16d001100a60a68000804f05240004025828e0002011c091000900860448004803f0214002401d80f6000200ac0530001004e028800080230134000400f804a0002006c0210001) (ReplayFast.packedGroup 6 0x88652e8221917a2f7210fcc39043f01bc10fc4cb04590876093821d8a1e2f5a10dcc350437106410dc10d028104fe3aa813f8e9a04fe618813f987204fe032813e842b299c6194213986e084e58b821390521e8a108cc3b042302bc108c6550423039c143420f8bc630c2105c231187104460328c3881f3315407cc549187d034613480d081cf066461840d183020722061c5bb186102e661d80b9910e02e6680887e813b30cc04ec717013b22e404ec6ab013b074404ec65903a90266088808e80db37d46ff400f801e004e0618013986e004e009806d817601b6065806d817e01b604d806d80e201b603680998132027604b809d9abe02766ad809d9ab202762f88c328027004c04ec0bd013b37d46ff401380260276731809d81fe0276730809d81a238da04bc097013b02e404ec0e5013b348404ecd1f013b039c04ecd31013b318c6994013813a004e00980f981ee03e670880f99c1e03e607c820b9c52082e64b8e2a841330dc104c209041730e4105cf030417207c78042099e0208260ac8f02840f081c104cc3f04130824105cc4104173e5c105c2e31f29081e103820b98aa082e7cb820b92623e52104cf97041304ec7ca42079f2e081e0de8f94840b416c102c0a320b9080662982018402081661a8205a1060816216908484034214100c1552105001e8568007800e42ba0fcd0bf03f3077485e41f5a18a07d600490c683d707ac0facc3f03eb314c0fad0fb03eb04e487c41eba1f607ae0d890f883cf079c62941e9a1de07a687881e983d206ae0d58c5483d307a40f5c1eb18a107ce325809083c301bc0f041f1986e07c640e81c683df3f2c0f7c9691f99065e61c8197903a065a002c005012107b641e81ed84e630f20f5d0ef03d7148c87841e9a1de07a60a290f083cf43a40f3c12721d5079616d8c3e83c71abc61941e1899608c20efc4bf0465046e08d81df887a15720e6cc39039b073411941dd891a077624881dd98a2077658f8c4683b716dc618412986a204a6633812883b3026403641d79f96075e4bc8fcc83ab19f40eac6850121074e11781d3994a08d20acc25302b3056462041d18d5a30ca0e0c95d038333b44ab413b838204ea0e7c0af039f232c0e7c0ab039f30cc0e7c1b3039f1c5461a41cd987207366358230839724740e5c925039730fc0e5c261187907261478c3a838f30dc0e3c5ef038f2c743d141c598a2071652e81c5828a2f720e1cc3b0387098414741c185e2070648f8c3e837f1c540dfc721037f063c0dfc421189506f617481bd85e606f6620813b924e30f208bc06f0275045608a8117822e023a0ddc8fb037724744ad41ab835606ee5e08c3c837330d40dcc067027906de1c18c48836b073404941b3986606ce2f781b394c61aaa0bfc06902ff01940bfc06b02ff05fc62441b1836206ce2aa8c5483632fac0d8cc530363154c61f41af98a206be58b81af828a2f7a0d6cbdf18a106ae0a281ab8a5231420d4c6b31865007e00f808e834f2f5c62841a1856630f20cbc74d0ff1065616c8c3e8327178c3d141278a22049e0938c5083230c3c1c1418f827630d20c6cc39031b130c116418b869e311a0c4cb6903132db404a41878eb230da06acc5101ab306406a417f986a05fe544817f8e361be20bdc17b20d505f60bd906c814f029c85d417ba0ca05ee0529066814f42d4053c0a7216d057e0af907e82f3057c8404177850e30ea06bc0d718a905d6003846282e715f462a4171856e30f20aaca8f02ab314c0aac42b1891023661c808d8ff20236401808d811a055208bc6c9022f045c61f416f988205be38a895482db31040b6c71b02db30a44aa416b86aa311a0b4cc4702d30d4c0b4ccaf06ad059e1a98c4682cb2e940b1c56f18a505863bb8161838a30f20afd07902bf001483d415d8e420576464895482671f24099415b97ba31420acc82b186d055e6088c5482ab1ecc04a41539832054e52e8bdc82a30164049414f82be053e38c8c34810b02140a7c07901210536549809082970b840a5c2f101b505266258149952605265408aca828f281c0a3c3b3189505165de8145976e051661e81458a5a31520a1cac7189504fe61c813f834208b209cc54b02732fac62a4137987204de119813583ee04d60fe809282671f34099c1f902670254098c0a7012504be1468c3a825b1974355412b92aa3102094c359188d049e5d281278a3630ea092d10b2235030606090448247030482141218182410204fc09f1dfd047e04f8efc823b027c77d410b813e3be2084c09f1ded003e0078e888187030c73a4107818639ca081c0c31ce104060618e6e813b027472740ff813a393207ec09d1c9503ee04e8e488027004c71e40f9802638ea05ec0bd1c3d03de05e8e1c817702ec6f340f581763792065c0cb1b9503ce0658dc8817f02fc6dd40f1817e36e204dc09b1b5503be04d8da880e301c46cd406d80da3622076c06d1b0d026604c8d7681d702646ba4097812e352a074c0971a9102e605c8d3881cf02e469b40e5a21a348a071cc4f174d0386622899681bf31342ab4081989602065628081958e020604080df9a2e024206ec2911875036e4ae8c4081b30ad461e40d798a2035e45e80d5976a2f62069c76d01a71df404a40c589aa031626e8092818340ec060c0012079027e778809f813e3bca009c0bd0027)) (q (ReplayFast.packedGroup 6 0x4ce0998ebc856f0a1c11a42b5a0260ad6658901085673f2c159c9711f990ac67f082b186663f7a157c187055f1d4c61c42ad9e6a0aba069c6cb0559002606980098012062a157c17d055f03bc05842ad822a0ab636080a5814a0242143d08d050f2a948474095812a0a1e61f828784c2079201bc037034101f603e828684eb30dc13ac27704eb333413a42ab987e0aae13482a983ee0792153c4c31891085e10b81e4854b3f2c152c3111f9907fe75f81ff83fe3af2151cb1d04910a8610382a1a1420a86826822682b320940acc1591871067648e819d8396067661f819d85e20362014c02918ad061e0c3819d833a30ea14fca5d189504a60948c4684a73124129c3a304a5028e5d180a3950a028e4b980a2853b312c14ec14d03690a6e625829b829a09ea14cc1bd18a90a3e75f828f812a3af2131c303025507b678881ed83da3c4a128d0d704a3031486a424fa026093e808824f84a2093e4db8c58836b093c625414d95320532067c203018f033c063c0c7011d062e0b081b48313005c0c4c01903150286050818884a73124129c06b0321022e61b808b98a2022e584808b8502022e0458276841f02bc107c0ab041f083c12e410f9c22043e0878e0e84a3404c128c9c3202105c67f08171866e3f7a02dc1a100b7016c0b8424f84f6093e68981428323064462440c39862030e061824f99aa0992126c721049b1634625424b84c607220f9c65f03e502260d380898112056a124c3ad188d091e5548246807f00fc0b84175863205d2011c023049300841474247954e024211acff3046b3fbc11ac235048f4024123d005048f407c123d01b048f0824123c207048f413c123d04d048f08dc123c227048f428400340f9922e03e649280f884873154121c91d187d09062c78c40847f0ff411fca5f18a108f61d88c4684773f447f240ed9fa23faa054c0ed015105ee798817a817f02fc78b41019d523b0a05dce7f1d21025e05d810080e3025c03840f5812e03d2036c09700d907ae04b81ea8137025c04d423996ee266205ec2fb0abd01b603680bc83d701b470c409b80da026a07ac0f503d501c60388e148137026c70d41eb80e2386a08ec1eb2201029e86d80a6800f001c869410b823a042a11bc11d212d030681280c0844b40941124235a0460892118cff7201908ae7fa900c83f33fdc807400b80163f6a084c1f9021108160fc820483eb07d410241799e4e3d0207fcf271e85027e76a809e81fb3b540bc400f801e3ae207bc0f701fd02f605e80fc8137026c6fd407180e237ea114d103220d02de69880b68217042c84c42278216424a038c0711bc101b6038806c813701c404d41eba1ee07aa053d0e1014d001e8528006823b414c08e40c1a0720302112d0370181048e81a8122841340cc0914121a0620482103d02f0241002e7dc800a816b3ed405a40b39f6202ca058cfad016102a67d480a882133e1408442059f060422079cf7f01e503c67be80f084033dec07840ef9eee03ba076cf7301d907e67ae823c83eb3d6c11e41e99eb208fa0f3cf57047d07667a9824082fb3d3c127417b9e96094204fceed013d05e6777809e81d73bac075415f9dd203aa074cee701d1049677280e881973b8c065411f9dc2032a05fcedd017d041e72f81068207397408141019cb2040207fce3901fd03f671b80fe81f738cc07e40bb9c5e03ea036c0bb00d903d607a806c8137026c6f14097812e0762072d109024902de68f80e4814f07a4053c0b703cd001e0fa800783f2001e0538007a156001a08ec11d0451042e0858200823b04740bc410b8216057a08ec11d20ed042e0859074823b04740be410b821605ea08ed0590455042e82b8204821308dc11240f3847208c2078c23b046903be125824881db0934103409f813e089a075c11f048503a608e82468197042c12940bf82120822038c0710195026e04d80f280e301c405f409b81d203c2038c071013503a607780e99b3203a607680e99aba03aa072c0e901cb039469a429787ee0a5610a8c468527049c62941bf8e4606fa108c657042106ee0dd8c4082bb0574620415382a63142146c28d1875074e0e98c3883830704620400180020e62148c2dd187d0a3e1568c3c8517256c620428992ae3102117c22f18710a1e37e8c3485032f64628427b9596312a13cc57718a908ce1198c38845b08b461c42778f5630da13ac7a5186d09ce3d68c3684e31e9c61b426b900630e2133c6ff186909962e08c3084bb1aac6194141828230d212dc387189104f609e8c3484b32b1462542038d6230ca00dc01b186104ce101813284af099c12bc84b187906c662081b1985206ae62081ab920e06ae38d895a827306c409cc139187d028e0518a2c828b05140d54097812e357a104c2091e0d094e1048f0884a33d7c7b1424f9ebe3d92126cf871f15092e7c38f8c840f081c7cd4249840e3e72123c2091e15090e1048f0c84833d7c7b3423f9ebe3da211ecf5f1ed508ee7c38f8e84733e1c7c842379f0e3e4a11ac2071f3d08c61038fa0840b0814830422b840a418a100c201211108a6100908a800f001c85941f983f2430a0fac1f52195089e1048f0e844b081c7d141eb83d643f2009c0131d0d079e0f390ec83d307a4879400f801e3a8204ac7c3012b1edc04a41458a4605160a28c50844715ec629422198a2) (q (ReplayFast.packedGroup 6 0x76e46181db855e076e16482988223158408840cf82b6033e0a280ce82232414088cc39022312fc088c8fb022330fc088c907022330d4088c871022321b4088c50f02233144088c8c3022309f4088c28302231464088c1270223163c088c57b02231634088cc550223312c088c2b7022306f4088c2d9022330cc088c72102230a24088c1590223087c088c22d02233124088c069022304440edc1b503b730c40edcc3703b7178c0ed42d994ba30ca15bcc3f056f314415bc195056f043415bc2b705b3297461942b782b60ade16c82b7828a0ade15b80ce85b3314416ccbb505b3306c0ad41bd85e206f60de82d9987a0b664998c54819f30f4067c0cf03410b5613e82d58a320b5662882d5824e0b560ad82d5828a0b5616a82d9920e0b6647d82d990e20b6661a82d9987e0b6616b82d9976a0b6661e82d983420b662c782d985120b6606782d984860b66086819485af15ec62a42d58b1e04aa169cc0503690a9615282d3912230f2165c1a505971d3406e42c985fe0b260a782c991860b2660d82c983760b2615782c9987e0b2649982c985e230f2159c2fd05670564159c14b01b50abe0a782af85fe0a2a029c02d00a508862c7822182da0aca109cc33042729741104009905200261098009962e00263ad8009801209d211ec81d047b232c06d4147828e08f20c6cc39031b01bc0c6415582aa0abe1578c34857b079415ec04505210ade3908c32829f053c61942438a8e090e2a8824282e730a40b9cc1b02e705cc625401380263ad2036c06d059106963b281a5986206960d282b78ec230ea157c42d18a5053e391814f829e3102152c145056d0676492819c826304c46194237846e30ea068c0d11875028e52780a283e323340f842a385260aba04cd0010133400c04cc0991ff50a3e620828f90520a3e61281c084f3310413cc82904f322fc09541ef841a07be0f78c4884bf2c7412fcc4704bf0a8c12fc3a304bf0ec412fcc4b04bf312412cc71b04b32a2412c415982b2097e12f8c40848f3104123c721048f3104123c917051508ee628823b963a08ee46581a6844f3104113c721044f233409542218e420972103cc41040f22d4103c9250515048e1108c5081933c44064c0c91e25048662a8121998a09e2082ccc50a1502667fc8099857e08ea047c1050131001e0918007800e023e826808f840e023e090808f856a405a001c433000710c4001c2470007000c0474037807200da098c7150263195412e40218042023a08ace11022b383c08ac2bd022b045461f411b851e046e08d81308207040c165410b9d7e042e3de8ebc800f413c003c10b000f089c00342a18cb20242106c2a1041b0a946184007a142001a0e8c14d18a901e612e807980f207420f6cf1103db3c4c0f6c1ed041b210c61f411b9d7e046e75e811b8f7a046e1068c3e8233046408dc11b01bd031e0c58e8a800b19fc002c689000b001406342d198a20b4658e82d194c6069a163c62d187105461298c30805b00b40a842b38b1a312a088c90702232414088c11118690abe0ee82af8a76069a11acc41046b232c0954193986e064e4678192842b06f410ac2e50515041e620810791fe0a2a055cc3b0157066405540c5842a031616380c4813f0b1c04fc2150469003e007809e81fb003c07e4071856601c207ac2b301e9026e159809a80db01b408341eb856607aa085c215021502ee15780ba800f0b1c0034227842a089a165c2af1d050b261578e848027004c74f40ab815630ea153c199054f30dc153c81d187109960a282658a6a0a020a5c1bd029731540a5c925029724740a5cc3d0297052c61f41db9862076e54981db9532076e0f981db84ca076e0ed82a78d6a0a9e4b982a780f60532136cc3304db233c129415180c2054212bcc2904af306412bcc4104af161462a42539866094e32a82538bc609720bac47f02e904b6619812d8bc604b207bc2a704a5032613680c984ae30fa007c013001f003c751406d856601b603680c99c56032671480c9819203da15ad027056b0ad48144215a0de085610a82c9988e0b2683882c985920b2e11f8c4a859341bc164c29720e108568378215842a41c2163d0cf058f09ac866401380260abe61b82af9cf20abe1578e7a856730cc159cd5b05673564159c5f1186d03de0f580f6854b0a94159c2b3188d0b162f7825c826707fc099c133187d08865da822085873124161c42903230e8c0c8426b8982314a0c8c191189102567e5809586363f32046cc39011b023404ac09504d50ade44c82b7801203620c8c0670321039e29e81a6815702ac0bb401b80de006e2f1801b81ce006e2f7801b988e006e2f1801a813737d404d401b9862006e055801b8be2006e2f1801b9862006e187801a80a7014c06c42a98b1e314a137c18101b9092e09c816281ab22ec06a41178852045a11bc1810495082661f820984de0aa2062cff3018b4024062c225018b312c062c287018b426c062cfef018b0314104d0050413404c104d01104134084104c3670413082411bc093046f413c11bc171046d028686b80a181424352062cc4b018b426c15b40a181420312160c1fd03c90afe7f082bf995a3f7a150cfcb05430c8c7e642379fd208de11b82a1a0020a8600382a1a03a0a8215ece11057b1b2470742bb9e363cd215cce8d0573002474541339d7e) (ReplayFast.packedGroup 6 0x23e629808f8b1e023a02ac05502d500a6625802994ba00a2064c14b01930ab40a040a5812a029a047cc53011f198c047c64d011f3104047c58d011d026661c8099830602660fb81d2811f312c047c721011f161c047c57b011f30bc047cc51011f3154047ca5d0539001e0648007a00e001e04c8007a042001e06080068113383c044c08f0113022405240ed81660482047ce11011f023c70740eb823e052a062cddb018b1a246ee40b18162050204acf2b012b03d404ac0fb012b028c04ac06d012b3ac404ac13f012b3a5404acead012b3b3404ac0eb012b049c04acf3d012b003c04ac1e7012b042404ac00b012b30fc04acf6f012b043c04ac1ff012b03cc04ac071012b02d404ac097012b044404ac0bb012b08c404a40bf820202fa04fc0650459025604a809e8133025404c40a38146040a02bc0570189025e051809681930254076400b812a002a05fc0c9017d003e007815b819205e207fc0c901ff003c07f414b81923c6a0a0c0951fa9004e0098ece80db01b474d413f80263b42098c0c91e3d049e0648f22824302547eb4111812a3f62086c06d1d31032e80280cb9fd2032e81080ca82173104085c8fb048d03f61678f6c81133844044c10f011103c661f80f1843603c608680f1829e03c606d819481d308ec074ca5718a1036e09d8288806700cc17a403f807e036206ac41f1895034e62580d3a136034e1438006818f031c74640cba002001e02b8006818701b4061c0a301870324061c0950187015c061ce9901873ac4061cecb01870494061cf1f01873ce4061c1d9018703d4061c0fb0187040c061ce9501873ab4061cec70187047c061cf1b01873cd4061c17d018703c4061c0b301873f5c061cc3f01873dbc061c10f018703bc061c071018702c4061c09701873f54061c0bb01873fbc061c10101874014061c0bf01874084061c17b01870304061c0a9018703b4061d001000f4074003400f8026003e061800f8196003e61f800f801e034e0858ed88197004c065c0c30197003c065c1ff1dad004e036801380263a8a064c1ed0193032461d409583de02566238095841a025604a8c4881873b3c07e40819896020654c808080db01b4051ce550147053c729409f80ae027e61d809f83da027e795809f9d8e027e074809f9e3e027e79c809f83b2027e100809f8166027e7eb809f813e028e7ea80a38162028e07780a38202028e0be80a381960aea04ac1d7012b0254618408d81a6099a044c6d7187d01ee7f9807ba01201ee805807b9ff201ee15f8fec80bf17940984057a092015e0a39046807309a4137403181aa3142016c187005b069461c400d801a0902014cc4b0053306414e402798a2009e12b802794ba069a006c50f001b3144006c1730019007661e801d81b200760c58276802309ac008c4bd002312fc008c19700230b1c624400d8a1e0036628800d91860036141800d8a2e0036093800d8222003601c800d987a0036131800d834e0036151800d82b600360a2800d986e0036006801184be0046008801d9872007640e801d8b1a0076625801d8b1e05b2008cb170023230c008c4bf0023163c008c22100230564008c1df00231634008c50b0023312c008c57b002300b4008c1ab0023067462a400d8a1e0036131800d824e003661b800d84760036623800d98a20036461800d834e0036008800d82b600360a2800d8546003601c800d987a00362b0800d8222003613e800d8506003628c800d850a003628b800d986a003600e800d804e003606c800d834200362c7800d801a00a60ac802981b600a60148031884200c6625803182ba30ca014c18f00530504014c21900530084014c1e500532474090400d962e00362c6800d98960036006802982ba30ca006c00d005312fc014cc350053077c014c81d005300c4014c02d005308b4014c50b0053015c014c05f005315ac014c39f005300a40a04027986a009e08b80279892009e25f80279186009e1598027827e009e013807b903a01ee3cd807b845a01ee032807b8b1a01ee619807b989601ee618807b918601ee32e807b8e4201ee35a807b814601ee061807b842a01ee0da807b80f60742013c14b004f163c06d401d8a1e0076628801d9186007661b801d8222007661c801d903a007600e8027829608f200ec285003b30dc00ec27d003b30e400ec2cb003b207400ecc35003b049c00ec50f003b314400ec8c3003b098c00ec1a7003b2c4c00ec089003b00e400ecc3d003b158400ec111003b0b5400ec08d003b01a400ec1bf1865004661b801184fa004609380118a1e0046628801191860046131801182b600460a2801180720046088801183b6004606c8011834200460068011804e004610f8011854600460d380118506004628b8011962e004611d8011988e004614c80119872004625f8011846600461168011805a0046008801d8062007600e82a98a160aa61cf8c568533143c14ccc510533044414cc1db0533053c14cc2630533230c14cc81d05a9098e287826398a2098e619826394ba098e2c68c4a807300e4131c263186508f661c823d855208f2131c72104c7163462541df82b2077e40e81df83be30e2020cb17035900e62c78039822200e6287803998a200e6461826280430104010c0390041098e1458263924a098e2bd8c54843f053c10fc15904c5)))) (q (q (ReplayFast.packedGroup 6 0x2ec015ca5d005723f4015c90500572424015c01500570a34015c29300571464015c561005703c40674029986600a6113802998a600a62c68c4a804b3104012cc33004b30e4012cc3b004b2414012c227004b314c012c58d1895008e62a80238af6314a00ac0150047163c62940158046005600a80258b0e314a011c103004730dc011cc3300473104011c8c90047019c011cc3b00471bbc011c655004705bc011cc3100472074011c09f0047330c629401598a2005603180158206005662080159866005603380159876005661b801598a600562bd80158b1a0056661801598960056390801594ba005603c8015903a005604f80159862005632580158cbe005614d8015829a00560aa80158046005600a8c3c8047314c011cc510047048c011cbb500472494011c2930047092c0ab40159f4a0056619801580ce005679680159882005661b801580f2005640e80159db20056715801580e200560ac801598760056031801598a600566618015813e005661880158cbe00562c6801598960056390801598a2005632580158052005662480159d46005661c8015831a00560cd8015812e0056081801594ba005614d801582aa00560408015828e0056037801584b600560398015818e005608680159d62005609f801582be005609380159e7a00560078015815e005609e80158046005610280158016005601580158126005686f8015a1ea005687f801581ca00562bd80158452005608e801584a200560538015836e005681480159e8e005600a802583ce009658e8025962600960798025988e00967fd80258266009605a8025861600960b880259d9600960888025811200961158025824a00960f580258262009607d80259e720096051802583b2009674a80258402009675680258166009676380258242009608f80258192015a011c0fd1edd005603180158206005661980159882005661b801580f2005640e801598a60056661801580ce005661d8015813e005661880158cbe00562c6801598960056390801598a2005652e80158c96005614d801582aa00560578015987200560148015989200560378015827a00560408015828e005612d8015808600560ac8015812e00560398015822e00560128015831a00560cd8015805a005666580158af600564648015843a0056132801585020056138801582c600565d980158316005609c8015859a00560f98015987e005606f8015810e005648e8015817a005600a802385f2008e019802280f330cc03ccc5300f301c403cc58d00f3312c03ccc4100f31c8403cc06300f3040c03cc57b00f3330c03cc06700f330ec03ccc3700f3232403cc0af00f302ec03cc28900f3072c03cc0dd00f3310403ccc4b00f31c8403ccfa500f3232403cce2b00f3437c03cd0f500f343fc03cc0e500f308a403cc11d00f30a2403cc91d00f3019c03ccc3b00f3072c03cc92500f330f403ccf4700f301e4041cc310107332c041c0af010700b4041cc510107312c041cc310107314c041cc3b0107064c041c27301072c4c041c083010b054c042c12f010b145c1524083852604ba03ccc5100f3312c03cca5d00f3019c03cc0af00f301e4041c17701070a4c041c2d10107054c041cc47010730140474079987e01e6087807983d601e607d8079814601e6036807980ce01e67968079801e01e67b7807983ea01e6005807998a201e6625807994ba01e61438079a13601e661d8079805a01e60cc8079830a01e60d18079838e01e60458079987201e676b80799d4601e61288079988e01e67fd80799d6201e60538079827e01e60af8079824e01e679e807983ce01e60798079816a01e60888079846201e60478079952601e654f8079953201e6602807982a601e61408079852601e60418079962601e60a68079810a01e60718079823601e615c80799bea01e603c80e19bba03865d580e18bb6038606180e18472038680480e181c204667f08ff0811f09ec047c1b5011f0554080407198a601c6038808f8b1a312a038cc5100e330dc038cb1700e33104038c82900e330cc038c06700e330ec038c06300e3040c038c8c900e302bc038c72100e32974038c28900e30874038c1cb0519018e62a80638af6314a022c071011d00566298015885200560378015812e005609e801582c6005600a804580c6011602281188213067c0ba41038b22314a01cc0391875027e61c809f82b2027e153809e81ab03ec05140bf8396315205dc13b01770c0414440a98a9e0b0204bc1e1187102060408142811f025c04740a59c56029204cc0650131023e054808f8176023e05f817a80cf019c047cc41011f163c629406780ce023e437808f8206023e628808f8cba023e618808f811e035662480d599be035648280d598a6035621480d59856035661c80d581ee035662380d585a230da033c06701ab163c6294067811e019e6248067815e019e32e80678cae019e66f80678206019e0a0806798aa019e62880679882019e60d806798a6019e21480679862019e03380d5897a035608080d5988e035606a8109831e04260dc81098376042610f8109987e0426084814b8416052e61b814b859a052e0b282d08213314408441418af6314a084cc3702131d340f840d5829e035639080d581aa063a081c58718a504060c88c48800b376c002c0051bb9) (q (ReplayFast.packedGroup 6 0x244015caa300572a4c015cba300570594015cbb500573014015cc0100570a1c015c1bb00570474015c24f005700ac032c42900cb3d1c032c1b100cb435c032d0270149014e62980538b0e3142014cc530053163c014c02900a70054029cc3300a72304029c0b500a71c84029c10300a70a24029c12b00a73e94029c05300cb43d4032c01500cb30cc032c06700cb2304032c0b500cb1c84032ca5d00cb080c032c07f00cb30dc032c21300cb178c032cc3100cb17b4032c5db00cb02b4032cffb00cb311c032cea300cb241c032ce2b00cb23ec032c01b00cb314c032c02300cb040c032cdf500cb43fc032c58d00cb330c032c57b00cb023c032c2c300cb426c032cc5500cb0244032cc0700cb3014032ca9300cb0a1c032c92500cb24a4032c11d00cb435c032c28100cb054c032cf4700cb093c032cb1700cb1e3c032cba300cb0594032c87300cb437c032ce8d00cb00ac032c42900cb029c032d0270129014e2c38c528053314c014c58718a1006e629801b8b1e006e00d802982b200a687f802998a600a66648029812200a605d80298b0e00a687a8029823a00a605a8029986600a6628802994ba00a600a8029918200a60338029842600a62c68029a13600a686f8029804600a6081802998aa00a63908029837600a661f802983fe00a67d28029850e00a62b180298ac200a62b28029986e00a67518029815a00a6045802980a600a62f180298f1200a63cd8029988e00a67fd80299db200a661e80299e8e00a661880299d1a00a6013802980ca00a605e802980e600a60388029813e00a60e68029974600a60d8802984a200a67958029859a00a67158029814e00a6014813c803743fc00dcc530037332400dc091003702ec00dc587003743d400dc11d003702d400dcc330037314400dc0150037230400dc0670037084c00dc58d0037437c00dc1030037315400dc721003706ec00dcc3f0037043c00dc1eb0037008c00dc54f00373dbc00dcfa50037158c00dc5610037159400dc12b00370a2400dc0a30037241400dc907003730f400dcf47003738ac00dc0d500373b6400dcc330037314400dca5d003707fc00dc0150037019c00dcc3700373a8c00dc0ad0037178c00dc0890037311c00dcffb003730c400dc1b5003701cc00dc0710037301400dc2510037024c00dc1530037029c00dc01b017f21cc79540bb986e02ee62980bb820602ee61980bb816a02ee39080bb802a02ee46080bb80ce02ee05680bb905202ee62380bb851202ee05d80bf842602fe52e80bf962e02fe2f180bf986202f666480bd98aa02f62b180bd820602f62c680bd8b0e02f604780bd980a0a0205dcc530177161c628403b8bc600ee01d8c3080a72304029c0530177028c05dcc3f01771e6c05dc54901ad022e482808a816b312c05ac58d18a502ce61e80b3810e0072051c24d014502b661980ad94b20b12055c0bf0515028e07c8288813324240b740979196025e6128097962e0872048c2290123040c072408b903a08d2044c5e3011317bc044cc3101130404623408785c2036a041c23f0529004e009808280db01b47584085821a3ac2041c15f024d020609281308013232c004407b84b2312a03cc079188101ce04c8c3880a722bc0854047808e014a038c4bb0211018e08180ba802b0054619404b988e012e7fd804b8562032a00dc00f0037004c00dc15f0037049c00dcf3d0037081400dc00b003701b400dceb100373b2c00dc125003704c400dcf39003707a400dc0f3003702d400dc1110037076400dc201003702cc00dc12100373fcc00dc1f90037402400dc0250037012c00dc1710037031c00dcfed00373a5400dd00500373ab400dd0210037034c00dcec70037400400dc11f003703247f4401598a600562c38015802a314a001d08d0007000c8474015802a006e2bd8c54802b005400dc58d1895005661b801580e200566288015919a00560318015802a006e390801b94ba006e013801b82a6006e2c6801b8426006e039801b9876006e011801b8206006e3cd801b803601ee144807b85a6312203cc715020d01ce2c78c52806722e4019cc33006700cc039c25d00e729440ea407198a601c62c78c4080df4024037c07b1ff5018e031806f98a201be2c38c528003000462b40639866018e6298063986e018e031806f919601be149806f804601be00a806f815601be618806f8bc601be109806f8b1a312a031cc4100c7163c6294057816a0442019c1e30067339c0d4402b9bb600ae6ee802b818a00ae33f809080533dbc014c0130053057c014c12700533cf4014cc3f0053043c014c1eb005303ec014c0a3005301b4014ce9500533acc014cecb00530494014c13100533ce4014c1e9005303cc014c0b500530444014c1d900530804014c0b300530484014cff300534024014c00f00530814014c00b005308c4014c0ad005337d4014c0050185008e62980238b1e008a012c225004b0304012c2b5203d008e61c80238206008e01180259882009640e8c368047008c012c58718a5008e620802398a2008e62980239866008e4668023804a008e2c680239896008e390802394ba008e0118029841e30da011c02300533104014cc3300533144014c8cd005330e4014c0290057314c015c58d0057312c015c72100570a24015c92500570094015c1cb0057) (ReplayFast.packedGroup 6 0x21c000c00f0003024c000c0c700030004001c0dd00070094001c19900071524001cc3100073154001c0910007001c001c26d000730cc001cdf500070474001c003014d00066298001815e00066198001800200862c68c4a8003016c000c067000330f4000cc510003009c000ca5d00030714000c08f0003033c000c25f0003080c000c0d900030794000c1950003044c000c0cd00030164000c05d000307ec000c0210003010c000401d803e0076008801d80de0076483801d99da0076005801d8026007600e802d80ce30da00ecc53003b056400ec293003b145c00ecc51003b30ac00ec029003b30f400ec261003b021c00ec00f003b024c00ecc3d003b314c00ec517003b0a4c00ecc51003b056400ecc37003b2c5c00ec1af003b022c00ec0d9003b0074016c051005b0174016c009005b30c4016c1cf005b14240944029987a00a6130802998a200a606e8029986e00a6016802980ce00a658b8029835e00a60438094803f004400fcc51003f33b400fcc2b003f0c1400fc159003f020c00fc289003f249400f4025842e037200fcc55003f15ec629401398a2004e62980139866004e009801f987a007e00c801f94ba007e2c68c4a8027005c009c30500270564009c10300270a24009c9250027088c62a401199da00464838011860a00460ac801198a6004603280118022004e009801f80ea007e625801f802e007e144801f9866007e52e801f8032007e61e801f924a007e2bc8c548033005c00cc2610033070c00cc12f003330dc00ccc6f02a1005e0338c368027095c009c5951895002e483800b8302002e134800b8016004e628801380ca0722005cc2b001709a4005c181001707dc005c07b00170134005c04f00170124005c30500173e94005c06f00173dbc005c1ff001701cc005ced90017004c005c0ff0017241c005cf2d00173cf4005c2050017002c00bc015002f38a400bcced002f056400bd0ff002f314c00bc099002f315400bc091002f027400bc289002f04ec00bc925002f008c00bc2bd002f0a4400bcc3d002f3d1c00bc237002f079c00bcc37002f3a8c00bc053002f00e400bc01f002f0a4c00bc519002f159c00bc0f3002f021400bd0f5002f02bc00bc037002f00fc00bc22f002f015c00bcecb002f047400bc0cf002f423400bc047002f00bc00bc069002f020400bc041002f3ce400bc1d9002f080400bc0ed002f3fcc00bc029002f07e400bc025002f005c00cc1dd00332c7400ccb1700332c4c00ccc470033437c00cc0a100330ac400cc0a700333fb400cc019007b02dc01ec09b007b035401ece95007b3ab401ecec7007b03ac01ecf35007b05f401ec0ef007b02c401ec04b007b426c01ed09d007b293c01ecabd0119006602080198312006603c8c32802f30dc00bc13b002f06b400bc275002f051400bcc31002f068400bc0170033006401ec1cf007b00f40b4409d80ce30da04cc54901330aac04cc1bd01330bbc04cc1c10133020c61e408b8526022a04acc3f012b30f404ac261012b003c059407d986a01f6625807d8e3601f603e829a811f090c047c0f9019d002661b8009999a0022045c04101cd01ee745807b808e3a3202fc05f188101b6036807a8013002461b405f80ee017a041c8b70021019e4658010808b195c022c067186901060418041852e312a01acc51006b2ed4020401f9876007e61f801f826a007e049801f84d2007e01c801f81a2007e148801f806a007a019cc33006700cc022c09d008b291c0224033806630ca044c0190113005c0b340079866001e03b800680ff30cc03fc8cf036501ee03b809880df23fc037c8fb00dd01ae035807b8b1a314a035c06b00f7040c03dc06d00f701cc03dcc4b00f71c8403dc12b00f7163c629407994ba01e653180798492312a03bc8cd002101c608180718b1e01c62bd80aa80db207461b406b91860042020cc51008322ec020401198a600462c38c50800b241c008400394ba000e52a80039896000e84e8003800a000a02fc91d00f1015661c8055988e0156038805598960156116805582fe01560358055920e015647f8055989201560bb8055987e015603d80558032015609b8055828e015623b805580aa142a022c6490541001e531805e8007000c003400f815230fa003c0f5000f0354003c06d000f3b2c003c081000f3ce4003c1d9000f0804003c0ed000f3a54003cead000f3b1c003c0eb000f3cd4003c17d000f03bc003c0b1000f3fbc003c013000f3cf4003c1e7000f03cc003c057000f003c003c205000f002c003cff3000f07e4003c029000f0094003c04b000f001c022c115008901d62c48c5280e72424039c90500df005461a40658a1e314a030c02b03c9014e2878c52808f058461b402b80c200ae023809280533fcc03740238276008e4928023923a008e1048c3c8037314c00dc58f0037005400dcc330037230400dc0b50037019c00dc0530037084c00dc7210037297400dc203003701d400dc029003701dc00dcfa50037006c011cc530047008c015c103005737d4015d0ff005730dc015cea3005702b4015c08b005720a4015c81900571e24015c79b005704b4015cc4700573fec015d0df00573a34015cc3100571634015c5870057330c015c57b0057027c015c08f00570b0c015d09b005743d4015c02700570a04015cc550057))) (q (ReplayFast.packedGroup 5 0x311c005c58f00171c54005c907001709e4005c067001705bc005c00300170114005c5e300171e4c005c03b001730c4005c58d0017312c005ca5d00170154005c199001702e4005c07d00170554005ca8901ed00060378001987e00060048001920e00060008c3a801330d4003c0070013310400d40078b1e314a001c06d1881000662980018002000e2c78c408003314c000c06f0003000c000c29300030034000c0650003145c000c01500033144000cc35000333b4000c00700033094000c001001309fc004c199001330dc004cc310013019c004c82900132c5c004c275001300a4004c1ad00132244004c03500130a3c004c57f18a90006001800180ca00066288001800e0006612800198a600060068001802a000661a800199da0006037800180e6000628b8001852600060008009986e002604b8009962e002625f8009808200261198009845a002609b800983fa0026004800b806a0b5a004cc5100133094004c067001306bc004c829001330f4004c02900130984004c087001302cc004c0d900130174004c05100130024005cc310017073c044400798a6001e003800b8b1a312a003cc53000f000c003c00d000f0054003cc35000f33b4003c065000f3144003c293000f0004003c073000f30a4003c007001715ec005cc55001730dc005c00b001f048c619400b8a2e002e25f800b826e002e149800b80ca002e005800f988e003e23b800f8466003e006800f98a2003e61e800f84c2003e06e800f801e004652e8c32801f02bc007cc3d001f0984007c067001f07dc007c065001f3144007cc29001f12fc007c00d001f0054007cc35001f145c007c21d001f097c007c50b001f00ac007c063001f1e6c12e400b98a2002e614800b81d230da003cc53000f30dc003c067000f0664003cc31000f0194003cc51000f0034003c015000f30d4003cc33000f2974129400398a6000e00180078b0e3142001cc530007161c001c00b0007000c003ca5d1865000e61b80038016000e0018007920e001e6768007800e003e61e8018800f040c003c007001f088c007cc55001f0524007cc53001f005c007c925001f00c4007c58f001f0a24007c79b0065002e62580078b1a314a001cc35003500060008003986a006a000c30500033e94000c159000301cc000ced9000301bc000cf6f000343fc000cc53000307fc000c907000333b4000cf2d00030054000ce290003002c000c01100033144000d0f50003004c000c2930003145c000c519000330ac000c01f000330f4000cf4700030984000c01d0003437c000c25100030954000c245000330dc000cea30003019c000c2890003) (q (ReplayFast.packedGroup 4 0x3102000c103000330cc000c0010007001c629400198a600062c7800180120006007800198a20006629800180ee00060028001987600060068001843a000661b8001812e000612f80018a2e000615180018002000e00580038e2a000e00180118516004661c80118276004625f8011820a0046285801180e200462b0801198aa0046011801180be00461038060801b314c006c58f001b0024006c077001b0004006c003001b05bc006cc39001b0844006c009001b30dc006c005001b30ec006c00f001b314c006c077001b1c54006c253001b0974006cc31001b1e6c006c2a7001b00340d3400f8b0e314a000c0730003000461c400d80120036002800d80ee003638a800d8b1e0036001800d98720036000800d8526003661d800d80e20722002cc53000b0024002cc37000b0114002c907000b01dc002c715000b163c002c57b000b161c002c58d000b001c002c16f000b3154002cc4b000b0014006c027001b1e6c12e40078b0e001e2c68007853e3142002c009000b01dc002c907000b002c002c005000d002e004800b82b2002e182816e800f001c005c06b1871001e003800b8b0e3142003c009000f019c003c715000f0a4c003c045000f2e8c003c00b000f001c006c25d001b2974006c58d1895002e022807e800f001c005c0090017) (ReplayFast.packedGroup 0 0x18a6000600080038b1e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000000000000000000200020000000000001100010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000000000000000000200020000000000001100010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000000000000000000200020000000000001100010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 56, 60, 113, 129, 252] 0x1000000000000000000000000000000200020000000000001100010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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

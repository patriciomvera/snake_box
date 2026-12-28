import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e460881)) (.fork (leaf 0x16625c49883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x12c8a8)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xbcd722e2)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x124e42274)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x20238440861)) (.fork (leaf 0x16a2a4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x133836)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xdb5af24a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13e675282)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62744d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xcbd9031e)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x133e604be)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c6b8c7)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x115623444)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe5dc4250)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x14585a)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14c868))) (.fork (.fork (leaf 0x109147) (leaf 0xfb5ef25c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc4581300)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12c651278)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xe05b9370)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x144e82502)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e27c4d897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x105e04406)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x123816)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x140850)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x11a804)) (leaf 0x3542e8570ac1562884502a)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x138840)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12a824)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x15369f28e)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x5a034)) (.fork (leaf 0x16a2744a815) (leaf 0x14b866))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf75e725a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x128649276)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2d452825) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x10de14426)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdd5b3364)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x141e7c284)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x150870))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1035ff260)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x122814)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x136e6627e)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3ac738e3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x118e2a26c)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe7dc838e)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1468dc)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14620c11803)) (.fork (leaf 0x1722844c889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12f8ae)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xc7d8830e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1622bc568ab)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11361f26a)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1448d8)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227448821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10960b264)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13b66f4dc)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1398c2)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12b826)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x157ea8290)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x87)) (.fork (leaf 0x16a2744c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf55e3258)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11d88a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x126645274)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdc5b1360)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1428d4)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62744d81b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xcdd94242)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11762726c)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe6dc638a)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x14ce92522)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xa212422809) (leaf 0xfc5f13e0)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc658523e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13d84a)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3945a8a5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x111e1c268)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12789e)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x145e84506)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x10760740c)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd55a3246)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13a66d4d8)) (leaf 0x1da3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb5d64234)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ee36270)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xeddd4254)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1488e0)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x6a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf95eb25a)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc2d7e23c)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12a64d276)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3545a895)) (.fork (leaf 0x1131a5) (leaf 0x2b3))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1348b8)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdf5b736c)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x142e7e284)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xda19416825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x131832)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x137e6827e)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xb1d5c2b6)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xd219422825) (leaf 0x11ae2e26e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe9dcc252)) (leaf 0x10e1c5)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x150e9a28c)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xff5f725e)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xc9d8c240)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x132e5e27c)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114621440)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe45c124e)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14968b288)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xea1942a845)) (.fork (leaf 0x15629c51883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10a60d264)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd8daa248)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1418d2)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x122e3e272)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xf15db256)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x15a6ad292)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 14 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x85)) (.fork (leaf 0x1a62cc49883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xf45e1258)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x125643484)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x10c611266)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xdbdb035e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x13f677282)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1308b0)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x121892)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x1346614c0)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3ac668cb)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1368bc)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe65c5388)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14c69128a)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2402803004003004)) (.fork (leaf 0x110197) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb212423809) (leaf 0xfbdf025c)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f80e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12d653278)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe0dba372)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x145683504)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x152874))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x106e06262)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd45a1246)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x139e6c280)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb4d62234)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11de34270)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xecdd2254)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x1546a128e)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x5d03a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf85e925a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11e80c)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12964b276)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10e615428)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdedb624c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x104a07) (leaf 0x14267d284)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1422741081d)) (.fork (leaf 0x1422744d81d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x103e00260)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd0d9a244)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13766727e)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1378be)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1298a2)) (leaf 0x3883906a0cc19031442044)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x14fe9828c)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x12222408809)) (.fork (leaf 0x1b22e44c889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfedf625e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x120810)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3ac578ab)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x113e2043e)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe3dc024e)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0x19226444809) (leaf 0x148e8a288)) (leaf 0x2023c4768e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e821) (leaf 0x154878))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x109e0c264)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13be704de)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x121e3c272)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf05d9256)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1498e2)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 39 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12d82a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbfd782ee)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x13b846)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x14167b284)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x102dfe260)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xced96242)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c728e3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x117e2826c)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe75c738c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14d693524)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd214424809) (leaf 0xfcdf23e2)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc758723e)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x12f65727a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1de39c578a7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13583a)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe2dbe24e)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x13224444809) (leaf 0x146685508)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e891) (leaf 0x153876))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1328b4)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd5da4346)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13ae6e4da)) (leaf 0x1de3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11fe38270)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xee5d53a8)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x156ea6290)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x72064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12e8ac)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc357f2fc)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x13c8c8)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2b7))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x110619268)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdfdb836e)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x143856)) (leaf 0x10e1ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2844f89b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde14427847) (leaf 0x105603262)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13866927e)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11be3026e)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xeadce252)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1478de)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 42 0 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xffdf825e)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xcad8e240)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x13365f4bc)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c678c7)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x114e22442)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x128820)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x149e8c288)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1662ac51883) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10ae0e264)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd9dac248)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13de74282)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbbd702de)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13a844)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xf25dd256)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x13625449883) (leaf 0x15b6af292)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x5)) (.fork (leaf 0x16626c49883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf3de0258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbd5732e4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x125643274)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdbdb024a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x10c177) (leaf 0x13ee76282)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x130830)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x121812)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x13466127c)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c668cb)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13683c)) (leaf 0x1be36c6589b))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe65c5250)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14be9028a)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x610a212422843084)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa212423809) (leaf 0xfb5ef3dc)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4d82302)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12ce52278)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x110e1a432)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x145683286)) (leaf 0x1fe3bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x106605262)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x123896)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1408d0)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb4561234)) (leaf 0x10d1ab)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1388c0)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12a8a4)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x153ea028e)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x5b036)) (.fork (leaf 0x16e27c4c897) (leaf 0x160eba296))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf7de825a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc157b2f4)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x128e4a276)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x10e615266)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12681c)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x141e7c4f6)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744d88d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1035ff3fc)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x122894)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x136e664ca)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc738e3)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13783e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x129822)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x14f69728c)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18620c21803)) (.fork (leaf 0x1b22844c889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xfe5f525e)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3ac568ab)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x113e2026a)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe35bf37c)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0x15226444809) (leaf 0x148689288)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x20230440841)) (.fork (leaf 0x1822844e821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10960b414)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x124898)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13be70280)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb8569236)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12163b272)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12b8a6)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x16228448889) (leaf 0x149862)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x4f01e)) (.fork (leaf 0x1aa2744c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xca13422843) (leaf 0xf5de4258)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x126e46274)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10d613266)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xdcdb224a)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x140e7a284)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1025fd3f8)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xce595242)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x13f84e)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b8d3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11762744c)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe75c7250)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14d69328a)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb214424809) (leaf 0xfcdf225c)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xc6d8623e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13d8ca)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x17e2dc578a7)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x111e1c436)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x146685286)) (leaf 0x1fe3bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1422744c821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x132834)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13ae6e280)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb6565234)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11f637270)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xee5d5254)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1566a5290)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x6d05a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12e82c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc357f23c)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13c848)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b5))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10fe18268)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdfdb824c)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x142e7e4fa)) (leaf 0x3d83f0780ed1c83305606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4d897) (leaf 0x1518f2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1318b2)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xd1d9c336)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x137e684ce)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xb255d2b8)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11b62f26e)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xea5cd252)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x14785e)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 7 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19222424809)) (.fork (leaf 0x17627c4e89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xff5f73ec)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xca58d240)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13365f27c)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3946a8c5)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x114e2226a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe45c1380)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14968b514)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xa213c2684b)) (.fork (leaf 0x16629c51883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10a60d418)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd95ab248)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13d673282)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xba56d236)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12363f272)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf1ddc256)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x15aeae292)) (leaf 0x2023f47a8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 6 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf4de2258)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x125e44274)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10ce12266)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdc5b124a)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x142854)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d81b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xcd593242)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x134e6227c)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a8d3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x116e2626c)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe6dc6250)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x14ce9228a)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 8 3 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x640a813024043084)) (.fork (leaf 0x13225c4a889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd212423809) (leaf 0xfbdf03de)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11f88e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12de54278)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12781e)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x145e84286)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1622b41882d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x107607262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd4da2246)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13a66d280)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb5563234)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11e635270)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xed5d3254)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x148860)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x6704e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf8dea25a)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11e88c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x129e4c276)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x10e1a5) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x134838)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdf5b724c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14267d4f8)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2744d81d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x103e003fe)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1376674cc)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb155b2b4)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11a62d26e)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe95cb252)) (leaf 0x388390660c818a30842044)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x15069928c)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 16 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d893) (leaf 0x168eca592))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xfedf63ea)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x120890)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x13e8cc)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1722dc5a8b3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11462126a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe3dc037e)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x148e8a512)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xda19426845)) (.fork (leaf 0x15629451883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x109e0c416)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd85a9248)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x141852)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xb956b236)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12263d272)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf0dda256)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x159eac292)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 4 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x5702e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12d8aa)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc05792f0)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b8c6)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2b452825) (leaf 0x15787e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14167b4f4)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcf597242)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x13666527e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11862926c)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe7dc8250)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x14685c)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12f82e)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc758730c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ee39c5b8a7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1358ba)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe2dbe37a)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x15224444809) (leaf 0x144858)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e891) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x108e0a264)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13b66f280)) (leaf 0x1de3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x11b806)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x139842)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xeedd63aa)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x16224446889) (leaf 0x1576a7290)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x79072)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xfadee25c)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc3d802fe)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12be50278)) (leaf 0x1ea3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x110619430)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xe05b924c)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x2022043c861) (leaf 0x144e82286)) (leaf 0x1161ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x620bc1682b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x105e04262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd2d9e33a)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1386694d0)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xb355f2bc)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11c63126e)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xeb5cf252)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x152e9e28e)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 4 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d81b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xcb58f240)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133e6027c)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de39c678c7)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11562326a)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1288a0)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xea1cc2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10ae0e41a)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x12581a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13de744e6)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xbc5712e0)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13a8c4)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x12c828)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x14a864)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 40 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb9443c82e683732a5c0dc8a988763205c31f88c30c79072e0e5881483bf077c40c41c7838e20521d7c81b0cde1b8436343ad8cf2081a1d5c60f0eed09de13b8816871708f41c5407380e6108440941d1902a07bc0e843a983a2205211bc2370466081211cc23b04710e9e113853f090611fa1d2c81f0a7e0e8e3e687bc8743089c24184cd08fd0e7e2f4869a873b074443781ca87371a8c46086a08733058c407438f8c8222fc32243898e1e1c441034387903e14fc45c82070e1e1f021c2c64d0c9608821c1c8150726066c09681c687031b7c371882a86ff0dfc3fa881286eb1aac1ba43778fc2178c3af874283bf077c34483758d5e088211cc23904090db603881ac86d7203c28688ad0a0d0d9e32d865f040d0d86321881683bf206434281df0d110d66146828b04090d5e13d8281043d0d4664b8ca6852b0a5457d434d852a2be21a4c29515ed0d0e14a8af486830a5457942438486282a19fc24314110cf61218a068677090c50243398486280a12ac25513f90cce12a89fa865709544fc432184aa27da18fc25513e9096612c89de863b09644ee431584b2276a189c25913b10c4612c89d6861b002c4e7430984ea25ea17fc27512f10bf613a897685db09d44ba42db81c62562134c26912910b5e134894684d709ac49d429184d624e212dc92b0522096c48e42d585222462162c8050bad0b0e40285d4857f201424940f1900603c210cc2190ba6207215dc7e5057317ac3a042b1893a142a154c0c510150a6e58685ed161d0a56577800115e109e60af880e803b202c060801d018d09b63d387a5101e012440b42678e261c54103426592a2254c12ec411102109664e9822713a909564f889f301ff12a440780ff0956204a127c9e110b6278a08eca0d141e0472121c9ff0456280204ec447013a205205fc9bf137a21544c940b7934e02dc4d4400b801626e44d389a901ca002c12f8275137202fc4b5897b1316002c13a80e3137202fc4dd899f1342264c4c38979052a25a2072c85312fd02fe4d489a712c2212c4b1400b853602fc13a897d04be25bc136895f04d2253c072824f04aa096412e82430016329465188de8017002c4764243848623ea12ec2651209096612e891284ab0964491424f849e24ca072c267128102fe13a825f01c609a4135898f132225fc4bd896b12da25844b1895b129224ec05f825b04aa246c48e89171216039448440bf9256249449380bf04f10a6e13a825f01c6268c4d289930526262c4bd896d052b25644a8884712a50a4e4c9884f12fd0a46148890704462422148c255121509e622f880a84eb25c4114897284bf038c136895c81c709d413c825f04b60954496892f124e246c48e89171216038c484427984d624f213ac269129509b6136826b04ce24fa136c269129909ae49a8003126d09a64a182251289099e127825f1261093e12c824f1241096612e825912210976132825d1205099613282671946328446e4267801623aa132c24311f1097e127825b123d093e12c824f121d096612e82591201097612e825f1942327c46d425f801623a212ec24311ed096e12782551219093e12c824f11fd096612c825b193e327446c425b8016239a12cc24311e9095612788fd04aa096464d8c9911a9096600588e284ab090c478424f849e095464e8c9b11ad095600588e4849f23cc121c80711dd002e40188e080130024446800a84830024445800a847b0024444800a845f0024443800a845b0024440800a800f0024439800a800b001441d80068457001441c80068453001441b80068007001441a8006800300044198002844f00044188002844b00044178002844700044168002844320244028826843f201c4018824840f20144048822840b200c40388208403002c400800883ff1fec00541fd8f6a002a0fdc6f5001507e6300800683eb17fc00341eb8bfa001a0f1c5fb000d077e2fc800683bb17dc00341d78bea001a0e2c5f3000d070e2f88006836f17bc00341b58b76000a0d3c5b7001506862da800a830b12f400341838976001a0c0c4b9000d05fe25b800682fb12cc003417b895e001a0bcc47d000505de23d8002828711e4001413788ee000a095c431000d04a62168006821b10a4003410b8806000a084c3f5000d041e1f98006820b0fc4003410387da001a080c3eb000d03e61f4800681ef0f9c00340f3877e000a074c3bd000503961dd800281c70ee400140cf800e0edc00240bd800e0ed400240bb800e0ecc00240b9800e0ec400240b1800e0ebc00240af800e0eb400240ad80060eac00040ab80060ea400040a780060e9c00040a580060e9400040a380060e8c00040a180060e84000409f80120e7c005408987360022043c399001102161c4800881070e1400440818676002203fc339001101f6162800880f708bc00240798452001203bc227000901d6111800480c707f4004406183f6002202fc10b0009016e084800480b3041c0024057820a001202ac1030009014e080800480a302240024047810e001201dc085000900de0408004805b01fc002402980fa0012012c07b0009008e03c80048043016c002401f80b2001200ec0510009006e0028023000d00660028021000d005e002801f000d0056002801d000d004e0028019000d004600080150005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x894045807100c90ec61d88816833f064c0cf45099036228c36343659022156c44c855886bf207c1b2886f06bd031606280c885cf0b9c40e43a78e220e9a1b1c363103d0d6e1ad881e8a0f0d9440f45058ae2204a281c56d102514062ab881089ff155440844f78ab6204227ac56f102513ce2b58812800f001c2dc44f18a12203a277c50b101d0a5e14b881889db00042df44e78e56207226fc0050c050e5e31e8816848309041cb44d98d162062269c6871031080e000820289a31a2440c43f980060fe21c7c38f102d133e3238816899b190440b42e18d8e206a163c2e11039039e11380e685330a6440c429d853a2062116c22d058d130611584c08997089403244c78446009a118c00504610ba6174881c85bf0b7c40e42e585ca2072171c2e3103905860b0880e80bb000c02e447f844e11fa0d7c1af102506c60d88812836706cc409427184e2205a262c72d1039130e397881c897f1cc440e44bd84821ff2137c26f102d002600487fe89771eec40f44b98aa6204225bc727103912b63e0881e873b1efc40f435d8f7a207a061c0c310150306060880a862b0d7440f41cd839a20520e7c1cf10290bf61ce881484d7089c2a0819308fe12844094091862a02444e380bf137a26fc4e48469101626a44d6899704d602744bf40e592fe113c40d4091895a0bf44d489a701ca0bf44d384ad012209ac4cc898105da117c13282d7052211dc16a8915107e245a072c993132e03941354091812225fa203cbaf080e2ec225ac80f01f605b40b4436b9486145c52240c7818e202a158c80f0a1e0ac20bdc80f06d605ec2898220803f007c10f44b38f4e12c63bd88c50ee511de23b892885fb0bf44d8437386e631aa257c37318d112b617e89b284cb09944aa445f88be2592255c1750a46203a254c7a10ef50086019802104951266282880e892b311c3d48c4885072d841418b6289272a5c2bf8a98891f2ebc3588bb080f3092403c824a890714840c4822108fb001410f447b95aa07b45694479954a2a9c54b8a99151621c4541445b96c2193c5b144518ad2204a20cc251107a09321f1c04b07c6202a0b3c167101d0c363e387c510550bfe35686a910550b6e40e821506e20b820fbc33102260c3a0f8c4cd09a6081a0f6c1ed03e207dc2d2880e83e3169c40541ed902a07b40f888130b5e202a149c81503b20ff20e4c81503b2072413ac19d0336081212fc80f094e106212cc2a70d62206212ac81d05920c5c170424f89b6135410342439022156c454855681c712142a940b79026127c2bc856c816b199433082068017093c23c824304aa09a44f7825905fe0b6c00580e304be09d44e789bd13a225fc14980b5137e11444a940b592b225b405b897f137e26f44b08963016a116c40540b792f625a44bc898d133e02dc4da42db85b6261c18680bf13350bfe18680bf05fe267c4db800b13a111e608e8a18849f28b45158479049e287223cc26913d60ccc19f831d823a285a134c31d08f20bf44db826905fe268223cc9cd05fa26c44d389a9139626fc42b89bc85fb09a44ce899b052609ae12d898284d3096c16d898884b70bf423c847b04d209ac23b825a88f709944ab447988be259a23bc47908ee202c49283e3124d11e640b847908ee202c49383e1124911e64078927009e249223bc9250096249a23acae1000e2b8a239cb1b000a2c72237c81b1652188c595446590362f743738bda877b30f41948c3e86e70dcc633804d18c90dce40e83bd18ce0dcc63243bd877a207a231cc8704823222184cc8f0012324217fc2db131a0c2422f825f12d50b6e17f846304ca0b6a231c45f12d10476506811d102a137c50741ad835a204a230c80f02e200f41cc445f92c201cc4b14163937a26fc238846b0441057e5ad8b6f16e22d845b18b5510fa2d2a02ac80f02be01540b1445d8442111e114821e8873156440842ef98420bbc611443781fe01cc2b381ac886b207439688bb0e5d10ce341881888631544408417b901e10640bd8506885f0a24142821e885b2a5c54c8587102110ae3ba88b50ef90dce1b9804d103910a63808703040d109e333881a809b1f74408404b809a012c407409581260254102442590321a2445d868a88471a1440c44218e52207220fcc210eae308a0fdc6bf0d8208820d3c1a703f620aa20cc503101d0f9640a81ef02220e72026c04d07ca205a209ca9703822a62208c47308ea20aa1d6c67b07591036220881a877b319463383bd0f9e2062203c6bd0d6e08820b2c85d02c910163858709040d09ce13988168807292452f40c98192202a200c68d10310ec62f587af07610ffe352889d0d450ff60e4881487f70bd441440cb901607bc06543f789461d021fac7e507121d12117cc51045e314a1f9c86b03910fc640a81e7076d0fbe6108c230ec61d9411043ed8196202a1f5c5a90b5a0aa2062c80b109203121f4c4c90ef101ce039841f10150f9e5c28b9887b32f9c1168be8877f31c41df43d1901607bc06243cd90fe0d8a1e3c57310250f0e164835c87770eec63d43bf877631e21d3c4c309460e9a0cfc813033e0efc40843c18fce127c3a043bf8af215ca1dcc7ef07710ef6632837918cd0eee63a823d18ed0ee62538568876b19dc1da43b7902a064c0e343b58cea081a0b4c169101d04ae095817f04410ece44f845885cf)) (q (ReplayFast.packedGroup 6 0x20442bc848b0871191e2f5874c8c8b1e54192881c87bf205c3d683df072d190e40a859b039604420bfc4b902fe140215bc2b70db62062084c02f098d0416084810508b1075e0eb87408c8320540ec811b03950f561eb83d5101e07ae0f7880a82531a6c0f586a502520882148cc2b1822305212dc36b14620d0205fc25b017e0a4231fcb6b0c7b2cfc5aa4639948605d452245ff8bfe205a0c2c80f093a1d240c284ee882b1abc20a86a08afb301460a425f8afa203a080c80f04be129c080463794861484522449b94da29d20c1c80f1026126c2778183078d07ee4078813093614140c184ee83232ebc0fd8bb0831f063c0c882048c5f290c28e8a448afb129c3d3825f0203040427745778aee15f22ecc8130af21762315c80b03de03022bec57d105518765d38bb88c232bf410b8afe843b20540f78125038d080e10e820283d7205c2ef86a503d6133a1dbc1e9076d18162ef84ce8c0707c43ba436186c2205a300c41b08a117fe2f587a5099d096612c821e8be720540ec83e4833f064c40985f3113a067a2f2c5e50b8e1c0427645fd8af608822fdc1e91015133653a8a8a86c3133445e881707ae1eb41b044cd902e0f5c3d684cc87630f7c1d845f98af6105c27a45f7800209d22fac815038e21840e645f39026126c2bc8504833f064c0cf88128be320642e887db084517be26e8292833f126c0cf45e19026129c20e87ef08a1176e07f8740809b1f7c0268818842f086410b8818835f06bc42e81b08bb3127c28245d78f021df22e0c3710b8105560a7885902a9175611083850bc2133a2e9c48b09fd173637d86fd040d143637d850c8b971d4c3aa822082cb203c0b283988b8301341ae450d8b9214322dfc4970f3d054e07681528b7b083410145bb8416081407582cf032e16e607e80e68b6f05b40b8821e86f308541918248809b01341bc881c8b6b207c3e486ff06b916ce2f284ec8b631b4415b88188a9b300c60b45499806304a1a1cbf717a60d0a2a0cbb317850c861908ba48a672e345d24531971a2e7a296cb6716f914ae14d8b508a532cec5a8447596762d5a237c47508dd149e54e8ab28a4b2a7455c452384462a1a28bca71150d11ee5388a8c823b047452f4027804e28ea239ca21147511760138a348683288451a4339864214cc5d04321864214c45c74321863e14b45bf431f85ae11ec5b442d7853611cc5a9429b85360b5c190834116090a6e14d8b3c85af0c7c16b852b15950c7e144852915690a261128527153d089611185251511088e111852314e5088e08e851714c1047604983391495024e013831f146d009e188811d1445003e007800d0446011411b802680cb0894049806903220192142c2890ca6195c142845c890714740c38482892f1bcc2ed44638fee17621dec7f7092d0e563fb879c831b0e540c6425b84b61532148c25b135a0a4423189c48623096c18883bd135d0dce2a08372845f08bc2a445af8a8215222d6cc1f185d169e60e8c2e8b4b307c616459f983a30b22c9cbfd181d16465fe8c0c8b1b2f2c1a6458797562efa2b9cbad177915c65d58bbc8adf2e145cd456d96ba2dca2b5cb5f16e515a65af8b748acf0cf45a34295957e0a522adcac10529156654a8aa88aaf2a4c5544555952a2aaa2a9ca6714f915465348a7e8017002c52b454f801629522a6c9ad0621096e2a6825b130915364c08998861331fc184433f98fa0c22199cc7f19050c7663e8c828123024451f42d5812228f2005c09100162902134c2d5144902462a6831d067e0ccc048826913d9153616a8a288a970b54513430999020c221ddcc7307750dce63183728a9331841b944af98be12ba2a3cc5d095d08be61d822e8a8330e41174477986e11da232cc3508ed117e619845e869b2f641a6434997ae0d221eccbd507b211945f043d987b22fb2299cb8b0a632dec296cb6508f72d3c239c29b16710cf6585833c86772c2419d432b960e0caa237cb0306410a6e1a0846f08e62c0414d8b1088e711cc58f446f88de2cb214acad105290c4e567831285db2b34176447595920b5a1a0c52b068211d4563847b15ad11d623a8ae48a572ac4294ca9b0a4f2a14292ca6f0a47297428bca47067328cc18fc11d143d0c464e18290823b118c08e8339063e27944e08310823b0474508446393560ef64c0899484cb245c1324351922a0992184c3510612118c6464309861232521a8c351077a118c64543bd8612324a117c22f189e0ef4622422f845e316223bc477189a0ef46214477845e315a22fc45f18960ef4620445f845e31521a6c34d08ca2f921a6c3d917e10d261a4846517c50d261ec8bee86870d0c2328bde86870f645f5433d867a0d0c14d8b18868711cc593433d88de2cd219dc33b067a0a6c58b433d88e62c9219dc46f16650cae195833b05362c5219dc47316450cae2378b3086430c84195829b16250cae2398b20864311bc5974295852a0c8423d8ade864311d45764313869a0c4c23d8adc862711d457542ed86920bb423d8ada85db11d457442d786860b5c23d8ad885af11d457342d585aa0cf404889e906550b5608e8a1485230a4419d83210626279a148c11d14250996176845f04ca0b5c14882d508ed124624888108a1f1c14242853f08fd0b06378880b05821bbc40b450d800218542f385be8a17205408d82928117) (ReplayFast.packedGroup 6 0x28c44348a2e8ecf308403c8c22866f0cdc3d28816896f207424685d1096e2334210476184260b7a085c10b02f2081a3afc60f0dee1e9c3c3877e8057047c015453d8a7a204234ec17302de20a234dc69b118e1a723aec77d11661dca3adc2750df2039a1f9ca1d08e629345278639145e0d021dbc81507e6072a1c3c3b71029013e1c384ba8097013c025880a8eb3129c3d387408ea309b413c474f8b9e0d42352c3750442178c35246ef96d60a0c0c44603902a0ff442881ce8ab31e2430145558ab2155454b8a99151e2a0c4388a8086bf1be41b8835e8d0311240e34593832607321a6c60f0ddd0ade15b859286570d342c942ed85da0caa16ac2d514a118460488a528b271a042c9433d8d02302a19dc33b0c220cf45a4472f86762d12394c33b16850cde3d38337101d10fe04e843f1015113e04e844f1015166e2cd88108bab175440b45dd88521cba2e1c5dd0b851ba605586e88e27029405086210dad067e0c3819e8c8702ac394448189022042046c65d0e2500ae046802a8bdf110c40d4439887220422c7c58f0c85179630685e489af135c2f745f9815a17e224ac653085e195c24a407985f201e235ac6b510291436330850c8587085c16142c5842e0b12239c46f08e5168e0f685a305f91ce621e881a8e6f07b40f4845188a2204a39ac6210c3e081a399c6590e1a1be440f87cd01931f9425640c39016032442880c284d709ac4084731881a099a38ac07f10510d265e38348874b207c38a83a48e5f081c12784a10a6a1cb2324c649103d16f62de82048c9319743e685390c911cb6242847e8e571d4c2f187448e53029432d85e90dd11c9e3ec84bc8e2f178c12f8220890312042bc84f68e271f34388c5390d151c162fc82068df30b3416782048da3204436884b88bf3029c05185350bf11bd604c809b04091bce214842a8b230adc2c843e1812604742018639145d0ab6156848f1031013e02783e1101d031e40580c710820fb2341cbb507b31a0c5e283d88de3202c02483d0835f06bc40946ef8c461864128827d102d0ab65d782ad1761035e4df89bd01ae11a440546eb8c321b1231dcb4d0c762d2a2e1c5cd0b8613b2374c4290b9213b22a0cb6110fa2d8a1a1c54106851b9e414832d02e60e62302c8170dc2181227ac4f51156140a026c04d10211b7626a87a70e161dea15cc7a505711b6e08b811904091b5e3d3824f0ee51b4645b84308d93204c54084930d8f2a2c550465f985211920afc15f0cbd1b16362881a8893112440d46c591420b822e9c7cd0ba51afe2e988188d7b099c30f84ec8d77104c0dc882887730ee440946b98cda19c41034479954e11e45408a8a8d6b073c42681c6832b064c0ca84ba87f7308461182ef07f51ace54b8583153116360ec814e8497093443a824a80f30bdc10f87630b19008603c8021043d1ac63408c088d47102c11046a180e61a6a346c6e10d351a2e3f487c289cf139c40e46898e9622b43a2466786ae09322d8c31b0b61139e27388a7097d16c601a814c8b1b000c110454b8bd213b229dc04910150aee3d782ba89231be43f287c287c703bc0a840258552009406040ef81de124440e41899696205c5b58b6d08b62cdc29441878a76065440940d3948629140c38189043d034606880d3105101ee03d821e8787207c1b883c2809f013c1f1881689a716c416082e0892b08ac110440190321f3410c435190321004269426986a228c44078a1d0c7209a451c8a4c86e712541b942b7856e16321a1c667056e0d0a22fc49508bd0f6615b83d888df0d442a5429b8c2211ba132c3510c22099414d8b5686571844195428986a209941448ab88677184419d45678c22159a16ac35105a91a1e1a88268804f09941a8802681230d4404842d786a2184413282d68a5709941a886110a55148e1a882650a4508961a8826504490ce6132861106a20ce218fc26506a2184418f8b7c88bb09941a8845c8d0b09941a88289156504761a882650239024e1a8826501250c461a88265062102fe1a88265017d088e1a8826504462a322a9c00b0aa51546005855086430d443088265064116be24a85ae845f12541174477892a11da232c49508c9164e33385928b23199c2c84349856e0d221a6c2b7179a0d32341c66717f11a063338bfa8cfb1b7425e41238896206a090c1210246081233dc12d025e081233bc47914d629d22c1c5850b060882116c27d045a20a233ac1d902360532142cb61050a2d8a2e9c6cf0ba519ae20b869e88d326fc23489bc821b1abc08686a0839b20540f4808f039909fe40a81d902360ea213ec27d04fe20a232fc81705062dba148c49518360a442d6822f08ca13ce1dd8547077e197a228c4f3116e114229dc53b102119a63c786028a9f1e1c3be400b86a2153c0058a2f0c71002e16a800a8ccf2fcc3868bf486a327841a889e113c603ba1a8c81d0922278a132c3510072099215bcbd1056e2f3a32fcc85061119561b58a1c82a705b40a945f3902a023c2f946518fce1c1c3e1464f889a081a0ebc1d70e9109ae1038485049e2044103842904d51936225844d040d1806409880f04be129c300824e8bf3081c20284a5074101162fc881280570114015464b8dfe1f0a015c02b098d192640f87e90739086640c82190ba7103c2114401912e100221cc439112a20442bc85d28873))) (q (q (ReplayFast.packedGroup 6 0x1160ea81e1039d00be40f85c1102a03e40c988131022061c40d802f060e0c0c22087ef00fa077c2cd843f020e072c40781ed0eb2067c02285e9049e1c5a0efc8111026206c220807d0fde103c36c830105f60c0c19b8243089215ec2bc8107101e129c3ac81d7078a17a42fe824f0c0207b4320851508b10616295852c81f3207c40d85c1060603e422485f503da2044221881b060e0c0c19b873908821fbc4058405070e087440784a70eb211442f48417049e061438b40f9903e17041838303102611241c387391015022607c845881070f6c1034061870a0e3a017c81f0c22018421f80891036170440a819310260cdc083880f0106170440a81931026041c4078347084e206c0cd830105f60c14183802f04ea0d6400084410886077c03e824f040e0b1c077879083f71b7c34c85770a05077e221844110221f6c135817f8b921afa044c43f103e170404480608257194c1104089903620540c98813066e041c40780890107205c37085eb0105041e40d86590662205c30c86e10d8902260c9881306020bec1828307005e09d4101881b0fde110422184050eb1020e40b81fb0fde1d643b887b3080900be01784c704c6093203ec5ef08090186308881f0b82205418082fb060a0c1c181843f052617d41fe81ed01120184408859b03b6103c04187f30f8a05fc40d86cf00fa00e41d98459101608741c3880f1026041c17d833700fe0cbc1228829069a0a1c095410784a20a3c40783370cb2077c07c8107094e1262095c3610c0a04aa1b4c547077d020e07788150bea0ff404480610b3605140ed808300fb0924126807d0e29020e408881f06d21f741b1881301061b443ed82e88fe7207c1b482eb01060d8a197c32f04f91f7640f836906f60d8a3e2c04d0fb60b1a308c3030b8220440c3881f060e10fc39c880b043a0e1c40788130a6a14dc2f78207080a1fbc2f487588b83111440d43e18fba1f12072c7dd01ca0f82148c7f3052114b62e0852c84cb1f74072861104c90a2607287dd051115be2e0856e87cf17041f3402781ca009a295c0e50fba14aa291c0e50fba148a112c0e50fba089219cc5c10fba0394308833888bb039422e468581ca1f74342411d81ca1f7408e409381ca024a05fc0e5017d100e3ee840284471f7407282228aa71f742a9400b8fba002c5338a7e864317043ee80e50c220c821ddc7f307750efe3f983be900f17045c048058fba2992401c7dd14c517c62e08b8287bf1b642f843db880a12943a043cb902e1bb41ed8396878b0f2c1e28221080a075a121c24307bd0a3e14783c283bb04141ba822103ba1362283c7ef0dee17ac3a54315903e141c4368314900312743aa87b88bfb15e42fe400f805e003a073c0eb01cd1ffe3f787588a2b03e408384f087bf14041b2804d0a290c7e37683de810b0b1c04282e485af1f742e080e505ae14b43fa831e89e71fcc11784f28ffb2a8c53685168a4b149417647f9806a1fe23fdc87b048d1fe6075832302991fde19182468feb2d2c2a08b4c8fe731b43f88c6e8b832ddc40d867316f115463ee8a650aa111e65488478873b0dc440f804d0b82234c1ce457f8afe06fc40947e389ba0454407412b897204ac28045b981d616e23efc8190cb21b3c26847dd94b2061c52d467790262a0c5478676849700cc140824a8fab1ac460c43e98f1e0fa212ac81d042a0952347c6cf0d1d1f4629487cf8a4e0a6a273c81d042a0dc417441f5903a1d4c27341c3838607d434447c581ca034c06b83e08f832a5c0de8a9883f306fc5358a9914ea1b1a0e9c1e902360764047839303a507160e281f90d1109fe0f4808f04fd05462db80ed02a113b610386b909d91efe39a877286230c44072c97f01ca027440547bd94ee2a2c3da453d836e078c3444187830e14f440a47bb8e522d62219c8190db2103c219461386e20b241e1886d0a0d11a63068613040d0c4618880bf08d226a23bcc7a70dee1de22c4c59b0b12180a3dcc74711821d222f0c8130b521782398c5ef0e611ede5b0842f16c51e561768aa1156d12565b0849516c50e8e40a81e903b20bf41d48811030e0e8a345c6cf0d151bbe23a86ee8e5b129c3a645d38ba62062381c0eb058d1a2e207868e8bab206420785d485db1844176429b8c220a6a189c6110625156e308855a852b184414a42d78c220b5a295c6110a550c7e308831e809f013c40845d590321f34211440d856a20621eac7a50ef90dfe1bf82b886df206c206879484830dbc12041a98cde1a2a0d1c1a9034609e21c7c817071e0f542ea415f96b6057a1d1c81f0cc60e8a315c80b009218aa34dc7030e59126e55284790926126a2c1c583102107ee3f7841b0d35060e4098183113a07ea297ca430a5e291232bcb610cae2d8a3dacaa314d6145a30dc61b0f670f741cb47678e8223343a141b183621ec2351cc2118461d943b34515858e03ba288c6a3103106c628885150701015e40981e90362015c0d647b186ea1a9420b839a80bf017c17446a38d46077a3d4c59b09711d3e40c86ab0e9d00ee01d81b08f3b01bc06347999036183c36585088f2f14fc2a182068f2b110c1334791894a11fa3bfc4a508fd1dbe2fd85f48ca314e432843af903618641d7444d889a206a3b5c33705f61dea308cac50b362b0a048c61101221da451c4091812229423b4ca43148a) (ReplayFast.packedGroup 6 0x3064358833d17fe30041ec87db176a1a3c5d1872517261dec32b84fb10760a6a0c0c81b066e1ee45ce8b37155e287434380910aa220144c9831107e6200c53d8555052a159c517834118b6203c2478739178226a41f08a7708f22aec189872903021fbc54187bd156e0bb459f815f16b617c42b4856f0ae220cc3b1418190222e742478b37155e287434380910aa220144c9831107e6200c53d8555052a159c15c8b4d102e0a0c2b6880f145e0d0439c89a907c229dc23c8abb06261ca45ac8b6f0be215bc2b883370e8217a40eb8bc10e261ee462d8c111862110412786d70ef620342d986c303fa128426f8523040e203c127840f0a6a11fc0c087b1020216ac2ce85650abe0e6c17f85990fb21402291ca830f7a2adc176835d100e2e5c5d38bb906920cac24c881d18021ac41488c19180a16b41ec85af176a0eec5d1833317260c2432b83bf0536151c2328c291842111c083863702c620ba26fc207049e2e7459b8687012215444028a7b0aaa0a542b38b4d102e0a0c2b68a7708f22aec189872916b22dbc2f8856f0ae230c44098a8109e6124c2ee8535156e300423f82ed0b2206041ae87b102c6201c31b8b970a462e9c2938bb905360d2432b86b109bd1a2e3ed868a9077291453586849073206c41886c4906f20540f481930be920d622085dc90671b8430c86c48ec7264c608848f18620d744038b97174e2ee41a4832b0ec630c424c86dd10621df23b1c81d18021ac41488c19180a16b41ec85af176a0eec5d1833317260c2432b83bf0536151c2328c291842041c17b876302c6077c417483188821cd2417ca6b0d091266608841f0e36167c5ff849889bf2e4c26f482d8b321c9a413c43d10152096365860f05c1208e326881a9043206c30785ef0cd611041278405070d0c7e40b8619063d203619483230ed61bdc40e45bf8c3e190a0dbc24f103a0c8c40d80350cd616cc31087350492101436e82b50f7207f440e83230d9e103c3ef84d90fb206dc2df879a8eb31fbc2f487090eb1202640d8443040d0c7e40b85eb063d1ff640987ef083a16a425384508ff309a440147f387e6200a3eecc05067a0a423e8c1d9022e1fe23e4c7a915411f164078a310c720b5a33ec78b0b3219f20fcc403000a07e406947b3937e03744de44498c42187c2ee42e3903a0ba442c82e2809b0134174400f8136003a06fc9bd01be11223d4c49315051e463c386f70ef51de61ee84048d331a6414d44479842308c1f782f905ee111a3b8c7870ef11d6e04c809b0dea03ac3ad473181b6087a128c0330fed06f654b8a99037a0942087c10f032d1c5e0f980c08ca72a0c55087b50ca61aca38ac2f705d11bbe14d8527037f2a5c54c86b3037e06f423e469f8c32181234dc33d18311a662578526813b20540f7809d0be919ae40d87730bde11042024601889e1104221830085cb0b9444182de87c3264c50e8601080600141f04657966e205c5a68283071d04ae5b08b630cae04aa329c637080516d659b86ee836f06dc16243a3902a023c1d14541943a203c51886390b690a4e40a8095052506264038541031119465aa85c089bf137c148463f849e12c20f2c1e50751188e55d83128c2329344014247848e0922302c777119e1dca300c993143a100c072862f02c517ee0f482fc8b8b120c52245c196d6201a2dcc0350b19095e227881a848f095c123454f9542153a2dac341080516ce311881a8aff110440d423184f608c22a7cb55156e0bb459f45378846308a03bc0770b6d14b624f8755091615e4260452b880629da294c197040912be201851688bf117c25783be8a3b1f44296451596822d52281c3d9167e2ed45aa8ba304532dac4038b9083bf290c52280d30452077a279ca7715021b2454587fc89bf30145d18682898f2adc17644a180660a0412644998d623064614846509e511260708828884f1bdc2a7442385ee0be410f4197832e16e21b2c48706c90f7e3e6865087b70e3c29843d38fb21f4c41543c5903a17443c387db08410ece3218206874b14ac141852c871f14a429643878b8a152a074c0e9080906de0f181b70e8d0d8629a8537040d0c1e54b857f15310bee2f182fa860b1f9c0414303894211fa158c06f0d3e1abc03c417b8562203c11083d302f50bee3b18742839f1abc3354107893a1d943dc407d8ec6137a017c02f103a206c08387c9039e110c1b0807c839f206c08386630d9e00bc40e83070606204c21f8445070a073c2da410790361964017881d10361104221842905f6205c30c838710220a1c2ee8107101d0c0640885dd040e203c29a84850f520f9217dc387102200bc40e881b06020bec182830303ee203c22084430bba187c321438786060c1c40d881f087e204c1c2c445087a0e1c4054245945e091440743618a722042071c40f0fb6038a1aecb4d102e2cdc141863e868f1354250869a865f17ac3ff424588ba0912147c37508161092143c5c90b6509ae20783de84a315fc10f42458806195407242438e9e14420f0c5c90845077e28e8521044106a654b8aa081f31fbc15c402f8606170401780f90352206c3678663087e073c398835c839f206c3318815030e17d440883a50a8614e439a88130a1217ea0d4c7cd102103e62e0843f102200bc18383030e0e1ce4046880b070e204a022c045102901f622082670351)) (q (ReplayFast.packedGroup 6 0x207c3f28707095a1f344084087807220540c98739101601fc04e8b37155e287434380910aa220144c9831107e6200c53d8555052a159c0ac8b4d102e0a0c2b6807f065a0cd44218c5b0e7226a440588150072079c5e08c11091e0cdc618838d011a0f942cd81d5173a29ac53a847915760c4c3948b5916de17c42b78571010e2a0c54580c5156e0bb41ae8807172e2e9c5dc83490656055c0ac8817007201fc4218739011a2e742478b37155e287434380910aa220144c9831107e6200c53d8555052a159c5a682830ada20540888a6b14ea11e455d83130e522d645b785f10ade15c440589a9066a0cb41c6833718b60f942cd81d5010e2a0c54580c5156e0bb41ae8807172e2e9c5dc8bc106920cac007840f10363044618841f0fb6167c2d783bb06660c241df854708ca30a460c86b117fe05546188485097205e40bb80cb0ef5055641c82c10c5601c4399819702aa08120abc81d18021ac460c85ad0b5e0eec1998309077e151c2328c291842308c1fd82f705f20af437880250e61055600080e18882110c10340cb89321ee2062c31107e6200c50e87bd1542039435d89bf01c226f2043c159102e1ce45ce880b0222003c20789a91326079c5e0881b091e1104065881d18020c8c2c880870646124c3f78a6b1782206c6088c310c3e188439a8083094a14d424085e30f72058c072847b15422adc176835d100e2e5c5d38bb906921ac460c82910b5a30142d783d907762ed41998ba306122e441df8b870a8e11946148c2107f60bd406240878d8a0b04315802500e21ccc0cb8237040a128400080870dae12d2046c44f1035021e40b8357043e086c13b4039902600e4383808d102101e607982068073207c03f80390be6202c01a881503b22044409841d0fde206c40a81110896113c2d182fd08a2055c25281550c9a1cd4321881c8073123c59b8aaf143a1a1c0488551100a00e4134880314f6155414a856710262a04547849b15760c4c3948993062215042798ab705da2cfc5ad856902be17c42b7881500fe044439c880b03de021c53585171022124c293829b0b6a201c5cb8573146201e4227881a80f3072c0ed8159102e0cd403c415990361b843754087966e2abc50e868701221544402803904d2200c53d8555052a159c4098a81151e126c55d83130e52264c188854109e62adc1768b3f16b615a40af85f10ade01fc40a881b1462207c2478087071a20cc1ae8807172e15cc4088079902a1ce4405881705062d344d4899318b6207c540881317822cdc31c8aaf1822123c618849300f20f942cd81d514d6145c293829b0cae2e4c5d48bb906920cac065881d18021ac460c82910b5a30142d783d907762ed41998321061226fc4de83bf01c2151c1fd865e8197206c220840f0fb61b4424287350bde0eca03cc44f103500e640f881b102a01fc088815b0072076422782fc8073206c01c8441015100e659b8aaf143a1a1c0488551100a264c18883f3100629ec2aa82950ace204c5408a8f09362aec1898729102a207c40d8833102e0a0c2b58b4d16b22dbc2f8856f0e72202c03f8111001e1b3c3ac84a702b2057462d87ef1782123c19b8c310f721c4c5ce8571087e0f942cd881114d620d4207844114ea207412786d709be1cd436483230a6a11fc2408ab701de0f8c176803906ba116440386c3021a0cf43528b8708e20e7416d80cb05be1ccc036807884c3128c287407f9022206c407807f0e0e1c4c3f283370f9a023425687c3030e150c29f87970e6a17a432187410e96206c407849d01fe207440987e5102a209c227883703d20d3c1a98345086e06b415882e2848f093c17e841b0e6d07ee0fd881280ff01fc4078337104106ee2348387040d06de36c878b105906ce35784d880ff01fc40d4181880611ea068c51703be100a03fc07f0e121c2c2208808818b0abc1a640a98bde101203fc81b103e205440780a9094e204c0c984a301fe060401a81d9066e1404047859303d2021c1c682fd0fc620343b985b30c32187c126881700fe09841318823004a0aa41ab80d106f606ec0d940a99036204419b8181006a205405487ef1026140404783a30fc61dcc40685b30c320934124881704c2098c06240a9902a0cdc0c080350572205c1f0808f01520e8c3f18773101a16cc123824d04c2098c06240a9902a06041f0808f101e204c19b87410bd20ae440b8713006a110441a824f036e1b5c40686970b661064123845104c2098c05483ea8a031ce4405433d972e2e9c5dc833c89bf1b7439a877c818b1ce405480c487c31ce4405433d86922e441958ba309322ed460083d90fb9060659b8c5b173a28bc4078aaf1822123c50e8687012220142a883371862264c18883f30682200c53d8555052a159c0c0849d0946129c54186771576206c5e0873910660c4c4d48817169a1ca41f0828316b21ef42b68b6f156e17c4176856f06ba15c44038b97174e2ee41a4832b1072137c34a873f1846167c2d783bb06660c241df854708ca30a460c86b1067a2ffc60083d9176a2e8c5c9865705361404517880f155e28742e7872502c61dec27d883a8a031a2c40844df97821ce44d4881b18b62044247835d100e2e5c5d38bb906920cac2538a83093a264c5578c111862103c3b18c230e96167c2f186930b5e058c1dd833306120efc2a384651852) (q (ReplayFast.packedGroup 6 0x172c2f1874c80db207c13a83c280cf019c03684ca8717111440d41c185e207041c544bb8fc60cdc45a836687b31e943b940158fca005445c84ba86770f6419d8bb689c3113c2c583a884af185c12b443789920a620b5c1f3009205aa135c26b148602443438a1d10ce291208ac80f022a1382192c81d064a1e6a1d7c527103904761d78810809f013c046c11d01190e260518388815702ac21b42ed8cde0bb21f4c2c90e1a1e9c1f444c3898620721b3c367101d137e37d84de84e31e9413844f5887a206a179c11b05e50f36222881483ef08d40fb41b38366206218ac0bd06290e1e32d838686b7207c1e6835a88cf13d4409408b851a022a1d1c8130746141211fc1ed08cd00ae11f802a85bf1f1c33e425b8cf20b7a12cc259175d032612d87f2808b20540c98044802b032440f4013802a004c06940178036005c06945358f42175a294c22b080d01e60a180788a4f108c3b0821e86730ce41a1425997620ab412c4523901e07bc230452188762052181c3030eed146e42f81608a330c6c2dc4511902a09d437a821c811701a404544c3891a1f2c261450f903619c40ac45018f4a18643ae44f3858219bc36243f78e161e9c1fb42998dee0a62128c28104a1137e2e3854a89b7123c5c444b98f5e1d9a1ffc6e107fd0fb635083ec896f2edc1ec44ad8726206c2228814873f1b941cf449b9032198c2e944918e0620721d5c7cb0cde1242089c80f02260cc41b34271902e0cdc136826f10f609c2190c3ab060723443ba42f382221f8c40782998f4e1dea111c535060506b653a86771522126a061c81503b20bca023c825103500b607f84a7035900a63d783208047008c0618047005a0a62011c02300520a62028c8170dc218642f58396806f014401b8298811b0c442378a390c2229dc111808d10210f3e1e7879309f10ebe11283ae82172a0c0854485901601c438b446780e6119c060436782e201040b242c7890a20720abc6d9079e116202cc36702ad014e02c805302a9017e02f82c687130e243bf43f581fe0fd224cc27300ea09ba0fac81d0b9e07d221ac81d0f121bdc21a448b87ce15c2244c22b0ccd10d640e84890eaa10d219fc6fb067d090e3678242839f1fbc0e744858fb620743c984b686db07cc1b644218f121bfc21044698c72184222dc41d06ea178c3f786a6870b1f6c1c2445194ea1b1c26341f7863607da12dc4730c22096c13444378712152a1afc80b019a1e7206eca6b14ea0d7c40840cb937e26f406e80d70196037a219c74b115e1d1a216c6fd094a1d2220cc1870be9102e463843288072dbc14443f38f9e124c4084039805e00e21f5c45b166d054e0ea815287c318c43be43b3903619641d943d1811e19021e3c815033a02642fa43bf94ea1b221ddc817169a0a0c32840098dc61fb42d58008876700bc01c43098efa1ddc26d826685370a6c184418b901e000c290818a81bf037c4df43b1902e1bb41d843af8a4a1ea402741998e5e2d62045c199011501860308816874722741e341b3881606ca1a6c80f094e0404277834d04410e764df841113790e1610385cd07031214210435f88f6023219fc5c90a95075e25381d685230a4419f4321894e0c821aec49d0e8507e62f18766835307e40d4434d8a32146c41542578e02095a1a3c0bf06810cf65b7827686772e74298433580e2132a199c73913510c863f785eb0ecd00fe01f805c863b2ea45dc41f99506204c32981f90f690c5605d80af0a210c4e2fd881285f3171452142f7952e2a64216858107010bce36d82fc85db1fa432542e58916130216fc0a501561af216ac0a50156170a15fc55b06750a5614a833a85630a542b3429b87760cca148c3bb06390a262f8856e850f17c45cb42778be22e52135c2d510090246048880484d3293c40141dd83ba2062131c35f103d095e32d828683f7113c1c241d38326074a0ddc613103d06de370881705821b9429d8272832f186c40b4195814a1ba2087c2cf021d05e629a834682ef09ac40c415f830e16220aec3290ed5046607782be81e303bc078400f8232003a0adc82f0535055e20281ba81531be4054415585ca207209bc4a501f1042e342829a807300e4222881a81970bcc178821e818b14dc610409d95421492046c7c90f7901fe5ce8ba2809f0a241764039902a01fc0888039009e0764046809d102a079c0ec811105fa113c40d409d903e1f9438388150f32095c405819503a10236409808d0c922042046c04f007201fc2f9880b10361b2c3078508809f013c40a807f011a079c01c86d902220cdc21f82fd0b36204440d873902b206dc207860f0882110c40b809d0d8a19ac0dd8843070e1df416086e3026e042c1e8878109721f4c208863108b1013e40f87e50e0e206c2208443009d02a61b883590629023604e8337011a00e204ec57f0151023640d860f070e204c3f786c509621df42f786e30882042c3c587810376020c25281fb1021021e37085fe80730234043881503b201fc01c81e71036044422782fc811b207c3f28707095a1f344084087811a1ce4405881b0d9e205403f803902220cdc04383af102e003c408881b0d9e0ebc40b87070fca1ce4405881502221f343e185430a7e1cd43b986c50bde113c08582c107e218ac000864306a601c4294881c810f021c40d84410151021e0438810811b) (ReplayFast.packedGroup 6 0x17607f805c8bbf111440d437995160de22eec13b075d0a1e2e08286870b20742e8838485db1f2c17645d78b0203fc0b0409d828216aa034c819056a01a404e44f7833212b2155cbaf05562ec21bcc79506f2171213bcb3f04ed0db6295836c892314ac0c04429854e034a1edc3db068509de2d68276870329ac25740b5903a1f6c33280b508520e02167c2cf09210f8e1f184f687c308e4187429d903208541b8829c852f18941f0409d903208541b88296800b26a405f8a6b14ea2a2c408880b000a02742e9c7b3037d0ba640e86f905d1173e38687e306161dca2c5c38f0f820c1c3db44ad85060cf21b6ca8b0b8900ee405881300de00ea129c21504a501761b6881280a31e94028404182e2010402e4475816629b40d643f1967e162a01dc03b018d0fb60cf854087830d0425787cf1696205c1c7833505ad0eb65a0847485770aec256881b075a03dc40a8125089e0fc21d6c8130fce205c05280ad103618541d6870f0bce0f043d2881687830f04094c129102d0aee407881b102e179c38780a5015a0eb430a88170f5e1f9415d86e107d9173623784af01ae0be2095c12b0506205a2b5c18f0ad62872205ca2f081509de19e82770fea2d5228ec46f0a3909f613e824c84f709ec108824c8b8f0e4c164830e81ab031406a83fa831f063c30882690ed20d02137c26f101d171653588110f2a131c2498a83095d04a63708128882b1fc43a5417b882a05ea1bec37b06fa09f22e1c80f009207bc02a45b98c2218e228cc4af0c71016e28c805b0b6116d623d86768aa70d0425744e78ce2090203dc4e700be01ea05fc0bf0c2209a43b483468817033451c82690ad628741a3417782ee20621ddc3110a5628741b583ba82ef17443ed840b02ed12762a9849c8a5f11cc23d85550cee14ba08fc11f101d009e066802684ef2dc413b428796e20a1a144cb710511148639785208b5b1cbc5ad45a38e5214822c5c72916b5131e55184c684d709ac53c451784d629ea005c26b001502460488a7888f7024453d44738122002a072c0e508f511be07285168623039453b418f862211ca08ec31108dd02fe05f8472801b00340c7408d811a04720b0c7a702c1151633183de89c3168c40a44b98f4e12e2073c2cf01cd060e067818286c71f941b143d1830e13821c4c3d110290ace2a283888157029405541db8566076a1c3c60d070d0cfe32d833e84e702c413944df8c1619b426f45698c5a10aa24ec55509390ede0ec83b68a5f188c14a449d8ad20a52066c0bf08dd02ce4098a8109261592035c0cd00d602ca1bcc307002614bc1bc447f88fe111440d447f88fe11bc048800b155e0ac42aa8a6b14f111fe2c5881a884f1c1c38942258f4a109a085c225021510be21787f687e7019c10f40f7888a206a044c0f7011105861368337101e058442f84b887db1274094c10302510aa615482c107d9047e077877f08fe204c07f81f3023d042e1f9810a8b07202c024848489531e0c254447d81ae1ecc23e81628a37097422c435f9016023c0f4835e876b19ec35a40ab815a0ed4055410382060e5a1ddc639101d06261dd81890b8112562278445038d032611a812501910cd64df89bd01ae11ac24a4273819e160a0c7c18f066909be28d827882cb2d3440b82830ad901d619b87a70f4a09b40b2826f101e09cc03a85b68b570cdc1cc43d58c320f522d1c11103a10ede08d83b68b4309d41c9850a8ad7203c517836b0b2515a60d6862282db203c088816c848b091428b45298bd213b2193c52904b1065e40b85eb0f5e065a120c5eb0d19076e0ed838d064e0902290c5690ad61fd45ac443b84061bdc3ff43bf887626a405f87f3077e111440d41f98fde07e42a0443b8a421fe421d83be8a4314840c385e08a43064c290434186220d020d4c1a9098d166619b826d07310efe40a8aaf077e131a2c9ca390c2112fe25f881c8b1702fc21e89a88b131f9432e87c28b031d1446887428aeb1a4c345456f814a193c40545678f5a1a7a2b2ca8f1549157e336824e8ab716cc12542498f0e09222a8c44f1035151e3d3872c899f183c213416d81f605b40b34249806a0ca4124414f806605c40a74015802a207a081c103099d150611085fd082e15d2262c49f0eaa1bdc3a242498ff60922151cbaf05462ec2124c329006a092225fc4bf1152131227cc48d09f114ee30787870605149635c815889730cdc3a844838f4e20021bcc7c108fa1aca1aec35d093a12e41744331903619cc0ac42eb86520c5c3bd40dd856a00d41bc40c9862e0cc4187404f862e00bc187400581ca29ac28b8311019203744088525009e0c1c359800501a50b9e1b882db042a1d5c175423b948a290c54b8a99060e161424140ed903a0dc4211821305ce03b410f4213903a084c38a4131842a094208fc161026209e2001c3070005042608f823b0211000e24986b31026000c3e0821e86bb1d941ae4537830e064c2f043878e120e1a293c1ed03de097a1b1c81f0fe21fbc1b181931025011e023881a883b105c35786a682cf203c0b3884302d10e7e20e87ef073d141626581f1080e188418144cb8e12187c3be440783e210143bd43bf8326204453583be8773101c0018258808f196402341cb83da16840e5418386ea177c32c83fe81cf066c07341019026203c1dc84170fde129c0c181010442))))) (q (q (q (ReplayFast.packedGroup 6 0x2d04132401f85821b8400f40cf8172033c22d4593823a164c1354597881603342dc422f985608ba232cc2b08c911de61584768b1730a41174573985211922b8cc0718291536602854c8aab2d042d6445f9862117a1b4cc3106d10dce61883728807100c2aa4289851215521f3c3e70aa914ce20185708a570a242b944798a5611e21d2c5c1172509ce1d28272817b02f440740c18182202a0e4c885039102a6054881e83cb079440a4519888a14ca1b2c36510210eee21e881a848b146412240118f1a165a006c011001906062408a3108ba0eec0c0880e87d70afc1f54181830218e2209c81d001e0c8c095820480131eac00443c188260f042bac01b08f9095e12b87db1036103c30044bd8daa1e1425e4565903a08541b883230256003c1ac455f8882065640d87350cb21b142f782070b9215d40ca41e583aa0792292c5251035154e1c9881b0a1e05642af856683c320643ed81e08aa315fc2f786f28443088440c417f90321f6c330817e85f329ac4c98a1d031e29d417c8810802f005c23e446d966e140a1fcc46d07f100f601e880e8a270d5c12944139696056c2c5827284631654209420f841e08c2013c813132604742da80270f661202116c2bd0459009e5418993023a16d42b28605004d12062d7826a8087026c02144138a260f2427c418590262a04249818485bb206c2078551070e163c24080e08477127c3f787550f4a1bdc32341f3901e28c40f9414d86320b740a640bd935202f45178a1d1326154c2ad823a837306e4209815c8aa728744d48993145e02f400986ee886710fc22283e483e718e42a941a38bae10ca060c80f03e6068c06045ab9506264c50e818f14ea2a2c4098795035202fc04980b90ba500164d48a8313260d0453584af1026001404640139352202c00985cc85f3264c17c44d18dea019a17cc4d105f217c2188c311151505ae196816a8703264c1a08639155e0e043e7426189aa0982299c815087e10f43b741eb887a07ac24a44db8d06136c165438590320bfc1c240e381c62e2227ac815022207bc24a423b8f9e08ec0ad44d18be20dac11d8a1d09e9119e40984170af6119a13dc1790882110c13d42258c12089225fc11b063200bc2e3446b870e093c309438587a6134217cc9bf137a035c23582f8816b183c3c385d1016a0e1425f873b03290cee2d5875c859714cc19d407f80fe155a027c20b0596013a01ec171007915e63c785048ad710f440d44c781b6031414080418066010206dcc2118460bbc06282f501b2036a24cc81b0c1e15e436284410cda07c2064c393019102fe05f8a7513262a2c3ca84c7003615aa09fc645027e16ac3be401f836e126400f40c985920322068c28101a1184e20284b28a7b1e9c40d875908861104202863e838b13242bc41c38886206a03ec1c50a7a178c0e1807c8c23035c35140db81b620a205eca2f101e264c50e834101790346019825280330064068428f903619640ac4221851e088205ec4af0caa02f2306c74f044106260c48b90866b0cd408545cd8f66042a05ec993095e18bc23785cd017a058a16bc7b30ab60c9a139cb4b102e09cc16b456b82c611ba226c81b0cde0562135c11d0ad502ce13580b2854f113400a881a81a72ebc5d882ad054e1adc069860c8843085c10a881d091a1f2c2104015903e19bc38380148c1b000c34c41c985a20b4c0e4441d8cb210720e4c815012a072222dc6e50cb2116a20ec7ef083910de3c484368be713243b844f581ca1e52232cc3108c90f6630c83d8889b13d42f9439f8f2e0eaa181c66d073d049e09281270605099e22682668be7177c40585f28bcf103c3ef45978d9a165c39345798f1e183c19045598f9a1c1c3cb8588883b17ac370841c86cb15e41b24397872e01e43b3427d8e6a1562118c231053e0a944144085810a09f22c9c6390b251796176829a815f2e8c05782288b5f18e401345a59822169a2b7cc050add0fae5a588170ada0fac2d14269947209a22a4c549184d161e35885a48adf1ac460d455797522eea2aacba70b0d14a65d38bba88e711cc2ab43f388e61552005c00b0aa90da662d85ae845f316c11742ed98b60da2159c09907e50576373880e8227044c0ae41178a52081a051c53905d9003604c800c81430284051856e81cb0c4407240e7822e039a0c1c0b90305029e05382b289ef13dc11f4311831e0c42074c8170f4a1d740748396816f204c3f780b6804f009c308458584120922167c3e70ae5094e191825280a3014440b427b8d721794103403d807a05a20a8c32304f60542095c2cf1039042651887c502b62a5c54c801b071e161409540058ab60012021c043021111a630c80c9102d05460a8821e88a329ac2284379823a28e4234845d0bce0de2305c33502b518162ad81be8bb31e9c0eb455b937e11c44de43678e121dca11fcb4b102e066411f415d86ce0cdc0ae87730962156a0c4cb4116aa0622139c3eb0309006e54c8273152d006600d80190f6d02be05780b1025508fe19e83eb04ed02de2ec823f016d17fe31986350c09021e04388168bf700d415a821501ba21ec3fb45078bce2a2a273c7a50a0d106e3f7841b09cd17c60c085c487e7170c1f9451b8822146a2dcca390b71176640987ef0bb10db6541836c82fb17ac3d2874b02fa0ae22f3c6390a55121608784850409) (ReplayFast.packedGroup 6 0x20642478595081e2e1c4c989bf02ae0de459b82770c7a1874114834917460cac34180910341071e30783870cd106866008464821b206c40a80151026064c28c41059036110c2208405010a205c3d286190eb9039640781ef01321bd409080fd09721d02044c739101502164c9811d004e28c42c9847b07e6203c5c38819155e205450e8639068211e431182bf010a207c0448391071a2f045ce848f051e1ce440b8b4d02ca202c4d4848b01ca29ac24885c5033212b430e83490656304440c848f170e264c1a08593023a11ec31c84790c460664256861d06920a0c0488c0108ca1f5434185a717460da4114829b0a2a0bb42b9810b01ae131a072c027101e021440c8b87091e2e745188993143a0d042c9811d08f618e423c83f3155e188c15f828f02ca122c40b8283169a2f0440e8bff083e05dc2c88b370f760cf430e83490b0e0da414d82ed0ae630443ea40919032123c5c3817708da16e2044c085103e009c5188993143a0d042c9811d08f6203c31c847907e62abc31182bf102a044440d8819170e2f0439c880b135207bc53584910b8a148404880e510262a0424981f30f9e15540828283001e0cf45ce848f07ce18741a4832b021a061c13a800104160ecc2e1808905221a0c5d18229075a099459b82dd08f90436013880f102a044439c880b03de10fc0e3410581ca204c2498085103e009c40788150e72202c0f78a6b13522f0431c8a1d1032206c36789931462164c2078b87155e205c30c8b9d091e196412b843f09ea021c20e81d70b1e061c0ee82dd166d0396013880f102a021440f811103f6206a048c085103e207440d817f0e72202c0448027101e021440f88150222206c0fd88128113206420787db0c010216013880f102a206440d80850e7201cc00a4085903620643318159102d01ce405800f0092151440986630f9a1c1c2c4853f0a86065425b881d058210fc0708001090901366088548804f1e9c07284c91036009c2fc84410e6a0d9c11f40279036009c385870901c1009e40d8015058a1c4c40c80e50f4e1d7430f85590b66132421b881d05d612a43bd87391016205440981e915060a3c40b8283038a2cdc5a68bc1071a0e44600865900221b3c247859506d626a42078b87155e264c08e800f09d613a42728459087e038436182270946009c40e880b0fd61f8420880c700e601c41cd86f9040a0bfc105810503420dd421884c10eca0132013c027102a202c00781e9103a022423884f1018e0f940888071028e07540a585bb0df20212013cb9d021a0c541f7801b08e60ac42b6848b0b2229ac04880270c461eec19e861d0692161c1b4829b05da15cc60887d4862b043435242c59032206c32c86cf002a03942ca87391016103c40a82c5030e064c40985f90fde11041b284670e6a08fc0ee8001010e09d400742c5903603941628759047d0b16409881b0a3108fe2fc80e083c3205c4c981890c1608a20ebcc011326047423d83f3068211e431183eb091616445a5881709221e5411f863d0c3a0d2414886831746062419a8228820b0f24044810507f1039639c89a90f4e20645c38aaf143a07842ea82830802206c21c881d18022e742478659051e2f045a68507094e124c3f784410a062cdc18a87d918221d6412785d701ca17bc20240e58f72075c0fe832514d61e7c0728497058a06ca18ac8191036078428384410a062cdc249828f169a2f0432c848f173a10e440e8c010e7217542008283143a26a45c38aaf062a304453580e5932604740c7847b07e60ac42b6848b0b2206b431187bb067a18741a484650faa1a0c2d28ba306d208a414d863d05da1e542b9861101c9141e0f08819051e2d345e0848f173a10e460085d50506264c50e818f0e7226a44058b87155e04742da852f0c4615b424585910a0e110440d45078a062cdc3dd833d0c3a0d242328683174608a431e8a6b0b55140e2f7846a87db064c40987ef094e061c0f6852707d912de41886c488df11943ca85028873206c0bf860502f2038205fc993023a063c23d83f3166e0ac45a6856d07ce29ac21c80bf02c618f423782290f9e2e8c32b85290a620d2425b85068c0b29ac5c385d50506206c3d381e1099e2cdc5578993143a063c08e85b50c46206437b817f0e72202c2f88619169a1eec19e852f0b462e741f3848f0c3a2f041a4832b135216ac31e822917461a0c60885b88be315fc36b45e586921a0c232c56f0b4a0da4232829a88b71a8c22d45d5902e0a3c40c418996960622148cc01052107860f080151035078640c84010bca20643838739102a206c2a287130be20d3c1a281e088031b3c40d41e19016204c0f481931032197420085d50e0e1e9c20787e50ab200040f081b5082601c401687408be3205440c881b0a8a204c0c985188bcb113440b45d78ef61ddc31084048ba7088c3df42918ade16941b4829108cb0bb42328c110af9162e2c3856f0b1517461a482cb0b9b1f542e4c57d184a17022e3c63d0b5d17062d384650b8116be1438229051201fc2d744bd8fae12f2283c32b0b71120624085068b83117c1b9829a85132e7414445af8b220d242d7432786920b2c2dc4041855a0c9c1ab80408b731a6c2d3836905360bb420f85728b5b18741b483490b5a0a6a2d7c7d50b0e162e2c585730bc916b63ea845b8ae60bb2132c08d0216)) (q (ReplayFast.packedGroup 6 0x42401688130006079c00f87e50cde0d541a283ab0a7e150c39a81950d8a0b04372880b0092005c21b8789084209f43ae84c3024e008c00085e9066e12e439e85c301fa03941ab8583046e06da00bc81b0cde20741d585430a7e1cd436286e5032a2e242268b4d005a0a0c59b8003143a18e46088059002e28c411480050c79005e40d8bc1003e20741d5853f0a8606545c4802d050611345a68b37155e264c08e8a1d031e16d431187bb067a01fc1a4866f0e6a1b14372880b13522e745d18bff0a5e15b4201859114d6107c54185d10faa0e3c00b868305ae024c06941099026205400181e7103600540c9843f0be903ee2c8861d069202ea074c109017b15d43e740598e6a1f9437b842708561b5c08b85e90e321a22025c2a305560ee434e882901f605aa016c81b102e186437085eb005a143c074402d9036205c028804b16962cdc40988150006079c5418aaf1326047450e86390222063c2da852f0c46168c3dd828f005a2f042268b89146212d41a0836d0c7a09dc1448c11087a202c4d481e100fe0d2415b8085059629ac02c40bb903a2ffc20f85870faa02461b4807d8ae60bb414d40599506204c4c983c0802f20745ff841f0b91000e40780031036071440d80170e161c240704017802e202c40a801f10360054407800309920f6440b87a70ee6187c2d98437103a0bac409843f01c2128c1d0801d83d2207410a8193001e092c2b287b9003a0b6c0aa86f900ce108a00ec135028e0f4200bc43d1035000e407881b004e206c001870b0e120382001c81b002a055c191801f06e2085402c812b102a204c048880b0006203c016800f03d21e9c389807d0722005c12582510b6608cc11b87730dea01c426a801d0d72134a013c60f0882110c309840509aa10ac3148116802f2cdc5578a1d0122202c4d480bd003e203c40d801502ae03ac5a6863d00b2300440a8003005a30441418bc103b6005c5ce8b89091e009a00bc01f1036203c048880b005a000c0ab8b9d166e2abc4c9811d04d616d431187bb00b2300460882830a5e168c5e089a9145e28741a0833d0176048400b85910c7a16bc11480c500fe2e8c15685e481d70414385870901c102f65178993068209ac407836d0c5e005a013c993023a09ac29785b50c462cdc2d18b4d0f7614cc2c88a2f101e2a0c14380e70c3a308461182ef088e0d2417a80df0c6e009c2324059966e2abc4c9811d04d616d4311880f1036204c048880b0dee04145a687bb005a0a0c50e89a9003e000c24180170c7a0a1c608852f0b462f045178a83173a100c0758b89091e18741a4832b00b229ac05e40eb9506264c114807f17460d241958085064e1a0c32b8baf17620ab416b810c81cf0a1c20185af0b222e242cf848f0b5901f6191881503d20f1c37c80a901ce03ac0a2402d902e0144082850f0ef1000e40d8015003e055c1b88323042a2abc4c9811d04d614bc2da8623166e168c409809110162f0440a81e91352064c5178a1d0682203c3d38a830e0e1f94213844d102e2d3414187bb182202ac600817f06a60d3c02f82e314d60be4083807d017a18f40b183b90cae0a1c29583a50b2201fc0018b890ab200042f484130e8201c4016400398020d243ea8a2f101e0b2c2e8857d18461704109854903be000c19c417f902a064c28c40ab884e1e9c1d582610a861e5c39a80ab0e4a132a0abc157166e2abc4c9811d04d616d4311880f1036204c048881d0dee04145a687bb102e0a0c20f8bff0a5e168c5e089a9145e28741a08a8314d60be405e863d0cae0a1c1d28b9d02fd005e5178993068209ac4078a8303520db400b831082ff01fc1a484031746164426d858a82af203c40d881d0dee1c4c3d387e5075609842a187970e6a0c242f480ab0e321a220a2c0ff05ce1ee205dc0b1017618bc1f7836d0b8d04861f3848b04ee2ebc5d882ad08520db2086c42902b5041638983d909aa1492060c14502a9024621e881a81131a0c042c5b9034101665e085b90d062e8c11483a51712195c28686190be1009e341815b1746195c1d2401f955e264c08e8819170e103c013880f1462164c23d83f310361b3c0428011173a123c32c843d0882110c4d48405003e124c2a285f9047e1cd402c817f166e30041588089150211d431185a3091602441418bc10b220a3c25b875d169a1b8c36f87a10f760e1419e82010c3a0e741a4845d090211ba048c819051e205a044c819010a206c220801f047e17a40008443080a17e439a8117087a10fc32c8027101e20540448091009212dc3ae82c1066e160c09080c08123206432c81cf0fde1654367840f102e021c1ff824103ba19fc2b08563090e157200fc81b08861104202843d087e005440c848f173a009c4078815011202144c98a310b262e1c557811d10262a0c2da852f0c4604140868391071a0a3c5e08b4d02ca122c048880f009200544098193103219640f7849b0ab21f941a781b5015a000430f82a9007612dc279875d0b060cdc09085c304f2007c07e82368123304440c848f170e0a0c2208443080a071c59b87bb067a18741a4832b087a26a4048845302ae206432c80110b2a1b3c207878902fe109420381f10d5a1e843d181a709f1055e40e8c010506264c3dd833d0c3a0d2423287d50d06169c5d1836904520a6c31e82ed06f215cc06b84c68123) (ReplayFast.packedGroup 6 0xb408480170036007401b8059008201241b88215102620540f381110646043c025870d059a0d2c37a83e500ae05042d9833a8083006c40d804102b21404336870b01c101065a6804080b3007440d801b005a20540018015006e1e24409804903ce04442208433013a1412020c813060e035c1568aaf1326047400e8a310b2616d43118b370f7614bc2d1802d1822010400d8bc10506000c5418739135211741bc8b9d0c7a14cc143861d06920cac042868317460e941c787cf14d6091200ec815103600540168037003610dc3d38813003e10fc22084430a0a1014194875d0b661cd425183a10039015e40a88130326104c1f280710296015c333404b86e2085440a81930646043c02f82db06ae051c0a484e1049a08cc37a4041800600b401b80490036206c00a801f002e2054084881303ce010440d870700361e9c1d3875d08821cd2020c0410e0e0eac3c4853f0a86141439a827d066e049c05285e904b609e439183f480830d4c19182db028e10ca01bc81b087a202a00dc01f002e085440a881b002a04245e0838d072200b41418b371026000c0f38a83155e264c08e8a1d0c720444087818f0b6a14bc31185a3008201240078359006e304400d8a3106820db41f88059155e264c08e8a1d031e16d43118b37000618e400d8a3106820db41f8802d102a204c0f3816d003e206c00a8017008200dc608810f001e0d64024852f0b4604441b8821502122f041c6839105062a0c5ce804b169a18f4143840300ba2e2424786590e7200e430e89a908c209bc1cc834901fe05cc0ba832b010a1a0c5d183a5071e056c06b847d01be087c3aa837b054a0704172405d8c7a08a403f8ba306920cac04283270d060e3c53580d280b3300453581f300b22cdc31e83ad169a1f3c14781b9055e04c414e829f0379016602c8b890cb200e42308399173a05bc0b980e707f60354263809f055e0a84116405998222e74037404b8dee204c0c987a50bd60f5438d84150f720174131401b902a00b440d8015002e010401b8c11155e264c08e8a1d031e14bc59b85b50c46168c001810917820e341c88283150603ac5a687bb00362e24247873913522e742998059002e006c5c4804b0afe065202ccc010b2229ac2d5863d050e039c02c8c2105de131c1d280cb060e147202cc07f17460d2404287d50d06169c1568369098e01f2025c6f70f4e128c36e871b0f71006e02c8aaf1326047450e818f0b6a188c59b801f1036042400b801501d62d343dd8037008214bc2d1802d00062e746008283067a20544098c1106462f041c6839115062abc201859100de18f403984c70b3e0da414d82ed0ae61f541a4861d003608ac025401b955e0ee400d845080e72a0c183879514d61332037c283067a100c2c882290b5e01fc5d184c706920ab40444059955e264c08e8a1d031e16d43118b37003e206c0848017102a00540758b4d0f7600b4141833d1026010401b8c110a5e168c191800317820e341c886f709062e74201804b0c3a0d2419580850d062e8c114863d00b210f440d40599352024a025c1110772054c02540379026206c00a80170006043c00f8815005a01040078359155e264c08e8a1d031e14bc59b85b50c46168c191863906e208540848bc1071a0e44141819315060d4c1a7844d087a2d344d480730f762e2419e8b9d00b2100c600805f0b2229ac01b84c70156005c40d8015102a04241c6802d0722010400188130326007c10a8371021e003c1ac834f064610f40398037098e0d4c02c8a6b17822abc4c9811d143a063c2da8623166e11345a687bb05062e2419e852f0b462e742018c010b22017c17189a90e0e1e9c2d58107182218f41dc822900dd02ae51881f3000a304431e822900fe1744074838e80df18745d183490d06173201bc81300de00dc0d74059902a000c40d8015005a005c4098041003e10f45ce8aaf1326047450e818f0b6a188c59b844d169a1eec141807317120cf44d4866f0a5e168c08886391782079c541841f075602ac29f8543146205b4608873506821b141b6863d04520a2403f83490656167c5d180590fca1c1c5d883b904b21a4c3aa811309761d2a02cc6830d3615cc1b9829b08be30942b883430a620e3c0ad855b0f6606fc3e78a6b095d010640d843d1015005e40a881b002a04245e0838d072200b41418813166e000c541801f155e264c08e881d17fe107c37b801700b210dc3c48a3107aa164c5a685b50a5e15b431187bb016230440208b890e7210d43ed81f51352058c1bc863d173a039a020c81d0dee1e241ea8b4d166e2abc4c9811d086e28c42c985b50c461eec141833d008102c639c880a8083012440e86f70f120f545a68b37155e264c08e84371462164c2da86230f760a0c297856d17fe204c40a81e7022205b45ce84030b2202ec1a4861d05460aac1dc825902ba02c406c804080b3005c40e86f717fe205440d8bc1005a204c59b800303ce007c5578993023a287431c818f0b6a14bc31185a3182201645a68159020a0a3c518816d17120d041b68277173a04842c880bb069218745d883b90d2205f202cc003005a207402c8c11155e264c08e8a1d031e14bc59b85b50c46168c31c8017083e2ffc5e082830f761ce44d48b9d01ce18f41b683411462024e53585aa80b31ce44054017903a1bdc40a881b002a))) (q (q (ReplayFast.packedGroup 6 0x13dc1d2861d0ba1004e02c875d00de2074407881503b608541b883230256003c2f6805d033a02642b2806703de0f1c1c884c714d604440e881e500923004518803d00a601d42f58b4d155e264c08e859308f606b43118639143a0d04248879503320a0c24e856d0bda2f046088215065a00e432c8b890b5e145421e80130846014201cca1d17820a0c60886c500720b043728b890b0616bc54083810a2901d629185dd073101be3a484a501c101663f7844301050146107821e807b207401e8169084604ec0aa404b8886020a016c8150222207400a87ef0b66183c310873500de092c38284a5033a026403381510f72074421180c0802f205c028861901f201e43b9400d9036000c013801b0096003437b8815101e07bc3f7866d0c3e17a42a58723034500365578993023a009c518859308f629ac0d68623093a012c4078815022218e440d800301461bdc00d81ef002a11043f78493003e003419b87a504da0584291839900aa205c5a6816501fe05d412c82830e5614b45e08c1102c6005c50e834109221e540cc802d01320f945ce859b0a6610f422180e113520d840858515050e18741a4832b010a1a0c5d180e30451003640d804b0dee000c3f7807500362054001881b0882012c02c800f050630442678b37155e264c08e80271462164c23d8a6b035a188c249880f0c72005c50e834109221e541f880151782007c05187ef0c32188439a806f169a0d84041842d051a026431e85e30e3e0c04143825d081e00345c4843d173a2a044d480be80eb1df438d842d01c100b6007832303de1fbc37c843301c204ec113802c80e7003c37c8323022207bc0f58433033604ec016c05d05ce00b2038c32b0109017637c823700b901be37c85b30c421cd404182270bda01761ac85bc80b31bdc3f788170c321b842f584e7072e1c6c3bd404b97fe206c00180a30dee107c4c9811d004e28c42c9847b0036205440781ef0fde124c5578a6b035a1274311804b05062f04608805d0cda187c26f85e9067e152c16a8b37098a068c5c487190b46058c36284cb0dca18ec4d487bb0302016202ec01b1036009c5ff804b182220545e0880f00920a0c5578993023a28c42c9847b14d606b4311849d022218e400180a30dee107c0f784410fde124c00b8a1d068212443ca852100ba0cdc3d2816107322d3407f817503321cac2968163173a039c28a810b0ad626a202ecaaf132604740138a310b2611ec53581ad0c4612740018493101e18e440d8441002e28741a084910f2a14840258c1117820a0c05186f7083e133c59b83f100ba04dc5a6863d173a039a02ec0e1103501662a785ae80971bdc40d8003102e014430c86e1010e04dc2ff80f30d721b12013c81b004e1c2c38480e0804f009c40d8003088205e42248040804f206c00184a70f4e11043ac87b9049e006c40a801f0006206c00a881d042a0c8c1978817001e15941b8812b0f4e11043b980270ba616cc07784a105b6055416686f9084609d42684047902e1b840cb40418dee1fbc38986d70856045c2f487190a8d00ee220844902f21bdc25387a7002a1fbc40b80510bd6154c32383d707ba13b43a985cb0e321c7439085fd08120bcc368815f09fd00ce19186a3018a10242bd803302e2053c2cd83e2806f20541e38412805b17b40d1401d887a202a00dc81b087a202a00bc6f70bf209f2002c5870ade0242001c8151026000c0f380171036005400d80050882007440e881503ce04440878499087e15e42b582c10dc2010440b401d8882165430784df022212342f981f1079e1e440ba8598800b006c40a8813103600540c980170006079c00f811103b615ac00e8037042a043c191803b0722009c21f84330096001419b87a504da11841cc88170276003c020856502aa0b6c15e86f90d3a0bc415940058096300440a801f1026206c00a801b003a00dc00181e7021e00ec1c88017004e304430784410886101429a8aaf1326047450e818f0a5e16d4311856b087e18e451880050a4229ac5418341095e10cc2cd89a91782076c36982970efa1dcc31486270f16045c5b180870286003c0b68565173a00b41bf82b904c61fac3f08071001a146c063402d969a0664016804905820bdc01287cf098e015a016c047171200b403740578a2a039a025c815003e204c40d80150036007401b800303ce043c01d8391002e009c608860f0882110c2028535155e264c08e8a1d031e14bc2da86230ad6044421f8639146200142908a6b15060d0425784330b3626a45e081db044a133c29d84bd102e2d3419b87a3097609b4141816d03320e6412c8b9d0a66010416082bd008e1a740dc8b89047a1f3c27b839d0a2a1874139822906920cac193404184da00942c1823700e900ee40a8837078e026c0544037803a15ac5578993023a28740c785b50c4614bc40d8813178220540018639002e183c0f3881d17fe1bdc3c38321004e0f542678a310882110c40b8b4d02ca12ec6088005016a05b412c8b9d1712122c27b80fa805b145405e815a803b15ac40d80151026006c00188150222064c00b860f03ce007c38387e50cde1134013843f03861a04362881708660d541a9834f05820124007803b0b0604fc00e881d05b608540878485027608dc101816700ea176a00ec4df073d006e2b5880a802f007c001881b002a) (ReplayFast.packedGroup 6 0x64c022835b06fa094c025881c805714dc4054027823607641c980390056207200fc81f054e203c00f81d30762202a00fc01f103a205c40d82a7101e09ec409401f902e010c40c881f10360a9c40780270f5a1b8400f4027902e1ebc40f819307260c5c164821506b61fc42f580268087010c0298043058d014e18d80350cea03bc40e86f70789013e0478393054e203c28583ed0c81010e40f83930086025c1db40439036196440f881b0d96025c284880b0086013c028c23505920c5c1c9811b009a0c3c10583b2809f204c40d83870bf20382026c00f0b41010e0218816807b2e1c13b863d170e206430e8529015e0642003c81b102600243f485390c1e19bc16f836f08ae1b1422a842b0f861b7c3c0830d0aee167400383a309fa13ec258403b83b2023c0f4808b05fa030c26e800109661c2c01e401f854e203c3fe880b011e204c1c98389006e007c030402b83b20a9c40787a70ffa202c04788130fde129c1b8839300560e2418c850b006e00ec3ac85a103da061c0ce8023041a097c2a082fb05d1012e40d875f089e135a024c7a7099d010e40d86e10c0e1b2c32c82e0807b038440d4033854e28bc019400d8396003201dc78703b21bdc179803990260a9c40787a70dee129c3fe84df0fde202c04786030046072c0c38100806f0a9c40781d90236142c0e5819e80672abc3118a6b016500b640f8193059206ec1ad828d051606941da402586660d1a011c4dd048d007e3fe880b10261fbc253841708ce1cdc20c401d98020092006c19f07f9000e0018811001a0e4c00a881a801b0034408801510350036006801d06e2000c40880330192203c00f87fd1016206c016802304aa03bc2208759049e0854164823506c6003c2b28037014e038201bc06d04060fdc0704033902e206c001801d059200cc3d285eb08d200b4220800d06e20d8c2ef80370072066c01d880b008614440008443010500ee40b85eb07960c0c0414039902e000c19883c2806f205c2f580030576110c1824033805a206c40b880f008e1104202832e805b204c00f4027902e0b241b883c30ce60d74094401f8326146440d401d8006007c168802d003a206c08d800f04ea07ac408881b004e2074011880e805b206c21e880a804f000c409881b003e0c2c0fd401f803a000c013881d10362044011801e804f203c0fb402382f21d64070401f9036204c0c98518803b207437b8003003a008c407804303de046c00f8813102e206c09b80e10bee1252011c81b1022007c409803b1039007600e881a803f064c28c881a801b00344088015103500360138003072600b400681f70716007a006c033102600b401388111036205c40c841d0dc2196400180430bd607bc0928393087e18643d28445020608741e38383001a09d411c8023103900ce0c98027005a07bc00181250726125440d402d9032009c0168401000608d440787a707262044207811b001e206c32c803310261d642208009049e00dc408881b088a1d6440c840f0fb6180201bc81d097e008c10b821904ea13640d987d90fa61aa4355834d03da1252019c81b0006046c1c981fa805b20641478816804f1ce440540258a9a08bc14d82ed009a11da011c04f000500660c4822900321f3a00fc00305a60b4440a839300861442005c5170015006e2cb85168007000c408401789221712009c34900e1000e00184451035003640c87db04761832001c01f1036006c00187ef002a009c0068013002e19b430f881504da0cdc40e8215101e07bc088852300aa0e643628025102a07bc0b080ff103a08541b8832302561e9440b856504da0b043728271004617b42db858104360ebc37a813b07c9005e40d8003002e17e407040179036005440a801f0036004c3d2881717820a0c5a6826d066e003440e82151802264c08e80271462164c23d83f3101e07bc001844109262abc50e81db0c7204441918523001e15941a084790732304431182bf02e6059400b802d00660e444378b9d087e10f421989a9027629ac16d815509221be4065879500ce042c0cc80c500ad00ce40780150f4a205c19b8815022207bc1368399103a23443f783c700e5009640e832304da1b3c32c873905c210fc21982c1027609c4012807702a900b640a81ef02c203fc3d28817002a159440e832304da0dc410a87ef0a8a19bc27986c504e21b942f680230b0216dc076821b06a600da00bc81d042a0dc4191812b102a203c0f7833704da04441cc87a5102e1594007852311a216cc30786210e6a1db41b0811f05b60b3437c82750dea019c1f2813d02a1004e40a801b004e203c40d801500260004006881d0222000c3f787090bd21d0407f875b07ca166c24f874b0cda187c2a581e3014a02b43ae84cb0ee6045431481fd09c60e541de8463064a046416181ff081e1b42009c81b00261c2c0704013803e003440e8215103600541918027101e205400d800308821fbc2498017001e15940168013003e000c40d801b0882009c407800d103a0854191801506e2005c40a800f0aca00b45e08049050604ac0888639182230044c9811d1462164c23d83f30fde124c55785450cde14e422684f317121d743628b4d143a1b941a089a9004611e45ce80330c460afc0b2804b0bda178c349805d176202642c1848b150202dc2c88a6b0702058c04681850a2a)) (q (ReplayFast.packedGroup 6 0x14005800d103a206400785fb000e20642fd8193002200ec004880a800f009c003400f889a205a006c00f054e203c00282610e0e002c40d83ab030e150c39a80110e2610ac36b81170b7e085c006401190360e4c227850a801f0a9c40780051036205c0ec87cb0e0e002c337831f07561c44227880b030e204c13f800e8013206400485fa801f159c05184dd0625003620682488017005440d40098246206c307866f0a12099c2b44005800a111440d4005801a0a9c407800f1036207c0048813000a002c40d843d1015002e0ec8193011e07a404583a909ba0044005400f801a0014153880f0012204c40f8013001e0eec4054013903e205c3d6881b0c322074191803503b20dc410a8193056a0c7c043880b011e07a403583a90b9e00ec02f842e80231bdc15a86db0b0a0bca004c00d0012206c22082a7101e206c22481790081003e40e803b0bf50026004843d103500260048005103e20741b88215056a202c04780130fa2076401a832300d60044007856500d20a7411b86f901a201ea008c2a7103600444074013903e0a9c00280091016203c40d8013103a17ec307808f103a0dc410a82b503b200d4191812b0bf6159403583e900d2017c11b851280270a9c40780391035004640b8047083610141974009903a001400682a7101e002429e85fa80130a3c40b4005801a207c0048013000a1ce440c87db10262abc40d82a7145e203c40589a9011e07a420581d905fa196426e8567102e0d7c008881b101e159c40b88190cb200d43ed878902721b3c0bb874f0aa208c410c82210b661222008ca1d004a00441b640058e72076440c881b091e004c0048813170e0034557881f054e28bc407880b1352023c0f480cd0816006c17e86770a5e137431185670a422d3427b80050026206400482a710360034407880b011e076440f881303d20bf426e86590fb60a6439286be800b2ffc1678bc10b22206c2b3881705062d3420f8049166e18f4114831d069200143418b9d1745004e0048a83155e0a9c517880f00262874343802504d2005c0d48a6b0999005e5578013143a1a1c00482a7145e003440c802504d214bc28b86770c4614842478c01170e2f044078017051e206200bc817169a0a0c27b82cf0b222e7430e834908ca1a0c5d182290c7a2cdc2bf85ef08d5004e39c8b9d001a0a9c40788191036123c600881d0012204c5c38aaf103e2f04517880b1352023c0f480cd0816006c297867703b220dc31182fd07220e34099828f102e2d340b2828306be122c0e28591166e1eec19e861d0692004c2c3836905360bb42b98c110fa9004e06d80190189002640c881b054e203c00481790abd004631786370485002e2b3881680131ce40098a1d10360a9c517880f1352102c1a38009001600445218a450c5e18dc28f84ab10320dd432c87ef0f621b7c1e985e680232abc5358016801700741418b9d1032206c32c800d054e203c0048a2f1352102c00987ef0016290c522862f0c6e147c25587b106ea1b7c1e985e68017002c50e89a9068e006c55784790c460a542908c11180220745c38819051e14f45a68b3709ee18f41148010803b2064147881680270a9c4078759103617e4070401197462e1c40c8bc107ce155c2c8834900261f5434185a7175e2ec415683690d82116c14d400d903e0e4c00682d105a602540088813076d004640f800d05a20b4c04a8393054e203c008830b05260edc02681870bc2202a008c81f001a0b2440e82a7101e00a440b400d903e007c00680110236076402d831b006a1634010880b087a206a008c81b089e004440f881307260eda00cc031050200fa008c81f001a0a9c40783930022064c016835b103a06940d580290d6a205c097812d046a0d64032867b041210ea008c2a7101e1ff440584c90022207437b87ef103e0a9c40785d9009d004600f800d0bf6206c153880f008e205c20d8405065d003640f83931036206400c823500220c6c08d830f066e007408d81d90b6203bc40d82a7101e1d6400681d3101602842258405040e093c111400d854e203c25387ef0eb2046c0ec83930ffa202c04780510c06008c027800d039620740c380b903f10076409844f076d00460088813103e064c40d8393089e142a008c011103e0a9c40787a70992206c40c8393003a202c047850a8023207c153880f0f4e14dc4058819103e206c04782a7101e129c3f78011099219641c981d90236190401b804f0396149c1bb81b109dd00763f78659101e16a437280cf02f5006640f839310360114021831b023600d42c681d90b62016c50e8b9d1696205c40d88190cb2123c5c3801f166e11fc40f8393155e2f041538a2f101e124c2278183001a0edc2858641050a2a04019819b033a0efc012806314d615b41f0863d007a0064245802f01020d241958ba3042e1a0c015811b0422053416c81df18023084257856f0b0e1f3c1ed801c808b204c22783b68087207c02182a7101e206c409819307260c7c40581cd03b1010e153880f103600e640b8759008e106c382402b903a03c43ed80f506a206340c583748043046c18d803503b20ad41c9808f0c0601ac0cd819d0472008200fc81b0c1e207c1c982a7101e046c00f803905a20b4c0e48293001e00aa01cc043003e207c11a881903b6046c01a82b50726206c153880f004e) (q (ReplayFast.packedGroup 2 0xf3407b80051036003440e80010b66183c310861f01ba156440c4001801a207400487d10016001440d80070cc60f7c40981930f9a0764153880f0f4e1c1c2c480110a861dcc36b84dd000202541d481e90e72202a004c00b000a206c003866307be204c0c982a7101e1e9c38380110eb9001e153880f1036) (ReplayFast.packedGroup 0 0x2044000881b088a000c40a40019036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000800000000000002800000000000040044020000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000800000000000002800000000000040044020000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000800000000000002800000000000040044020000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 77, 86, 90, 102, 155, 157, 215, 231, 235, 250] 0x400088000800000000000002800000000000040044020000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)

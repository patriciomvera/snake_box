import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1141df)) (.fork (leaf 0xf21a433849) (leaf 0x128649276))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbfd782ee)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x85)) (.fork (leaf 0x1922a444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf55e3258)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xea1cc2a853)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1bc3582f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xced96242)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xde13c1780f)) (.fork (leaf 0x14224447889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x118e2a26c)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 6 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc758723e)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44888d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfcdf225c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12789e)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17e2ec4f89b)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11361f26a)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xd5da4346)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2644a893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1328b4)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1021f43685d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xeddd4254)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb6d66234)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1398c2)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce39471863)) (.fork (leaf 0xf61b435863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc357f2fc)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5b036)) (.fork (leaf 0x1962ac45883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12e82c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63cc59873)) (.fork (leaf 0xf21dc39837) (leaf 0x146685508))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdf5b736c)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x2023fc4087f)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x110619430)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c436831) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd259d338)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1a22c448889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1318b2)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe9dcc252)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb2d5e2ba)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x138840)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1b43582d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcad8e240)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12222408809)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xff5f73ec)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021e43a839) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc5d8b3)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x115623444)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023c4778ed)) (.fork (leaf 0x1e61ec39833) (leaf 0x142854))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd9dac248)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa2d44a815) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10ae0e264)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023fc778bf)) (.fork (leaf 0x14624c41803) (leaf 0x14c868))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf15db256)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbbd702de)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x124e42274)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21a433829) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11e80c)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x4f01e)) (.fork (leaf 0x19623445883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf7de825a)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1d439855) (leaf 0x145683504))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12681c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xf61cc35863)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xbe15c0f817)) (.fork (leaf 0x16224446889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1035ff3fc)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee39c6b877)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe7dc838e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0xb0d5a2b2)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11ae2e26e)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x120810)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11620c05803)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x151872))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xfe5f525e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe35bf24e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3945a8a5)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x114621440)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1e61dc39863) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd7da8248)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0xee1cc1b833)) (.fork (leaf 0x1aa2744c895) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x109e0c264)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x110a1f)) (.fork (leaf 0x20220438841) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12b826)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb8d6a236)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x122e3e272)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11f80e)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x73066)) (.fork (leaf 0x19a2744688b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfb5ef3dc)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc39837) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe05b9370)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x17a2d44e895)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11161b434)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239454869)) (.fork (leaf 0xf61dc3a873) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd45a1246)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1422741081d)) (.fork (leaf 0x1a625449883) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x106605262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1021f43d86d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12a824)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb4d62234)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11ee36270)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xe21bc2782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10813d) (leaf 0x121892)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x11018f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x130830)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe5dc4250)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c668cb)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11762726c)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023c4768e9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xdbdb024a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xda1ac2684b)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10c611266)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023fc70881)) (.fork (leaf 0x15224444809) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12c8a8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x126645274)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21e434867) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc0d7a2f2)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x87)) (.fork (leaf 0x13623445883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12d82a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f63dc79873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdd5b324a)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x20238440861)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10de14426)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x122814)) (leaf 0x1161ab))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13a2540e815)) (.fork (leaf 0x1a224447889) (leaf 0x154878))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x102dfe3fa)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe75c738c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c728e3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1378be)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc7d8830e)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2744680d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12f82e)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee19c2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe2dbe24e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f636c5d89b)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x113e2043e)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3946686d)) (.fork (leaf 0x1e61d439863) (leaf 0x1418d2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x124818)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10960b264)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xee5d53a8)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xb7d68236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x101163) (leaf 0x121e3c272)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61b43584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc4581300)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x6a054)) (.fork (leaf 0x13a2444688b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfadee25c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e638c59873)) (.fork (leaf 0xf21dc2b837) (leaf 0x1448d8))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xdfdb836e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3344e88d)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x110e1a432)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021c434831) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x123816)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x12e25449883) (leaf 0x185703604))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x105e04262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1fa3ec798db)) (.fork (leaf 0x104a07) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xeadce252)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11a804)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11de34270)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce38c63867)) (.fork (leaf 0xe21bc3584f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xcbd9031e)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x15222414809)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xffdf83ee)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23d4728b5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x128820)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3946a8c5)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1368bc)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1e61cc31853) (leaf 0x14167b284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12589a)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee19c2b847)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x133836)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023fc7e881)) (.fork (leaf 0x18628c41803) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf25dd256)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbcd722e2)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x125643484)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x107169) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc2d7e23c)) (leaf 0x1141a1))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x5702e)) (.fork (leaf 0x19623c45883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf8dea25a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63cc71873)) (.fork (leaf 0xf21dc39867) (leaf 0x145e84506))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdedb624c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023e440879)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10fe18268)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021c436869) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd1d9c244)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xee15c1b817)) (.fork (leaf 0x16228448889) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x103e003fe)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x112a23)) (.fork (leaf 0xf61ac2d83b) (leaf 0x149862))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1298a2)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xb1d5c2b6)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11be3026e)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 9 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xe21b43582d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc9d8c240)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x14620c11803)) (.fork (leaf 0x13e2444788b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xfedf63ea)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43a869) (leaf 0x14d693524))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe3dc024e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17a2ec5a8b3)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x114e22442)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x114a27)) (.fork (leaf 0xf61cc29833) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd8daa248)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10a60d264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14622c41803) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf05d9256)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb9d6c236)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x13a844)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61ac3184b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc658523e)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2744888d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe0dba372)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be35c4f897)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13583a)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd55a3246)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x15a29416825)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x107607262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1021f43a85d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xecdd2254)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb5d64234)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11fe38270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xde1ac3382f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcdd94242)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x11518f) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3945a875)) (.fork (leaf 0xfe1ec3986b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe65c5388)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6a8d3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x117e2826c)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63d479873)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x103145) (leaf 0xdc5b124a)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf61ac2d84b)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10ce12422)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x20238460881)) (.fork (leaf 0x15226444809) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf45e1258)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11d88a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13b846)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x116a2b)) (.fork (leaf 0xf21a433829) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc05792f0)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7)) (.fork (leaf 0x11e23445883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf5de4258)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63dc798b3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1438d6))) (.fork (.fork (leaf 0xae12423843) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xee1cc2b853)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcf597242)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba1540e815)) (.fork (leaf 0x16224447889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x102dfe260)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x148860))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe75c7250)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63cc6d8d3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13783e)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc758730c)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2b44e88d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xfcdf23e2)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14585a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe25bd24e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be36c4f89b)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x113e2026a)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da394668ad)) (.fork (leaf 0xea1cc31833) (leaf 0x141852))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xd65a5348)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2744a893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x108e0a264)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14b866))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xee5d5254)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x11b806)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x12163b272)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac3184b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc3d802fe)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5d03a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12e8ac)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc33837) (leaf 0x144858))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdfdb824c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17a2b44e88d)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x110e1a268)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021c434851) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd2d9e33a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x340580a012223846010) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x105603262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x102a03) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xea5cd252)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb355f2bc)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1388c0)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c63867)) (.fork (leaf 0xda1ac2682d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcb58f240)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb215422815) (leaf 0xffdf825e)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da394668c5)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13683c)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023c4778e9)) (.fork (leaf 0xe618c29833) (leaf 0x1428d4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12581a)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xde19c27847)) (.fork (leaf 0x13e2644b893) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10ae0e41a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x18624c41803) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf1ddc256)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbc5712e0)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x125643274)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e639c728e3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13c848))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11e88c)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x5602c)) (.fork (leaf 0x15623c45883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf85e925a)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ea1d439855) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12689c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023c440871)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1348b8)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x108a0f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd159b244)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x13e25c0f817)) (.fork (leaf 0x1a224446889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x103e00260)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1f61ec3983b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x129822)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xb155b2b4)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11b62f26e)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xe21b43584d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x120890)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x12620c09803)) (.fork (leaf 0x10f18d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xfedf625e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe35bf37c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2ec568ab)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x114e2226a)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1121ef)) (.fork (leaf 0x1e61ec39863) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xd85a9248)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x109e0c416)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12622c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x12b8a6)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb956b236)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12363f272)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61bc3584b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11f88e)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x79072)) (.fork (leaf 0x19a2b44688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfbdf025c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1cc33857) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe0dba24c)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544e895)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x111e1c436)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23b4728cd)) (.fork (leaf 0xee1d439863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd4da2246)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x1a625c49883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x106e06262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1021f43d85d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12a8a4)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb5563234)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11f637270)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 31 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee39c63867)) (.fork (leaf 0xde1ac3384f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xcd593242)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x13a2340e80d)) (.fork (leaf 0x11318f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1308b0)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe65c5250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c6a8d3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11762744c)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xdbdb035e)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xde1ac2784b)) (leaf 0x117197)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10ce12266)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc60881)) (.fork (leaf 0x19224444809) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf3de0258)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11d80a)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x126e46274)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 8 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(bitC h 10 1 5 (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846f8a1)) (.fork (leaf 0x1d21a433849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc157b2f4)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x4e01c)) (.fork (leaf 0x15623445883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf75e725a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d439855) (leaf 0x145683286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdd5b3364)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xde1ac33863)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde19c2782f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x122894)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14224446889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xf61cc3583b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe7dc8250)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11a62d26e)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc8589310)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44680d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12f8ae)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe2dbe37a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394568a5)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11462126a)) (leaf 0x1be35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9611421803) (leaf 0x124898)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10960b414)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x2022043e879) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xeedd63aa)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xb8569236)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12263d272)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 17 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639471863)) (.fork (leaf 0xf61bc35863) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc4d82302)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x72064)) (.fork (leaf 0x15a2744688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfb5ef25c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1dc39857) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe05b924c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3345688d)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11161b268)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1d239464869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x123896)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13625449883) (leaf 0x15687c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021f43d875) (leaf 0x14a864))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xeb5cf252)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb4561234)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21bc3582f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x121812)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19222424809)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1005f93f0)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c6b8c7)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x116e2626c)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1e61cc31833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdb5af24a)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x63e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1338b6)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023fc78881)) (.fork (leaf 0x13224444809) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12c828)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x125e44274)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc357f23c)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x5a034)) (.fork (leaf 0x15626c45883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf95eb25a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21dc39857) (leaf 0x146685286))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdf5b724c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023f44087d)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x110619268)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c436851) (leaf 0x140850))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd1d9c336)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x4207c0e81b)) (.fork (leaf 0x1a228448889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x131832)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1181f7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe95cb252)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb255d2b8)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11c63126e)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfa1b43584d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xca58d240)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x18620c21803)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xff5f725e)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e43a859) (leaf 0x14685c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11562326a)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1161ef)) (.fork (leaf 0x1e61ec39853) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd95ab248)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xba15426845)) (.fork (leaf 0x16a2744a815) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10a60d418)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x18622c41803) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf0dda256)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xba56d236)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13a8c4)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc6d8623e)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2744888d) (leaf 0x150870))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfc5f13e0)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12781e)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x14227c4e89b)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1358ba)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf61d439833) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd5da4246)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2644a893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x132834)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1021f43a83d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xed5d3254)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb6565234)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x139842)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc3584f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xce595242)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x12223c46889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1025fd260)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe6dc6250)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6b8d3)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11862926c)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x10c145) (leaf 0xdc5b1360)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb215c2a853)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x5)) (.fork (leaf 0x19226444809) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf4de2258)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbf57723a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13b8c6)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154627d8a688a9f13b452644f389e628f22a6c4f3147513d627a8a2e89ff13d451644e9943e13fc2748a108a9713fc5064537920a14da29ac9050a6914ce48285328a6324142984529920214a20a5c8ff0295052647f81488a93242404a8547877604422a2c5ab11c21ada190c32108f1150e21d829305d915062fc85fb124d14fe48b86fb109a208a288c6fb109a1c72287c4830aca1d7c2ae450d822a2422285cbfd052a2ffa284cbdf00022f82283c1a1121900fe4848111007e045a282c08100f5140e48586511326193a27ec30f06c60a0c1ad44f7948a291c278c56f121d025e04b891089df2b2c2468acc89d72ba45758165921a059448844e795b2257456d44e195ee12bc57c40cf8b42033c48944dd956e2ad454489591515042654f81091541002e0058ab1153e2a8426f800b09f213ec55884dd14be29bc540800b09f613b455884dd15662a5c54c8a89151629f4536850314b9137e539895714e913765508a9f14aa252c52b400b8a0a138427d8a7109f2298c27b8a5309e6290c27884df09ce13ac27784dd001635d46b989d28017002c4f044dd89ba27ba277c4ef13f113ae2758a0689cf139c50b44df89be289a278c4f11469138627d84f909da13cc27a8a85150e29cc53a8a6f14be298452a8a57149e28f451784fd09d213845078a11141627fc13689fc89fb287c50c8a1b021613f2282c4fb09f213b454d8a9d15122a2c2808a8114de2984281ca4d148a2514523450195162a24539895314e913fe27f89fb090227f227fc4e113fd13f62e9890889f729942568a6689f313b427b8a5089db13e427d84ed09d213845108a231436283c5088a0b13fe09ac4fe44fb89ea28c227cc4f3147d13de27b84f509e228ca27bc4f3148113d65148003145513ce51b8483147113c626f84ed1449137e27384df1429139e27584e7140913ae27784eb13ed13be27784f11ae635c44e844f18016277a277c4dd13d913b626f84e91425137e27384df1405139e27584e713e913ae27584ed1ae235bc4e744ed80162772275c4dd13d513a626f84e11401137e27384df13e5139e27384e91ade35b44e644e98016276a273c4dd13d1138626f89f109c2139c6b58d691391139e00589d689c313744f244df89be13846b68d6b1395138600589d889bf279c26ec90313c5002e47f89d4801300244c8800a89b700244c7800a89b300244c6800a89af00244c5800a896300244c2800a800f00244b6800a800b001449b8006895f001449a8006895b00144998006800700144988006800300044978002891b0004496800289070004495800289030004494800288ff2414480892288fb240c47f892088f72404482891e88f323fc481891c88db002c47e800888bf002c47d800888b3002c47c800888af002c47b800888ab002c47a800888a723cc005445191e2002a227c8ef00151136476800a8827234c005440d91a2002a205c8790015100e43b800a87db21d400543e990e6002a1e7c87100150f3638d800687971c6400343c98e2e001a1e3c715000d0f16389800687871c4400343a78e1a001a1cec6eb00050dee374800286f31b9400543758dc6002a1b6c6e100150dae31c800686bf18dc003434f8c66001a1a3c631000d0cde3178006866b1844001432d8b1a001a195c58b000d0ca62c48006864f161c00342e18b0a001a16bc583000d0b362c08006859715fc00342a98afa001a153c55700050a962a880068547153c00342a18a9a001a14fc54b000d0a762a480068537151c00342998a8a001a14bc543000d0a262a08006850b14fc00342818a22000a13fc50f000509f6286800284f7142c00142798a12000a137c507000509b6282800284d7140c0014269800e14040024267800e13fc0024265800e13f40024263800e13ec0024261800e13e4002425f800e13dc002425d800613d4000425b800613cc0004259800613bc0004255800613b40004235800613ac00041f9801213a400541e58012139c00541cd89c200220c8c4db0011063e26b8008831712c4004418988a200220c3c44f001105f61e4800882f70f1c0044179855200120bbc2a7000905d6152800482e70a8c0024171854200120b7c29f000905b614e800482d70a6c0024169853200120b3c297000905061378000827f09b4000413d84d6000209dc269000104e61338000826f0994000413184c60022097c2610011043e12e800881e3096c00440eb82f60012074c1790009035e0bb800481ab05d400240ab82e60012054c1710009029e0b78004814b05b400240a382d60012050c1410001027e09f8000813b04ec000409b8156001204cc0a90009021e053800480fb029400240798146001203bc0a1000901d604f800480e70274002407181360012037c099000901b603c800080d701dc000406980ea0002033c07300010196038800080c701bc000406180da000202fc06b00090176034800480b7019c002405980ca001202bc0610009015602f800480870174002403f80b60012016c059000900ae0168000805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x13dc52441a3834629624c5c911012a09440f64781922a1bfc3f987808607313c1818c508f5b324c3d68c94878309241e085df022526163f588d10fa61c8423d4983858a0afc3e94981800a11f24bccbc504922f0a4b7cb9916ee2dfa4b6c90701f6253c07c495b80020c3c49a48a98b561aaa36bc2c50fa1171e14983f68b6f058c1fa455b813a141a2abc43d0a01069e0d3890c8a9f057c4864513915a22a44934501884e25e420f44fb894a07b212bc4430851092612484fb04ae243227dc6d7121109264898249122113e648982270431076e0ee81db08f113be14d82a30e790fce1f9891889db111c49544eb8902144a273c90f0d0a26a434044e1921e22c426cc61d0cf912ce3af875b08f5046e484850d1292046a084c36506c22492083cc4f0616314206cc4d9129a0d14259400b89ce256c27084eb09e62b9c27785570a9e002c27684f909f62b1c55a8ac914e614040838a7514e62adc55a8a45148e03642db8906820f2934530810914ea29cc55b8ab514aa295c08385c7121104265378a5d14da2a0c54b81091559153e2a78a7d0ab6137454945578ab613742ab8a97155e002c564495b960a2c3a273cb231642256c58884e71625256e2798ae30b1216942c0cb05161913ce2c0895b0aaa2abc27985571531256e562855515522a7c5508ac3156e256c55a455589e62a54549850109eb13a453c44f389d2153c53f44e98aaa25b44b784f309ea25ac274496f89ee292a4b6c1a314b525ae4868a1b00a628624b4cbd1000e2f4a4b1cc0b000a30324b0cc19058a306a4aeccb9077a32ea4acc9171a1a21946854957922e34dc45e8d3492a7355c26d8d588ab3357c0048d608aaf153c5418559034613e452f454f8aae254c27b854e92a7068c52e44f7948a243c52384f70ae2241a0f6c1ed1221252e48788b1128b189433e493782b206b40d341a394aa025c52b41a18e421fac28c873e814b24340d080a5034524d614682bd04e11a0e341890e9267189434143c5922e0f341e288208b23059404b81ec8b1f163c2c8847a9263245c41189b510491dfe3bf89148cf719ec487492f811a11f2190c31d064107de0fb8910925b0d4c0b5835892570a4c1f74929921610cc0ca464d8c9a242a45ec8bd121d248e48485e5059624862f7847e923f22bc40588a28b831704483491d817202f423c491b87c20f7c23c4903885a10c44924901877a0bda3a8c74b0ea211fa40fc9150dfe1f8c3ae88af0c0d1e1648a8783136a1e12165c9090bca0b2c2f046078f022452302c81f122d18063028607124d17fe427884b1092213423f85ff0c02249a47fccf110a233ca47ec7d9134a1f6a47dc2c5084923e6213897b084123de1fb896107e5056e488815b040207ba47ac8e10ee616c43e846118c22107a103cb89040e2e2a479c90d0f4a110c38b82ed034205a4478c0a508f91b863b986e091df244c31e866d0d5923b646289190d2a2442472c71f08f523463b888d091a734f42558d3e91a31c7c3e948cd8b321dcc3e948bf923210ec21248798d861ab23c9c7eb0f2520d64af81a4804f164c472820f0d6100964868027004a20d402c87a490ef2cfc5aa48758be217cc3aa41198232242241ac02700b2009441a487387a621c621d841e8f0f1e1c48a486b87a6210e21e841e906b24344b8871a843308644894833888e0bca40cc63d102f186c30a48079a3e135c690480592ce08623e4c91304861c323e2cc9306d232523e1c11b12110456484894702291efe44e89b111451eee6368c7e8f6f330c2588cc48f3f35043cf47b58dfe245a3d8c9130b3e238435847a588860bc238ac7151a951e7e38a8d488f27133426885950ed21f5a3bbc84b1092249a3acc5950b791d5646188bf124d1cee42189188e530f241e6873c8e4f241c36185930b791c06380891686bf0d7c4854725923220fc4e388428e3b163c2ae435f86be0d3c324471b88860bca38cc59f11c21f5a38bc90d088618e238acd4509b2351a2f1c5e312111c4e21d89188cdf19bc336847a8e171dbc38547118d5e26c435a45e38bc2267c2f146eb8dd6241a387c5990b751c3648981d3042d1c2e3b6847a835306a448646ef90c6245a376c329068e11fa375c5bb133e16e20fecb8903fa2e2a374c9070d861a62372c863122d1b8e37f88af103d086e10d8912842f085c48946e18ee211ea353c4d90965087e489824b043d1a6e10f89128d33241c3f5859f0b751a5e15982ad08f115c6042857112291a564868163087a141a15ac2b905691a460b183ee8d1719a4338c8b31135196e1b3836308f918ee1b2849506ad18e60d1890c8c6f22a445f86359142270c44e46339032206c23d45bf8b7e241a318c7a90f5611fa2e1c5c3120d0ad615a84788c5f047c090847c8c5b244424f809303d918ae3aa875908f50c8e192832308f1184e48881f712c607ca308c817122d0f1e48a8781078e1e0a245c48b0cf90c6618d831908f1183e17d830108f917ee6b38d768a1314245f545f98a122fa22e9c50917cd17462848be489c3138458145a589c22c022d0c4e115fd16362708afc8b17138457d44eb89d62bd22c4c4eb15e5161e2758af08b0b13ac577458389d62bb2277c4ef15ad16062778ad48aff13bc569457d89de2b422b7c4ef159d156e0058ac68ab313ec537455789f629b22aac4fb14d5) (ReplayFast.packedGroup 6 0x258c5be46978d2e25845b346978b1625645ab458b8a0a254c5a045058ade162c59643198906004c18c85048adf160c2b78b18805f003c0068481009a1a5c017457b877a1ffa03dc483017202040e8807a8a7b1dbc2b184830cd615dc38e453b891a205433688188a731b7c2bd44d5900614f2269c86d0a75112e474853882a3112c0a841cb89aa072a0a6c4d3029913a627489d889ef13a455284f710222af22c1c4e90b06201c55345f98bf2255a4eac5f913a925e64bc89d493ff33bc67e49fd99de33ea4fdcced19f527e666a8ce093ef335466f49f5995616824f9cc91194127c66478ca093df324464f49ed991e327a4f5cc6d190127a66378c7e93cf312c62f49e5989a31824f1c50b186d14265d7850893c32ec428449df970e2e6a4eecb5d16e1002e0058b4c93b7002c5a549d9954a160a274c9d909d229ea4ecca77152115666a785588b4b35342ac45899a9e354a2c0cd4d1aa5137e26f8b3489ff137c599400b89be002c59b44f389fe2c6a26fc9d90b0216942c484df09e62b924ecc4ff163d275e27f8b1c8ab335442ac47159a861c524abcd3312ad27566988956931f34bc4c749d39a5a263a2fccd090bf125e668385f88ba734142e9495d9a06174a2e8cd010ba1168665b85a08b1b32d42c647b799661edc4ae8cbc8f6f1edc663450b97f6142a2c3cbf90b0d16165fb85848afb2fcc2be4509978214222a8cbbf0aa115365de854c8a972ee42a5496b971a25a65bc896396c625865a98959967a254e594858b8ade2c522c1cabb09ed15be40889530b16160c56e8ab90add254e5828b0690232a8c403ca771519068e50581a28bf728240d145598bf615644a98d5c8ab315646b245fb8bf6201c4a98d5a900f15646b145f98bf234744ac8d128bf3201c69345d38ba6346c4ac8d108ba7201c69245d18ba234644ac8d0e8ba3201c69145a18b42257466045a18f6e332a2c6c58d12ba32fa2c6c7b71991142e2c685a10a1630222d0c963182d16364b08c248b0f161c2c6850b180d16364b18c148b0f258461145858b0a161c2858c048b0f258c609458592c230822bec57d0b0a142c601458592c630422bec961183d1426284857d12f22f3a2bec96917b915462fc855112f22f322a8c96917b515362e9854d12f22f2a2a6c96917b1152e2e8854b12f22f222a5c96917ad13fe27f85a109be2b842c344ff960a2c2a27bc4f70b1a16142be8ade89ef2c1458441a38aa2068c27b854d09fe152c4b546278c4e243a1ecc3d91232204448b49d19a2a111468b4561902a18743348614804f09240134143891a05740a1455d890615842ae45c79232126c2e34935800224d2047c483015e023c03d48a9922623844544817891a205a300c483012601ea2ffc849109618042ff49cf89060204189807a918f12340af81428e53231448c88c70d22244236cc2490db1144600285108a4f0f241e685270e5125d61ac897506b5268e2d886630a1d266e03e806f06ad2526038809906ad21ee1ae894906ad16f648385bd1336170a423c7d313461f6a08ac11502311c463888912815b12b405643ef87de2462340c681121d19fe33f890e8d0b1a1448746e7800e1b9a329c65312150cee19d89148de3000437844d789ae21ea410c821122d20fe41f8918908b211c48c48419082246241ec83d1231138e422891889b7136c27140ff81fe241a2ddc5bb120d16e62dc8906901316f448346b18d62244a356c6ad122509c600082708af3025c48285788f071e0c48a45538006154a258c4b110112736246814286730ce448a433d867a245219fc33f12290d0e1a1891487a312c41e84341868224524c6c48300f503e607c89068207040c48340fb81f6241a07ec0fd120d040608089069277120401741a5834a2432155c00505550fc61f8891887ef0fdc48c43f587ea24620bfc4af02fd066e0cd890a832b06544854197832e242a0ccc19912151856246861483e307c448841f383e624420f7c1ef122107d60fa89109047208c48b4825904a245a327c64f12151926324890a8ca31944485464b8c96242a413c827122d23ae26d88ea8d671acc489481d8cfa243a35ac81d122d044e089890882230444484421d843a244a2f3c5e712111abe241855c8bd717ac48445e18bc224222f4c5e912111aae35a89128bcb1794484457f8d5e244a272c6ab1225002600484e487f70fec20089248a4f26e43a144f5922e218c45e8604807b00f4293890a89bf15fc26f8abf15822adc55a84dd1276137c55f84dd156a2adc56085f512122a845528a8f09ea29cc0678a749277241c0938909153e2a9454784f50aab29cc2d78a7489bf26342aa8aa1153e137c2aa8a9f139e26344e684f5152229dc2a881a309ee153427f896b0a96282449d8a0a939f155454f898d120e2a2c54789cd09e9137e5448a8f09be13d24e6ca73016e29d2477c9130d8623ba4e5c3590cb60d941b081bd038224920c9c193121513b615e82c308f1032e48c84a51232058c27640c78196031c23c49c9920e1af42b685be937b24340ae85068e4f241c291872692fb1f444dc87d68daf109c21288e712fa1b5a4dac90904a2012c08846e38dc6245a3d9c0090986139208bc11712111ebe3d787b3124d2646213897d084925ae4b58a1c8aab1554554495792ae34ea4c7c9571a7126362aa8aaa89ef))) (q (ReplayFast.packedGroup 6 0x27d64e88a6893af2a344fa45d193a217423dbca8d0f6d1a5e2fd89d68a972a3c2a54585951e16120d1c5fb03461a5c5d44587951e161a4f1ca8f13c513fe2fd84fe963b17ec279456f834617ec2b744df8bf6137a3b7c1a30bf61dba36fc5fb03461b7a54ec1a30bf61a5c5d1458b8bf6068c2c545058bf6068c28245838bf6068c2c144dd8bf6068c26e49dd801627724bcc9d112f117e64e885f893ab27444ea45d393a2174a4aec9d112b927e654e89f893ef2a744fb458d951a16322d0ca8d195a168258dca9d19a12c6654e8cd28feb1fd44754b1782c2273258ac919161f058c0fa468f92de2d7c5b4468d8d1e1a3423f4b0d877a1fec1498352961724241dd81170a1a0244026847881ff040449c80fe955310f40af85068ca722bc554464d9216194c4d3864c95831f9c56045718ae2243a584c4a512212c1e55b85f5156913a648a8c730f8a13a2582c911094a058c0f74b039016285c4124b0192262bfe121821c95fb33dc67c88ff19ca339a57dc6fd08fd2be6485851715ef1b243254af5834617ec593858a930f10cc210c421130e108a17ec2fd05fe2492579c72115e31f8c3e94aef88661092576c90d04862bae0b181a695d3090c34d4ae79876316c62e8ae58606310c6138c2e95c3315c62c8303184e21b256dc71513a61e7c571440990a2102448c49db8d76243a005c5fb13b62b6c5928ad915c2002a56dc4ff00152b6654c8b10953b33341ec8cce8bf72b6448b862715b5068e0d18a9d120e14942fd4a8d996232bc54687f7120d2b8e6aa855895c313cc26f4adf92320a4c56ec43b07dd21661168a831039215e42c885708fd0e961d2838c90670a4c4194ad7877a1fec1ae428b85160d8c43d4ad5956e049c55a4ad3872a0e32568c9170c460a9e37b860484db0a9c136847a959f030c06087d2959b0a4c1d7835c8b53169c2d4847a95970134564c03112752b1e2f382890bc113c6278856d0681296e48385ef0a3e296c562c99910112b0e2f885f3124d296e52d8906958315b43034041804a010449d4abf8e8a1d1c292886503252af648386c90a461baa432c865122d2aee292893a95732434027890d088e058c2834347903a0d1c3404ab3851e09c2558c03512752abe489822704352ab6125890895570fbc1fa828b01d611f2554c80b1139265e4cb8746954f0c1423e4aa59226090c10b46f38de61bc20e1cb3903862cea27bcb270e3913a663b8c87192d137627484dd09ed2a8e0418a009507089c541890e953b17ec01e81a2953730bc62149499672195c59d405781fe03ec4a4805708f92a6659c81b5167525ce649837119290fce48c83f312e60fd230fc90b0c3e195c3284a97921202540884119823224b43174a9582422422193c787064e181a15dc2c1057611e2549c1cf03a211e2548c08901592a3e5f6870117dd12a646284a912312a3665782c919612a1e5c4868d1715265e4cb8744950b188c42786b49507189448541358aca11ea099cab7156a04cc09a847c9503185423d434f869e1a0a53fc9090496044253ecc7b14f7322c64d4a79857e292a53bc9130496085a505c04f141529c6122870c94df187423d429d8c960a743284a6d99b629ae6748cf694d325e44ae871513a616043cf85a494cf2da45bf4a65887a107a2b5c56b0f110a8e483851f0e82292415189990b81298e2b186ae94c318141a7882694bf1bfc52ec73f053e1d1a52dc51f0bde170252cc9090bda15d42f34a57922a1bfc45d860694ab148c431873e8aef15dc3574a53886a10a2528c9070fe2148c5264a4f8bde1bb2526c9070ada1b242dd4a4b8886107a399c911094a058c4c547318e621ccc4134a4985460a7c40442e1903a0b843414a47920e17b42b385be948b245c50b8a20948702ec05f847894831b9c35b4a3f8fc21fbc3bb4a3d922e209450b829b14770a843244a3983e2257c0f94a37941e069a206c40d124d28d627289ab0d6113ae28c84ea9467025c04a85e0816b0ecc05a838c8dcf18fc31e847a865b0cac19686e69463146c2754a2f82be2732516c9150aca22ec4ab4a2b8b56241c35e85ed0ace1fac2df496b818e25aa514c2cd0652179a513c91711761bfc4104a258c7a205a4abc9150dfe255a511c9070ad217b42df4a21922e209c41286fb0c4611fa1e4c8250792181250fc7df0fd21dda50ec80d101e11ea50dc6f70de106f624f84ab113106de0db81bd0cb528660e78142942f2134427847e8abb15cc2ae4a1587b20f4c48b88b1113502160428a1389e2241a508c24904861ac20fbc91103ea25340fb4835921a20d431c4a0f847a094c4924a0d84ea09c2505c031017e24ea504c1d903ae11e2503c6d30d721ac2502c1ad0362196a501c22704661ac21eec15d13990f6e1ee83db08f128060d681b108f92766066896b87660e324b4c243044e088247bc8f7123122f645e891692c706c40cb47f39016245a1d1c03312750b261d187f312290b1e16382c908f12586409881508f5256664d8c9d0f8a321c6388c7692af24543f186068207241c081894301f9254e63a8c8491d3314c633486d985630fa2becc2b1889152e2a5857c90332e3c5d14811971e2ea2403cb6516f5200e5b28b808b17162c5aa456f8ade2cc23ffcb1716611dbe2b78b2a8e3b2c5c59546df8d2e25ac5d246978d2e25a45c846978d2e) (q (ReplayFast.packedGroup 6 0x1c1c2a78918828f11bc2338085098e244c2468147166616ac48485b30b6211ec235846108361b0438981c50e0e153c48c471388de11842638913010a12340a38b330b6616c423d841b0e3e1bc2360c55b0e3e1bc20e2c55b038a1c1c389455b852a21ea20dc5b3091a16c423d859f120e1c0437a8942828f021424684c5098e244c473846b08ce11c42378b8d0dc21f6c48381470836027454a890f0cca1ec4124890d0886156c0d38051009202ac484847d03da025c531847b06f61f441438ad6828f1f6c26284c71226239c23584710d82051c5b8890e828f242c5ab81468d832734360890c97230d644b88356971f012438b47db971e1f6c5c88701028e1d1c4854b9188d611c448881431219269e1628b7c828f051c41047db88d611c43ed846f08c202144a18b8f134e11bc230808512862e3c48b86ff0e8d269e4858147122e1bfc4104943922a0d0c4a1833c8fb7269c4e64155923205543ed815513992e3e48788b1122d2e365c6890f1162245a5abcb57121d21e648986e710f12e36263891311ce11ac238890f0cca251c4858b8d028e245c41089b31049251e12c8235128e244a5c6c9cd0d82243250dc0510f491d1e3a38916861724240c3c09506b102161858187098a021448a875d091a131c48988e715e6286c23d4b81921a07e60fc8b7d921a012422182f100be1c5a50dc90f122a1d7450d4b79808e04525b1c917115e202c3a34b29813a03540fa4a958d7a243a509c6bd0ada16ea2b8c5711425286e51689168b6b242c21985b4934f1b0448649478d761b9c35647db9232035c1fa843d12191d1e41089a7104d16d601d819286171c7c0c384c5010a24543ae84c71226239c3f187d2830f131c489846708e216ac4848911030e262c486418782ba24320a9c15f07dd021604284431219043e38386f0820322c44524085821e0214263891311ce12d425e846b08ce11c421282b1084a061c48581530cb6123448987471666167c2da85ab0b6616c454a8909091a11ec162891710c61bdc4e8829506160404016805907760bba3a3c1871216054c32d894716f22732185c7ed0fb61d1c023830b05dd251e489809d121e199451a8249171e010c2ad493d9026071a0e2c707038907c648881f5128e07c2384c90d034a24f40d34153921e244c3328153139a02ac5c78a350b5624340d281a7127a24220c3c425058a243c3848187122619942468a1b013a2e0250dc9cd01ea051c59985b30b62245c23d88b112c2229437b89d110420a5441683ee8e132df432d81531399103e2cf82418fd61f4a0fcc05111e5071e38f8a1a838b1c241f74187838a071c08440f592262e3c35886bd01ea2d4a087c48d098a131c48988e7096a12f42358471082a103c5b1890b16f227341b2818703f22e345c88a350b3e16d42d5890712122ca412080ab021e196c021811a8483069c120890c830f244c0848189122e2e6459985b30b62061c23d4b99971e28d4332890e97232e3c0db890c971f09240d34b8d8cca243a5c3c25112212e0648881431219061e38f89d10212061c14a8330854f245c23d8961054d2de6360890c96e3244c35d8665120e1ba42cf87eb0ac61ab446886e696cb11ec31987070e3e1bc20a9c15312192d8e5b18b65013a24340a1891096cb27340c1890d009206925b1cb7d139a196c0a9890c8d8302740a1891081eb00dc4834085898e244c25e846b08e203d4207808516ca2d8c4ed890d16e22de4489890f0d7a1b0448380370336027402481a496f32df44e681530cb5021626389131216276c0428b651296245a5bac04705d92d8e0428b63121a050c4884b71835e28041bb837312052d065a0890e92c70944283441b921a050c488433185e60bdc480893f12fa03f62d5890881eb0214263891308d611c45b28b8108d62de426284c71226239c2468b650662021425a84bd058a106c48780f5120e258c2da85ab1212048407e8b751296245a4b1c48d010a244c5b280f5120e2dc44878913121600dc4b18b53038a071c0844b7996f210925c0cb811216276c4a589168dd3241c29186e897032df44e6865b02a624325bec1450cb52dee40588c511492a562cf85ab152a241a5bcc44312192dd64838085121600dc081822f16c6065c0e3810896c7243c0a38b6281fb241c35d86c1121600dc07e4b71810a244c4ed894b122d2d9e02181a692c7242c358890d049206c40cb809d034d03d648789130b3e1fac35e88d1119a1f4c356847b11022434137863f103a1a644858b3d01ea258a5b2c665121d2d8e40e8b579162245a5aacb3d032d2d4e35d86c103292d3604a811296971ec41248638968319944a54b3f8a1a01c40884b3d8c4e245a3bac7750ae20cfa599c5b30dc100fe599803f166f24b423e40b7816e16bc4844b35918a1c2c45243cb8e8e29741e5847e8aef169c2bb41d583aa2442599c909023e022c08b4b31861a03041d78ad2965b0eec04a8352924317b44904b2b9162245a594c123024a24920bcc17908f92c8e48589170c4a219c32549cf8126273a590c9070b2e16fa58fc4d1098e226a546c4dd0b062b5454f44f5922e1bdc27a4339922a0ce44bf833a8fb71fb41de837d0fb503c609780f10c7129a635989a50d5527464b08a1a8bf7245c4e88ceb13fe2bf453444f38bf62c9c486890b16262a642798b2f1685) (ReplayFast.packedGroup 6 0x2d8c3108afa83830f541eb86ca837306e40e0865a8fa31da43fd87d097d7145c2e14955922608644aa821c94f3133453c49df93be2ddc5c14bd7922e22c43024b49862a0c344be4b478fc61d743ee4b19921e22c4170444d90120b5c2dd440d889a1032574cae912252a3e2d686ac946f242454f855509b927e6627874f18a127de486836506c2281451b45a18b4227e22c2c5a113ed15362a6858489ff13fc5a344df89be2d224fccb1913f1161e58c8cdc8a17161c547850b18712f262c38c348d9f161c619458d99521632365c0d11791165e05b8597121116be05b85af121108ce365890f0d9e08cc48346cb92161b2c48745ad816e16b44844aab95562462479cb7d11e52f1e1308bc695670054559454f9362153a548c0211521274612d89d096072c0c48b4bcf875e0ef41dd8be712112f0e3f88bd696470f7c5e74a6994d2244a58ac433164512a648888c509522c52565c0b1159508b6113822d1506192a503ca07122516de457880b11350e8e15c83a28633246424e85b6801b003418c476b80962f0a2bbc76b0aed24f63b8893c945f0f5c5174a35946a244a5f4c6610c3218f430a47ff8d2e1ffa5f3c7e70b2a1f5a08bc9090112045a566c30d15992f9637c878897c71ddc2ff86c70b7d2f8646288a297bf22cc44f4bdd87aa0f5c23c4bdb8cca226a5ecc22312052f5e2b68bd58dfe22ec3c44bd387a62462329c757118a194a5e7c3d907aa2f3a5e8c90f0ada1b244a54bcf9232168e462863481871f6447e821b0b46030c4834bcd994e16325e5c8bb14892f1e5e389169277013c49d4ab387b62aca5e4c0d308f12f1e50b862310412f1630e8614819f03140648478816f02dc067890693af275c4fb4bc381622b225e0cbb106122492029c05312192efe3f387d68f87242408b893f0f852c6e64b87b7963632943db4bbd8fc6260a5ddc12b0bea242251cca3912212ee648385bf132617025d2cba507812bf621e891893ff245c66b8cd919d627fc4bc871515c61e7c4e98afd12b92ede45b88ea8613313c1848c50976331441838c4e975f1d8418889149753103c472c72111c92e96028890c97472ca448644cb8996239c4894603824e180c4834a8d951a168c53a84dd15422a7c58380b31512160a546c907151602dc53a8a8c81ff03fc4834ba182ea11f25cdcb7f17252bde485852315ed0b1e06882c69733241c5458a8c94db2c645364937926e2432120c5a304812b064598ac0840f245c458882683fb081c0fe8924952318bc5484b8d87de05b41fa4b67922e18843024b538ece1dac23d43fb922e22c45814125824604941fd862e95e316ac54a4ac78fc61d7457988d108f52a563b487fb12f928a6179897105e1269e48386c90c4d253e3ae8af08eeb09d416f46c188f2247449d4627920e1fac291880888d71d7420dc7e70fa5101e5c4868d17150fce48582270329016602c805d01f107164d387d6828f02444c640af815e02c423c40f59632336a06bc0951721021606b8147010a1314263891311ce1184235846708de2a540e2841b129e027436089170c4e2d9c4858145121e22c43028865080e24343ae8943122a123437087210ed2243c458891307e6059c23e8a01088603d21f9c87b06ba0d5c59a8909077a025c50387d50fda287c3ba86d50cfe24445638a2907e5101e48788b1122625f45a988b1114a055448683bd080e2314143835c96a711f40018037121a28045a982e110ae285c2034b71850e0d725b3c62710c61814458890e9653110c2834aa98d7e217c475494f88d611c448881431219106e233846b0836027448b880b15bd106e2358471122e202c4a78918838b021424684c712261184235846708de2ccc2d585b30b62106c484847b0e3e071426389130b6212342d9847b1026245a0e2c6f1038a156a54ac665121d153e46887d30e4219ba06bc147010a1314263891311ce11ac233847108de035c332890e87e7215c50b891902c20fca06bc91701ae24340a1891081af035c458890e81af244c483859f152a1ac412480d70a9e2ca448989070b3e2a543588249013a000c55489190c4e241c54a82e1142d2ca6594847c934f1f4c1de89a69553243421e8b6715512cd648c843d07dd153e489859f152a1ac4124890d0d5a0274246800502aa101c42782870a9e09ec3708b35114a0d7443d844f077a24245b887d68a9f167c5c6876906ba21ec2a78356971b229446281ed06ba21ec2a74b718da628fa2a7c097077a242449085e8880f246421e83f482ab101c428891881af244c483859f112a153c04e8a950d62245c48682491016246421e8aa907ea069c20380d716e1051e263891311ce11ac2338471028e22545c68147010a1314263891311ce1184235846708e211bc0aa89171016253c48c4b8d920e167c2a7809d152a1ac44868249122e202c48c843d15520fd41f781a701ae05b45b8c04308f9153e48b89cd1016153c48c4b578b6616c423d494f945e24323edc111129e044a3dac7ed0fc60cfa389c9130b66251a0aac895112621fc48981550b6616c4319809d15bd055604e8913121a1f6c3f687e306860cfc3808571121e245c389880b0c4e218c432891902aa2074485843d07ea05cc23e8a010f691f6e3e9844311f6219436087128f6b00dc5a94713922e189c35a46c18e021ed44a141c5838a)))) (q (q (ReplayFast.packedGroup 6 0x33ca1d1cc79190e254c5a78c968163012c05883a295eb2bd423c4ca5863e0e5c060838c994302543ed4c9f8606309a474c86d11d132763ed8908928b243c45d894498232e245a88b8a8e07304448845bd8a3a17bc2de46f38e061bca60dc7bb1835326612481f4992b244c0668a768eff1bfc3bf4c9383aa074c3564c1b93da275a37ac59f0b2a1bd4484429b853616fa0cfc19f022113662b688bb09b1295e2b68a5692e72d4423e436f92e611f4649836f19291d5e3ab8c1a95c330ec6188c4315c132462568a00980f1bfc3034b73922e098413286231605267648b86fd18c1247e255849f123d17ae4ce85ea847712b423f42239226088c11d821c96bb167428c85ba969f1f146384af5864624d24e9c9d30f3d27a62ca87fb0fb1234e60388d313d11eb646987ac8a13301c469850893ff234c4ff45fb91a617ea05bcb4f016e2bd24fac8d313e923a660388e8834702dc5a781a293d7301c4f547bb980e1eea2b7c0b70add1dbe05b876e8dbf02dc5a786de953b02dc5a78a9c8b1702dc5a7858a8a0b02dc28244dd816e137243bcb4f10ed27765a789dc80172d3c0058b5d16e51c5646987148f3f234c3cf4c69980e31a25adcb4f16b52d665a78b5898d7301c6354a578fe2295a01ac59312421712017c035005d31b6044811295b7234c4ea8ada982f05542568856970b2e1410a8c6d0876084405c841f09da245c64882931016305c0b08910982f305c458890e99232b7c0af890c982f305c4e68851167a2fda647c65b122932260aa83f0990b129459a4c818c3a2f5a63fcb4f016e1dbc43b8ad90b152046408854c97b722c45ed4c75862a1d741a0405d813201745d04c6f87720022636c3d707aa2472271c6ff09c52f7e3ae8bde970b129448848d391a624424b7cb8512dd319e2b381b98dda26520dbc1b7037204224cac5bf132a170a1a7c36b069d2d4610289108ddb20743768680969f2d3c0ea8b508d1f2ddc5c1868e8e97313c3a58c5098cb03d46744c6384ce098c50b891698c3245c4268826903320642a5407b81260c4c03d42798fb209e42dd4c5f92260914067821698ab16743f587210fa9253648b884d0e8d0d6e1ad894d06b9314e5c4820117152e664898245019a085a4d8c1d51362244c268895094eb2194211477b877601443bd4a73893e262a3bdc44305620bb22bcc2c51495155605b8579173102de5398a750aaa02dc484466796d62dfc3bd41d583aa199c4894c11812a3042626c6cf188d312e48a87f10ada1dfa4dbc479119f024c1a948cb8fd6241a39dc6610cc611ea2c1c91d09f115e62c184dd160e2a8229cc5190e421fac3a244e3922a1f8c3c343db8866108a0a9c91907b60a4c0a944138e7626dc27142cd859a104c2bc88cb0a72233a622c11f02562ee2620c59d09d530fe14984a516592fc604a8354976715345c98ba695830c3c23c497f81d211f21aac35312fe0d52451c8a311311546560891480fb0cec03e83428a9b2ecc2a645099766277c5c28509172e278c5d589e70aa21eec36789ed188e275c62d89fb18d62fc44fa454b9766152a61ecbb30aa127865d989e098732ecc28448a3935e228a453c8a7158530de48a847d0cb609dc1a04c358b2a1fac3ee4c338c462482616c68d03ed0a0e187828304e130ae4898243042d2a8e1a1833f04ee2a8a2e3c48709122fca1f7c9190526171c05483ee89b7122426d47619226131c4a84315862a1d8448a4c29877a2b5c03a8ba080d7019c03581ec87f3058c1fc4c2580ce01b41a9407586ba01d41a944a78936129c4504c2387220c341c64c218faa270c3ec4a6d91661d5c44e49e9985e312461089e518d627a463d89ed1916275c64d89fb179a29b44fa4c2198922b9a338c75d0ce1307e470876911312b8e2c986bd0d6d1eb663b8c8d13e6275c4fd89790e2a2b8c3cf89d312ba33dc67480f5179a326c4ac87ad19053076484805102351026458890e82ab0554204847c98331a34487495192262c044a88aa4950f2ce432e8b3a938b2a1c487477b972a2d7c40346b590ca1ad23bcc77b0ef2181241fc919107a271441f4aa78ff63062083cc4f18a2041c5534c1b915e2dea2a7c54f0cda2d5a60cc5a908f61c843ec4add922209140f980a703d90fde48c8add087602a41fb4c1788760fe260acb5712f9304e470866f16f5304612281ec95bb2b7448c4817902a205a38dc60f0e352cd648c816316692bc64708af0981f19ac287493f85ee24fc1794c0d8cd219ac23d4751989e1d446284c0b888e302602882ec976b2464223869096c7243412186949327241c5b1899314452ece5da82331765137e26f8b27165d301e6328c63062a1d8448a4c05921e22c440e4c038b3613aa540c961150130062cc850e97ff245c31286ff17fb1ad42fec9c50c0917de2fb85fd08fd2fee2c9890888bb22f422e88a081f3020c07c809906811a4648c849d0d212fe6057800c97ef245c41089b31049199e333890e97eb01441db82ec97e706cc0d7892497e331ec67b8c8b19d2326c5e680f494e32c4c3ff890b16862d1454c8b250e39201648980c1044e086e48988050435106e259841a8deb29c448946f18dea12cc3784953992e32643d68c8312a51936485851d0c992fbe18a875d1229193614b864c97db1bdc52a4b63920e15a42f685c095f7245c4578a171606) (q (ReplayFast.packedGroup 6 0x15b44a24d4590c618943714d438cca23843384bff922e218c5ff4d41899a108a69fc4a318dd34f63328d3b9166340a165c5e5059615021fcc4a505260fe269cc91710c6186c40a86e29a6f23b412889109a6b11e40278694880b06ec23e43ff880a0ffc49246b5810a13b22fec5fd0d691d5e33287569a67094434a4d318ff616ac4be4d2f82ca141a696c6bb121d13de27b8d2b95b22d0a1f7c91909360fba685c90900a209446854d2799fe25723a7c74f124d14fe29f847e9a4b245c310884f104529564728a549a471884490416f82ce05bc1794497892e24921a5c91909362b7a1a4c34b06920bb2007c3bd0886246400785428a83212442585409a43125c63745e180a601442f04a7d81262e42535ca6b0d9e29f268fc8bb18f93476488849d02c607b268dc49d07f12c3e488849d161d240635d873b0d59003e48c804f0092126c149800f07de24041918c289a331f8c47287d89a2f2da45cd8ba69a2b10cc12b44f78ffe13dc5a24d0980463422286c909014a1432689c7e311ca3302688c9190936003a687c16702de0bba686c16702de24fa685c909077625ca3cfc443083d0e8e64183a312b21edc2c6879e9a1305c4497430180920c045144d07875e0e32682c6650d762682681c89f138e226a4d0c6ad13421aca547c215151d067e48480c7033d340635e859f0d592e4e5c98b5892eb01744ba4a7d988e29f2509c9070a3e17bc404459b920e166c5094cf3920e1fc46794c4b8a3e20225efc8e117bd26ee4dd8c4a99fb316c4f543f387e6242a5e0c9f9000e2f0267dc6ff0e7d33e648981dd018a085a679cb5d0965233e48d88f88ea3041c25687508b13335c5ad8c8b13e2275c46745598b121562677c443121933b65bf8b4316d10d1e1a3890e83472ddc0d14ce196b2142a3cac2950f2a0d7266fc32707961e1a3e4c9130d961f22667c85b1092209a5a3c3bd168d33365e48c4694fb316c53e4bf98fc623845fc408f83b2023a1a3c56d0d7a0d1a118c23109b51eae48d8af48ad71eac2b54cbb943a071c23d4c7b8b0a31ea650c865086606822b4c5690f561e22277c9070a3e13bc2e04c858c3a2fda0c3c49f030d31f623d8a1d0c3a181230bc9110c2b127c0eb8cba8b4b185c30a45818b02169263dc58d14d52ade24f83248bef2adc2fb8ab498d7146423d4a13920e1fc428c8a1289b3243c33086bd09b1310626e871c987b316c5ad4aff95fe244a5fcc7570a9e1c7c38389d097430c44084835890db15f45d08c3b10d92a8e0448c9c919f31dc4674153922a0e7c551400f8026003c0a940f9920e03e448a49e1802600545fc46f18e3e0974378450b93c2142a61ccc390a15278e4f089e28e2b30e44f145898e2a16222c0c7150b0127ae63589ea975b31ac63e4b5b98d631ea27fc4ff16b5137e26f8b5a96b32eb461e4b45968a2d62255c4ab122106e60dc890698271da46094c298ff630a2603cc07122916f62de8906969f2d3c48a4b5d96ba241a37ac5af0de929ce5398910978f321448c4b7984ca2f1a548c01f1521274612c89d0846f08cc11b43e387b20f8a52bca5712292c5e4ca8906920b1c84620441388262462141c2730505052659e81488a6b014c29a414b967a052a299c0530a6514be02989050a5d14c6029853087470e8c2744a09999a2c5a2a5cccf0a9526d6484812116f104ce55b8ab5194204ca469c6cf100e234a258c5ff09621dda286c62f0a19232611982270d59067e4888909076602540cf89b51411067e48483b3122224241288095033e29ca2c8c919082621144648590953b2a742a548cf9936321c4674cdd988e316a636c909177631b266dc1ed00e607d2408cb93102115365bb86668347068c2a64a139426241a36dc4d30db517ae48489210bd6248a66ac9ed1916275c64d8bcd14d7338c48c891719ae23fc5354cd38c622f0a668c913048a074c10b4ccf96be2a725f1cbe3120d29b66068a6c9733244c2648b9898d30cdc490479f81ea33646748ce719ee33d44ae879e9733074c5cc4a7d98d629f45e64939833224e40cb4c598d7e23aa2f3c0970bcd13ce2798b5894e329c45ac4ba198b231a24c7cba106b91e7e2fc85d10e2a263c2c4879f0ab1333659e8824805f03240174cc7998e24220a3c081028d328600285f68337066c59e86048fb71f6c484497399422422100c20112e51f6e04a82510fb52e2e5c48b8b080e0814100898099972e245c582050402183a29bc0530a6d0a6e14d85ba998b2c4c485890d164e2a646624c97861a04241ae4a37946e15545658a8897572eac61e4ba180ea017c5d04b4396862d624dbc321136d233e5e68c9701ea1edc4ff4325864a233a559c323156611e262bcc5718d13326459866b11350fce01d83f2998f09442a445418a82285a662c71d10ed330e039809b172133061de838511f932fe01e803b0e7d32f617d82aa997705744c548d39022234a65cc87716d532de0468a38996b21dc4034cb3861a32c632d892e93f3313c62889f90e9a249a657c98f0f3d32b66188c429957315c6348c76860b313c1828c5095c32b846344c07915e301a654c755114924be1ae8359050e24ba5d3cba70a99329e23e860f055505e61ae807502f131e6146835284e30a3413846df8dbe152a535c9fb01ea29ac4fa4c178a3e1d025a7c6ff115e0c9a4a9ccf1182e) (ReplayFast.packedGroup 6 0x131426587d7077a1f4c26389130cca11bc233872111ca28b46ce82070dfe15943be8788840f11bc2308147128503ae26284cb0232260c3eb83bd121a110c02880eb0a1a094448841999226199435e890d0f62014412488f314ae367402a89191a66244208cc917098e244c2cf89070b56242408c8acb000e066423c8085095a12345ab85b10b66258419783330df222c42198865040e2b4447289d1078608ba199c98919de1092197c00708de118448a8147128508be52f847e8333131c48985ab1212167c48385af08de11c448b88b1045e06642b889568233131c48984c50b5624242cf89070b5e11bc23884cb058a23f408c832f098e244c16185ab1212001c07f432f866616c42d98665091a2d5c48b89d10f420cba199c4ed13c2263448a85711166255c48b432f9162258445241198586131c48985ab1212001c07f84c712260b1466085ab1212167c48385af08de119c238835305d204646b8890c81ff022c04880fe8233046448442738cca1aec4a5422f812227820ccc0911319051e238813906ce03fa09cc09113c104de057876b028e11e207fc08508f1001e4c4800701fd048e59e8625033103fe00b8011002a2bd202ac8b116f5001e2638913121e199402a8915000211bc2308467098a12d425e898909961c0409b813904e6245c4588007121e015448a891704e604e409b84c708de119c26284cb066619e2003c007003e048c2cf85af0b56143c48389090c5e03fc197839b10f62dec48c835d12221e3c1ff4123922a0d9c45889130cca048c54a8b91011a2442091c909077621ec5bd891918162432003c917116209cc09c81370e02244c3328001119209d41398139026e1c040008913000e16ac2d881231211001e11783f70e4226e448b88b1122619944058ccf06ca0d84486844311f62ed44cd8a911206242463e80070ee625f445287f918b210321fbc3f708fa181c488422f921a110c117893491931ed446488b10b6616ac484887b18260fdc488860708f9232646483bb10f62dec48c83f708762dd423e48c992122b5c4be87d511261dcc390847b121a18742218a9117ad08be1b083651226199448b8a91140222c44058bd70c3a189421288c9085a240c3f58907045e360c4888c0908f923263e9873f0dc21464137890711922d2a604c15713ed2ed61dd8c0896f71da45bd4b4b997e066a548c8650849266e1038865084924d659a89108f23244c33286bd1695048e197891702721c0400085b30b3e16bc5ab8961120e18745eb886501fe048c4868109086e109233cc9130f2222c4489866510f61da45bd867912311e4648485ab152a2b5c4cd8b91012e243450084430f2201242f0847d0492069c0ab89108f2320d448847798c0e244233cc3bb18162432303c90d088635a2205c6070f0e19e43bc840b1041143e48b85b316ae16c44b0861d10410d7647b890c80ab24d409c8137098a1d74000846f08ce131c489898909961f8c2a7879100aa16ac4848977122101563f1875d0fae0ef41ae817100aa110c486405592261d743f187d7077a01d402a8353121e0cc604b875d15e6143c5638633084a245c30e8d8e80ab24641fb843b0a8611f402a83308f2324d44c48791098a1d74263891317f2245a3c8c137121a2ed4488478f83f62a423bec8af0f1e1e443be88a50d5e25826d1c43d15dd24d62378934807f2424488809504a235c401f434f85c20d3c23f4da1921a110c0288d48974b2e943584d9f96a22a424bbc49f16590f364bb82ee874f0e9c1e68840926b0f7c49a4099813201c41ac4d539aa6243227bc697121a2c9c59784f69b3b007c00c808b0cb60d626cdc9070ada1f9c2df4d99837624326cbc47b0b5228c26cac3670116047c0564d938aaa1a5c5978b430a9936461eb83d514850a4648c829107aa2f1a6c7c8650dc5363667b8adb92ba2b6a6c5c8e10eba226a6c4c52310c619526c3c90d034e2e3450045698fe215a26c2cce3106233926c1c90b036200dc0cd4d81886e35fe2168422826b187409a4d7d886e108a6bdc843123135e61ea88429aef0b143a24d75852a325a6b9c54d16b124e649c890a95b7275456d89d311ce16023afc2ef12f60bd2202c9150ebe28b20e1cb39167624340e184049ae324440ab898a8e13028c05587089adf0c54186884692d70c344b54115920e242405783bb1212014408a8910983f231460f4d6d8cb6250a6b5c1d5185624426b4c1b1009220d25dbc9130d962a4c615467f921e22c433f47e58fca2eda6b3c90f1aca0f646a183d317fe24626b2c90f1aca2ffe5ff89169acb032c48849b590c633ea054c919121201442218163022a26d41288319093a2e3408f80a908f916e63738d048643241c3f885230b7105e61d78049009e0c840bc4d63915e358a3a7c8e5186913ee488816309f5154e32e85528e9b1d343a74d6392c2226a6b0c7e311ca211a0b4ccc303e503ae0b48a1a815303ac05481aa876b0ed424c87b29abf0bc40b4c16905d9357614a82ec9a5f09246974d5b80e635426acc80b1231352e337889a85f70bec6a54d578f7627b23cfc3e10f3d35560ab847c9aa72fcc0d34d51940206aa6a7cacb08f1353659f88f28ca31aec31286509a970a1c17b4d4984a226f25b3c2c50fc623f21e5c6ff115e33ec1e5851b12c22d9a6a3c29517e92ffe45d8bfe928b))) (q (ReplayFast.packedGroup 6 0x16ac09b846f08ce262426586d7084a05c407140d5800e242c2638913121e199423384710996028c06a8111121a110c3844111921216ac64c8a3481c7038c4c1406180a2244c0888c9d022616bc48386c30fd6189c4c1812b00c10a06003890b098e244c6b3890c84df09bc48b88b1121d09be0038989121609bc00b8011002a2bd2137c7010c0a07c64318916826f04dc486416b8e020ce209bc4c71226001c48587710ee61b9c44b889308ce11c4265890f0e263414370890917d205944c54007800e243a07fc8970a9d017e02f88f081d71d745f3407d9a1a250c0ba816b127d0186358824911e5015e1b1828715ad00de5be8cb0801f18945eb400d8ed22d92003c90d01fe01f438084c7000e11bc230846708e2131425a89890996003c01b80570eba224c3b88773122a04dc030800d1221018648a8443084a244c48485ab085a219448b8bd7167a187423d88e509021f54488811902862e4403087b480af03ac01b800f01fe131c4898665098a132c0f880571166242409b8914801b110c237846708e212d425e814712be059c5c88367036e02140d284ed05d20bac612800c82cf024c04686b4828f181c22181351962196c1758b91137a024c276406180c211e209bc3bb026d03ae444800f01fe131c26284cb00ae342c4884057922616ac4be4037801e110c03e84c7122619942338471098a2624265876900ae24640b384cb1312131426384bd096a11c4003807d01fe003c233876900ae246422187011226199401b8af1122500de484826f091a02140af8a2f122e0fd459e88b1006e0eb40758147114900de4848051006d09be48481390151059e48a88b303e21ca4488816702c609bc488844300a209440f68d5b095109be578890883e3245c4528815028f204c60a40eb910e208448881f103f60ffa02bc9130cca015448b400f898e244c33284cb001e015c02a8916815313b46a7405982ae354202bc00f077a1fec484805101fe001c4c48057015e00dc04240578152244201bc91104a22a8a007c3bd088601f4237846708e2131c48984c51312132c01b8893028e01642d5817104de08cc007880b122d003e0078d1107de260c3f683bd1232003c1498b0d09da3094030805680b303fc6858910806f0ef407f807d0e02131c489866508de11842338471096a12f44c484cb06ba16ac50387fd0ff200dc13787e30fd208cc35d891505e201640758083010903ae3f189150fd211bc03e87f90ffa131c48985ab077a110c07f87010cca118425a84bd1312132c02c808109da266c0758916806f0ef42218701122619942d58a070ffa1fe413782330d7e0ccc48986bb04661c0414080370362245c0ca88b106610bc6221833280b31f8c48a87eb0fda110c3da81b70cb600dc0248059032a1054178435d81fe342c4884137800e11bc23384711b3a04e404284ed026d0cce0d683ef122e1ddc4588bf7104e2194091433190ca360a140c3bd12221c04684892f196211f448a83710eba22cc3c3417182e2059c56b426f8886244c33286b10ef209244888d09026a11f46618cb6826b06b419840ff80fa1c0426389130cca001c237846708e213144c484cb120e167c68086bd121a1ec412480df028e224c3b487eb05020b1416187d5077a04d426389130cca1af43d88249121a110c2378467096a12f402880ff06661e4209ac9090ef2173c488880904de1b8424684ed0c5a024c09a83588503110c212891710ca32841404333814a272a197c1a105032f5c30e86e08333110c1588aee828f1c043f5890d0886244c33286bd0f6234042cf87190fa6260c1de8281084a245c43288b10332234448485d714c631f400740eb940e1ddc00740df922a1d742a8407d81be03ac06f814701be24343f6800708de118425a84bd0fc60cec03e8343010202140db8479009e110c41a8910828f1fac48340eb8fc62452071c7ed08de11843f587e3120e0cec03e80810d69037e48680eb0eba2454233876908de037c48483bb1b3a0214263844300a2038c4838791140228145b840e3922a001c237846108e2250c09b82c3028d037e26280eb0eba24543b98771098e244c332846f08c211c425a84bd099616ac4868333058a10543ea835d12860d9c0db8085065e13b437380810672038c06f89cf1221038e0ca80e3139e24421aec90d0886244c2d589150cca241c35e87b1004e1de448885cf0b7e15c419e81b70662196a199c90d13120ccc26380eb0eba2204449846f08c212d44c4835d128624342218915084a10b408c891086bb243422189130b5628ac52d842510ca2912199c0cb12210cc60ab81a6865f2434221875d122a22a41248911034e181c09ac1570cb5046648684430c0e081a075c4c7122613144c484cb02321f5c4c18917116203ac484832f098a132c08c87d701d624243fd87d31306245c1de84c708de118423384b513122434488800f101624342218d690e3e1c8447d8a91085a0cc41038915103e04d43714331922619944a1833106b10cbe48386bd121a291c221800f084a202c4328a131489081e4868c090cb503ae08c84c509961f5c4c1891711620ef426389130cca001c23784670332241c56580eb140e1fe42ef87fb0d621afc07f8b91161a051c48c8915101622943aa86ff081503ae07584cb0232260c5658917000e02bc042848d1162) (q (ReplayFast.packedGroup 6 0x20242df851f0ace285a0f8c367067d072e0b285068393111c02883cd18150716485843307e505c61de83af12f9059e48b862511620f220a8c91311c219943898900829f1994458889c829722bc6c54139921e199448786250d762c62047c081011d04de2b88b40825724241dd8112824b18944588824822b0a541764111875e150a087c8e71225040e67b8ce901ea2f34080c7c5193503c648a830f04ea0d02008c01700220c8c24f8352814f219c48b409d877a0ecc3ea408584b208d412a8aa680c31bdc087405d920e1fac52d400d83aa074c31a4007800e242c26384cb1226131400689090b56244409b846f08c2119c2388989121e199451a890d0492018451c81f502ae2bc46b2891502ce021402e87ed038a1f5c1de892e80bb017419f4085868a04aa030c4c712261314006890915e2001c48584c70996244c00689090b56243c3328a350492243448884b5097a027448a8061036e02140ab8b8f0cb502164868443034d018648a80071216131c2658913001a24242d58665146a0924486808500c224444c480f103c6024c22184ed0a0e069c024804f01d2029c23e40f1898e244c262800d121216ac09b846f08ce132c1ac83bd12f9038e34a81a700862aaa053c28308f102764898d67121902162638913098a0034484846f08ce11c44868085013601cc5788b90810b24440468a3880c3001c48584c70996244c00689090b56119c2388085121e24444898665146a2434124815d19b50036006890c804b364c5d3400d800e242c4c4800d1aca245200dc9150fc6245c457886309c62d3c1e5400d826e001c48584c7098a132c00684830036009400684710271009648388ef1309006e0068471098e244c2cf8139120d0036006890f098a131c48980850996001c485813700c2006c33286bb013a2cf4012887f0d062d446ca409d88e226240a1891080c3244c48386e9029e243a00dc57101061ba2006c0071216131c4898d6709961314263846108de001c09b801b01e2003444a89171216038c4058919170e018421e84ed176a01f414780a680c3242c5c380e31226241c3f5809d01160182078c917000e242c312890e8037001c485898901e2359448a801b01e2205448b401b8036186c48b40f1898e244c262813709960ef44be8b5701e2204c48b40f1898a131c489813709960ef44be85b11a26245400d80071216245c312890e814f02bc23c804b0a1901764898571121e09cc48b401b801a2424263891308e2001c4858d2d121a110c26584c50b56244409b846f08ce34c44be83bd00361994487401b9422006c658803782ae069c07481f6803724342378467096a12f400d804916fa1c5c0b389ca801b003426380071216244c487857104e6245a006c4c71226001c4858d2d122e00dc48384c7122600346ca890f0cca2d444588682801b131c48980071216003431e8863121a00dc483813708ce13144c484cb00ba243c02880e3170e0354458890d01e216bc5ab811b0dee24f40908829052a20b405340f192fa0ef44b9891081c7244c2d5897d0bbe28d2053c15511ed0176332890e801b131c489800d0cca243a006c037120e131c48984cb134229a45478249001a047c6ca80730f8500362638a691226132c3568a8f1342001c486803708de119c23884b5097a262404280e3049216c448588630c96146c02e890d001a03a40538051035101762d88a8102ca262c486400d927a0a540008907001a246447b81250229003649e82950dee000412e800d0ab601441dd8b0b00ba1d7a071c911012a28e206ac665020100de2638913006e19944874037898e244c262859f0996001c48588ef0d8604dc3d8890d04922ea44be83bd0bbe018404b8a63121d009609b80071216131c48984c50996243c33286bb006e044401289070f6209243f5809d921a167c38c87d3077a0b140fc40258222132c26284c708c211bc003890b026e0a0406a8913121e1aec33280e308fa00942cf87b104921fac0e24025898e001c485847108c211bc1378281006e044406a890f013a038c23e862f010a02bc0a58151047212d409c890d08f2012c012810301e208da071c0e306c6250a088c4c7000e242c14080371226243c35d866502222d4434188b1122d0446003890b098e244c487813708de11842338471098a132c08880831b29044648381110ae21ba2088c913022224344898b870cca12a445288b1122d04466ce8367077a044419f414f9226167c4778563175104463f6871881c71c040f88bd6813b110c486403781aa001c48584c71226243c2658665098a04dc237846708e2262448485ab146a2434124891101c6027401b80d501c6243448881e30886243c2638913098a001c4858909099616ac48880d501c602743328a35049204dc2378467096a12f44c48111082a34c44be8b91077a04aa01bca390886053c20a8d3112fa0ef401b414f884a024c276412b96fa196a088c90d0b561b5c21283bd0ff613b419289cb05d218e2071c0071216131c489890f1212132c2d58665146a0924486846708e207b40fa8073010a052c0a781cb0886001c48584c71226243c35d8909099616ac3328a35049211c423381ed03ea01cc04b86d5140e141c0d38053008604c423e800501c606240e4865f0cae1974346847f0d061a1428982d70ff217a2071c4c71226) (ReplayFast.packedGroup 6 0x4fc0158478925f314c099453186ce0d8c298492d98a6260420349018ace2c5a47bc56708fd23c648586e711d7218c3128af691a72d6446948cb836e09ba051c0ab0146205a198c90d03620cc2178c90b0c7a0bc2352c6330d4915de2b185768c97148c32548c98da6151245fc2b1121a110c20f48a98492090c12888a9121122de593890d120e2a245838c7e8337147c292847f1922066a0f8c915010607c2455c6250a1d229e115822082a31dc43b989130dce054244dc00709812266488815d14e5225e4588916912b285448c48939b462462444c7730ee21b9a423cc11108d16e62dc8912910f33a44fe8d8c91032c9c27f84f716de1a3a43fc9ab0c9102c626e8555153e02c454445b78eba16da071c90d1232058c21e808d01c521c61ec880b117d012e486804b0db516a62d4886991ca1f52433c90d140a205a15cc2b915612186162843b08490c864838a510d9215b44cf83208bfb202c5ed40a7814e17f2423c4071222000c629847c908708d44728604876b0b143024247848e10fc1da482d89da292a414c4ed083d00ce05e80331275205e48681a7128206a20f7c08703dd08ee4a4823b038512fe25f8d20901b1da4352480583a624423f2c3f702b211f23e6c82710ca108a3e5c96117b51f0e43288f88f6b2d4c03047b396b229aa3d0c311113518ae3158cd28f2f2584458831a808b011408d479190c6003a3c7c3bf0f651e264d98744886f10dc22089248f03167c48385ab1a1624423bcc75d1ac51bbe1dd829318151b1615f88728d471aa4351831a8d7f359c342890a8d5f2ddc333410398ee32344f989d713f6040c4fa435d86ba11fa038c0711471003e00789168d4b23145f089af11311a6e4898a9312a1181631f8a308b670b1427687d500f6232a2c1c5af0d4a1a6a2b9ca8b01ce2a222afc909093e0254128892d0226026423e450f92161b9c32544f98fe222dc42f86c511d5130621e83d3084d125e33286bd1421123e1eb841e87670a1c17a817506b624420d5c25100a206aa1d8c4c105910e362b18b16864f243421e8aea837b06f437042c98762002212ec04f1591096e24784968083010423c42198abe15cc357411183ae076427640ff857e044200fc01f00322fbc3ae8c8f172102be29186c30b8900fe1e9891904ba0f8423b83df000e0e3410c875d122e0f4c48c847507b21de4470891104b60f6448b88af07a6246410c875d11c21f8c37f867f07c20f7c07f88a5007e16bc057891d12fa24243fc890f11c2281c3aa885f064d00fe48b88af0eba244423b8475007e273c1648600807f00fc1f083df08f22b24027890c871b160c489425d92162ffc487425b84ba096c2d98d61052a143a193c6bf0fc90b262b88956807f08643f1891707a624643ae88e10ef211dc2348475058a253c42388fd0b5e0ef401f890c84330afc1e9891905921d7410c87cd0f960f841ef8a43122e22bc23b8475000e24440b88d0715a61e042b8860108f20b0448642c992162ffc487421984320f841ef8a43122e0f4c48c847708ea001c193890b09f20e341648395180e15c44c6809312210c9e5ff890e84330f841ef8a43122e1bfc457847708ea0f64003875d04320f841ef8479072e0b2448b83b3072a0b2448b86ff115e0c9c1e989190f220f841ef890b0f1e24321d9c9b512160b044864219871a244c27c890b04321bbc5418604871b0e343c485ab076624223c8c91710c6148457d478f858211e23c4c6e3071a23845a3452984661af410c44ff89fe2ce426f8b1d16262c444b28b3a807b241c01e8528865f0cbc48b426f84de24323c3c8e51b2d1df669a890c8ef31d745fc476b98fa245a3afc995120d1ca64cb8abe8b17162c6c940258b160092384cd3712191bc62648ca4826f276c09b4125824a245a371c8e1129d1b6e699890c8daf35a44864135826a2432030c80d00c10fe622383f88da3341448946b59a922432356c2bf16cd1a3668089128d0b0ac468a4231874208c233fcccf122d19e654289168c5f1114434431b9142270444d41f983f2244a047c31b011d045616281148c430ef46ae42c18582282a30cc8e7151d175e1618aca8b67096437845b1803a00640e1457f849207b22bac77314c50b9e48682e905ce0a1c50081a48a9f1f7c2a7456592262a4c55240fd84a203f4508455b894612545f945518cb60d6a2a7c513195114c648681b704e5143e4bb89088a1b245c40588b114890fd643088ab07e91396681889b12320f6443844e39a06226c48c83d9108512a64058be08817335c205446f921e189460686c91809119e48b88170c3620941e48c6888c322ac453441585da141c09e80a10d95103650b88228817320c4ac84e918f50fde0d3823712fd0bd617a894105ed0fd636888ea87e725845eb42a9921217b415485e887df0b14221841e86b324841ac43cd9226133440243cb8db21b6c29843c3933219fa1d6c70106750dc65458907153e242443b80b716722cec4a48d9902650d763108b0286b31e5c3cc85e8868b2424490847f0aea17a2199c66511622282192c2bf06490cc60248638864b110c5fa42f19216186457b428f92120edc0288b3e837f06bc0df8502850705bc50042819806014c5d14273921a110c121826f906a069c0248d5484731c041a04237834e010c28341f98afe26b427241f58d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x108c485842f026e25f416c853118e904c6613893d12fa1dcc00f83f30dce036c49a848d137a014c3c340db841a08540318c8319fe137448884f70d2e137c5b7868f0b5a24343948c73122a1f145c280bd0172246c470897d003e0fcc3b9800b13be278c5a487251a52338c2218c6f19462c9c66b89170422108c0c4857301b61fb41cd83a1156a16a43b7848d0a76070c48e8165027607dc0d38943031604c20c4c215121a110c2118915122e04dc0318911003e13dc34b84df16de1a3c00589df13c602e439280bd123634a45c28b2719fe0f64641820d03121c745888d810862063408c81a70e8231d20c4c917026e338c639891519ae245c0e18c750e021e444874131826206244924741814204ec48e43f38d2e137c00584f716de277c4f18c3b1946243466b890b198a195c083833b1836195200fc08d003d070e3e28b7712220d8c32d81c318a621dc1f9472991c21d744be4725921a110c1068049046e26f449a87048e0f238448b80c307b212ac2348333121d1c16486844300320074024827300be28a21acc44305620f6a085c0c307b2245c06480c51236238408584ab0666243a18ac2b107b5043648683bb00a20434176410b8b5a03340598907018603144708705122a018c1068315088a0eec0858211027a033c05087028217042c08682ec862b030c1088707019e04f42d680cd0166241c06480c3018a246c4708705122a2f741ec8063122e0844106890f0cca2f6c35e89110e060c5404a816510f62b740f987250cb621340018c19142e159c273410d86b224d2085c10b021a0d52383c0a10e051c163ae8bbe85970b2c48446b9922e0f642348333121d179632d8277197915fe2f285e9012e15fa061c0c312191abe48b880b0df6102463043f396be153446940c3842a15e410a8a7907e624543f1820d0412030c3ae43f394f208542d686af0af2243c48b890b0c4a1aec43188e1127a23d43ea850f0e6a146c1f946af9222245c35788b1121d1abe48788e10196245c40586650d42018c2d6821511c22d24106814714951aa635c88c88d470a3450646a18956127c450465782ae06b440b41ed922202340f6890f0956127c19946559a521abc3d9464b8d86243c39d86250ac620720afc15f034e060c4e643dd82ba0f740c181a68c5b14342f6862880c708540318911121a18b406285a48c5b24340318a7912122bc2039c91102c608dc5878d1d00e61f92314c6bd12011446288890c8bd7192c48545e382ca06d440b45e188761782131c26704c6291443288f88bc30afc20f45a59b4220b22c8c90d0a83014428ac90d02be1446223850689d7242c29186488933243c3328682883318a42d24413836a195c485440388f623943da43ed80a605945d143cf9402242a1acc0a10a0d0cee61d810713cd0a0661d810719b9018e031890e839b209c4d4882283971f544df87d280c7018c33241c78c4a19520dfc7eb10d104fe485862510c62be2031c063120e02f405c891b02f5018e48b817b07a6246403186a900a9018e0bd83e107be033c4848577123a0f4c1e7813f07b2245c10a85ad037e1fac03141bf978a072c0e389090ff61a8452c88df11b2246435e89170f722d4c3e081bf088624320dfc423037e21941518519142e0e9c4048741082622d41f68ac2838f242448c8917038e1fac04241c788f61c1c0e341cb922e2f142bb87fb0e9e31545a941bf88460f6c58a8517121505ee1ec8c1f11c21da444a406387c20f7c06789090aee1fec48e83d3123205941e7813f0d7a0f6410a820d0b5a291c03183e107be247435e85ad019e0f4c48c8165027e245c10a820d122218a40bd8baf0ea606fc5d18909148e0f4c48c83d900a600a448d806b09560d64422805d142d05ee1e989190c52245c1f083df019e2424488891d0d7a16b452387fb02ca0f3c1ec8211041a1f5c35088d911be106422281cb005218b448d406389d6111441584230a0e014c014891b122201b4031806b08b61264248817b0d4223943ea417b90ca1114484891715c6179446c88df0bde0a041d389a9116a208c561870108060cf419d8503039a05ec6a944eb87c20f7c48e86bd0b5a033c4848a4707a624640b283d9122e083428880530052246c03584ab09d62114383890508f514461068ba289d724243fd884f109a285c49085eb10121a8428a8b530fad0d66484870506b106fe48b83d31232243430e816507b2111441584230396069c4328189005206fc4128823123622f4380806300d60cf419d8499092205ec0e689248833243448489191746014c2f085e50bd61504382859083472d7c0d143cf87b2034c06881c11232246c60f43a790ca2912140c917117626746198930827f04fc4708769142904fe01583d9123204fc062891b183d04fe48c841900560f6410685ad041204fc60f891b017224243fd8919183e0b1435e89170fd628ac02e89e90faa285c35486a111b2237c275805303962d4c140851902ca202420982b110fa29145fb83cf13662cf43118ac30e5211fc46083a689d724243fd8917120a17942f18b530f161e645e2861d0c522fdc2f588b50a221d2456141cb83962f1209fc419005604fc16283d9122e08342d680d10d96246c24680a10a0e22c446280530d461efc275870a929305d417a4941875e32ca22ec4ab08b924fe1fb81f6926b) (q (ReplayFast.packedGroup 6 0xef4405802b041a243422380c3077a084410a8013028e028c06c88f88147083418c8013170a030c149890d088e242428a8049042228bc05182f7120e0ef40a38053091a08542d6890b14960b141da8240805700a423c8c250956126c199890e805300ac01442418dc2090217bc3bd07120e1c17b8b0918510c664868541019d05b6640891680e7243448c83190d2205b403940d59016035217ac9e51876311a0efc1df153e13745388cc505e91056028844305d9102e1888baf14ad0c8e23c832318f1077e48884f303a624345af8b6904a2014422181de87ff110c414401187760254146801087e7155438e43db82c61442079c0f30235047e08f808b02390ece486816312c50e8e48a84b314ad0e8648b86fb109a07321cec91116ee074c5af8b9d1a2d0e6e2ff81f486af2cbc5a141df8a0e2e745d3891116ee077c1ab436f975620145ce435797122e6a0e6c1cd122d0bd62a68ba71222074c5ce42f388ee34a216ac80b183d0b4e45884a51232202c35042cf804600742f242a9924a1a9c42883ff123104066418c7318ee3234080858509d2163407a89fd07450a0648389210eb108ee5fe891683ef2e0c5cb41e390a6215449341a785a6309a0afc211041a057a0bac8e108d500a601482ec828f0f5c5ee84ed0052150a09fc917080a1daa09dc3a906c20d6a061c0c3122103e63f687d711a21dcc2d440db950e08ea061c147121a030c14a80630422083406d83af07120a0417a81750886359c5be89150cb60d9c0ab83f703ed03a6186855081b716b448b80c3034e051c104820d0422036c470880b121a0a544be844305621dec6b3839d17de1dcc180890903c60aa4483813f026e03e40ce81f703da03a461b40f9856224340528a290e360b5416780f881b716b41068917034e202c0a380c311c225f41ce81e3120e02cc54f890d1a1602e43b986e71ace245461388ff042a04ec0298787091a19b451285b3105a036c41c86b88277051c48681a71ace245448b85ad041a202c06188e112fa0e740f18907026e342c05c877317de110c10a8ba3014a26f40b285b3105a247429d8705027616a432d87ed06810aa63738717102e014c0b2853b0f0d078e470897d0ee61b9c431890d0d8631540df866f0c3628942f585e31b11051e48680c3052a08541068147018a110c08685a48073242c0d880391251051e485890d01860a540318215041a195c154849f05e6110c30384bf028e16b43944147922a0c4432d8cb1028e0d5c1d48067011a11f452584231236119421880290e2e2e8c5148bf303c605dc35342f3921a018c24f820d1216195c14a83af063e0d6c03a890d0c0e0afc4a4847c85b3246c53c42a991c20aa406181a71076245c4058333121d0b5e0e085e085530834486890b0cae2a7c26e81a7122e202c061829500c6320c10a860706de243c33288b111c217f43508bef0552243415f83af05ea01d41d9898f04e50aa66a1801f18e60d6459384ff121a242c54c8b13163a2cbc5a18b6f198a2dac4b78c2719fe0fca140c3af070e0d6a102c62d120d070e2b685c4834f0844106815f9232243448880cb121a244427d8067031503660af890c8187084410680c301b22464486891109f6019c0c5cbdd00521a520c4ccd716d625bc4f1865513ce306a09fc39f122a1fb43ae87d68217236427c40d982162a7c26e869709be002c27b8b6f13be2c9c486890919fe030c1ec80631906245c10a820d01b2034c06880c10382246c4838a89116e34a45838b6b12de06244858b13153215345ac850b12222ddc0d18bc918761c941d78443057e195c623836f082a35044f28ae700a621944f587eb0d5e27b40c5826104ca27142868b610dbe2b845d68c8b127a04fc205418b920e24242d6892312421a4c5908a13055211fa0c4c0d9018608341d782bf16fa018c4868d67122a0c3422183af0182241c3618917042208344888189034e07dc074865b06b60a1c1fb890f040a1024312849883130c3415f890d08860ebc05081570d9604f41ad836306ce196c139804900be0be209fc8e1115e1d7437f8ca11a9504c6490862881b31c1c470810b01860f640318917042a084410685ad12221ca448a813101b2243422188e1122e309c4be82b107b6062c09f40d981b202341b3801f1722243c23a8bda81b3042c54f84dd0d2e137c00584f716de277c3478b77121204c445b866716b2142c03185ad042a1ca4639891118761c1c061820d0d9e311c4f287bb09ba13dc45b8667120e2c1c54485ad121a1ca448a87c518e6110c6378c3b11c2328c5938cff07b2320c48b893d12fa2d2462a87eb0ee61b8433787d5058a108c432818912162c4c54c83311b0210c432b8207034632c4083847d05022e4461789710752019c6218c570b1234a4232891b0052141c38b82f303c603645f9418b90c6242a09fc9071216238448b87730ee21b9c0c5847b027e243a0c5c90b0d8624342218909122e19b429d861b0d6e05941f685030daa069c2bf865f08c2119a06cc17701b1062648387eb122e1ba437386c30e4e186c16b8419142614fa098c0630b5a08544868729122a1f14639810b153e137427b869709be2dbc347891108861c1c470890919fe245c47f80c31906083405e80b9170a246c09889110b5a08544868729122a08342218c6f11c2245c1cf82b107b6) (ReplayFast.packedGroup 6 0xf644868141121a03ec22182b111c219941ec803b086601d41ac814b17b624545f7839f06020414431800f026e1c0419c82df0682063c17f82071221050648588631ace24541cf8137028211d423283ad001d050648586bb0c4a218c47083d917b61dc43b9850f0e72003a082c90d06b20ac459384ff09e616c429f8013041e0504662854c81f7243428a891701f62424082890b10c615cc162872d001e21c402883bb034e1e922b9c10501f62c9c27f8515121a17042eb84f70a7e245c2b988e10b3e1fac02488d111e115ce54585b30ae635cc28541058332243207dc515121a17042eb85e3122e0ac4221819914962a44212890b05b60b7409b890b0d76245c31281950b5622c4009820b01f604143f582f10bea0a9c2b180ae8bcb242c35d88aa8bc72c9c27f84f70a7e2e7444085888baf137454f82b10886014421281a71451170648689130b8213dc26e8a8d153e092c15881408b832e7c59384ff0a7e2dbc61c868f175516ce593890d12122a8456a8c7e8a23244c4868243173e2c9c27f8511016630e45af8bab16da1a3c27b82b1028116c659384ff09e614fc5ce8c390b0a2eaa2d7cb9f164e13fc29f8b6f18721a3c5d545a591c60d622c6ccc90d163582070c9df01c116265d58c3881c3038461c458596de1a3a2a6c54d0ae633822bfca9f09ba13da18ec4dd0d2d02d618e80b48ae72dbc5b5896e8a2b14545ce87150a862c9c27f4551982216c4543892c8a631b842fe45158562145434b84df09ee14c22a1c00b13be2d7c5b6454189be14fe0058b6f13bd14c60058b6f13be1a3c4f1430f861e1a8a28ac4dd153e02cc486824b0283137454f890d00a20eec0a088f28a23002c4ef8b5f16d90bde17b890a8a071a842528d5889f724240458099022513e63f5859f039512fe395873511f9002622083bf0011120e2d589110b5a2434234c90900a2331a191c5d70645119e48b8bc50c3a20bc41244618492090c51a444d91761dfa21ac915062235b220ccc8309d1102624d892a87bb1acc4d286aa876b206454e89c5125d0ece48b88b11016143423f89b316f10c9648385230899031e484832500a2331c14680c6870f16bc2cf821686e3001c1e984848697094c050432387760c8a18cc90d00a2111c1d942f9921628dc538414f918a053a17bc87f0c9d0bb637b847a85d3335c66c89ff11ce17ea171c0131a0d052e438814a8483241c2b386e8846f014438b421997a60d2a106cd43138e2f7a104c91917ba2b7a0f7c4cd166107b656285c0833b245c30e8a26832b242c12c823510c6146c28741938b0213442ac4189921a01445d14183921e1b2449941179212045c04481ee82d330ec17a89e7193e1b3a0afc0f5110d026e21a8d7e80f3026c03c8340808f0484023811c806311e427680311275051e1ec8917101635ea09fc28d027d05062aa8a8909ba047c54f413f857a0bb2086c183035503863478baa81b3195c4864073922224641e9807280eb0d644c4819880931fac466402d8ee60862015c02d0086065200aca5b0409004e4878215122e0054458890d0886140400a82150026246401589170f86012403a870112b61bec48685790fd6110c2d680d911c2005410a8013123200ac48b87c3009201d438086f7121a15e43f58443041a030406e80e7159e233463a88f106ce28141b1826f12210366151850d0cca1af448689170422082410685ad04be04e42b382e1121606e459e891101c224741ee819280eb004c48c80150056243410a85790fd61af448b85ad034208ec52e861d10162384332850d04c6159c3708acf0371012648b891514ae22bc37f875b034204fa015c917081233fc10a80631906004c48c8a8b120e03040598909018630ec03a8ca301b2043463987c5122e155434b84df001602e41de8211041a24440a082b112f613b4613890d164e13dc0158037137a2dbc588804905c6277c38e805f189e0dc40c44141802a0854525890c821b359c48640d9922a359c48640759216241c05c80150422083410a88f912222434416844307b900ae48684430662238440583bd1222028c0ae890f00ea19942fe86a10055028e32b805f893e017a050c4491a41017e1888cb08053195c4864019851a05041ad4015802a110c48640158186005406289090172241c03680670906004c48c8917077a018c108820d1222243401b80a10032007411b8331009209bc485805f0d860bbc14a88630fd624f435786e7005102861de80a308d2028459b40a3922223841ec83bd121e19946a182d3014500de48680371221028e658891481432444046846908ea05a200ac015041a08540518865084624d417480a10a0d028e06c88e1002a04f41ec891704220324067891b0142028c199890e81b324244708015050e04f41ec89170422083406c891d014201d206cc90701b21af448740d9920e1fac00989190b5a284c102890e814712ac381407583da24fa014c907121617ac6918726802b005425583d908d2245c4708333121d0056106810d0052030c48488e10026246448b80630422083400a890e80572fbc3ae8057122900561ec83bd1a8617f448a8bef00ae0052014c0c3077a00a448d4015922201d4486893f04de02840ce8157131e24d417c401391c210ec00983d5042a004c00b80151051004e486844702be018c14989170186))) (q (ReplayFast.packedGroup 6 0x60c3f58307117a245c0ed8a0506821c04171827b0652159c2b1867503ea0db448c42e38fd6245c2cf86bd00a61a3403184c7024e159c33a81f512322444649880b12d220844048289142d07d612486951221028604c89150b3e1af402980750fd60c1c0c188bd122e076c50283410e02028413d81f504921a5448841f592320ca42b385630cea0db2050c8bd03b61fac48b859f0d7a014c34684c7024e19d4171891912220284649880b0b96004c5fb896903e90db650e823b17ee219450b82990e8a0b1422188fb1312108a194c27b122e122c2e286470c3a0a242e586410a6e135432242e384921a5448841278fd6167c12480530d3217142e58909024e02cc08d41db8492014c38b41838d7a0c1c48a824900a60cfc5028716814306b40d889090142157a0a9c915140a02641b6859f04921af4029833f0686054c2b882770b76170c50087e10512172c1948bbb00de24241e0811b0c16030c306868d09a609ec29b40998492014c04c83bf0132076c35e8307122e24542cf824900a61c5c5028681067e1c0445e81830d7a131c27385630d06187427c82bf05c5060e0c1868c877f245c16a89190d2a24420edc099122e01d416a817b0562224a04cc6bd03b6026448a859f077e281434087010306245a1dfc24900a61c5a183c7eb0b3e092402985710d32171406e80ed0b96046a0c1c7eb04f6139c2b88563067e22f40c18683066a190447286430e8a112c14c853283b7014c35e809904f6076c48c891700ea17f437083350dbd076e12486951221026604c89190492014c34a891081430efc1d585c681331c1c04c87eb07b21a3448a824900a6245c2fe83330ee21dcc255891100260fb438b8549178a16bc2ed85a881331c1c04c87070d1a076c48b40998fd60f6448a859f04921af40298989122e139c2b8856307da110c38b80a1178a28144728681067e1c0422d85c70e8a0c1c1d483d11a1e026450041db8d7a014c1f083df09ce15c438d82b903b611e430089108e37030c06785db12111c1e029868d122a167c124870700a61a3426383ef122a167c12487170d0a281434087eb0e021f0c39f4707922e22c440585fd0c6a1dcc48884ab00260fb438b85af0a922f142ed81be84d30984132826907651b7e59584988d031af436f84f1117a1a02382c763115e2f92378c75d1149160e61e8ae50b0517ee5bf85e48aab33942aa85fb19161f14378470399161bc64f78c9b02bf275c5e6815e8dbf0d0c4a1833d120e15c43fb86bd0b75021e613857d10da160c0814071810e01c21c6c6bd07191b3e221841e8d870afc5c046b9857e1e7a0e1c6bd03851ace29082f68d5f1fac58b81050a322d4c2b18cba8d4f24241258c1c8d47165454a44b7896e229a098c131120d0196483857100ca14a4375410191d20402350c2850e85185630a896a86270c4c56046979ace0b044854693858a0afc3ea469187b2202c57e8500840f128c103466f920e1a0440e8a4f162d19b63f88c068ccf19542b9465f852612941dd8bf08caf160c32acc3b188519460198478892b242402685488407023424a820303e5193e2ca87eb1841192e3f589e880872bb40218b628bd7189448b41219216218c2f5404592120484022462d90623222314c80b122d186e2268b45164e0fca066c913019a092c10b45fb98e2245467287ac8bcb2d7c28a8b771969178e48b86fb12990ede48483b7051f2424486828f17010d8e1b1890c818f368406345df921a014412580a48bb3242454f8b070edd03a65a18ad9072d00761d7801d050e03a21b1c36706c6232a2ebc7f90fbe1f72289c5130eaa22822e0ccb515b211d22d9c90904a22d322d7c1b1035a2502055c1c5015616d22a3c4ed0ddd0626486824b031113e647284f888bf242c431845e847f194448541fb89ee1a3a044c23f03f602240f9445f8a36179222cc0510a8d115e5e680f50f6e0ba222ac8dd08b2115c22a845f0eaa03521cbc397168a2c9c620458b8176246a2c4c9150dfe22ec4dd8a5681c32774070458589ba13dc4ef868f0b11066e0cd890a8203040448a40a3814624322b7c31d0add160e62e8b5a8aff31745d6457398ba27aa2aacc5b17590bd65e482f48a9b2f2462445438d9e0bd229fcb9516b114565ca8ba689ff13fc5b6451189fe2dba005c4ff0015137e26f8b6c89ef137c5b744dd89be002a05bc0b7100511d605b8806889b15543ff44098aaa1a5a1cbc4dd0ffd07d60fa890681f30e5407c41a38b16068a053c0a7122d0ce611a864a85ff251448742cf889a2452166c409123107be15f81ee85672ca44864237846e2432016c5a70059007e3b4801e849f18a44834207849e1e3a0f6c8b91551069e3c88916831f07542c14033856600ca0a5c2551085050625582cc820b07b448340fb850e0b3a030c71f0ece0182058c0b10cca050407d88e10b621aec0828a8b0d1a1ec42cf863d029613dc2bf84dd154217642ef8a630e9d052e0a08b9d164e13fc29f8b6f18721a3c5d541058aaa178a07dc0fb02821f1c0824141816203ec15b890d02821d740f7891482830adc26680b511c2245c5ed83af0de102d61ec87f314ca2462058c0fb056e0e5c4868913099a16bc27b84dd01622a7c48880b50d3503ee07d8b9f164e13fc488854318722eac2c284f709ba144454f410582a216c207dc91701f6) (q (ReplayFast.packedGroup 6 0x242c2cf80810b961fac38f80af0ac623c448b408b8bca15445d9408180020b14004890b0b3e092402989090fd61c7c1dd808b0d7a1a7404089168117040c48483bb10f223cc2b1808b188a04aa081c0131a99037648a8c730205000647080091216092435e805300021b5436985db12221a5448c891701ba189434f8120813b245c40587ef0fc228fc3aa885d10490006029811b00a60024485800111c2245c089806f089e1af434f864d0139046e48489190db62442089c8b10c4a23842cf82490d7a251c0a881db1a061f2c22788ed0ac6298c0a086868003000400487eb0b96242c2cf80af0ac6159c488824900a61a5448c890b0a461af42f5891710c606544788649143a1bdc14b840c81bb245c2cf880b02a21f7406a87ef0fc228fc3aa885d0249000600480010d7a1a7448b80818102242a04ec90b0796218c1ba823e8003242406e89150012242c2cf82490d7a014c48b86250fd6148c431819502420274324869f052e14dc26a86dd0236000426281cb02262442000c3750fd6245c48a859f0002072436c411b921202742918bed10f2158c48887db0b75045615b839113b100064888909056e0e4430a83df00021402089c5b3097a12d44848311030e0d941b081b70c7206a421b8157025a157a000c9090b3e185c0cf88b100020ce443c40e787a6155a06ec0091ace242a040c625024100262cf82490d7a014c00487e701020b14390871f0236246448b88bb0dfe018c2e585d503863004397876a81030204470406392120eec0318b80810300242b680e70102176c61a84b309b2245a040c59f00121f9c2b680e71212027412486bd00a60374040891709b212ca040c7dd01021b0a06ec59f00121f9c04c856d01ce14dc26a86dd1212027435e80530faa114c06e40e78d7a09ec28c81270d19037648886d90fb60de46cd409985120a140e1406381163274031811281032424124808b193a0f04031cbbb1b35002648a800911c22fbc186859f00a62d2420785db08a60b14390852f0886135426983490dba20042bd846d0db1002648a859f0492014c00487f700c60df41bf839507020e0c14780ff0886246453a801480c7026400480e70252238402982c5023624642218a2904920acc0b287210fee245c0f680630daa1b4c2ed85771a6228743cd878d0f3a2104425874d0961018e48b8053058a046c48c84430e421fdc2cf82490d7a242406e83bb01021054479811506a212b459f8113142e018c5dd868d10120e34357872f0e56287419a88228253014c162811b19c624642218a2904920acc0b28721194606b40d887f7122a2a64593800b0c5204a42ee85db153e244438c831d0dc22cbc5f48b43162614443478c411972057c25181ae82bf2ddc5bf82d1184e277c4f18911190605f40b28c3b19fe245450281b3035a1fdc3e28c7303e6064400381fd0ab634a45c9801f0a86313450081070f7630f40bb89ed191633c464d8cd702bd07ce39086e112220b143148c27088630ec67f8c730b3e0fbc53a8423122e335c19780150862158447f87010e4607f434f894318a22e742328d290a1106be1dc8cb082530b141248053121214bc1dd84d511e6045443784fb0956210441e83e908a218ba08dc2490d2a2442079c603049d03b63128d8881cf00243fb891501322814488859f11c2039c169891681cf072c3ea83bd0bb60c2a06ec0e701e5026612480530e2d02061448c4a80ef0f643e1400991c2014c1248081013209ac142800900ee22f435e8d030dc2206c48b861d17ee21341a7408192321a5448840778012026413589150d7a01dc502833f122e15c4124805312221a542708531123101de12480530e2d01be40583328013110c488824900a618e40048a01000a245403788bd0fd61af42cf8a050a0e0264142852502ba02043f5859f00a601da040c34109e206e4076808101ba046c2ed81290faa0b1449d87aa8253127c26282c9057e0e942e34009922a01bc45e86bd0b3e09240298639122e281404c8009122204a438086fb068213c4041866e825312b448b85230fd60a14135859f04921af40298695093e023448c8a170252131415f8152825314cc5c8844b0396190c162872f0e3e08ec522876b0c3a0f642bb86410d9e1864234890c801312240d781b3121204a42e3825b097a00220a9c41f07b21f32037c6bd0b3e09240298639122a28143f5833f068601bc50080779a1e05bc1de869280df15c4124805303e201bc03b8b170b9604aa094c909011604a41d5811281431c040074099922a167c12486bd00a602840a987eb060e026413d81f3140a0cfc1a088bd122e1c040f681db0956113c48886951232340c40586e1066a2fdc2ff85c50ace285c14c8745058a110c00f828283e70924029871681331af40a983070fd6026448a82490d1a049c2b385630cea19dc0f98a050682245c38081f5122e014c14c891116c624641d9880b078907d63a285390e3e0fb454041f38492014c38b41538d7a0c1c0508099122a225c0fa81b1035a28140a98c3701e2245c0f9827b03b630dc488808d0956092402988ed172107ce3468b510492014c0f9824900a61a5448841f39232202c22e8911011a07cc5498211057107d612480530e2d076e199889f0ee625820e4c4530fa9060e14983bb0391028604c89150b3e1af402980a100ea) (ReplayFast.packedGroup 6 0x29d41ec83a083db241c685891083d3079c0f4850682e31fa40f640ad8622196c5c84071810601c40468367198602b20a9c35908860ac448586bb0c4a29d408940e795162c9c1f940c795160fcc4838cb5076902de0098968807b2e144b44003800600f4047c4431ace242c37f87e3011d00f64888003007a246448380b7120e244400187e30dfe22ec01e89190ea615ac50b80c71a1502de05b8d0b0b56359c485844300a60a2403b40b7807e1bfc45d87c30cf202da063c75308861fec3568152816f1f8c37f875d0d7e0fbc3e18cde811f0a64142808f06b21cf2047c3591aee29d2001c00312161aec4318625022600f448c88630272143202fc90b0d76187c2098d250c7a19245a984be80072444483826b011e000c48a80530886342c2d5852d106a23840d6805f07520ee42e380e7091a05ba047c911120e342c488826b120e014c04783e108ca05ba047c9071222031c5ce891504d6335c24f88b102e2328c01e8ce312322a2c33286850f86202c5b98b5f04b6309c1d085f71626101c5bb80b7153e023c04a8899064505be221849f122a0c4441a8607035a281421a8b91011a024c50084ed02dd02de47f8c83122a1f14639840909ba137c4ef87150c361a3c5d585430f7627b44eb89fb16d202dc5d981211916326c5e680f519d233dc23a881915c210643db8cd919ce33d42e985f90b0232bc67f85d08187030c4b4426b807a24640d7410d884e0434414425b8d76218c312810a838f1aec43181c68443124424241b3857e061c2c58d068337287c0f6877682e3241c48a8317057e110c1ca8053075e341c09f879f1485039e0d8805f02e21b8201ec19b007a244445883d302c6127402980e71222014c578890904a20f6a073c21906220fe4405837110a212242438bf70c4a039c485403d922a07e40cd83d307de1f8c37f89071ace1afc0d98cfb04d600f4295844b0a6a16ac03b40e78526111c09d80e6842311fc2938a2083f3219426041b385321a820cdc05301fd05d642b8a2082172fdc1e4834e81ef1d4c66940e787b620d40d98a0e81cb039401a82bf10d5039601a859f0cca039c3f5886b058a1304432825b0d7a245c40588b10742070c522861d0ace1bb42e2826b0133238437087d2806b167c01a407f9886057a01ac0351221018e48b880f033900d603f891903521af401a88e700c602643ae84c71a79026647386bd0e221ac413d86610cc6239420d40638cca084201ac07f0fe215b448c86bd00a6359c22180631a1602641d782bf030e29d46af891707b20e8437f88bb16f200d40cd80e501ee341c18f8d42813301fc04c827d02e9026603f8d671216110c12b87f1013224640d48221122e042c45d86ff0d7a1984331873b11ca12cc50e86f308362f0c5bc867f08fe237c0fc4221841a01fc6b3890b00c6031c48b87f1013206a435e86ab0a66112c32184d90c8107e619687ae818f090c113801303a6088203bc6e3007e0fba031c07f08861fc404c89190d7a018c15f80c7030e29d448b8a2307b22f2a031c07f0fe227242cd8443013215b448c86bd00c6288c2e685c91346245c37f88bb142e28743e6819d19e61ab2031c07f0b3601dc3f889c91ace242c04c856d123206a435e8053121211a429a83bb04a2004c22584d30b6631b432188010c1207e4320871700c636843308a0109da08341438ab683f30f740fc86610cc6237c679857b1a3101de03f8077123108fe405870b029d065e2f985f10a2501fe2cf8197122a01fc332891903521af410882bf08861fac53a801503de1ec20cbc07f1222031e063890880ff01fc3328915123206a435e80530b3e1fac3d888e100261adc13d82b315e2110c48b806f0bfa07b4458880b0956230c5f786e1047e244430e81f3106a2fdc5008a050bfe015c06b8196856711a4488428f872a290c15f8d0680931fac470804911a2290203fc07f0cc906e65238a751489065e2f38b9080ff167c0d486bd00fe239c26386b080ff244403f801303521af43d8407f851e06a435e87b1122a0c443f584431232245c35e81d3101622c411f89691426291c0dc8a1710ca218c4d987c314ea20845bc83e109da2cf423f8601000a01fc0328a010a4a065a11fc9170d7a242c29188630c4a178c11f811311ee00d2147c1a90d7a11a400987b08513127c2d7883481d32cbc07440ed8d7a03b20dcc3a10372159c522413184ce04c2141cc3d0b061d2c1828bb301b633b212dc299182d04360ae810d139903b637380ec84af014c0da8834849f023c054423f84c20994522411b96ee046a108c8e7099a1ac20fac91711761be43a341f38cca238448b85fd03970b4c00f41c991c20d6448b890b0bfa18f437041c385c20e9a0d7c66511c2015202cc05908f9002665c800883530004332419f897a34fa0c8c4d9068e18aa0c3c2bf0d9d05f615f825682bf315c2bf41418d7a235c45687f4825b245c37f8d1e80ef1fac2cf891701321bfc45d8753178618c45bc80770cf104ae0e688bd075904a615f83b680132ddc5bf80090a7d049e666858281032ddc0408910824330bc045411b997217ea089c297050a1922081cc4d0f7630f438140af984e30ec5af8c73122a32d429f8169189a1eec2f28c2f0b06310c04380dd1032315c18288468117153432b408196be299c045400996be32d2000c0010012)))) (q (q (ReplayFast.packedGroup 6 0x199448c880b11c2007c0ec85ab140e05f448a80af1222140c2798a991626338c5ce800701ca06ac0088a9f164e1b5c67f8017015a037404982c507de1e7c232891b009e05ba06ec9150f8a320c6398c27163a137427b89df0e2a310465c896f1756150c3dd89ed189a328c4588665101623840578503011a335c47f85ab020e32c40568c3d077a28cc32787d50daa2a2c50f8b7702362fdc6178623188604cc62b80dc805334a4037863703f6230c4fc8bab13ce31343dd8c3d13da322c4eb8c9b13f62f3407a8ce919ee33fc56d40178886055c01481ad034a013c08c809303ce246c0a1801707fd04660468b910232026c17382eb06a9014e22188b10cca246440588e1003e07642d58a0702fa245405789110a0605c405481b30bfa01bc3de88c3004a20d41248251047a094c0298a0314660b2c5c88bf706c20d9448181228367007c1ca82c1000e06ca0bec80b0b562384332820d0eba01dc37f8007007e115443283ef039a175c0cd40778b5619941068007007e05f403b41d99222342c00f4177861a17841d782bf1b222b4a0b9c49b062202341e983f9015a11f4049817702e613b4419804f156505c646c8170835710c41184011893e0c4406b8011140a110c127815d03550396072800283af245c37f88bb14ea096c33c822e837b245c431863d0c7e0a9a07fc4a501fe0a4c1d7804f136d05e664d84e908ad038639b8a5a804b0c341d78607005232c200fc9070b3e038448c801f11c219940a88a150196244200fc8e1120e038448581d71a52199435e87b10492246421e833105262e7454484091626186c27b8a99164e0fcc65c896f175624dc2d88cd7122e1fac2cf8c83187605a400f85910379007e4848a9f160e0174012891116ee254c66680cb094a058c34a808f0a960f5c1f88179003e30c45708ca3020e199c67f855483af24641e980cb122106f61dd8051052610f437782ef0a8e1a4c4c18091174a2fbc4ba4063920e24542b687eb122e018c167832b142d06a61008b0481e703cc1d940e1920e167c35e80e111c219943d8815111de1c4c48889070cca23846b389150b3e1ba43f589a70ac626144728633061a1f740de85cf014b110c48480510776094405287170b66016c6584145920e167c37487eb0296158c1768a5481c3110c483859f0d7a242c07088e10cca1ec410682490352245419889110052196c48b85fd05a62fbc658801f01ae2e441de847d1212025c00285e90bda17bc1d940e19216110c483859f0d7a244424f8607122e051402e8a2b142e018c188808d11c203841d980291301018e48b8907122a295c2b6806319e5051648480510776094405280a30abe2fbc52b414388f2246c0a2814283631fe43ef87d4830f335c6418bcd01ea0ba44fe87b715b613a467b8c5719d215f4671854b187e2a7a098c9070b26099409840e79906039a0bfc3af058226da0a9c4011aa5053e1d782af1845039e4ac80e71915040664189f113da322c3e28c710241039e32a857e811b02341b38b9081c309445fd849681bb152c08040a9872a0c342d781b1035a11740f880a8818f17b42b3875e818707fc0bf404185760102057cbef0f4102a600e847c80fb199435440218046008408340579016053a001c0570006241c054890b075e359c15f891516620c3456985ad02a2238415f807c8153014c48880570006061c15f8147088619944708d4302f60b4c48a85af1069021e09b8239034d01f6458866509c5015e001866512222384029805712161aec31280fd07b624642fe84430ee21dcc28386e702ca117c54040578006238448888b10cca34a448380531a1616ac221807d00ae110c33288e105a622c40b18293011e007c3b98087115209ec30381db0dc225843168c8480af24642fe866511c20b4c00f8bef120e342c1ac8af118e624546138cff0b562a646518a8b081213745938835165e2814500826b1722015c27b81fb03d2277c4f180c3173a05445d58b130a860fcc3dd811b02420a12047c6650bfa2854065408780a60f6a03ec75d177a139202fc915080a1d7457987788007244400181110886075c0ec81ed03aa241c43583ff14ea24641ec847307be246c0478915051e241c00181d503da2444088844314ea21ac48c81d903ae0ffc1ec891b11fe023c12d8cd707be0bcc6718a8b081213745af84df13be074c5ce8cff1946017c130829702a617dc59d8b27184e2cbc5bb871504d61a3c5b48b7f015e039c3b78b1101522a7a02fcca3000624440ec81d707fe11cc483811103aa07b42218a7510d624641ec891b00a623fc047891518e6096c2408cd708c60bcc6718a8b08122d7c26f81d3173a33fc2038c3b00be000c48881110886014c211807d031a20d203ec0031222074c5ce8a8b081213745af84df13be0d64613871503b2075c1ff83df120e02a454f8a99187604440ea81ed088629d4435891907b2246c47f808f122a31cc66b82f319c633fc58981df05f230bc347836f0a9a310c17a8573010e2c9c5bb80c680bf242c5888625089a186c347836f01c22c9c41a816907e62ddc1ce87bb199a0a0c14280dd0ff6017c57085f7103232d423a80db00fa2a7a047c4810886014c45d86970dfe023c522823b0b561874259855d1976188468c428599ae320c3e28cd484fb23840a8897c84d734ac30d425b883e) (q (ReplayFast.packedGroup 6 0x33c234400b80221e0448386bd093e074c0008989122e0f841ec87eb0816017451588b10056285c1d38bf70c4611fc002890b120e00442218013011a108c50084ed16aa180429280648003004448b80490d7618944588045087a0004488824302c612945c6849901c6010c0d44001808a10f447089170092002c405805f122e01144058011000210f445886650092189435d800b1222074c01e84c115da21940e1865d0d65017e0378831024a2194213404591c2245c024800b1232000c04589190092023c005804508861402022c049122e2444005813900c6199447082d30022074c18884851232120c40580031162189435d88630af205c4286814b17ee13d429088490122244448c805f0089024614e82f70a1e18f432c8773013211542a7408f97fe2452045c06f0bfa01de3b887730dce202c458866510c6119c23d8b330295000603b843d00c6245c024800b07de140445889070b3e1894431852304821fac00082a3102a14ec108833717ed01de48b88b10092002c48c8003101601c4221850080e3241c2cf814510c6148c12089a7148a18f415081c680c729e400840498092032c4884053922a1d7452b40498092242c48880110016014c0e881cf07fd017e488801103a6014e48880110f02002c05b87c300ba0812024c00b12162444342804580160fbc3c08d0b120e1fac48b880b11622424005801100261f0c3538263054603ca015c91500c6366a005c00b01962442005c011122e131c458866509a201bc2fe880b12221dcc3b8800b0c4a218c0de8467166611ec472845f0c0a146c0e3844304ad002e008890b153200ac26684c7122e13442fe8bef00de12ac332820d18e6245448888ff194634a425d84c30426083c66b844300e233fc0cc8c27066204d4004847d1962338c1d4816302a60fe2004cc3b16262c7448587c51222320c593813506c613cc005810701ae07ec54f89e318820cec004810280570044263891709a217f43b8877317de01bc2558665041a24544888215041e082c48386bd0b3e1fac478844308d20234523801500ba0ecc4328863026a001401540279212005c2a340018d7619943f58049013200040a5401f8776014408f401781221162008c01f0cca244400884a5004e1aec47080fd002e0f641e98a15122e350c5f787730ee205444588625122a16e42d681371212011404a828b00a6056c24c40179222005c06540538cb611f46cf8498804f2384013402984a60ec2013c917002e24440088665003e00a402985ab004e058c21e83d30599009e02f807717de22c44858163094a10f414980cb0dae023409d83f107b205545fb8b3d0c3a1b84240820901262e4431d8355140a196c1dc893907fa10c4013402b921611f4500802b106901de008808f1221014e4888d0b003d00a64858911002e004400f8291094a0a4c06583d702fd009e5078bf3064d005e470801700521b4431e86bb122e18940138195101622c400886e101aa20c45fb40299222342c00f4027922e005c0088911004e238433286d10c7a18fc0148483113611840c6832680531b842fe40279222342c00f4017804e242c00b8359184d005e67f8c3b173a2c4c58e84dd0cca00a4470805309e613dc4ef8715003e244400885ab140e242c48b817d122a202c45880af19ae30fc54f87c518e605c40138ca31532320c5938c41197225bc5d585430f7627b44eb8077087a1b5c14984a507a607e443981ab1a36005c0888851141205ca03bcd2900de18dc461811b13f230bc0908c431916315c0bc40539222342c00f4027922e004401488e1000e01bc41b85fd0ee633fc0b88b9d16262c74332805309e613dc3478bab164e16ac50385850b6e24543e2883111862fbc6398b77101618dc6948ca312162a6447f88b11222058c252801f19060a4c61f89f9153e335c5fb8c41167a188c30e811b11ca0bd40d887bb0eaa27b442d89d7074217dc03b85ab11c2199435e8027037e219c56b40779516152c618808b1916326c0c38c2708661cc449c81b509ad014e4888d0b003d00a6470801f0052245400881770cca245c008800700de20c4014880b1162244400f8bf7167a12e448a890b02c6129421e80a9159a24e421689f68053238448b86ff101622c44888011087a19943788831039a21944c883d707aa03fa008c8e10021000e01a80028023007c0088053122a0e7c01481d90da218fc48c8917101604dc03b8917123200a40ec85ab015901de43188bf001e0724232816a80a7359c014c8e10022242c1ac89171216001c6948053194633fc00f8911122e22c43328919101600a448a80af0a06335c5938b9d09e62c4c58e84f70d1e2eac046801105621f1463988ff12162a640588ce3190630ec0b487bb13da275c4fd8adb19ee33a407a8bcd1936322c093811b18822a7c12883bb170100a648c8011121610cc0ec8077003d0046014891503b2004448c8665003e110c2d589171162189440580ad017609f447087fd0ff2281c0cd8bf6817716ac1868395057e341c4708151017e02ec20f891b17b502b6473800702a217f2014cd670021002e00589df16be13fa008ccd7003e24640ec890b11c219942d58a07122e05f448a87c518e605c447f880b173a309c5898b1d09ba13cc27b89df0e2a338c6418c3b00a6328c014890b122e014c2218c3b1162) (ReplayFast.packedGroup 6 0x132415f809b015a040c1c78d0701a61b2c48d848d11f2328465d40eb81c603ac2ca893d015a04b423d87fd0ff2217c5f1819c822b165c2ca8468820f00044864013922e24440098915000a243a039c9070fd600ac2f688e5020a1874397872b17ad01962218b0114ea08cc52381068093127c188824501ae33444aa80c9018a01241b0836517b2233a02ac7eb11a222c4003876901c6260c606887316f62462002c007120e243400285970b3e2a92002c90d088622c400389070fd62344002890d088622c4332849700022dec039400592262c041218233000a1da4071805500e50016188849f00ca023402e8a47021e202c1d980050bc60f3c139410f9232058c10c41018202241a081c49f075e131448982231162091c087810308ca0f841ef81e506ca1b2c64b8ba10e1a0a5404b809303c224f448d82a909022fdc606861d007e11ea081c4c5124a240c081410f848e0afc18b84c5021e240c529892502070e4c11484da8027244415f84c5121e241c4868443002624342218911057e1314487890702061ae4525887314ea0f641ef89190f920e8409887eb14b60eca009c909192a01443f586bd0b3e000433280130d620c643848d2f123218446a3883d108229d4228891702820e6a087c4870441041e48b89070fd6296c4588a448207165c2c98aa48203147c1518a490f1103fe48385630e1d03f6475890a807b24543ae803c802724240098245025103e65448a9f01aa1702014c441005103d62d7881681e71fec3b4874e81e3134408740ed858a192a00bc9090496031400b40e781921252072c4df0101038e12a82350b3a261206ec59d0b3218ca06aca890bb2241a063c30d099a045205fc5ed162d02ee288868e80fb320c3e2807c810724540418367068101c60388192812330bc08080e7012101f64f6807c813b004404e8910816f10ac6be40ad8b4e303a054c449049a31ba047c08f0c3501566068054814b078c318409d9226074c3b04003853e000a04cccbd06e60ddc49240118022245a03ec9d700f9023e56c8356802b0e5c56c801480fb29ec03e408799b2021a03ec9fb179a01f4632855919ee023a048c9d7179a27ec632807d19ee1604047c95d00e1022e2c389fc811303d44fe408781ea33aa040c4dd13bd01f6694897880ef34a44ea40719a52274a032c0a512190026498800880c705d448b405f822e2442014c4a30051012621f819e808b0204487404387b6243201fc5990ae900f63368914804708d422f401d80460072018c203122100b60448910805719ac0164027855a0c3a00ac56f1685004600880150002131433284cf11620c6c40583d90196244200ac001035e0054000891907a619940bd401580220afc221841e802300040d78af11222246418c8908801f19943cb400b9216148451d400982562092001c2a50c9100060088001000600240058015122e0f640d386ff122a0f541eb800f0492244403d877c802b244448380010006245c00586250d760024458843d07b200440d388630262148c5fb86fb15da0054008800107b2000c005843d1222245c0d3890715da1bdc45881b5067203b200ac4eb06be197423f400f8d761994470854511122852005c90b0022000400183d30cca238450a83d90ce224545f789171162129c1ea83d71222090c0b1877d10ce29f2004c00100060f5c00883d51212033c12580268007000c48a866512320004106803f0cca000c48a891711661d7424189070d7a037c2b687e71b361bf414d8785065611fc311867c8007245c0048015026e199400083d911622384057800b0006246400884430026359c431800f0e0224441218d3f0056119423b84b706c60cf2015c63500ee17f200ac66500020f6448b88b111c202bc004800b00062464483807112220b4c00889110486002448b862511621aec332891900020f6422182b110c602341808167024a214407d847d04e603640dd82f70a3a0d3a005c919122e2444332800107b2004426888b1015e131c2fe806f0016002410684170976130c1078d0b06c61dcc3b886e70d7619942a285ab122e22c44318077010e119c2ed80f880170044483859f006a000420e8417042a12ec2618213041e131c26880090d76199448c83d9122211a448b88b105a6189403785fd006e0d8c057807111861dcc3b880d717220c043738097196201f41de809d0bd2031c1fa85ef032e21741fd40098016242c3328919000200441068015044e244403d8009073e10cc0e2803b0b6a02ac502809f02920ad40a683e507c61dd407880830c1d0026008800111c22464332800b041a00544888917184e2ddc1ec88b1015e0b4c03d824318e634a45898b1d09ba242c54c8443002607bc6518cff0056004400a81ef19462444005891903e6110c47080010cca083448b83d9116202bc16988ff19ae090c4858c731a522a6467184c309760022015c9691a7e2d7c0e784df006213b44ef813d1b02108c596813b08622a7c0fe839703ee2da44f18b7f1726150c3dd82850242204465a8b2718810056005802b120e2464470878100020f643f58a2b00ba245c00a88b100de17f40b88a1710b621d43b9877117ee041430e8c6a80570044488801308d1002e000847707be0f84003890b0022002c48e89691221002e48c802b00162442015c011122200041ef83e11212))) (q (ReplayFast.packedGroup 6 0x742cf88e10d7a010416a817b12222464252843b015a1ac4486841f0492058c02b800f070a0e2c02f8d868083243c000890c803b243c4588915000a075448980411232202c488863509562314186808d003a243c483890d04e604542d780908083244c4878005015a133418682bf00ca341c1c9843b091e0a4c1d788b103aa243453c83d907aa18d42558acd06a602a403481b717ba0104027865b02b20692056c90f116200140ea890d14f22c8c488808592ce2ae454940578002242c43180851212015c18c891881472a244838909153e2c1c23a4093964e24344838909160e03e203fc6ff115e1f32005c8b10cca23843f5876901c61f2c38c889f0f4600fa002c005121a002c4878001035e245a002c90d120e002c0028919121e003c48483191221003e00088e10a7a03cc12a800f122d015e03f876d00ad0216458862501fa14f40de407f85e2008c11f400b8016243a039c913099a2a94068838914c9019626682d680ab038c352402b9162072c681401380ba245c4588907148a004c039864e80271fe43fe805d04d2241c3f5891711620e845228921012e00ac08286c70d9a14643bb8bf700260732021c4a5058613b40b08208807b165455683868017001401e8769120e244c48b890d0fd622c4030804312161b24291862510c603fc32484431222090c1c38325134e002c5818919063202fc1938909082602144b0805480c31da445880f10952244448c831912121fec3c94043800a00f43b489071226245c48687eb116224441218aff070e08cc021890d15fe1da44898319088e242457681850842035c076404392320184462880b00ca22743348c0d01262d7450b867317ed00f648b80431232202c4588911121a241c08a8091000a010c48c8269120e244c48b890d1222090c05180f1088600dc3a88115173e309c5448409164e023c27b80810e2a02ec5d5854311fe338c0298cd7153233fc2668ca300fe02546d08051077604fc01e80cf04662ba201ec907187604fc62680cf19fa29fc08e807d0bea00f461e407f9226133465180f1173e309c5448409121a2c9c04784f701021c5405d8bab0a86035408d8c3b185e3134333807e8123242c36480908147244c48689170086246440588b11222090c4838387043a08cc0488913121a001448b80431232202c45889110486241c1c38c2b11fe338c02987eb19ae2e7c54c80d916be110c303865b19fe02b406682bf01462422056c0631b420eec06288290032317a032c9070fd6159c0328b5d1819024648387eb122e242c3128863134e0c9451e40639946309c5448409121a2c9c04784f701021c5405d8bab0a862ddc488890712122a7c06a8b0700ba170408d8b8b187620646178c4d10da0242021c9131222001c489890d1222090c4838c2b070e087411984a5121a058c48389170fd622c418c8293088e242402e8a4700c62434489824302c6205c0218293094a061447c842103160bac6124063921618944318b0301d62cd2003c4a5121a058c48389170fd622c408a8319121201740318907121a045448b8319121201741218ab9052603c4252816300a61fac458800710ce234407a8721181a02b42088865178e202c0398a44815b0b14252886110e22f740578a7c80c7242c364862510c60c9458180cb00c602b207ac7eb1ade2b5c32740d79226090c10e8c2b01a2035a075c3f100c70f6403140bf922e242c4318625120e148c36487eb1162178406683d91212059c05f828081af10f40c281810852231c163407f80fe01f2068c91303822a92056c9190526111c1f840a394b62c0422182330371025e04b89068123199c0484007921a058c25280f4800b001c00288e08127241c3f5851f015a0402032c90704be099c633404988861f32009c6f714dd001e00284cb121e21f4448888d000e241c130891704d2188c48c8bf706d60f4c3e18012800f243c483800712161b244888005111a132c48b81a710c6189437d890d154a165c3f589a7064a002c23f400792220014265888d111e243c0038049121a241c48986f516022a941218443046601544848cf90192246c0494055920e1fac48b853d0c96017452382c511ca11fc53a86fb02d9012648880050996243448980551549001e483800509962444068890f122e001c446888f1226012448489070dea1fac48686070486043c03280a3058a0ef43ec40d1920e243c00289110996245c003888504460ebc24f831f011a0074489890d04862bfc1a585af045209bc40b8445088e10e40b28d75107d02fe485891717ee218c1af40ad81fe239204bc567017d024e221810c80ab034c06882d8807b366c6394013922e0f0c0854007922a15b401e400580261d744878911120e245c52b8005121e004c48b800701261d5c02a89188127243c00380011219015626286c4800f2444009890f000e242c190890714a2165c234890c800f024c009890f122624444838917012e1a8c4848245000e0e1c02a4097921e241c3f8875d0ada245c5ea87a911661bfc2b4891309922e6448486c512320ecc28f8a5b0dd6165c29440938026244448789170eba241c5e787f10ada301c1888bd506d20d6c14989191016127c5c8809701ae24243ca80eb0eba1fc42b68c0706222f541b4835b052624644058913093e2e44049828d012e035c48487950dfe) (q (ReplayFast.packedGroup 6 0x38c65d4019921a0064000890e8033244c48880251226243c002807f121a169448a875d0026092c48883bb00a2110c09f802f15260ac418082fb00b200c40038629040e286c4518027095612ec00c40259216243c48a875d120e1f9c48681150026092c1dd8051000a0ac450d88b30ada1b243c183c717720a6c195847f095e183c0128c6c803300b417e401598ca022403140138032005448389090b2a243c00389171016004a00cc909002a009448780190099009648789070b2a24543f3804f00d6264c483890f0ada001c48b880b142e07d4237401595122a7c4838909160e00545af8b7714ce24442ca890f009a102427b868f0a82001415883031876320c003890b1626028c29f850b02d224340008443060218a454c8b9f00da333402d87c5010a019c07884cd1946015c639812700822f342d0805d171620646568cab190e2c6c03f804d000e245c66b88ff0049015e03f89070eba015c345898480cf001448583591219016e002890b120e01342ca891501be009c07884cd0e5a11aa013c359000900960438066803324340028007122e244412186251162202c2218001120e165415886c9099a0ebc0a7830d0722350453c802914ea10bc053836302ce1c042788019011e01ca00bc909121a092c11b84430bbe014400b83bb000a00946d085b308f2016c013865b003101c648980011219013e48387e7009d019e045806380c6019c038401390c6004a03fc90f00fe2434000891303a6244203fc90f121a000448984c7000a024c125807f14ee032448d82b11495024e4838909121a243c0008913098e00f404989170c4a001c40588b110c60f24412884f1242269a049c0051216243c48680011226131c1ac408f920e1474047409180d21442047c5ef0b85021664187c506060182040cb5f01c901fe48981dd018a085a001c90b0006044c28e8552804b0914012404f8b3a013a03ec007000a069c07083b280f31a2451f405f80be018454d8bb1061207f45d94077920e1b2429e858f17d611ea039c9130486034c3658a9302ba30b433d4007800e2444087890c80db141400a811b03462e7c0008b2480d7241c36485bc80d3243418e80e880cf33dc03b406399ee349a030ccfd13d9017e2b989ec8087010c48c403f8cd600fa011c2590045013e02f8906800f243c486891700c203c4483804f0cca001c48c800511620c6c21e83d910260ac46d184251216219431280670cca18fc031406795f201a2030c04f0cca001c48c800502f60ac4486843d083d013e48b891912262444039800500c203c448c82b1130e242c0038907121201f43b488d511b61fec2ca804f0fce243c5e8856d0d92366c4458883053609e42f885f314da07d40528704809f001403080f11232245448982b1130e242c21d848f122224345b180b51496090c0b180b7009e0f543be8327084229d4549856500da019c2178b0100d6184c09784a109260fac1f38925073201fc1fb890f014201e203fc277013101f6002806101e224641588911122610ec247890d16c6292c02783d5176d01ce4868163031101a6606806280c32464002890d0306001c03089070d462422032c1d115d1018e36487970ac6252a030c90f000e001448682b712261334488891914ca1da403981d51429017e28b8a4c80af1d946644015802a2432025cc3b024d001e48680070002243a003c007121d002e48689191222002c3994007921a012c4858919000a244c21e8315000e2442025c919121a00140c189070fd6243448c843d12122af42ca856700ba0a4c48b86e511622444252816301d6032a007c9070d92148c3f580fe8017243448c81cf03a2012c1488478800b003c002890f0016241c48586c903aa0bfc48b400f80ae002c487800f0b36241c35e856d0fe200140ea89170b3e0a6c45d819080af243c0078001121900960738908801f002c4878005122624440e988b303a2073c2768b5f0c0e24342218a99173e0754483891719ae003c00589170dfe243c00281d3116607440e784ed12ce243422184cd028e29d40b68a6100ae002c37f890f1166241c2b687f1000a07543e7863503420e8c27784ab01ee009202bc00b121e00140e988b303a2073c27684cd03aa1d74271400f80a633fc02b84d1028e01fc31a8d85001e24346bc8084801f246432988ff001e04540314057801600140e9875d122e243c459890d03aa241c27185b700c2001c48c400b80160014238800b000a015c088891080af002c4868443000a107c23b404d820e244a00ec80b0b45003e1dd890f1162241c3f5800503aa259c0e781d10cbe02542768919101618d42558355051a2a4c067804d152e165400e400b921e245c4588907001e1fac48a800503aa2434221800b1226015c483800f121a243c48b800b1226017c03080071221017e48680051222073c0e8808509da35e202bc91919c6202c4888635039e074425588c509da045402b83bb012a0d541468a93019e007202bc90f122e2ddc4868a8908122c9c0478907001600145af8b6916fe31cc27b8081184e2e7c38a80bb1756150c3dd81d51162202c31a88c511fe335c65189151212024c009851514ea048467f80f100f9010664187c514f5002e0058000801f003c48b401d800a259c24a890f120e0254026811d157617d4082400f857e243c00281d5120e) (ReplayFast.packedGroup 6 0x121e00240008003122500060008005001a01d44864001922e242c48380fd0c7a242c0008007001e002a006c00d11c2001c00088c500de245a006c00312250026004891300222432004c0091219002e01184028013002c4888011079a242c004891514f2245c1ec8d44801700340048915122e1bfc00984d10562207c2b8840500a61d74005890b1a8a34e4372881312c221c45638d6104da09fc16d82dd121208b44b640138886245c3488315034e242a006c09d001224543ae8911048622cc0068919122e101440580151216089c00984d1163e1a2c0c78ac68027002448b8405002a242c48a86ff0fc61d745a7800d12322444008801308860af400b81d6801b002448b8405002a242c00684d10015003621e8911048600444a88013155e073c1ea801a8017002420280111222089c005809d001224543ae8d0b001a35843348018803702e44144017858a239453a814702d9005648a875d1a72239400d40098012246448884a500f6058c1218ab90411004e1218aaf017a1a6a006c919094a058c0218209017a0972005c0b900c900264888011001a0e7c00584cd01820f3415b80b51ad6086c48580b70456089448b8bff034e22c442c87010ae200a418680088017244448b801300f6202c458800d0486002c48482b1006600541138359086616940cc84bb002e00ec48b880b073e2ffc0d387010e5a1cdc06c82df1ade020c30740178b6a00e40e280ab167a027c32d8bf70ca20c4c428828d04ea04ec653855b011900560068911122e004c03d87c5190623fc04e880b1162335c65180b100162a7c18e8011173e242c5888bff0bc6218c1cb8c73024a13dc3478851175603ec06d8b27002e3104671811b05ea355c4eb8015179a012c020400d83de007404e89171016002c484800d18e61d742c6400d813a00445cf800b153e24446138917002601ec00e800d1532110c65187c5190623fc40588b119ae0c74040871504862c9c04880690d1e2eac2a18d5713ae0094593809100d21a3c5d5800d0c0e090c06c865b0886245c47f880b116209a466b81a710c604943808851003e075428180af00562e44658847d03d20d3401040259626310408d812100822f3400a8ce315722f7400b885117ee2cf450c84ed0efa0c4c54882710e02209a010c2e505550036651891711fe202c1348cd7063a242c5888863072e049427b868f10a22eac006801f99461f14641831d01021c542a18d5713ae110c12180370ea2005c6718015179a010461e8c3b1899005e1218ab917ba0fe2006c9171216218c4588017001900760f7800b153e0c74488801109a225445af84df013a245c40589b11162270c44e84ab039e18dc46d88d5002601ec3e28c8311fe09a466b8081173e309c38a8b770486328c00e8c7317fe1bfc4858b13155e0e5c05e891d0d1e299c1898bab187602342a18c4d088634fc2768049051a108c04d88511b0a04ec2188d8f03fa017c59e8bb313ae2a6c00a8bcd0082057c0108751178228040ab80c2803b328c0058a9f063a244400884d112a22d7c26f81cf013a245c40589b11162270c44e801300f61f1464188ff19ae02045cf8c270e2a2ddc12184431a7e13b41ff842314ea005c557809b086202f448e831317ba0a34671813b03fa07dc5d585431aae275c00a8bcd008204845d98a67164e01a200bc31d16be137c3e28c8319ae020438a890b162204941cb8d850d1e2eac2a18d5713ae00545e68041024201145938c408017005c48889170016004e04e88b10ed2004c4d884a8802f004400b891080331d7469d4017812a01ec059824b0886014400f83bb0bbe36840c4804708fa0474276828709fa0d5436081eb01de087a009c8b10039002608483408007001c00184c709a2000448784cd101a241c06e876900aa25f43d3803e8007244400282b1000e000400488c5121e241c48b88b11016004c122800d101a236c46a890d08860d64028803d14ea005c485812502ce18942ff801906ba000c38b4019921e001c48385670b7e01e433d4013922e001c405890f000a0ac448389090b2a2434221835914ea242c0b380188013002401383e107be243448b890f019e0092004c02f121e242c2f5802707b2245c48389090b2a00c4431804d121a001448b802f1216218c4888031120e24242ca80010ff6004c48785eb004e0f841ef83d307b20e4418b87c9006a00b400485710dd1013648789070d92245c000800707f62c645eb85670bda2244334807706f61f42018c9071212165402e890e805f001403a890c805b0004003890718c6213c1a24027800a0ac4525890c804b000400381af08ee29da00cc007122e202c48386c9012e01f200bc2330d7a2552009c9070002243c2c48916800300044838911121a0454002801307760ac404a8251082a0a3402884430032243c03886c9002e1ad4067811d0bea189a000ca8908122c4c30d84f70d1e0014158801307762434488890b1436332c5bb80190f8a0c0c61d8c83121e2d7c0008a67173e2e4c5d9858502d233340308917003230ec002890d0b4a00040128c73024e01040098071018e328c5e685a1000e23fc15886ef19c6335c00280130032031c6518c3b00fe049c0208bcd00290096003807f1016001400983bb0032244c3ae8911012a031c345891f19920d5414a8007120e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040008006000004040000000000000000810008080000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040008006000004040000000000000000810008080000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040008006000004040000000000000000810008080000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 79, 87, 100, 107, 174, 182, 205, 206, 219, 234, 243] 0x8040008006000004040000000000000000810008080000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

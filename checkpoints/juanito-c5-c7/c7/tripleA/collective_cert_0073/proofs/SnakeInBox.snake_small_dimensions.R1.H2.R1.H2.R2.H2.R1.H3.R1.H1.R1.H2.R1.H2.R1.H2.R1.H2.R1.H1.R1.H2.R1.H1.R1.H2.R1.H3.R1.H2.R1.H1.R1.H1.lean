import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee1e43b837) (leaf 0x15587a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xf95eb3d4)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xd1d9c336)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12be50278)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0xb85692d0)) (leaf 0x11621441803)) (.fork (.fork (leaf 0xca15422805) (leaf 0x10fe18268)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x128820)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14ce9228a)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fe3dc5f8b7)) (leaf 0x1fa1f43d85d)) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x105603404)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xdadae24a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x136e6627e)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0xc3d802fe)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11e635270)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xf05d93b0)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x165ec4298)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 9 5 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(prev h 2 3 (by decide))⟩,(up h 65 [66, 69, 1] (by decide))⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 62 [61, 46, 126] (by decide))⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 24 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 12 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(prev h 5 5 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 18 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 51 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x19a32c2684b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x2b7))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xfe5f525e)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xd65a5246)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc216424819) (leaf 0x130e5a27a)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x11d80a)) (leaf 0x1922a444885)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x115623444)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xea5cd252)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1576a7290)) (leaf 0x54028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xb355f2bc)) (leaf 0x1fe1fc3d877)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x10ae0e41a)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdf5b724c)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x141e7c284)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xcb58f240)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x125e44274)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xf4de23c2)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x173ee02a0)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 10 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 63 [61, 59, 127] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 7 6 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 19 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xfa1b41e82d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15787e))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xfbdf03de)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xd45a1246)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12de544a6)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xbb56f238)) (leaf 0x2904a08c11021441004)) (.fork (.fork (leaf 0xd212423845) (leaf 0x11361f43c)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xe75c738c)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xea19431825) (leaf 0x1478de)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x119802)) (leaf 0x3f04007d0e81b02e03c)) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x108e0a412)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xdcdb2362)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13b66f280)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xc7d8830e)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xc214424811) (leaf 0x121e3c272)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12c828)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x16ced229c)) (leaf 0x3a05406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 21 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 10 3 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 35 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 3 2 (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 2] (by decide))⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(prev h 28 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 15 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 0 0 (by decide))⟩,(low h 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 25 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 12 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 6 6 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1d638c35863)) (leaf 0x102a03)) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1025fd260)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xd8daa248)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x133e6027c)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xc157b2f4)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1378be)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xed5d3254)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x15eeb6294)) (leaf 0x78070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0xb5d642c6)) (leaf 0x1fe1fc2f83f)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x10d613266)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12781e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xc217428821) (leaf 0x144858)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xced96242)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xba15429815) (leaf 0x12964b276)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf75e725a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x153876)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(conC h 0 (by decide))⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 11 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 37 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(prev h 1 5 (by decide))⟩,(up h 63 [47, 31, 127] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 34 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x7a0d416825)) (.fork (leaf 0xf21dc3a859) (leaf 0x15687c))) (.fork (.fork (leaf 0x760cc11813) (leaf 0xfadee3da)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0xd2d9e33a)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x12ce524a2)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xba56d2d8)) (leaf 0x3105209411821441004)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x111e1c268)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xe5dc4386)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x14fe9828c)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1e23b4688cd)) (leaf 0x1fa1f43a85d)) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x107607262)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xdbdb035e)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x140850)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc5d84306)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11fe38270)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf15db3b4)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1696cb29a)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(prev h 21 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 2 7 (by decide))⟩,(low h 66 [65, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(prev h 15 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 62 [58, 46, 126] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 6 2 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 31 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 18 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ae34c2b853)) (.fork (leaf 0xfe1ec3583b) (leaf 0x2bf))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1005f925e)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xd7da8248)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x13e84c)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xbf57723a)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x117e2826c)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12a8a4)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x15b6af55c)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb4561234)) (leaf 0xfe1dc2f83f)) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x10c611266)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xe05b924c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x1438d6)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xccd92242)) (leaf 0x14226444819)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x13b8c6)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xf5de43c6)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x152874)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 22 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 48 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 63 [59, 47, 31] (by decide))⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 13 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 8 2 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(prev h 19 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x158880))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xfcdf23e2)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd55a3246)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12fe5827a)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xbc5712e0)) (leaf 0x1922a444887)) (.fork (.fork (leaf 0xd214424809) (leaf 0x114621440)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1298a2)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1546a128e)) (leaf 0x2023fc788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xb155b2b4)) (leaf 0x3f04007d0f41d03605c)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x109e0c416)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12689c)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13ee764ea)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc958b240)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x104151) (leaf 0x13a844)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf3de03be)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1706d929e)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 3 4 (by decide))⟩,(up h 68 [67, 84, 100] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 0 3 (by decide))⟩,(low h 62 [61, 64, 58, 54, 46, 126] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 40 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 7 2 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(bitC h 39 0 1 (by decide)),(pinD h 33 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 19 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x19a31446885)) (leaf 0xfa1ec3a85d)) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x131832)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd9dac248)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x134e6227c)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc257d23c)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11be3026e)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x12b826)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x10c169) (leaf 0x1626bd296)) (leaf 0x7e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x11b886)) (leaf 0x3f84007f0f41d83703e)) (.fork (.fork (leaf 0xca12422805) (leaf 0x10e615266)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xe2dbe24e)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x149e8c288)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd0599244)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12a64d276)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf85e925a)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1548f8)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 62 [61, 58, 46] (by decide))⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 11 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 37 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 5 2 (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 51 0 5 (by decide)),(inc h 50 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 63 [64, 61, 59, 55, 31, 127] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 14 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 43 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 9 2 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 34 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1c628c31823)) (.fork (leaf 0x106a0b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xfa5ed25c)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd259d338)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12c6514a0)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb956b2d4)) (leaf 0x18a29442883)) (.fork (.fork (leaf 0x105145) (leaf 0x110e1a268)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe55c3250)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x14685c)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a2334648c5)) (leaf 0xfa1d43685d)) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x106605262)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xdb5af35c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x137e6827e)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xc4581300)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11f637270)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xf0dda3b2)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x14d8ea)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 21 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 2 5 (by decide))⟩,(up h 66 [65, 82, 98] (by decide))⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 15 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 62 [58, 54, 46] (by decide))⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 24 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 12 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 5 6 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 18 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xfa1b42e84d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x2bb))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xff5f725e)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x124898)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x13165b27a)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xbe57523a)) (leaf 0x1922a448889)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x116e2626c)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xeb5cf252)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x157ea854e)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x11a884)) (leaf 0xfe1dc3785f)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1338b6)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xdfdb824c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x142e7e284)) (leaf 0x2023f47a87d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x121812)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x126e46274)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf55e33c4)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x176ee62a2)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 36 7 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 4 1 (by decide))⟩,(up h 68 [72, 84, 100] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 63 [59, 55, 47] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 41 7 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 19 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xfe1dc1f837)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xfc5f13e0)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd4da2246)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x13d8ca)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xbbd702de)) (leaf 0x3185309611021c41006)) (.fork (.fork (leaf 0xa212422809) (leaf 0x113e2043e)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xe7dc838e)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x153ea028e)) (leaf 0x2023fc7e8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xb0559232)) (leaf 0x3f04007d0f41d02e03c)) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x10960b414)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xdd5b3364)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13be704de)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x120810)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x122e3e272)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xf35df258)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14f8ee)) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 21 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 10 4 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 3 3 (by decide))⟩,(low h 67 [68, 65, 75, 83, 99, 3] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 15 7 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 0 1 (by decide))⟩,(low h 62 [61, 64, 58, 46, 30, 126] (by decide))⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 12 7 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 32 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 19 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x15229444885)) (leaf 0x104a07)) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1035ff260)) (leaf 0x1b2344648c7))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd95ab248)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13466127c)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x11e88c)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xee5d5254)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x14b8e6)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0xb6d662ca)) (leaf 0x3f84007f0f41b82f03e)) (.fork (.fork (leaf 0xca15424845) (leaf 0x10de14266)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xe1dbc24e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x148e8a288)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x122814)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x129e4c276)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf7de825a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x17def42a6)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(conC h 1 (by decide))⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 11 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 37 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(prev h 1 7 (by decide))⟩,(low h 63 [64, 61, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 14 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 43 5 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 34 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xfb5ef3dc)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x123896)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12d6534a4)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x11c888)) (leaf 0x3105208c11021441004)) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0x1358ba)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xe6dc6250)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x150e9a28c)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x2023fc788ef)) (leaf 0x1fa1f43685d)) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x108609264)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xdc5b1360)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13a66d280)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xc6d8630a)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0xc214426811) (leaf 0x139842)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xf1ddc3b6)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14e8ec)) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 21 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 66 [65, 68, 70, 82, 98, 2] (by decide))⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 15 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 62 [54, 46, 126] (by decide))⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 25 2 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 6 4 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 18 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1ca38c32863)) (leaf 0x1f61fc3d83b)) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1015fb260)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd85a9248)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13365f27c)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xc057923a)) (leaf 0x19626c4788b)) (.fork (.fork (leaf 0xa21342580d) (leaf 0x118e2a26c)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xecdd2254)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14a8e4)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0xb4d622c2)) (leaf 0xfe1bc2f83f)) (.fork (.fork (leaf 0x10ca17) (leaf 0x10ce12266)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xe0dba24c)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x145e84286)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xcdd94242)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xb215429815) (leaf 0x128e4a276)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x12d8aa)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x17a6ed2a4)) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 61 [63, 29, 125] (by decide))⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 23 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 11 4 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 37 4 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 4 5 (by decide))⟩,(up h 69 [71, 77, 101] (by decide))⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(prev h 1 3 (by decide))⟩,(up h 63 [55, 47, 31] (by decide))⟩,⟨⟨(conC h 5 (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 13 7 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 42 6 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 34 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xc216428849)) (.fork (leaf 0xfe1f43d85b) (leaf 0x2b3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x12f8ae)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd5da4246)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13065927a)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbd5732e4)) (leaf 0x15226444885)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x114e22442)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe95cb252)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1488e0)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xb255d2b8)) (leaf 0xfe1ec3b86f)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xdedb624c)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x142854)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xca58d240)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x109151) (leaf 0x124e42274)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xf45e13c0)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x150870)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 10 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 3 6 (by decide))⟩,(up h 68 [66, 76, 84] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 47 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 0 5 (by decide))⟩,(up h 63 [61, 59, 55] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 13 3 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 7 4 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 19 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1d232454889)) (leaf 0x1fa1f43d875)) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x104e02262)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x12581a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13f84e)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc357f2fc)) (leaf 0x340580a012223044010)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x138840)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xefdd8256)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14c8e8)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xb7d68236)) (leaf 0x14621c42883)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x134838)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xe3dc024e)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x1458da)) (leaf 0x1fe3ec7b8bf)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0xd159b244)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13c848)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xf8dea25a)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x181efc2a8)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 62 [61, 58, 126] (by decide))⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 24 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 5 4 (by decide))⟩,(low h 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 18 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 2 2 (by decide))⟩,(up h 65 [66, 67, 81] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(inc h 14 6 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1422741081d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12e8ac)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd259d244)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12c651278)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xb8d6a2d2)) (leaf 0x14621441803)) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x110619268)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1288a0)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x14d69328a)) (leaf 0x1fe3ec5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023fc608bf)) (leaf 0x1fa1f43d83d)) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x105e04262)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xdb5af24a)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13766727e)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xc458123c)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11ee36270)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xf0dda256)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x14d86a)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 9 6 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 2 4 (by decide))⟩,(up h 65 [66, 81, 1] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(up h 62 [61, 30, 126] (by decide))⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 24 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 5 6 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 18 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xc21742884d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x2b9))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xfedf625e)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xd65a5348)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x130e5a4b2)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x11d88a)) (leaf 0x15222442809)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1368bc)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xeadce252)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x157ea8290)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11a804)) (leaf 0xfe1ec2f83f)) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x133836)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0xdf5b736c)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x14267d284)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xcbd90240)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x126645274)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xf55e3258)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x10116f) (leaf 0x151872)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 36 6 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 63 [61, 47, 31] (by decide))⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(prev h 13 4 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 7 7 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1578fe))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xfc5f125c)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd45a1340)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13d84a)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xbbd70238)) (leaf 0x12e23c44887)) (.fork (.fork (leaf 0xd214424845) (leaf 0x113e2026a)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe7dc8250)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x15369f28e)) (leaf 0x4007f8fa1ec3b86f0be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x119882)) (leaf 0x3f04007d0f41b02e03c)) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10960b264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xdd5b324a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13be70280)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xc8589310)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x12263d272)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14f86e)) (leaf 0x5a09406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 21 6 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 10 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 3 3 (by decide))⟩,(up h 67 [68, 71, 75] (by decide))⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 15 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 46 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 62 [61, 64, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 12 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(prev h 6 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 32 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xf21d434865)) (leaf 0x10317b)) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x102dfe260)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xd8daa352)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x133e604be)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x11e80c)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xeddd4254)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x14b866)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0xb65652c8)) (leaf 0x3f84007f0ec1b82f03e)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x10d613424)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12789e)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x1448d8)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xcf597242)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xea15429845) (leaf 0x12964b494)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf75e73cc)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x1538f6)) (leaf 0x420740c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,(bitC h 60 0 1 (by decide))⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(prev h 11 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 37 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(prev h 1 6 (by decide))⟩,(low h 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x15229c14827)) (.fork (leaf 0xf21d434859) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0xfb5ef25c)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x123816)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12d653278)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x11c808)) (leaf 0x3105209411021441004)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x13583a)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xe65c5250)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xd219431825) (leaf 0x15069928c)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1fa3b46e8cd)) (leaf 0x1fa1f43a83d)) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x132834)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xdc5b124a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1408d0)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xc6585308)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11fe3846e)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf1ddc256)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14e86c)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 21 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 66 [65, 68, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(inc h 15 4 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 62 [58, 30, 126] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 6 3 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 31 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 18 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1b634c2d853)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x63e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1308b0)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd7da834e)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x13e8cc)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xbfd7823a)) (leaf 0x19623c4688b)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x11862926c)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xec5d1254)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14a864)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xb45612c0)) (leaf 0x1fe1fc3b85f)) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x10c611420)) (leaf 0x1a233464891))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xe05b9370)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x145683286)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xcd593242)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x128649276)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x1528f4)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(finish h)⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 11 3 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 4 4 (by decide))⟩,(up h 69 [70, 71, 101] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 17 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 1 2 (by decide))⟩,(up h 63 [59, 47, 127] (by decide))⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 26 3 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 42 5 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 8 3 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 34 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x19231c24847)) (.fork (leaf 0xfe1f43d86b) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x12f82e)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd55a3344)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xb215424819) (leaf 0x12fe584ae)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xbcd722e2)) (leaf 0x19224444885)) (.fork (.fork (leaf 0x1921a428849) (leaf 0x114e2226a)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe8dca252)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1546a1540)) (leaf 0x2023f4788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0xb1d5c2b6)) (leaf 0x2003e87a0e81b02e03c)) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10a60d264)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xde5b524c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x13f6774ec)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc9d8c240)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x106151) (leaf 0x13a8c4)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xf45e1258)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x1706d95b0)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 10 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 3 5 (by decide))⟩,(up h 68 [66, 72, 100] (by decide))⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 16 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(prev h 0 4 (by decide))⟩,(low h 62 [61, 64, 58, 54, 46, 30] (by decide))⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 13 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(bitC h 39 0 2 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x16a2944a885)) (leaf 0xfa1ec3a83d)) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1318b2)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd9dac356)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x134e624c2)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xc2d7e23c)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11c63126e)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x12b8a6)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x14c868)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xb7567236)) (leaf 0x3f84007f0f41d83705e)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x10e615428)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xe35bf24e)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14585a)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xd0d9a244)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12a64d498)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf85e93d0)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1816fb2a8)) (leaf 0xc216410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(up h 62 [61, 58, 30] (by decide))⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 11 7 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 37 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 5 3 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 2 1 (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 127] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 14 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 34 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 20 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x620b414825)) (.fork (leaf 0xf21dc3a869) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0xfadee25c)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd2d9e244)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12ce52278)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xb9d6c2d6)) (leaf 0x3105209411822042804)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x11161b268)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xe5dc4250)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x1468dc)) (leaf 0x1fe3bc5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1e23a4688c9)) (leaf 0x1fa1f43a86d)) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x106e06262)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xdbdb024a)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13866927e)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xc4d82302)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11f63746c)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xf15db256)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x168eca29a)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 9 7 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 2 6 (by decide))⟩,(low h 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 62 [58, 54, 126] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 5 7 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 31 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 52 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1f61f43d83b) (leaf 0x2bd))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xffdf825e)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xd75a7248)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf216424819) (leaf 0x13165b4b4)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xbed7623a)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11762726c)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12a824)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x15aeae55a)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb3d60234)) (leaf 0xfe1dc3783f)) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x10be10266)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdfdb836e)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x10aa13) (leaf 0x143856)) (leaf 0x2023f47687d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x121892)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13b846)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xf5de4258)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x1776e72a2)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 11 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 36 7 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 4 2 (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 1 1 (by decide))⟩,(up h 63 [59, 55, 31] (by decide))⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 26 2 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x18c711620))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xfcdf225c)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd4da2342)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12f65727a)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xbc571238)) (leaf 0x19222443885)) (.fork (.fork (leaf 0x1921a424845) (leaf 0x11462126a)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x129822)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x153ea053e)) (leaf 0x2023fc7e8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xb0d5a2b2)) (leaf 0x3f04007d0f41d03603c)) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x12681c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13e6754e8)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x120890)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0x102151) (leaf 0x12363f272)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x16fed829e)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 10 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 3 4 (by decide))⟩,(up h 68 [67, 66, 100] (by decide))⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 0 2 (by decide))⟩,(low h 62 [61, 64, 58, 54, 30, 126] (by decide))⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 32 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x19231444885)) (leaf 0xfa1ec3a86d)) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x103e00260)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd95ab354)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1346614c0)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xc1d7c23c)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11b62f26e)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xeedd63aa)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x10a169) (leaf 0x161ebc296)) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x11b806)) (leaf 0x3f84007f0f41d82f03e)) (.fork (.fork (leaf 0xaa12422805) (leaf 0x10de14426)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xe25bd24e)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x14968b288)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x122894)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xea15429815) (leaf 0x129e4c496)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf7de83ce)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x17e6f52a6)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 62 [61, 58, 54] (by decide))⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 11 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 37 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 5 1 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(bitC h 51 0 4 (by decide)),(inc h 50 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 63 [64, 61, 59, 47, 31, 127] (by decide))⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 43 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x15a2ac1682b)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xfbdf025c)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xd3da0246)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x12de54278)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xbad6e238)) (leaf 0x3104a08c11021441004)) (.fork (.fork (leaf 0x109147) (leaf 0x11361f26a)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xe75c7250)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xea19431845) (leaf 0x14785e)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023fc7e8fb)) (leaf 0x1fa1f42e83d)) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x108e0a264)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xdcdb224a)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13ae6e280)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0xc758730c)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12163b272)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xf25dd3b8)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x16c6d129c)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 21 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 10 2 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 3 1 (by decide))⟩,(low h 66 [65, 68, 70, 74, 98, 2] (by decide))⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 15 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 62 [46, 30, 126] (by decide))⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 12 6 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(prev h 6 5 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 18 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ce38c33863)) (leaf 0x2f43e83f07b0e41a82d03a)) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x101dfc260)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd85a9350)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13365f4bc)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xc0d7a2f2)) (leaf 0x1962ac4788b)) (.fork (.fork (leaf 0xba1342580d) (leaf 0x13783e)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xecdd23a2)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xd219424829) (leaf 0x15e6b5294)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xb55632c4)) (leaf 0x1fe1fc3785f)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10ce12422)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xe0dba372)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x146685286)) (leaf 0x1fa3b46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xce595242)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x128e4a492)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0xf6de625a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x17aeee2a4)) (leaf 0x3a06c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(low h 61 [63, 57, 53, 45, 29, 125] (by decide))⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 11 4 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 37 4 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 4 6 (by decide))⟩,(up h 69 [71, 85, 101] (by decide))⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 17 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 1 4 (by decide))⟩,(up h 63 [55, 47, 127] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 13 7 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 42 7 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 34 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(inc h 20 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xf21a42c849)) (.fork (leaf 0xfe1f43d83b) (leaf 0x2b5))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xfddf425e)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd5da4346)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1306594b0)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xbdd742e6)) (leaf 0x19226444885)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11562326a)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe9dcc252)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x156ea6290)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb2d5e2ba)) (leaf 0xfe1ec3b85f)) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10ae0e264)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xdedb636a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1428d4)) (leaf 0x1fa3ec768dd)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xcad8e240)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0x10c151) (leaf 0x125643274)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xf4de2258)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x1736df2a0)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 22 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 10 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 3 7 (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 0 6 (by decide))⟩,(up h 63 [61, 59, 47] (by decide))⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 13 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 7 5 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(bitC h 39 0 5 (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1ba3344e88d)) (leaf 0x1fa1f43d86d)) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x105603262)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x12589a)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13f8ce)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xc3d8023c)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11de34270)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xf05d9256)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1656c3298)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xb8569236)) (leaf 0x14622c42883)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x10f617268)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xe45c124e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x14c69128a)) (leaf 0x1fe3ec778bf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xd1d9c244)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13c8c8)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf8dea3d2)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x181efc5f6)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 62 [61, 54, 126] (by decide))⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 24 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 5 5 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 18 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 51 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 2 3 (by decide))⟩,(up h 65 [66, 69, 81] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 27 2 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 14 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 9 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 20 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x371c4bf4d9192e236444b94dc79b8e37046e2896d12de255c4ac8dc911fe247c61b894f1b9724f4400893e986f30dc49a4dc992b2255c47a87f711ed37166e08dc5120937066e08db711dd37066e08c3f11bd37066de8dc1119d371e6dc8dc69b7b36e46de88bc9b7336e46dd88a89b7336e46e18db511262254445888d10fa21a443187cf10c9371e6e38dbd1b8237146db8c3f12aa30dc49a8953127e24f445e88cf11be23bc482891f11fe240447a88f711da237446688bb116622d408585050f3d30de6e28db91b7636f46e08c3f1b6e33e461b8dbf1206224c48e88a9126e22f448c88cf11fe237c4774dc59b8a36dc4784dc59b8a30fc4704dc59b8237144684dc19b7a37044604dbd9b7a36ec4554dbd9b7236f444c4db99b8636e443f4dc390ee362c43c4dbf9b7e24926e3cdc71b6e30fc6e28dc11b7636f449c893b124a33e448e8c37120623c447088d1118222ac44b8dbf91161f6c4464c37924a23d43fa88f699f3249448587f91219371e6e38dc11b8a36dc61f8dbb1b722484491890b121a33e445588c111a223844788903120a23d447788df119e22f44548c3710fe224c06c888a986f21dc61b887899f336f46dc88971132223443f8cf910f1371e6e38db7187e37146e08dbb1b7a36e46da8907121223d447888e111a222fc46088b31156225c44c888b1102006443188689b8336ec6e088ac9b7722846c688a29b8f36dc6e388f29b6f23946cb88e69b8f30fc6e388e2987f23546c788d69b8f37146e388d29b8b37146e088c3118a22cc45688a1187e228a6e3cdc71b8a231a6e3cdc71b6e22c26e3cdc71b76227a6e3cdc71b7e22226e3cdc71b8621d26e3cc29184e21826e2cdb71b8222ba6dbcdbb1b6e22726ddcdbf1b76221a6dfcdc31b7e21ca6e1cc27184a217a6e0cdb71b7a226a6dbcdbb1b6e22126ddcdbf1b7621c26dfcc25184621726decdb71b72220a6dbcdbb1b6e21ba6ddcc231842216a6dccdb71b6a21b26dbcc21183e21626dacc1f183a215a6d8cdb117cd36ce5f28db18f662f8a6d3cda715ad36be6d38ad49b5b369c5694dab9b4e2b426d4cacf1b4f1ea45664da5801220c40054da3801220bc0054da1801220b40054d9f800a20ac0034d9d800a20a40034d9b800a209c0034d99801220140054d97800a1fc40034d9580021fac0014d9380021fa40014d9180021f9c0014d8f80021f940014d8d80021f740014d8b80021f5c0014d898f6a1eac3e34d878f661ea43e24d858f561ed43e14d838f521ecc3e04d818dee002a6bfc6f5001535f6379800a9af71bc40054d798dde002a6bbc6ed001535d6375800a9ae71ba40054d718dae002a6b7c6d5001535b6369800a9ad71b440054d698d9e002a6b3c6cd00153596365800a9ac71b1c0054d618d8a002a6afc6c300153576360800a9ab71afc0054d5980161af40044d5780161aec0044d5580161ae40044d5380161adc0044d518d3e001a6a7c69d000d353634d80069a971a640034d498d2e001a6a3c695000d351634980069a871a440034d418d1e001a69fc68d000d34f634580069a771a240034d398d0e001a69bc685000d34d634080069a6719fc0034d318cfa001a697c67b000d34b60038679000934ae0038677000934a600386750009349e00386730009349633180029a4719840014d218cbe000a68fc5950005347629d800a9a3714e40054d198a6e002a68bc53500153456299800a9a2714c40054d118a5e002a687c52d00153436295800a9a17147c0014d09898e001a683c4c5000d341626180069a0713040034d01897e001a67fc4af000533f6256800299f712ac0014cf98926000a67bc3c7001133d61e2800899e70f0c0044cf187820022677c3bf001133b61de800899d70eec0044ce987460022673c3a1001133961cf800899c70e740044ce18736002266fc399001133761cb800899b70e540044cd98722002266bc38f001133561c6800899a70e2c0044cd187120022667c3870011333600483850015332e00483830015332600483810015331e1998004998b0cc40024cc3865e0012660c32d000932fe1958004997b0ca40024cbb860a001265cc303000932de1808004996b0bfc0024cb385fa0012658c2fb000932be17b8004995b0bd40024cab85e60012654c2f10009329e1778004994b0bb40024ca3800a0bac0034ca1800a0ba40034c9f800a0b9c0034c9d800a0b940034c9b800a0b8c0034c99800a0b840034c97858e000264ac2c50001324e161800099230b040004c8f857e0002646c2bd0001322e0f18000991307840004c8783be0002642c1dd0001320e0ed8000990307640004c7f83ae000263ec1d5000131ee09d800898f304e40044c77826e002263ac135001131ce093800098e304940004c6f82460002636c121000131ae049800498d302440024c67811e0012632c08d0009318e045800498c302240024c5f810e001262ec0850009316e040800098b301fc0004c57800201f40014c55800201ec0014c53800201e40014c51800201dc0014c4f800201d40014c4d800201cc0014c4b800201c40014c49800201bc0014c47800201b40014c4580a60002621c051000131060278000987f01340004c3d8096000261dc049000130e60238000986f00bc0004c35805a0002619c02b000130c60148000985f009c0004c2d804a) (q (ReplayFast.packedGroup 6 0x1e7c03181149ef31e8c101822e9eef0acc3d74f758e6a211c3984f7382e2361a7b8c51d0f3d3dbe291879f00c20d1c0894f6d8f6e032405c8d8307ce0c742094f6b812e3da60548d829ecf3d9421687ba9ecb1d343ab87b9084e1e927afcf5f0f713d8e1f3840c9ec31ee43a38f5f8df21de27aec2b50f5d3d6e3dd85fb0eaa1e3a7acc3231e893d5e20087b69eab04743cf4f5387ce104a7a8c7b7094e12a4191841301ca038c1f387ed1b053d3e3ce8c5f18d200ec6f74f4d9952330462f8d829e971e8c7a085a304061e927a4cf151e0a39127a1c35906ea3d0c7a3c66d0f5d3d1607287cb01d13d0e16783749e8308b43d14f3f8c0617ec3d187a5040608b279ec4131066103a79dc6e71e73103c3db4f378f46318462e822c9e6b165c2ce8f33848e1e9273dce7b0f713cc63d0814f02a21e74797c49d0af13cb61f587b69e571ebc1658f2984e20aca793c7af056a208c15c4f258392074c63a8f2399de361a790c1130f3d3c7e05180951b053c763dd874b0bf61e5c3c74f1b853a1eb278cc79f0a3620fc28e4f1787aa114a78ac7170e223622789c3e907d616e2788c22b0f453c3e304855b0bad3c3627684f30f7d398e2ab8e629e17375c05385c09e131e7425a8f078c3e121a782c71b0e2a3622769c7b9066e10747698f0390221152780c7a304d63bca77fc14d0a9a1e8277cc1471df13bf62cb87a49df7063c3d04ef9829205343ce8ef789aa16e271dc7a31c76174a77ac4d50a921702779c2290f453bc63ce87d51dd93bbe22c87b89ddb007c3ce4e918d563a42772cee516d53b8e7718bb69dd73b945b64ee99dca2dba773cee317713b965b38d9d16d13b8e5d98da317693b867618d850b36170276fc7b9066e115466183789dbb0d4c19b83789d433a845bf4edb9d422e0276ccea117053b5e5c7836317213b562fa85fb0bfa1e8c3dd83f904513b4e3dc8337083a1162768c79f1d86361427785169d9f36746c14ecd9b420e4a765ccc71b053b262fd86169d8f1ec433487030e593b162f687a49d87132c26c8d849d8308c43d14ebf8d621abc3dc834f0f5d3af66cd83e705f13aee0c887a09d7313dc08187a49d6f1e9c29186109d6b11443dc4eb3883e114a758c31b061e360a757c5f50c2d3ab618b830b1b053aae30186169d5311543dc4ea78ac205bc3d14ea58a461842751c1a5079e072a750cb7b1b3e2df274fc7a1093a3a7629f85809d371ec436e872c9c87161c7214e9999d633d40e84e9799da33dc0e84cf188e633c423b4e9583e2093410c4e9387661b9c3d04e918e1e1dc2747c14d042a16e2746c6a30d4e3612745c7a1028205646ef4e898f1a1eea743c5970b7d3a166eb84d1099e3a0e0898e8180c21e7273fc5970b7d39f63dc8ca91cf70f9c2284e7998ba39bc65483729cef339c6c34e75896a194a739c2d30f621bfc3964e718076128c3ce4e6f86ea0dcc65c8cbd1b0539b63d083b100820632735c72f0f6139a61bc882306e9399e38b87b09a0334046c24e659bae053410985b89c7738ec731c55f1b11398626d85d09cbf09946f84e5d891e1e7272dc4a70af139661a383430f3e12ec3d74e57806e395605380e29ca70fa41f98e518ef21ee2727c1550391393621087570f75392e0e88e49833e06946c34e4780d21eba722c4790f75390e2c481a11b1239066d18d869c7f0c541848d829c7b11dc3dd4e3b8f46155c2cc85d29c731e9c09686109c6f04bc71ac6110f4d38ce15087ac9c63306c6154d959b2a2d1a717cd95168938b66ca8b429c5736545a04c37986e28a2714cc37144d389e61b8a249c4b30dc5114e23986e2882710cc37143d371e6e389b69b9337244d14e1f9b92268270ecdc9133d386e6e4899c9c3337244cd4d919b2225f270bcd9112f538566c889789c2736444bb4e119b2225d26e2cdc512d5383e6e289689b8337044a64e0d9b82252a6decdbd122d382e6de89149bb3376447d4e099bb223e26dbcdb711d5381e6db88e8987f30fc46d4e05987e23626dccdb91195374e6e988b89c07374c45b4dbb9b76229a700cdbb1149370e6e1887c9bff370c43d4db59b6a21aa6fecdb510d137ee60e88549bf31ed42d34df78f6610ba6fac7a9051937ce3d482829be3185c3d34def80461e726f6c5971bce37ae1fc87a29bd31e9420f819f041609226f3c5970b46379611787a29bc715142dc4de18f761ee422a836d08ed377e0ca87a09bbb0dcc65883769bb715642b28d889b2b2cf46ca8b3e986f286c6c98a1c9b8b37044a88dc5186d375606580cd0f46360c2708d9b1b0937066de8dc11ba937166e08dc5123d36f66ec8dbd11f937066de8dc11201376647a88f71baf02943cf84d701561e726eac91b126224cc67c89149b7b36f46db88ec9b7b36f461f88dc9b7b36e46de88cc9b73374c6dc88ba9ba722cc45a8dcd80d61e7c25b80670f39371e6e48dc7134937264cb8d991331371e6e38dc51b82264c4c08dd11b9224d448e891f121623fc06b88f49b9336446e38db91b7a30fc6e08db7132637444ca897d1b9e25a44a78dc9117623346e688dd11da24026e8c98313021ff44924dcf930626044ab880312b137366dc8dbd187e36dc4c18981129e254449e893f1262246c6e488bb119a237447688fd11ea23dc08284ff0f3d372649f893d1306260445988b5020e14043cf4dc79b22) (ReplayFast.packedGroup 6 0x39c42508f910f39440605c80c91b0543fe6cd8682a1fb1b9439650fb87f2425283ecd6f20f9415e3d08e630afd42c68589056a1f3133c6f14d939b26079287bc5971e95370e6e18890a1eb28ac51650f3945628ba878ca2b146143be53e8a80a1db29f454150eb94fa29fa874caa31549439e5518aa6a0cf419c55950e5a0ce2ad2832d06516c1418e8318b88a0c341845d7505fa0be2efa82ed05d178d406e80d8beca05740ac5fa5059a0b23012871ca2b146543865158a34a1bf29f454250dd94fa2a1a86dca7d151143665518aa8a1af2a8c55550d595462ab2869d067156d43468338ab8a19f41945b150cda0ca2d92865d063171543268318b8ca18f41845d850c5a0be2f02861d05d179143065158a36a17f419c55d50bda0b2301a6e4cdc9136942ee80d8beea17340ac5fb4dc79b8e273a72dce5b0f4142de7f583630f2542d61d38167032542ce65d8cb301d142c61fd87b69d3b00e40228e9d0f3942be1ec83db1b0d42b638387031c8e072a855c7070e06391c0e450a988fe11f43df50a78082010c31d50a580d20f540e450a39f5a091a850c7b10e0a1cb284fcdd709aa038c84ec0370f39426e2a485450f3a018472750998a921e7284bc7bb1a6e34ec3c6509588261eda849c5550a863622749ce930f61424625084a90f3a423e04f80e2a11b1e842bd8d0d0af1422e16982cb20f61cb2844c72d0f613e563cf8dcd09723e52840cdcd210e3dc43529080a0ff1aac83f50879b9a01a428a50859ade3622841c0ad1b0542066848d84a0ff1c0c3bd507d9a2a362283dc7030f5d41e62a485450a9a1e7403081caa0ef1cec2dc507589ea3b12839c5990b8141c639686e11e2941be3dd841f0f493d5e7ab84610f2141b66828ec4a0d702746c150698b2e17026e9c0991ba5383e6328d829b8b13bc27a8d849bfb152c29e8f149b6b122c3ce4dd1862a1eec71f8fb51b23107423b4dbb8f361e9a6e9c14303fa08626e7c0f91b0536fe6df892c9b8f371c6e4cdc91b9e36f46ec8db7187e36e46e98dbb1b8622444458d91131e260470580db1215373e6e78dc11b22263c6e8892c9b9f36444c88e17131e373c4b24dbf9b7e33e4705892e9b7f36fc6e188911b76374c6dc8c3f1b6e376467c89109b87370c6da8dfb10a621446fe88630f9221926c8cd911b8a383449f893d1c1e255c4008958a0cf1e9c5588f9b155d41965ae8d9b16bd418e831879f170e0d245c25063970e3afc5c25061975636845d6505f977a1ec47498bbaa0bb2f0c6d28bc4a0b341643d2905d0f72300c7268c00a0bb3004601905920b71d4c3d2505998063d9c600501b97d2406c3dc873f17d540ae5f88bf32056415e7ab87baa05740ac3db5055868e0d247e34ca5894215242bc4ddd8f3e045c08987ef06e60ddc6ee8ca520a733146c1505182d605843de504f95b2188456d504d95ce2ba4319862b0f7d412e05e80c30f7941262a28578a08f053c0e55045812e02a47da5043806e3ec2820c5090a163f1281fc7a3197232dc113503d8ba21e8a81dc7a509f6168476250399b0632dc20c50378b8a1e8a81ac33f01523af280fc7a50bea407a819c0371e8a32e47b450318f5e12d430f8658a05f367c6c2502d8b3a080c3d1502b97e20fec5f950298a8a1702813c5010a063f12812cc131829408e6bb8d7d0f623d1c7e4502181ea03e471f501f8b2e3b1280ec5270f4d406e5f48f2d17d5404e80987a09f57165c7d550198f6e0c8c2074d499a92361280bc2490f493fde0508ff6a02b056c0ab87bca01340243db50139f4e064a808c5bd0b7e375c41d8e82a01f05740b68d869e8f0b3c7a3500d87a2361a805cd8b0f7d40261f4840ca00f074c3f181d0a00b26e42b089baa00715743df4fb99f7207427f1c0691fc540063d88e931fd93ffe3e881169ffb1ebc32b88450ca93fee19c83411b053fe61908ff78082038a7fac4870f393fce3dd8f571fd538ce14f87cd1c653a4e74987b69fe336ec6e94fef8f6e0c8c2094fed8e6a1ec27e9c79f00c23f4a7f5c78f0f753fa618f83729fcf2b643148ada9fcb2b9c574828705161ef27f1c7af1b9a018432c8fe18c3e1e727bacf750f613f767ee8337067e3ed46c18fdf860e0dd27eec37706e60c4c7da4fd59faa3f227e7cfcf1f893f6e0fc82429fb302740598fb49faf1e7c790811701663eb27eac2d30f623dd43d64fd3815e3c827e8c7910f753f3e3d788390cb53f362c481a70f493f2e3dd878b10821e427e4c7310f613f1e3ba87b89f8b195c3d74fc38f161eea7cacf21015e1e727cdcf9b1f293f063dc833708a13efe3d08547094215e27dec3f307d23eee3bb87b89f731f4c0e64fb78bf6180c3d281f10f453ed61a983591b053bde2a48ef69f673e447568fb19ed203240724faf825a0d1c08c4fad81e603dc6c14fab8f4617d42e94fa98f4a091463582489f4f059c0ac8d869f4b1c143858fa388a61ee27b4cf4501c61fb47b44fa187f2103a7cfc1f1040617027cec6470c9a1efa7cdc2650bfa1e927ccc523068e3c827cbc26b0f4e3e5630287a29f2701a40894f918172025c0764f8f8f361c143b84f8d80663e2e05b80e69f1303fc75c8d829f0f057c0b287bc9f0b17ec30a4f838f463d0411780c302be1ef27c0c79f022a1fcc08b4f7f8f3a124441b84889efb00dc04b80e69eaf3d5c3a287a29ef7))) (q (q (ReplayFast.packedGroup 6 0x370c6dc51a79b86469a6decdc31b7946a66e191a89c0b370c7024edb9b863b6a76ccdc31db1418e6e190629dcf370c773505f9b86417a862cdc3218941766e1905c9c37370c70d50c39b86430a85dcdc321753fc66e18ff0a057370c8154dbf9b8636fa8d5cdc32355382e6e18e0aa3731d642d451b784da0b7a8dac26d077146ce1b382dca3630d9c14751af880a0a128d6c4350865370621883e29b7b36f46e051a99b7a251a8d5cdbd2355382e70591a8a34f382c8d34ff19fe2250a815d02b128536e66dc8942a3573fc44a451a9a05625228d3cdb9129136fe6dc8dbea17b42f46074dd99bb2303a6d8cbdb1b61381e5ec8db0a18f431c5e84e219c422f42866d0cd1c0d43ce8798e06a34b43345cc51a3a1e62e626cacb271b2943c659390f0a3432c94878519f95f62c3a6fdcaf9161d435657d8b109b4f369c5725067a0ce2b9286dd0db21a9434e86d90d29dd73bac8694e019492297a80dca4914c130de5008c36a19728048654dc79b8e27a270bcdc713cd38367068e169b83370480d4ff19fe224a26dccdb9125140ae6dc902a9c07304460a4dff90c637fa61fc8651bfd42e643190b89c13219485c5061a0c22f3a867d0cf1c11381e8678b9a9b6f433c5ca5065a0ca2e4a704d065172d36e66dc89109b7b36e46de4ff19b723fc285ecbff217937665fe90bca0b32fec82c4db197c236c26d9cbdf1b65431e5d290c69c432e8c86350cd96aa4332879cb532199365659d8d94a1e32ce46ca4e2f966e38ba871cb351c5d38b65998e2ca1c32cc47164e2b965e38aa860cb2d1c55369e5658da6a0cf2b246d34daf958e36ba872cac51b5d36b65618dac9b572b046d54da9957e36a286acaa121a9434e54f90d4a1af2a7486b50d19536435a86cca9921b142fe54b90d8a1cf2a5487350e99526439a702ce0521d13b9654790e89c0b381454850db94f6436a775ca7921b5437653b90dc9dd329d486e50df94e6437a750ca7121bd43b653790eca1df29b48764edb9db643ba875ca6921dd381670290ea9db729ac702ce0514993b665288e059c0a28f2831ce05148130de50b8c36a197286461b4e29942a38a2864ca131c51389e5088e269dc7283c7134e25941a3892711ca0b1c493b9e7738e22a1eb281c7114e059c0a43d2773ca091c0b38144f7505f93e6381670289d4a18b2764702ce05137941764e08e059c0a26aa70dce05135d387e4c68e1e9c3b262c70e50c3a186386a70cc9871c3538167028e18a18738144c44e1792ce385a80dc9651c2d38564b18e149c27258470a50bba176384a708c95d1c2538167028e10a177257c702ce05128136fe70289449b7b36f46df4e0b9c1636fa702ce05124d40ae4958e059c0a243a7f8ce051225370e6e18ff09c6330647184dff90a237fa85cc8531bfd36c66d890b89b6736cc8154db19b6242ea6d9cdb32035431e86390c2a0c3418482e50c7a18e4312830d06120bd431e8638ee6a0c3418477150c79752431a830cba720c1433686690c8a19f433c8655065a0ca418a866d0cd1db1433e8678edaa0cb419475050cda19a2de2867d0cf16ed41968328b74a19b433477450cfa19e3baa832d0651dc943365ad90cca19f2d64867506596ae419286ad0d5217d435e86b90d0a1b3436486950e7a1ce4392874d0e920cd43ae53390ea986f30dc8604e299c524382713ce2721c5389671290f09c47388c87950f5a1ea28147104e19930a3862708c95b1c2136e66dc8dd89c0b38147044db99b7236da702ce051c0d36e66dc8c3e9c0b38144648e03111e38026ffcdff1bf6219a82dcf6720b5467625384a92337375c07151999e5a1ee28cbcc17183238c2840c06921013a760208e9c9edf14a47b74f998a523e627d7cfaf0f3d3e462538f90a16b42d43d04f9589763e5281ac3152069427e267909ea1571c148555091894e4242798c1471e613e167c287a69e7f3e6c79f51959d5e1e9a8c9ce9307693d5e20687b69ecb3d947ab4f3d9e7a1eda8c8c6170f4d3bc67788dee99e333c43dd518f9b4a0f228c6c24b0f49462e12287a4a313366409e518784821e928c2c2270f45460e23987baa30317c43d2517f8c2a1e9a8bec7370f6145ee30c87a6a2f3184c3d351778bd21e928bac5eb0f4945ce20687b6a2e31e243dd516f8a361e7a8b6c01d0f3945ae0c987a0a2d306343d051678b9a1e8a8b2c5ef0f49458e2ea87a2a2c3174c3d1515f8b9e1e8a8aec5170f3d456e3b887b8a2b319543d74dd5817637528abcda30db1455631f87aca2a7362c24a515188ea1eea8a7c2430f49453623d87baa29719643d751498cb61eba8a3c6450f5936866d086c8a28b1dcc3dc4d8f9b1e020a8a1c57f0f41450620b87b6a27f10443db513d882a1eda89dc4570f7144e62bd87a0a26f16043d051358af21e82899c57d0f4144c628c879ea25f14543cf512d89221e72895c48d0f3944a608b879ea24f04643cf512582361e7a891c2b70f5d44866cd82f8a23f0aec3d7511d822a1e7a88dc0210f39446600d879ca22f1ccc3d851159b1e12f2889c6430f59444631e87aca21f19043d6510d8c761eb283ecd7d20f9442e3d882cf05961cb436f87ac9c8706ac721510983ea16943d14e9f8f42160474f84a301c5334e0e681c9034a067c6698d86a20f194c3d75105814e440e01c80e29c9b3d9c72687a49f23) (ReplayFast.packedGroup 6 0x44a46638f9918be38fc1bc91d723be16e43b590891d263d5a8efc0b323be42528b2cf13063e0ec47ab51df996e360a8f0c7a123c612743d69135063e3a4c7ab51e38f421b9472d4dd187fa3ce28e3c6fb1b1146be5c791d5172140866e6806900c24082783cf070f3940867fa861f0f5d3f4e3cf8e851fa616e2783c49f1e0d475635a91d4a30b32ec76051e7875e0ea46c34df797aa1c845e951ad909239aa692cfe90f59352e2918d4b0f3e15243ce809f1edd352e3d08d4b0f6e0eb41f28d249be70de422f91409a4b0c8c7ab4e4784ea4482828c379103a0dda7d7c6690f5d3ffe291879f068e14a47ff8fae9a97352c828854f1ede1e7281fc7991e2a3f22828c7b10f6e148c3cf83470a52352c8938f211872331c3d0814d1c9a3dbc034805d0f3a1ebc2a1855520a23d1c81f8e971c8e34943d18fa71a5e377c74983b100861eb430f910d064a0de46488df305aa3af416c91ad1bee479c231845f230934967a38347198e34943d08e4d20de407c81080f506f2324480a8ddf1be63af48de8d830f760d6c3cc8f151f8537ce3d7879d0c520a546f982d5235e0b6a723c41f047a1eec0e887991e2a0f5c7e4503f8a461e7c03487af0a520d1c7428cc7038640fc3d28e47238e37443dd87991d9137463d185230f3e0d1c29483f91ba237c43cd8e7b237a31ac6318f109ba3148c3cf83470a5217ec76a8f9718c637448de83e72129471e1a38e4d20de407c6f8902101ea1e643cd87bb1cf6479a723ce4702f23e9c8e387a29c8f106c8e987bb1acf1e646f851c78f4a0d1c726906f203e165c6f890210f32471c3dd503f998e0d1c20f80f30f761e6478a8df11f9240fc3818e7b1b054146291879f068e14a419183729d9f3b3c6c24d2598de03c4692518581ea407c8c25015a02a41446c3518598d6318c8c251c98f4a393483791c8a3ab1acc6c2503fa3a641bc2fd87a30f4a3e9c72f823b207e0de46598cb52309352e29185291a961edc3d891d50f761e646b1879f068e39346b387ad23ae391c8f18f7521123c547498d111a1e47848ef9165084a38fa8f1c79923c637c26b3c7a1063e0ec48f08d670f41475620e85230a52352c3db87b10f421e7c1a391d50f5a391c8de80b10f3a187c3d783d5238a39f43cd8df09c8f1e7c04d8c5f0f3a44a430f8e46a3ab148c29487b70f421e7c1a391d4a39b330c6c14e4186be0d943de4fd9962a192c58951c395ee2bcc8d091c2a3cf3ed41bc4d4b8f42148c3cf83470a52352c3db87b123ce0c941bc8fd90f761e643cf834723c637c27ecccc307ae1e7c1a3841f238a117c2318fd90f4a37c43cd8e7d1d6a46f47968c5d21ee40428f3c7b10f42352c3db91e70f761e64291879f068e14a46f891e38f320f5c2c887a1029a1e7c8e9906f0bf61e8c3d28e5f23c61ebc37d8e41239a47a685a8e4a9acf1eec3cc83d71aba1e7c1a38e4d063e3fa41d882cb06f240247a387af0df61c0c73e8eb51e5a40446888d891e2a368c7358d671fd63f448e9906f0bf60d6c6c387a30f4a07fc72f819f1f5a46328f3c3d70a461e7c1a38529083a47543d691d7238a37c43cd872b1cfa44348de849f01361e728f2ce432391471620f87a5083610743cf834720de3e5c3d18fa707f237b479b8e3f238a0de28eac41f0f4a375c18f83b1238e165c8ea4e418f4a072c030810b0f3a463484981ff1c81478e3cf8069214a47340e54d4b9bae148c3cf83470a52352c19287b706f20dcc3d88f4723c23a4c84487990f76107c2318fd908be1e9484a8f2d07ce16f47da8c5d21ed47863cf83470f62375c3d091df1be21e643dd841f23aa3bf48e351c396162c1c5908b1d21c646968708b51169e46946db8ba11c41352e3d085230f3e0d1c29487b71a963a4c1d887b10f5a475c8869089093e1e643ce87bb013602c48e151d7a3ae1e7a6a5c7a10a461e7c29491df1a961ec48ea87bb0f3237c28eac7b70f46107420d83f91f4e3ce48ea8e3e9a9714a4291879f23be1e840a687b11a961edc6eb879f068e39346f887990f361eec20e841f0f4a407c2cb91c71c7e408404e91290b7a070c7968eb4a38f0de4804845f238e16f28efc7a1029a0d1c30791d320de1e8c7d38ebb0f62477c3d68f7523c21eec2fd87110f4a10948f1871721261e728f1c7b70136470471f83ff1e7147863d187b7083a0fe47cb8f391e6e38fa8efc7b7063e3fa401e8f391faa1e741fc85430aaa476a837c5f50c0641ba697cd2f0f4147763899092a3b73c543dd51d98332361a8ebcf470cd2391c6ee51d598c2317478851d38836108c8e8c7bb239f17ec3d251cd835e08f489451cb8b1e07228e4c59722c9352e07091689a5f3e9c8b551c58f6e1e7c1a383f91fb2471484a514ba20e452c6978d4b1b09471e7969140a38b3cb480851c3883a46f28e0c09b0162360a8dfc3ff212946f67da8d259c7e0de267dc7af222e45248838cfb1a4a12c43df51bb96022c6a6dccb01162d43b656e8aea9b532b745774e059c0a36a2772cee51b513b6676c90eca187293c87650eb949e43aa773cee7147d43d687a8a3e9c37275c4f850c593ae27da831c9ad137d38664d689c4a17742ec70c4e119c223862702ce051db73b6c76cced920c63b9e773905fa0be41748625011a0221e7a82ed05d1c3642ec8614faf8a463eba85dcdbf21753e3e7c787b89b87)) (q (ReplayFast.packedGroup 6 0x1eda738ce7100861e82987cf970f76180c2fd87a31cbe1e92730ce610f454ba63d6861f25d132160e481d1187632143de530d9ce200dc89c530b899e16f294ec79f22524a749404f779eee1ee2706c063069a3c8273bccf51ced372e26a85490b8547660ce91d89b8f2c543278b129b7304fc0a58d869c57430471592ad1b7144260fd91090f49385e6e48e1713a627446e389b9101626ea6ded2a91b7a25644ab8dcb1c194ab659492ad16554c265b8832516e54c1e3d88bcd25e22f2a6e4cdc923f7269c77f89a8a553223495487ad23f61e84254888aa5532234022888a9b8f272c6e34e0da352383290cd21925521eb27bbc3e91d694aee90b92bb0f4932ae06180bd220232ac7bb5305903e44f297ac1f325e94c0e37d908523594c06020832101dd47b648591ed12194bfe56c827b15b549567319254a147428c3d25255a4aa379297ec0cf01a6360a97dcf211872449a97cc32722e54bde3dc834d1d694bd605c8f40a3573eb48c550b9a17212046ff4e0b9c1633e48d552f398c63d02978c3d70e0e1ee2977c2cb068a0dca976c7b721660c4479c52eb828e42aa974c4a122194b9e94687aca5cb3a4c89a4f93869a3e4a971c3fd1bc94b862d085bca5470eb495152df879e06940e65229875a0e9c91492dd875a0e9c725500b833e050c0e9528d8f424a348a14cfd962a4a9467e900aa5b741f48a152d99a6634f46e252d7a15e391296acdd701cd38ee2cb8e3a9ba30e946e852d3874a0fd479c52218f4a07fc91052d1816e360a967ce7901c94a3e39d928ea4b70cf492d52b58d564ad43d752cd834a405a965cae910362b9a964cad904fe2b6a963c82306f14b1673884a12422038a94fd29f0f414b0e29e85c0a55746a449f893d09f24aaa960c93f09ee24f295fca4314a54af64dd925513714aee4f68e4313d54ae61fb8d82a56f072c751819f1b0d4ad616592b3a4b20dca958c90b01962432955c925234e4aac48552af806a031407252ad962a208458952939b464a4a955c925234e46a4486893d1d724a227f5c7bb1b123c543a08feaa5532b643138adaa54f1ec46c48f150db645f26d0c6df0c4a3682952cb1516260aac15187bca5470e9c6c35277808249da950cfc31ad63a2294fd0570b82166494c529d81f23c7a94dc3ff1e814a6636e86e11b11376e4dd8ddb13714a5e574828915cd4a5693a8fad22514a4e2cc8d88a52348343d2528f8f42415c731928d907a44da945caed16054a2626d8dd4a50f42e42418dfea50b3eb493f528399b633d46c352819e42200408f527f9eaa1f84893527d8f4244dc89a86e11cc549ee7d6914ea4f3128473887ad24ef0c9c071527586760d2c6c1527386460dca938c54b0a7a3622937c7a10df21bfc6c4853d20ad49b63349256a4d71e847388039213244d2934cb1505522c4a933d10101d1499648584db1219498e6538faca4c343bc874525f8f4644047a084031b05494627c9250a4bb318c6608d82a4b70cd46c152599d7e1ab43cf9257868a1eba92acddb1b4a3dca8d2cda916122c8c87190ed160a2c7c8d252538a9e1e72928cf8909e2493e6ce8d84a49b125c3df524b834a463a924c0411d62038a923c05900be1ef2922c0cd1b05490e7c48f32a4831bf43868d88a05f13848178d82a46715a4919523f806603946198dde9a271e7430f8d131e1148be91787b8a47b0284790523b962a0a9c58952399b9a01a48ae5237996e3d0272ac7a1244a44e43ce8e711ca948d65c78b9106ae0d6c6c151e78082479c8b452338ace3622918c61f220d3dde7ae8f77188a32343de522f8e963eea916ce0724572f548578bd2a4530f3c6c3522781d21f640764e83899a3a0a912c7a1228620d489c52238f4a07dc910c19f202d487e37c86ff1cc548768b38d0722c1486e7038dd8a4332b641398adaa42f27b40d389eaa42b09c40329118a427166429e85bea423029c3ce50038ab6400a907c55b0aba3c327bccde71ef21e92906c79f1f5a449a742ce85099e1e7a905c5fb1f6e1e941328de4a413375c6f752078b12161c6c44e339c661eb2902c7bb1f2e460a901cf4b1e7e48067cb87baa3ff317465d8d82a3fb2f545e983df07ba1ef2740c4cf09a23a043cf51fb9116010c44651f9947240b451d51f7962a2c4c72e86490f7d47d65ea8f0517a547ce4dd8169137147c60a3814d029216e4268879ca3df1e940cf81ff23193f4e0d18fd2a3db03540688d82a3d73d1c8444f739d4e3dca794c7af00ca3ca272ecb150ca22c4a794cf290f5d3fce78a8ff2a35b46b47f64d139a2639727e9c0570395352e7d38ef2a25b1e746da883922593ffe7319138a2cb31dc73b51cb9b9a472a8f0c5230f3e0d1c29491e1086e1edc8b2879d1ffe01846638f9918be470471f8379196e42528b2c7b122ca3d1c8f083d70f6e10dc6a585230f3e0d1c29484d11fa60de48b98e93211242543cc845f0f7547168378df0a07302cc81c51658f6e352c291879f068e14a41b98ddd00c21e742688fd29edf3c548be4fd38a461e7c1a38529063e1eb424f90211f3244a46638c5f1c7d47863d887b71a96148c3cf83470a523a147898eb50f3647843ce8fff00c23f4c7b780b10136331c6ee876b1b0638fc7a38379196e45047499088a3c3148c3cf83470f6e14a46a58e850f623c4c75a879b23c245943d6849f2042) (ReplayFast.packedGroup 6 0x4a1c3ce53c1a05a405a9e1c3371f46330c1bc5071909a41c29dfcda51b1141b6870906c9e5b19b49a8501da22e213484451c78e02471a9d3c70322b54ec69d882550f4a1e9c9d387bb0bf61ec43cc8df0a7072c0c582938315fd4ed619b833f220144b63d3879923214e9e9d393b10f4e148429282550f4a202477f87af225a4ed480e87a30b2e17d42e085bf0a1613fc2848f2d203e46046c093bf0f624f0c38093c0a7871e8c71d905721623a4c8a053c18f5e1b846af9143220e45643328cff20054efe19187b6a03b407419187b6a03b4e9c80e93b10f4e148c404912d1dba43ec7968ef70f3a4ef63db83f91eda3d129ddce4d1e054ee62fd938ea76f3c0c22f8378a76b44b40c18ef91e5a4d92896c2550f4a202477f87a102921e7426a8ef90b823cb42cb90fb0f4544fe738804127573c243d650fb8f6e0c8c87d53b1a7624eac3dd87b90f5e1edc89f87b11dfe1e843dc86ab0e0619a4372912d1f8e456c39c8323275a35e494787a2a25b1e6c3d3513f8f5e1aac0a487b10f3a4ece38190378cd239d29d8c7b90f624ec43cd87a6a7631ee43d787ad27561eec3db87b10e060c7c3558eff22b61cec39f93b10f4240dc3ce8153028a4ecc74983a51b0e369482b93ad0f454ece3d687b7063e1ee43d786ab0e06456c39f9172a7631edc1d89172a06f202426a873f0f6e3bfc8b98e93030617048c89143275a40da9d5c7af0f721aac9d3901d0f4e148c3cb87b10e064eac8ad87470e7e4ec43348e750f3a05243d086e50e721dfc8c853b18f6e20240dd8eff27621e7426a87a70b824ecc3d186031be14ece3d687b706464ecc3d080410762039489f82231df54ece3ce84d50f5a46443bf8fd52766010489653b386464ecc072512d9ce249ac8968d1d25314ece1918e7901c54ec63d68323007246443bf8fd51e8a39e407153ad87f24ea29d3d3a70f761e9c9d687a504aa1ee43cb8e34a75f0c8c7ab53ada74e1eec3d385fb22f54eae3dc87030f2a3f1a9d3d3a70f614e863d185f5274134e68878d39221938ee71d87a2a7531cfc84a53a78f4e4e9c3cd8e34a74f202477f87b904aa1e943d38e350f3245ec2fa87b70f460fe47cb8323212a10ec796938f0b7e0d4c7b68f4aa74b1e7426a84a11e114e8e8a8881522994e862cb9160a73f10a46c3539d87620c7c8b9539b89aa12d4897504fa592413c3d753998a46133c89753978f361ec29c0d3810f3d4e567928cd503914e4e92381cea7231cfc21e905b1ca14e3e3dd8f971c794e3618f87aca71701940e752858f3e093c9424cb581c632d40765389863a0fc48904d4b9a961e8a680d1611a02458a9c3d3272141494e6eb809f24a616e29c2d32706e5480e90185bca6df4dbc3cf538395fa4b2c8764d0d9b1234346889162a703093c906537f9f6a38f29bec35d0f794dee99a8ffb06e60ddc1a98e3ea6f341541b4905b1c794bce63592f2a0db2d3c8664d039a0641b29bbc0f51b9d4dd671790cd169e38b68708e2d255a2c629b9c3f908314dc616990a0a6df44943ff8f20a6db203c2c9536986b64da29b5cd171b114da61ab91d51b2e360a7ebc79f049e3f5a91bccb9246d4d9e3dc92411b121d1c72853658f6e0c8c8b94e758f5e187c73a53638f6242249b0d26d186d351e6318d82a47f48fc3d04d0d9ac234346c45161a2c2351c8b14ce799d2339c7224eb1a2023ac4072535fa5561ec29aece7101c932ce8b98cb322794d6e49f893d25823e243d25359927e3ae449e5357973e41845eb53558f3a30fc00a8e08a633242c05d890c9c3b387498c533384fe1e729a3c9ed0b0a27aa866cb51219a36dc9a3534da69a2ba29a5d34b26923ab4999535398ca3bc29a8ce7109421eb4190934fa59e038a9a6c63115cd4d2e19a835306ed4d266c18ead24330cf41b952c9a59248643ce5347974238829a2c9bb246626e284ec5530a9e42748b4508f806e423a9a1c03724a53d766228f5ca3f328e451d91f90b461e929a0c59f0b7d4cfe1fe913ca67b319c6f2533b95d218bc57353398f46165c8b14faf87aa3ebc3d851898ac2462299bc0610f3a1524810532ba6563d5299ac30926670d641ba53318f6e0c241fb8f38a65f3ed41ba532d86860f547bb532b86823eb2994d31107d2456a993cf470f614c963dd86030f454c8e3d293218bea17ec3d183f90f7540361e6900c9cef31d473b531f9c6a04cc75b80e4a63b0c8401c80eaa63700e47d84d4f8f5e19a47fe91071a9e18746c24e1f8f72106c1e58eee986f19c41b94f038f723c0c7774edb8f72106c1e68eeea34b1ee42fa906f0f4a09547544cef83a633bc0e4530986a60de2955cf4706e54aa695492aaa60f4c1c98491a4a3874c1c98491c2a19f4c2486751fba3f64aa476d505fa55247ec82f505da3f64aa482e4e179c2e30da865ce172195370e9548dc2a34f4aa48d34ff1a5523fc2815d2a9205536fe9548dbe9c174aa47054e19a3f6386285dd2a9217536f66de8e1ea3534aa48d450f3a61243ca76cd1fb25523b62866d3092199431e98390c6a0c747ec8314e21a60e3882830d30720c1468e98491a29b6f4c246db5065a6124192702d2a923f63812773d2a923f63b9a98cd1fb13614c5e8fd89b29b9337244e65315868a41ec98a4cef99de31e46c3531586920d1c8ad52578ce219a492b8372a627165c77a531187e6)))) (q (q (ReplayFast.packedGroup 6 0x4a8c1f28ecca85b19a461b83430f5d50ae57690e116122c72a14ce9322e53d1e75f8f4706e5509e3d387971f0947fe07191ff01c9466639f9198a84b1edc1938f66a847102410f80e8a8430fa43db541f884a3ccaa0ece4d083e3b12a0dc3cd08463e8aa0cc7a524a2453aa0bce71006e4fb43ce854f1e1150563d18ec1102a3c42a09c30b27ed504697d87bca80304aca0080e8a81f318c799540d8f4a17d42cb901f281736048c054098f3e0d1c09593cb224d501e1b6836901c550163d18de51f4e3dcc8a1516d9bde1f348b65403a78a38d2a00c79f068e449c6a38378a7ff4bc43818fa2a7333afc1a39398a7fb3afc3558fa29a8f331465c8d46a7f74f1471a53f9836e453a9fbc35906f134967a386691a494fd66488378a7e70c8c84753f1806e038a9a1c34706861e7c3d793ed268644fa805d00b201d4c3e9878df0a7df1ee420e83371d51480671a917b108648029f6c4d5006e1e729f5d3c522f54fa69e2917ea7cf4c8481e537386464dca765c31722413f6e291861a9ecf1edc1d88f38a63f1ee43828e50a4371eec7018df724354f3e97893cea65b4cb43dc52598b723c4c39f87b89d7f3afc92c879ea39b32dc8e6500b9b4a48ca8ebcdcd23ad3f5e1d68fa6a5ef17d43d14ddda0de44ec12887a4a3af3afc088912ea7bf39240e953d3a02e331c8c64f4f95fe4b2c57e52858dca1eb29eed3dd0f4935968448d651f914f9619d834b27554b9693587aca62331ac7a04edf8f4e3b7c3d785b526224b943d893e5250a3d3c3cf8edf0f5e4f143db9311074e0ec41d687ad01424f4c12c93df24fe01a40a38f2104320cec1a58cef030a4f2a9e9c7b10f3e1edc9e991d70f36093c7f7923d0f49475e3cf83450f624f4c3cd83b10f5a0eb41d393c527be01a40a391d71e423774844820d23d64bac95b8df102f21e9498785f5264237929f2d3111dbe1ebc7a787b7227a32cc9f287b10f3e4f1403492f71fae1e6c3d293211be14f7e3cf80690f621e7c9e292f70f3642847a3926d1bb94f9612c879ea50b3d3c3cf82591e9e1e7c76f87af00d21e9c74993110f6e44f46598f4f1dbe1ebc9e28fd70f4a4bdc3cd923da64237c297bc79f278a1ee497b882524793f5e3cf8fd724ea0d2c04e92849e9f3d3c12687b71e9e3b7c3d793c50b6e16d498893e527c61f8c1e7873d0f624f7c191936525ca3a4c95187a7028e07dc805879b043206148f58e79263d4f969888edf0f5e4f8439e8f4f0b6e16d49f293df8f6e4f149ef8fef06464d949728cdd1d260ec43d383ad1cae39243d887ad0f364e1c3ce870525660dcc1ba84b326c60d0c19e8335196e164c8ae8fc71b0649442f38f671fb54f969888edf0f5e4f847a785b527c94f7e29187a6a7cb4f143db8fef06464d9466e87b125ca1e9c1d693e50a461e6c72481851be2038c072930f27be083405680991976405c765918ca5cb4d9474993c5226a13a497253e5828e4b729f1d3e30f713d3e7a787a51dbe1ebc98887a70f624f7c6f8879b0f720f549f0d3e10f714f8e1ea93e186863ad2972c7b706464b9489a87ad1ce24d741658e7901c53d3e3d293110f4e1ec47a7879b1be24f7e2fd85f50f7643ec3d14f4f84b61ee283ac7a50ea241d276fc7a726224d9476f820f278a1edc2db85b51d2609643cf85230646038c738913f22694eae7d68d830f4a03d49eec74b0bf63b12737cec70f593b7e98885b51dbe39bc9ee510584363d12737ce6f278a1edc3d391050f5a4eac19191731cae3a4c29187b10f3e1c0c3cd9362a75744143d693c50f6e0c8c972c7a122e64b149725105a78a1edc18f9105275645cc84a85231d260ec43cf87b1226a0184381879b1eaa3c848448f4706ea053c65b8f4f1ff54f763d393110b6a3b7c73793dd0e061ec29eed3c50f3a4eac3d693651d261ec4334879b21114eae3db831f22e63a4c1d887a124f244d26e9d05b1e6539be3db832322e602843cf87a71d264f1405680990a461ec4381879b211219a47a387ad1cde49ac0724edf8b6e16d49888edf22763ad465f87b9068e1e7c3db93c51ba63fbc9b283231d264f6c89a83b11cae4eaa9edce7126ba4f6c62e80e29ba74f4c3d34edfa6224f142db85b51dbe4f4c3d34edf8f721edc7f7936506463b7c6678e9319ba0c8c1e68d871ba64f6c89a83b11cae1eb43ce8f090f3e02841a390211e414f6e738935d01c632ec84150b3a1660c4484a4fe180823f843d653d5a7aa1e8a9ecc7190cce39aa8e8c41d084a47429ebcce118ee361a7f0ce71006e3f847fa53d589c240f29e9c7b90a461e7c1a3825d23c23aa29e8cfe1214d489e82b87a29d631e8c8808eb1244e31847a053cf9f5e42229e6c3d50f5d4f2e0768cb51a8d4bc697887b09b6300dc7389134a3bf02748ef5039813a40e2830d0611b6137266e489e4a62f37244f14dbd9b7a4c5a9e4c90b121a4ac494487a2a78f080c0f885baa4b349641a887b8a78b04b43cf85270f4d3cb624e8f2ca6071c049815295a52a1e7a838d0710f6134366b08d0ca6a312749a8520b8c06482a8f3d1e70f4140fe81f87b0a27f00dc89f539ba7361e7a9ccd3990f3d494e05092529c1b38343cf52c5894e4b12935c04124d549e624e92789f27097c7c952d3a5a61eda8f5d2f123d542b638290aca71302b49c4527fa4fe1e7a8e5ceff239546b68d687b0a50f) (q (ReplayFast.packedGroup 6 0x35c499c54919b5a3b3a903c9ed240e27aa70bc7ad15fa413470b4fe7927e4ddc49e4e17960e385a9bec36126f950f6a1e8da91e9e2c247f3548f9c4651eaa41cdad1b563b3ca4151e58f4a17d48f2548d9b8638429a0c53d2681522e3dc87970e96333aa44ccc5198e4e3aa43c3f91e7152166d59478a90751e48665481a18a388ca3d8a5321de43646d68ecf219a51e46d5947fa1d2439c54590eb242e47ee70d90f4a2db45b43ce4e819d02097c8fd547d9d2642227b3c7b7063e3d9a700d4430f5947ee3dc87a70f36139c71a53078bba16fa70ecda916124e0c58e8e2d163244748608db728ee2e848328b9f20c14afe7318582a0c32f74830546fa3c61eb2740ce810f4e3e6c273917a9d031edc740946ea09f413c95f5383a09e4e0a97fd2ff1c3950f6827943d260d47e68fc92ff23f5417e97f905ea0bb4bfc82e50bba5fe42ea708d2ff1c21369e8278da6a1db413c87650f3a87a43ca6d4d04f1b513b668fc92ff1db1468ea1e91a29c0b47e497f8e04a0cf413c8334ee7a5fe47e477350f5a3f243d2865d0cb23f2380280dd1f92196406aa3dd1f9148551e68278adea8ef50f45a64dc99b9227f26decdbd139151d66e489fea8e747e45225471a3f2291a767d04f15c150168278ae2a23b50f45a74dbba87a2d42a33cdbd138d4eae33486e5222d51bea3787a72756519c3cc87bb1b764472a34c7a30f760f9499e8fa706124cc41ac8f791d264a8c1be9183260a3664993855128d14c168cc83e90b7d44766eb84cf068e3c843d393c5083e1e948bd906f0f4650ec20d911d198e3934268879d09a6132498287a1029250148cc83e907ca4cf47678fa71b3a3de46c285bf09fa16348bb4ecf8f46106c1f28437267a3e9c0e593311bca31e495153058f46106c663834709a613249828ecf280b3ad484a83d11c7e318c6a54ecf883e1e9420d83e520f23e9c6f65305883e106c1a384d10f3a134c26493050b5641e41919094a0f31e946638e4d07ce41e48bb84fd1d9d4c163d191e30f5a0c7c969930527ce3cec6c3919907d2501410385bea8df519c3dc879b0f4d519e7409466a4372f7490d54679bae133ca3383471c6e3c82a33d3ab099e375ca338ebf1c6e3c82a36cb0715da3f9e5918fe6a67b1e8c1f283e71a963e9c99e8d82a8d746641f48e7ea0f31ee48cc83e9086e41e42df54699e0a445a83cc54b0f723ad483c83e51c853a1618c8e84a5174cec945544d861a5132a33c7b920b61c0c7e35305a60a4252a32c3f5074a45029f3c3e5075609e41e881531d994de637d87010e56415a742c2771d794eae9d583470f4e133c6eb8e850f321e6c75487b707ce3a04988c7bb068e3e6488e94470f4a50ec8bd8e3d0bea3ed46a39310a49f336c66e8e449d0b3a049d58347099e375c71b8f20a7571e9c3dc870302564eac75f8e84a7571ee43cd84d10f3a133c26984c91bae3f1c8ad91990b6201843db93ab278a138c7908f5506720d0492787bb288e1e949bc90b107f24f9aa23c7bb01e6511a9d5c79b1c694de69bc9094a49f1d2492793aaa6574cac7905463829245a2a15d3211c921e928e1ce492315412682487a09ef70d347bd51c5a38a1e9a841c09921053a4674887b8a19b50f457b8af3161a2c848718d95219a470c5a78f4f285551861fc8de4a62f15e43d05185a30a379285cd0cb1b7a372482792ff23f227f48648a4714b646a47098e1d1392277c4fc8ee3148a295c86e90d121ca2b8c4e189db13ea388c5218a5321be42fc6d68ae1259638048698da7233e1e746e18e1120c6386c87a90c321d236ac56f8af3160e2c8c6ca937516062bb46d4904d1dca42e48fd4e1795da3f9e5819375a87a4dd26e7c069039938ae9938ebf06e546ee8dd8e2aa6eb2c7c9ba4fdf86b23f7a634cdbf1b8637fc49f893d26b631a46e7879ea19737248658fe70f4a385c9a38a029fcf372490b90ca9b9336f46e489c71fce1e8c98b91f313a13f9e6de8dc9138e4c5c964d00513a5413e82787ad25923f9c3d750cb93fa432aa2fcfb520a151763bf87baa8b30b2c94291eaa8b71e9ca2d83d50f7251643d8545b8f4e0d1475987b128b31e6c71b4eb39d661ee2a2bc2c9059a1ef2a2aceff271601944068e4e9b7b36f497fc983278a260273fc5451cfd4afea1e91f9149627d47138a4514ae3a8485f8dad15c2470c56f8dab21d2386c8778e25257d3f9e7f392ff0f394c2e2cb930aa42b48543ce54539cc641f46bb91169a93133c2dc506d868e047a66fd43d1b46337c6c48ae71b8e2bc45908b0721c62c748364d419a823522839c53d20e54e963ce8549274951463d285971b8a3b12a27cc3f002e3822a26c3f72281512e90b89f4a5972bdc5858b0d15fa4b2c578544994ae3a829abcdb720ca2e849ab544781ee3ed46c1944587ee38f2767c0f51d9d396e3d086e50a8a396a850c7b10f36428267bc1c9039a33dc6dc53999cb24e626d0c73b0aaa3682835c0b320d5452e30f914aa88351043dc54438f6219a43819088a5af4b5c3dd53338c4e4ccaa20ce97287f0f3489d543d96964c9c5a4543b8f4e4c848bd5439a286345c2e054379a324a62a1ad0b11e7150ce8808f44a86332bc88080e49e4b18b46c4541fa202351ca0f53cd896a4f32741c79f1bae3a0a6bad15b1aea3eea667c7b91f76212c7284ce199c207246678f24a85f) (ReplayFast.packedGroup 6 0x1e9aa43d4870f6d5196a3287b69d07132c741541ba8361ee29ecc6db27b14e169e293849d1f46647474ecfa64e0b5267bccf70f454496892879ea94352843dc4da18dfe36829d1d3a30f7550a68cc9428a7d33e6c9f453a78f721aac9d3505993da06ac4f5546d8bea37c294bc7ad15fe4a5ca36535794a6276c9ab53e58f621b94a214e1f8a46387c3d7547b96164b2c57f4e259c4a51ea93fc06924fe4f9479050c1a18236cc82c54799b02398a6d6d2871b7d438e8718dbaa1cb4394a024c3fa1de30fa6d5cdab21ca36b4a3c94051d9e2bcc5768af5161a2c1ca4ecb0329394b8e3d18fa725c6361a716ce2d23764472815d05b214533e6a588e1a9fe33fc467c902aa537032494d50f1a1e236549568b20a51746bc9455249993632740519248a4cb49946c2890b09c22432755ceab0f4d4d5e4fa948ea8ef1ec478a8f74a18336a49c18b09163e2c6471690c1223b4474a3b9356a417180c90587a2a95f3aac3d3520b87fa059c9055311a45636648fa4e23a33e520261fc7a51516481c8748c3ea95352a48744e139b924324a388a5b21963ba486d906728ce46a470992ff138627844fc8ee328e6295c75090bf1b5a3b3c57b90d513b627d4711947b14a643bc8748dab28f22bcc8668b0d293e3b9487590f51c36418c7088dc31216243426e84df23ed4dfe6e1937e993332649885125a24e1f7c8924e9d8dc24a647318e9c9db33724864947128ce46a470992ff138627844fc8ee328e629744928ff11c22418c4ee89f51c4651ec52c90dd21a24394a028e1b21ea295486f90bf1b5a3b3c86694791b5643a48778ed92562298a9c3ce71226d4afe25092be9bcb38446f251778a7a16fc0718d171d3951a665e8cc5224d42168448e6b211a44e46b986ff21094bd697a87a2a6230c449334e3f8f5e2cac95290cca01726ec80589b8a9132c54589926905560a8c80a4d678856428a7a9c6db1cd53e9670992fea22335b48a3d147106e444270fc06928b55236a469062a95343bc8e7c9f5291e294aa37c6030f754a2e9ba928b1b0940be485890d019a40ba966c423259933863d08149006e518c6708ddea8c71e8401b94629df71e8477d88071d754bae12c92eaa7bf0e9c1d68db927bd48566eb8eff107648526a1cd430f25426e3d3860322fd33de77988131e213d8e3a18d8499e31edc6788f631f59452e3d784cd229533c6188831d1f5940be485890d24ca4c64817537f9c224dfa63dc33926113fee0958361016a3fec1bc5079a0f23b929bfcee51bcb418c83cd1fb21d53cae9608dc2a7a34fc49e880e2a1c3438488e54b19c22418a740c7b71d0252c43d38f9b1be13a063d894b10f4e3e6c268879d1d021ebc03184cf1bae1e6c3dc825f28b645ea7bdcee51c394cf68fe8e06a7834f043d2545ba78a0d147904e0d8e9e3d7a7c9c5bf0f4244d489b8d17253151163dd841f288952ae3a48fbaa5e733149798d82a96352c474087af29561e9c268879d00c6133c6eb825f1f263e6412f87a722f638342fa87bb28b61e9290dd21b0f6152c66eb84cf1d0252ac3d794b10f7638347c954b1a962375c26884c909a6133c74094ab267a1ebc1a687a70f3a018c12f83d51f263dec7958e390f5a1ec43cd91e329424f8c7d185ab20f152c66eb84d10992134c2678e81295652c43d78de50f7638347c94de5869a1e740318de51c1a3e4a99ec7af267a1eec7c98e0d8f4e4f14a4d8e38a67b1e84a5887af069a1e9c3ce80630f6237943cc93fb1f2537963d183f90f3a3794a43913d062a4cf4706912508764bcc9bf533da78a4cf48bd4de58f460fe43ce8179030a05fc6f28ef31bde44646338c7b04fa3ed467892a2a67b1e8c1fc9487266244f41b78cf1271e107499e54b18f5e1e74a588cf70f621ebc1a6806304be0f5484d8f2b28dd33de3d1834d0f3a018c3d88cf70a8a473c3dd94a907f23d9c3d684a70dca160c0b48f791bca4c1470f913d2546060c0c58c7b1bdd52c63d7834d0f3a018c3d087b119ee473ca5887baa39f1e9c3cc8e371be24dbc8e74cf784be052485254b18f421e743d794b119ee0eb43d183f90f620d343d380631f4a1e947a993c51c7245ec3cc8d6702124bcca448e3f212a0f9c9888d831c9a106c6ce8fa728d236146f684fd260a162c8bb4d678f5e1e7412f8f7a9ea71e8c1fc87a7224a4bcc7a9841d198a38f49dc8d669ea738fc7a991bc9f4b1e9c3d183f9069a018c12b936f083e52847bd8fa51c723aa41e580f70f3251a267bc7a307f24062a58c7a307f21ec41a687a700c61e6ca58913d1d260e9c67b8e37270e52ba67bc34d04be0f5467b845aa9631e9c3cd844b1c723832a54c7bb0f460fe43d3879b0e0a38dc6f89125291252a2a53d4a70f4d52be3d183f9224a4bcc9bd54ad93da06844f554ab8f4e1ee43d8879b09ce38d2a54c7a31ece4bcc3d68e3f186e51f4a4354a78f2e3b22740ce810f6130fe70d8dab21ea51e48758af31dca30fa66bccd7223133fe67f9158a32f30348cb54a59b5651e4579949ea3570fd41fb8e492355528ea3d8e25242e386aa4cc7a51f5a5262a50c34704ae3aca61fcb0d293d38263ce8e09187e003c00887bca93f36a45849383293b2c8ca4e544fa89e1e72a4ecd9526e9526e421917aa933428c63c918aa92f0d641a9933ca92b31d463b9016a9274304a3b4d71a07a))) (q (q (ReplayFast.packedGroup 6 0x38c8638e9d29964a4495a905106e63f2489282951af2351c75e8e50a523532c3bd915b26521d3c1f38ef7252149e692487a10a920c9c3cd80e31eae03a493c8f3929960fe43dd8f93256a41441b9903f224a0a548bb93891a8d3e4e3bd93290e8e3e4a7fbd26d0f364222924c3270f3649dc92483b11fee423c6eb809522e61e748cc94cb0b7216f46888555296949b63db83270e064bbc3d750a58f6e1eb4852932724da49ca852c7b7064642928b4ceff0a9245a2852d0a52332448c3cd947d22e5535e63d83390f760de41ab9472a14b448c3db87ad214a027c3ce8cc11b421e6ca6b8cb31d261b9436d93330646327c04f80a1014602546eb9173272245e42de85970b3a4c3c85151799d7e1e743d1837306f23244662835522f23e046e6806900ae01743d78f871df600cc7f087bd1dfe079c8b551799e7242c4a4387bb22e64e4475f837906ae51cc64f85130f4a52d48bc85431f364f1c8515333993e027c3ce80a301421e6c19191118ef6416c8ad8dd722e63ce41f291110f4616f42cb859d261e428a888d05b290e1eec3a587470f4a49ec84993c69967448c3d6879b0f6e0c8c9b154d78f6e429478f91230f5a1e6ca6b8e931966532c65b54d79e3e0c449b151238f5a1edc89194d70f6e429419187ad01420254051809f0f3a448c38187af00d21be46608da10f3644448cc873d0eb650a49d49173228e42c466e83ad279647fc9999295021e31eca6387bb1d1251cc7cd91c30f494a5664f8d9f1f024a5494e8cc7198a1e949dc903aa6670d5c1bc51118df2375c88887ac98db201c95b5147a28e1eb2888c5b921261b6c8888e6a9e4b1b6c6c4503b8f4a3b1481d859f1e4a3612891c703068a1eba660c7a10a921284a5b53d1862203241ff80e51e724f2e0c28181215542963d690a527961eda974c7ad0dca01a403087af25d21e729e5c7a10f5a1b943cd832324ae424484250a58f6e42949e580690f5e19a4191942927a14f2e85291992796330489187b7023e3c84191925727e64d9493180e901c650a43ce83a7075a060463690a71b76074c9998c4323b23b2ca2b8d4706fd42969e58cc10f6e1e6c8528dcd00d201843d7879d0cd2187c6d08dbb06463f8c89280e901c60de49e88c631ce251a474986db26ca0fc41f38e511afe424c6c4912b1a3a16fa852d3cb1982448c3db879b1e420c8c92b93f30f3a36ec77c90a522b6144c71a53cb8f6e4f2c8cc90b3064649b4074942927a21ebc93a8c6328094f2e3cd93149983448c3db92f121561c0c37f87af00d2373ca028cc11e420c8c071818126ca466477c4cc1829633041a593cb030205cc97692751f5a4ddc6318c6b0f4a3b54721918122ea165c3a594daa2471edc891919906464d940c280e2a9b750543dd51238f6e448c19194db03ce07a43cd926301d2038c9f88c37030a1e7497694230f4652bc71a946d0f761e949fa8dbb224a4bec63687bd06ba0de29fac79b00d250147908cf10a26456aa11c79b01c606148b993911e724bb49b186db0dbe4fc43ce8c3701d23dd40f381e9290e508c1fe821b0f761c4481f909329ba325497d904b27ea0dca64ad09f192a16eaa6ec59f0f4a428c9e083ed1c9132561f783f11ca649ea891c79b2629536e40381e703d21e6c9788703215a1ebc0d794051886536c191926301d231b4a2b87bd224632541bf54db86760d2c9e5818502ee4bb493a8fad18c61e9476a8df0a7734c849dc54d99af2424aa64cd6d2991535e1918c36a9ab40b43d254d39af23f22a08c1e71d4a5042a68c50d2021533e2ee85bca99b165c2de54cb9d7e11248ad54c99af6424aa63d095239a0de2a62c7b10f2a51daa61ccdb1926464c76791b3076d394e1f487b90e96394a918c7af097248c2a60d17306e63a4c97f4f2f9e5e1e82a5fd2a30f4152f63cd931ea9771e5c75554b7a96e1e82a5cc3450f5e1e6c3819054a96f1b9498b4e17a2e6337484a52cb8f5a4b2c8788afd15e643345838e5d1646385a65bc7b706123ce465b8378a5d319a4974539da73a1eda9c6c6e5271a431a700ce9307623802a5ac37306f24c9c7da903f0f7543f687e87aca967511c799527b8f4a0ff41ff8e4924f54ab69d387ae9fa34da47e8542f8a0e50ba711d0e51c453656703911d9bb24092718d1c50f45486e90d8e30a04b40947184e039c0638c28ddce49229d4bfe99390a0a8e71d2c2fd8e88a8e343ac85d91faa80b0d14034811e9b771ebc3558e74a19327e4a3a4cb1938636f2a34d4691a8e32c46c14e29879a108c22d4e21a64237c2859d0b30f6d4e0e67887a49d33242c4869319248932e665c8cbb271d3f3e6bd8fce99c738f467191509d2f3a5c74c8e449b5336a49c150afa15e3dd28f6d1a9234e24fc49e80f923d93ffe7ff87a0a89b51343db50c79d2645ca7ffd2991ffd46ae8d587a4a6df20648a752638066038a7aacf5524c64dba658ccb101d143ce87990c6a347468c7105475a8ea38a26e4cdc92191418ea3a90c89b7b36f44f04e199b7a277aa33d46713bd38467088e18a17742ec8314e2f9c5e36ea6d7cdaf280938a67149470a1934324a384e279c4e51ca771cee328e5385670a92fea85f1e7c9bb9126a83f507c3d25401a8021e7a842d0850f61516e291945a9ff702fc7fd4ccb999650ba9e1d3c30f714c0e98187b0a0874f14821546da8da) (ReplayFast.packedGroup 6 0x489c2e185b90f4a1e6c3828323262a0dcc993947d06f2387c71a8df11d4a3e6c81c8dcd26da4f0482d91e1297940e6790932b042e40e26fccc651dd9342e68587a5205a171c683860b1bf246e43065227a44e1e6c6f8932106464ea2913c79b1c721e6c382919906463fdc3d085451be2489c65091c10f5a3d5c749937120020dcc9bd945d297147063d08545212252da7fbce21273a495c3d652278f3638d419187a52332387c38292270f5a4bbc3d7939d1fee47043ce84b90b26429483e91db1bae345474f51c180c247027fbd2ef0f5e1c1425d850d20fa164a913d3611c4147068e0932b867203dc89451c180c24704995507d8f423b7c85285c11a324a6483e9142a3b71e8439d919923b64a649134e21a8fa4d9270fce1f0f6d4c1e9838df09c3f0c8c70f4fab9f561e8a70fc7b71c3e1e842a287050f36096412f82531be21e942fd85f50f761e8c9d685bf0bba394283ec73b20fa3fb2852cd81204641541b94e1f9c3e094c3d24e1f9c3e1eb41d890a49c3f387c382879b26c251f41298e210f4942963cd8e219c423ce270fc79b1c71516ea64910ea4931edc19192491d261eb49b08d1d0f3642243cd87030f5e01a4a2d8e34a49349243d187ad26c23474740879b0f6e49b470f90a50db645cca658ff70f5e36ec79091251b9a01847f18f070f3a32dc8498d7f1ca20f9c6789377281936ee2918e349fef01a4a2d8e34a14b1eb43cd8d1d26c6387e3cd87031c3e38d2924c7ad26c234743cd9249214a3a4c84450a58f6e49b468e87ad26c249243cd90a50dbe1b6c7ab8f39290e532c85883ff1fee36ec3ce80611e42148c71a4dbb8f763a043cd849f1b763c8489290210a86424c78a87471eb64e0c728526da33245ca852cd1d0f5a1e6c9b0924921113fde034945b1c69492638187af00d2516c3cd8e349a3b1e6c3db8d1d24923fdc74990a51bae028404f879d24da4e22852cd1d1fee3a4c93590a5064a038a8bbd05b1f513fde92487a1214a0c943db8ff71bae028404f879d27963d5a7fbd0a51fee0c948bb919922e53fde3db90a5064a34749368ff7285249e2924cd1d0f6e49b49244d1da14a0c943cd87ad26c23474a3e9262a5bf3bfc6dc85c125be3bf2931cd1d0f5a4294192936124c602846eb879b22e646649c894cb222216f42ce8597196e028c98790a2a2231edc85283250f5a4d849318dd70142027c3ce8cc122e64f2c8cc8f391a3a368405180950f361e8c1ff911122f23c7a9e5c54924b1444679c83ff0f3645cc8cc91110db6422268ec7ad214a0c949b09263013e1e746608d1d27964f444e98183031242aa9e5c7b70f5a4294192936124c6027c3ce8cc11a3a4f2c07283ad074e3a4c38187af00d21be497880a30142375c3cd91ed216247fc11292b70e7a1d6c6cf8c691cd5367e6cf8d8518f651bc84b4c698b36136c2e0915f1ade424a95bcdd71cca4ada8f6d09527523a3c95bc5bd256e3bf29e8d0a5064a1eb49b092630142292c501809f0f3a368466087b71a3a0eb495d8dc914b64f2c0728e930e062cac3d790cb014602546eb8afd17f224943cd87a314ca4ac48f993d123da44047748c6928ce3f9c91d90db1c2a27e44e18ee313b6295c4fa8ea1291e435c5298da721de43646d7919f24ea1dac9d68c090f764a0490d8f15157a4a1c85d9235173a520293ac7030f5e49d474992f126c239ac3db879d1b4231ec3dd8f150e4236642a192a30b760a942cf83790f4a330c9254d1d8f6e1eb4852832526c2498c05180a11bae1e6c8b98f39233234743d185bd0b3a165c98787a5295e1eec1fb8d669a3b42943d6832526c2498c6eb80a1013e1e746d086f922e6466468e94870f764bb49404d1d8f3a18dc31c86db1b12424c2dd8d1d1b694bb63ce8f150a8616e2940c79b1cd5498e3d690a5064a1e6c3db92631d261b9436f86370c721b6c3d093f1250203a4a1491730f3a532c97687a31fea36ec79091251fc60de46a383f107ce404472885991afe36227fac79d00d23c8471a909f0a22144c7ba8ff529b21dea976c3250f423ce4858879b22e6532c9c893f10f3a4bb4074948704460ff410f821b28461eec8b58eff028e36e46d28d8929ba16ec64a927f1e4237340da914b202e34dca3952638f5a1e6c93190890dfe4a0485283250f36424484252638f361e843d690a5064a4fc43ce8da121124a0694087a3214a0c9407193cb22e6466438187af00d24bb497880e924c61e6c65587a51eaa3be48558fd303ce52bc3dd90511ff6515a655c7a30f3651b2940d0a5064a038c9e58f3921621c0c3d7806925da45cc978803f01d2521c05c87bb24ea047c9408cab0f4a4f742cf8f151e3932ae3d7806901ee32ac0f3819b1b9d42963cd87b7214a0c9c74e92911f26375c050809f0f3a3af43d085490b7250a49c4c7a10a9216e492c85c1244a50e48ed87a30b8a37c28edc73b064e3d5c9d691db20013af69938327008239e40724f93a5223a7499387b7214a1e6c7c98ebca2ef4c9c3cd90509f273a4c1938f572852532c1b94ebd8f6e4294193926b01c5414698a8372a52349b48524e9d8f6e4294193879b24da49243d08e9d1bae028404f879d0a9249648448e931ead359e6b38f1e9d3b1edc852926d064e3fdca149279864e49e43ce803901c549e692487a10dc23a4c3cd92790f463a4c19392ed01d2)) (q (ReplayFast.packedGroup 6 0x427ca005471883e472299bcd4701d133e687790c314ca43d48028cf8a24f0de46a3811f224e143499b4e15a8ce418c52d8ee921a2439486590db20ce27e47718a571d4242fca488af721aa46a47f88e151386276c4fa948f14a643bc874948515e64334586949f1fb23b9493294709b5f372452d8ee921a238644fc8ee314ae3a8485f8daf21963bac6d3949115ee435470889db13ea523c52990ef21d2521457990cd161a527c6e38ee5268a3792686cd711a194b0e2cf92c2a9a71be4a698f5e9ef33b543d24e398f021eea835d32121ed340e6d18e48a1231b948424e65a4ee399473654d78b32150c2e052ef828a054c6c354b98b5a17148a154398a7a50e271bc12b0f6e0c8c71b879b28da52e438187af068a1e6c97783730f5a4c9ca6b87a10dca424484254d7a9ae3bfca5c87030f5e0d141b982c9059a4bbc1bc87a325e235046818c7b07f20d641b093a920d616f43cd8df10f460fe471c87af00d23e6c7bc81591f0e521c8efc179254606a40e74d039c6e529c3dd54d7a9721c0c3d792ef0f5a535c3d09091296d535ea5c87030f5e0d141b982c9059a4c9c97787ad06f21e8c03486ff0df24bc471b879b29ae340c2cf85a31b121b6c8ef8c7b07f20d641b0906b0b72375c740909f01c64fc48928e710f3a1eb47358df11ada3e6c8878f830c4e3d72835ce3904b241ac92451dfa9721c0c3d792ef0f5a1bfc37c8e3729ae340c2cf8d890db60d141b993270f361eec78a8e6aa9af52e438187af068a0de497787a31c6e1e6c39e875b275242c499083f929ae3a243dd91df23aa168474185c09a83375c740883b27e21e72681ce390b8616fc6eb8e8104b249dc9244e839d06094c68151dfa33238e412c91df24913c763dd874b0bf61e6c2cf85a11e2a3c746a08fc2a9731e6c71b94b9262a0dcc790923d1e7152e671b879b297251b43d154b9a33238dc3cd8f571e420dcca5c874b275a1eea790ce93264e422271bc79b1c6e3c8419187b69e433c8438187af068a38e403487a504a61e6c9ef87ad0f6e34741bc924924ae478c77f90ad1d464c3c0cf8c6d2156428c75b94af22524cac3dd8c5f237a32bc8b950ab8f421b942539084a1474bc43d28eb7225208dc11e923725c6428c6578cad1d993e7e660879c98db3a4c9519085094e1e828f1ce390f4a094c68e8e8127be49248f180a10b71478e9ef87ad1c721e941298d1d23c63a043db8f210e061ebc03486ff0df24bc43cd919918da1e8c7cf90ab25d64b7c94985c09f3f38e43d282530f6e3c8438187af00d2201c8568ea3033e4a8c9364c6d8f4a3d5c72f83a7075a31b47cf53df9e421c0c97787ae9e431e6c71b8f209f3f1edc3d28f571f3e0e9c1d693df19a6392467690169e431edc1918f211fee1e842a4879d0a7a38e43d282531a3a494c3db873b0f363f7c3d6924924ae129c372809b016244e439c8d6f1bfa36243dd8d7918f641548de4fdf9e423fdc3d087a504a61edc3cd8fdf1d2640041d283ab211237f4724932725561eec9bd94b9298a45da7efd26d24a53fde3db832324a61e6c8cc8ff69d4b2e3c7208b909e43494c3cd8f211dbe38d2790c79b1e423e6c6f84f219e423a9474092530e763f7c3d1929f0b8216648f187ad0f6e0c8c3d2902d04a6374c9af94b90682416c3a394b2a6bf494c3db873b23321e94129879b26be40fc84487bb1d2637cca32944d202e428c7238e489ba73a943d292530f6e0c8c74085c1205a094c3cd8dd326be50a48444fdf9e423a948f187ad24a61edc19187a51d021704816873b2332094c3cd8f571cbe3a4c800943921123c5499392ab0f763f7c8154f218f6e3c843d6832324a61e6c9b14f21a4a61edc8cc831f07623d5a9b1d42926c53a9671c87a504a63472929d2530f6d3c4e64491f186f20dcc6488c730f7953167cd8df0a07f40fca6293271fd21eb2929d2530f364c543d28253025647c43d08f130a921e74030809f1d4a3c82789d1f102560c8c9298e810f364c543d285b923c602843d6837325de4c9c3d790891d26431c65b8f1307e24e9c9c051f182560c8c929879b262a38e43d2825323e2396c1bc8373264e324470f924926020b4463894110aee4222a08c041076239b477d8c332821387e74080a1013e025405185bd0f3a3ed468885550f763c547e44e5b82560c8c9298e810f364c5471c87a504a616e472d80a126520fc492492b5076232dc90652539c721e94129812b1a39396e2dc85c30142051c913d109043138e671c87b6a073204c8c5529ba5361e8a6e9d4b9021a374a815d4b9068240aa71cc79b1c7240e419192271cb6494c0719227064640e472d92530f364c541b993270f42151470f87051ce24124a5b92790f59396e3cd931506e61e842a28e1f0e0a3a0472d85b90b861eb497793711faa1ebc7ca85931afa50da81cc323244e1c143cd9039211e494c93b80e301d21eb4021936128fa1eb49b092530f364c541b983791c6a1e6c98a879d0a9e48c484f85130b7240247c752318f3a1eb46d0854f1c3e1c143cd8f21224e37340348d470b261ebc9188d9b2046408430f86a1099a44ac6c28d1b1e4a34e281cc323244e1c143cd931506e64c9ca3e90391d9246543dd94870f4540e63cd8ea520721c141919227262a387c2a7879d0a821544a5e80b1013652d2a5ec54f0f3a018479050399d02) (ReplayFast.packedGroup 6 0xfa43dc8fbd2332333c3d78d3f250b1ec499382cb250a39aa905c7a507d21ee471b879f0a460c8c9e2821107e20fbc7cd8fb70c06482c94d93d30f454b168cc83e90f7238dc3cf8fbd0f62394437f850f0a16394c3d285230646149429093c504220fc41f787250e461c7c38e8f151be23e6c7db860325361e8c96287a124164f4e72493d32106499a962c32307d21ee496292b50f594b1696290851cae1e74854853f1efd394e1f487b91c6e1e7c19193c5042246643a5922f1ca6522c2fd8ebf0d521a9428585030a1e4bc43d787b1263e1bfc9ee92b506f21eb49b48f150b3e17cc0d38d1b1a1e411c7bf536987e24da47e190b7258e11c42358d971ec64bd2823c065208d4f761f487b91ca6466471b879f245e1ec437f85030bf61d2c19193c527ba45d468c8d771e2a36247a9c7b1256a38ac7a987ac9bb704c409487bca68b4d146ed87a323e61e82753c15d1d4e1e826a1c35d248d34fe9e2832325654cde99b83789a6f34dc8a38d3f1a8540e67cd90389ca70fa43dc87971ca534ee05b80e89a6f34dc69d8792a22b129433584b12229521e3dc8e370f3e1e6c9d34ceb9046515c956c36106f139ce16592ff0f5a1b943d8549986ea0d8488b547b95ee51ea73cc79b1c695186a3087a29ebf1eec3dc8f5f0f3e3ade3dc92b91d6e38d49e28e710646038c0728c5d1cf252640568e73258e50a495654999bae0c8c3dc87a120ee4a7c41a879d01524b1c3d793a70e063c8493650778a9641da739c7a1258a39543d68e731cc54ae663d927ca7df1e6484a87bb27de4ae263dc7a10a7a152c7ff5117a8ae1ef41ae8374a58f0c8c7da92c726955286799880d230d4be63db83b125f140de81b87ae99ab33543d34e23a0ce388a668d1d506f13eb67b68ef29e3f3e6c30185fb24421e8a9ebd3d71e8138b679c87a107a20f3489250eda1da38b2718c3230f6d31b673884e901c533563db8cd51c6e1ee41a3832302560dcc1bc8c6d1c623c7c7d6840707ce33448cc8e93264e528497884370f621e643dd917b222e504c63d8f9b25ae39146cc94991e0a17d467594870a961e82a50ce3119aa3c7c71b87b90f6e0c8c09593c3068e3e8c1bc8c6d1f5a101c1f394212332526c8bd87bb1f3641bca508fb5285e1e8c3d280b91d0243dc2de4fad9d521ec43cc87bb08be425278fce3704be1ee266accd51e3e31b471b87b90f6e04ac1a3832306f23eb41f383e5086e406465b949b22f61eec7cd93211f6a0fd4a4c8f231f513eb63db83231ead335678f8c6d1c6e1ee43db812b068e0c8c1bc8fa31e72117ca4d87ba9e3f38dc12f87b89c6338d4636cc6d1c6238dc3dc87b702560d1c191837904be0f341e887b10f321eeca098c7b1e3e33547498fad284210dc1f384071f6a3e643d083a72546511c3d191291a8203a43d28d4718ce46eaa23ce370f720f9c3dd825f1f4e511c880820529a250527ccce370f720d1c09587990f76504c1918c7b1e3e097c7cc87a32252038c0748e7124d6449c3d64f999c6e1ee412f910124ce03bc2758f9924d64ba27d6ce370f72097c3db8323068e3aa422f909499ab38dc3dc83470256504c3db832318f63c7c12f8fa10f4633548cc9421086e0f9ca6887a51f5a4834836850d036e16f42ce914ea9a338dc3dc94212332097c1a3812b0b2e53448564cd59be63aa2718cc6d025638dc3dc83470f6e0c8c1b992f11e421edc71b87b918da38c480c936519aa10dc1f3927b1be135068cc8e370f7242b46a08e86a24b0ff4892527b9f364c8493d91ab264938c671b825f0f7131b63db83231c6e1ee41a3812b18da38c473d8f771f463ad49e191e1233250bc3dd87990f6150be71b87b91c9a0c8c1a3812b083e504c3d28f1f24ce1e8ca66942f203d38c671b825f0f7131b63d8812b0f6e0c8c71b87b9068e0dcc636825f1d6a38c474993c31cf64c9c7908e6b1ae6428c9f98dd728014fce3db812b1c6e1ee41a3832306e63c846b9825f1f464fcc8e287a2a7e71edc71b87b9068e097c75a812b27e61e7419193c31cf6499c04a91bd0f761c5c849902ca1470c8c71b87b902561e848519135215639c46eb850d2811428e2a492710f3a35bc04f930d01c542ae71b902d0f7138c671b87b90f6e0d1c12f8fa3064604ac9e18e7b18da1edc1918e370f720d1c0958cb71e3e499c7184c6d9c6e1ee41a3825f23c31ee48f08fa29c670ec477d4e1d9fb2387293dc7a507fe3eb493d4ce599ca38ca751d0690b2e4fe676f85c2a05b4664a1085b8a92f1eb418982cb04de3c6a930d0f5290a2954930549ba93638d2675c7bb0f460fe43dc8fa31d52391471e8ceb292d44a68948e370f720d1c74093c50a464784781919928420f9c85685bd205a1e92894ce370f720d1c74094a11d6a42b43d2502da05a44a418493f8a15b4664a1094cca3c7068c0e952579f3645ea68ed4210b795236a468e1a9a5f3a4c6974fe985963fa29efc9f529622772a15c3fd285548f68cc94211bc54c567cd917aa2531e9420f834727ee4fe67d693f922513a0e37293cea88f1e943dd82631c7a511c7da82011e654eae9d587b09c6f38dc3d8509da13a1e82924c5c914c53d762cd84cd0b8144966dc8d2ea2070c9c88154878f4644046c18f4b25ea16fa63bcc771e813d7e71b87b0a0734c84722527b8f4a0ff493d8e492071379693387a2a803))))) (q (q (q (ReplayFast.packedGroup 6 0x1e740328f2b0f621e6c9f287af1bfa4b1c3dd54d18f421ec43cd93e50f5e46ec3d190c7264e19bc3338323256630dc19e8335220253447ed8f450a921e727edce370f3e1e842918fdb094e45bc2fb8ed52272158c78654d19bae3a0407450c79c6e1e7c3d8879b0f421b9436e87ad064650a486392b51ca64d049388cf90e9e1dea8ddce370f3e1ec43cd87a123761b942ba87ad25720c8ca1492b51ae946ee71b879f0f621e6c3d0832322523d7c3018fdb0f6215242a5879d24e2398c38b930d1a8339ac993934ea2531ec437c90891fda4c9c6bc92b31f8d511e738818722693f3e7e790929933440c3ce53f9a7f21702707caf31f7932d66f78cb51c1e03b2665ce710072443284cd0990f4152aea5587b89d933b243d34e0d9c1a1ee293ec7b920b63eeaa4cc7b10f761c841f05483a18a520a675cceb2931399673287a0a9a7534c3d85125a24a1e828efc17523bd36566ca87b098f731ec93e506b9f3641aa9e5ce5327954bd638292f49b2336443dd50398bf640e278bcf170f713cae795879ca7c34f843dc4fa19f421eda714c2551c5133266648ccaa22b149488a53eb9f364faa966d2cd0f495286a5087a4a6df4dbc3d24c6da78a31b2a4dd49b0f4d327e64f8c98a7b34f643d853859d7e4e12757ceaf0f4d4b2670c92c919613e6629187a69e4700d406180e4996f16e468885bca8bf38c40714fd98f5e2ca47ec94829d0b3a14a2f542f8f42151482b4e81899e3a026bbc06100ca1e7c9d387aea2eb0e941d58e48a5eb4bc438194550f5d35266a485b91d033a043cf4cf98df21bfc6c453df9d42437c5328a53200a4f7ca4753579c224d5c67c4e1d8f5e2ca470e539f8f76460c8a883f5273d37466e887b6a3c701548f14e799cf21e9a7b1c45b07ea4032762c42b0f49502ea058ec4a55b04a49564f7f9d0e3dfca66540f98ce503a6cbc79b0f6142de726841f20de407c27f917aa08f05ec9f68de70b79343e26a90689a3701540e74d459dba3da2924d24914c9487690e91671a8a3a3299bc32307ce4cda9eecee51c0a4b04546524598ce491288bd117127d4c7e84f85b8a917393420f901f0f4a13fc7514f7f89fe503493850a9998632fc1bc53d3a79a373425981c8a6d352747035237a46e420aa55c6a5295538e65c88ed71c714a6e09480bd01c93cae13e80a92231493624d924ca18b469c7d289c313b627d4862921729623cac3d251cfa17e436454590ef242e473aa4ecaf515da2c2ca4e5483a8ce469c7d289c313b627eca3a8a5b1dd2389c52b8ea121ae4394a478a5321de436463194829b1f00fc09881e900be0b346c752c58f4200cc0b28efa999f1e6c3d852f39e6e499a72fc323275952ee40681ce9f7b2c245838f4f15d936565ee921b26221e1c6ca52dd84aa4b72905d3c506f14b3e12a8e4aa59b09549664f7d81723df29ddc27d20694f861a193e1102e3bba99fc7b725464cfc6c351bf8f6e0c448df54c987621eb43d883232859510601b8149032d50863dc9421006e4fb49f7879d227e1eec2a1855526ca1ec474987991e2a46b29f7d3ef27da44fc2da8eff00821eb4a0b80370f3a187c25a8e710f6e394c87d93651fde1ec43d18e93030a0fdc9d386691a72443ca2087030d561974a64917ca883096c7298ed32882420c951821903fa07dc9dd8d82a7df01043d694171ce200dc9f6879d0c3e44fc2da8eff0f6e394c19194cb26ca3fbc3d88e93030a0fdc3cd94870cd23b4c12d8d392106510410c92a303fa07dc9f793bb8f4a366c19f85f5277651427fcc32105963fe269fc4bb220d36461a98d90a99743ec3d1537f875a1eda997d3c522f552368d48fa51c3227e477189c313b627d4a478a591d42437c5318a5521ea4ac4a464d0986fa1fec1bb4d059a0a34248ae50798f4a2a3490b9078a94b3b9487394a49d5b3ab49974f298f5e0b2c7944f1786863c5a966d2cd0f493ca63d783431e514a5e8d38fa51c3227e47718a571d4242fca4889c313b627d4a478a5321de43a4a428af31b92296c77490d121ca432c869906715ee4354a3d90f1252e527c9ad937ea7231ee47cd860328da46929cbd3971c69445e928893ca8db0cfc19b87bb1f6a51146c153178f424e3498b4eb7a78a3fa2994ccc3197a3bba631d0e928fe2a3479594b09e6739248035059a0b252b4951518d8dfe442a9d9c7af0d564eca729c3e90f72394c3cd87b0a6df4dbc8c6509d8a8a4272921d2430f49414e7cd8fb50f76180c7db85fb246e414c7994d3ba856352a87ece2b21f9394e7298e349a870d846a1525d81d2497499b4e5387d21ee471b879f1ca61eec2918323278a08441f891990f62521c3d792c71946026469d80e301d2499c05a8c6718c61e8c99486f91d6e00fca3691910f4a3e6c8c6819b0346445a994c3f107d21ee471b879f0a464f1472987bb23321ec4a4387af258e328c191809924ce1e8c0748c6318ce08449949391299634fc1bc8f211e7211a4a368f329ca7085c3d88e53259e1e9490583e90f7238dc3cf8fbd20b652ec3d181f10a460c8c9e2821107e20fbc074926701920cd48968e5f0efe405c799928528564bcc1bd52cf87d246643d794870f61482e3d08e53241646427fccff900824b3a7dece5307d21ee471b879f06464f148cc8fbd199e3afc35486a50f5e4b1494d87a124164da41bc529ba58a) (q (ReplayFast.packedGroup 6 0x394c66e87b0a45300dc3ce81471dbe517491b91090b86153c06d93c5244645fc7db87bb27de1ebc8038c791a5a05ec9148f78a44706146964f1d9e4a3c7291bc14726f602b47298323246e1ebc91194210f623ddc9e7944d1bba3fba9e7cfef19ba3e546ee4f779a5a1ec47298147246e1ebc91187b926f6029c3ce93c527363afc7bb8cdd07621eb474993ce9bbb1ee48ff90a9066e3c0a911d237028e4dec053879d1a5a416e1d887ad27661ec291bc14726f64cb46cb9053815a026419194031c6a46449638f9b1cd21eec8298603215248da963d3c5258d3936726905b0f713b7e76f8e351dbe46643d88cdd8f4e1edc3cd87990f7245ec3dd825b1f3634b47f790fb19ba4c843d1906f24461ee42fa8ddc9fef3fdc9ee8cec9a1f343c6764ef79dee33b298fd31f19d941767fb905ca24f3fdc8935415a82a33b29abcff726ad4f4e9e98ceca79b4f34676521da43a33b285bd0b719d9445e88b8ceca917522c6764f7f9efe33b27cccf9919d9411e8238ceca7bf3fdc9ef4fd999da3fdc7ec4cd599aa3412a0bd41719d95086a108ceca7674ecc6765115a22a33b281bd03719d9520e6768ff729053d4e7a98ceca487490c6764c6399da3fdc631548d9fee5232862cced1fee43129f7d3ef19d94a5e6768ff7252d52aea558cec9b5f3fdc6d753a7a74e33b2a58cff7296138467fb8e109f4b3fdc7d24ed99fee3b62709cff71c253a467488ceca74b4e94676530ba61633b285ccff721715146a288ceca7db4fb46765419a83233b28ebd1d719d944fe89f8ceca7634ec46764e759cea33b29cdccd5273541d683a8ceca6b34d64676535ba6b633b2a2ec4d519d94c4e9898ceca25f33548974dcb9b9633b296cd2d919d94aa69548ceca5834b046765251a4a233b295ad2b519d9344e6898ceca41f483c6764cfb99f633b282fcff720bd38167fb8e049dcf3fdc77350f9a1f233b283fd07f19d93be677c8ceca13f427c6765031a06233b2820d04119d937166e28ceca04f409c6765087a10e33b2840d08119d93e267c48ceca3833bdc6764ef59dea33b278cccd51e313c267848cec9d733ae46764ed199aa3b42761cec319d946e63538cec9d1b3a34676515d99aa4572a5ec6a319d9465625d8cec9e4b1aa4676512b8d4a33b2810c6ab19d9408e25a8ceca013136467652318a1e33b29b0c50919d9423e2858ceca86f14946764d7d8a4233b27cac52319d93f562658ceca6e3135467652798a0633b2a08c4ff19d94c0627a8cec9ee333547b8513199aa44c270fccd5225d396e7079368a7031eec39d93a90b3e3fca9b1c03318660392815cced1b9a12ec0e94d3f99da1ebc3848d3e9c8f33b48cc87a71ca617d4a66932f0646427a836c43920d952ee6e68eff2976472aa26cced0a4638d2a32cced0392475c22d503fa5e23882a59d3ed19d94d7e66a912f239616e2779cd831ed602ec075519ba05a36c48cd53d7a3a6474483787a322024f5c77953fda7fa33b26e9c3230f6d32ee7a293f119763daa8bbcced278a0c8c84f500184aa096c80054c5a85a1ec29bdce5304314006a6687a4a0ab3afc978844d22b53f7e19187b6a15f1ee420f913a994f1e943dc82550f76107c7598e45194e42bc0cf8c9899fb33f449f51f98f4a1eec20f91f8993332643dd4ee18f321e6c3dd87b9083e095478b4d2d9ca64d926dcc7a11bbe3bec1d38db89a5733b46958d2d1dc1494e0d1819b28ae4df46844ff799aa255a676ccd50f3d329665287a099af180c65c4cd38f4214f4669545ba8b645f266cccd919ad4dae738936a99a7345c8a14dd19bae3a040744e2d9d2638b2838d2f11d063f243d690711ba236648064fe986863fa2949c1a51f7139ee19f8e7aa5bf107c79a52eb95d25272681d2f1238e340c7dc532b9c923ea264ccc991c7950263d783d51e513fce3ca8ff2a1571e747b5935301dd5006670879ca7e73a042cb85bca897512c7134f6f9ede1ec2851d305107634728f0d2331cc6377a9a3cee31c4e280c9a389f4a6d32f743d88d57269a47d49b453259bae029ca664ccfa78a333c8bf511f81ce1fec0764f278f5e3c9c88f82c9248d46ae0328ce0a4f752ec0e45223a4464032836c36d1c7948363dc841f22754ba63cc87b0a24f276c4ee89d3200a52c26f5d0f70b2e37aa8fccfa928d952965fc8f671bb21eb457e8e07269a527282ecdc923523e946e18e111b7a27e47718a5d20ba27744fa948f14b2437486890e52036434c8338e1b21ea295486f90bf29222bdc86a947b26ae529482e8e1b21ea43ac8fc900514c94f766df94b11c3643d487593dc9a1f3bfc0a481471a1e1e72899ce93226532667d48fb4a7773e9c3d18f9b20de180ca4a93ba9a3b466468e52278f6e0fe47b690f6a4073a0406e92029e634e343db53dba162420c9ed84e51e62489c81e54159ca64664a0a8ef71bae3262a0ace5324b153562d194d4a88f3c849a7536ba26a44dc6b4936a9cfb3f0473e91fe9fb73f6c2dc8dd7288e038a786c5b91a92375c881516f9ca638dc92c4fdb9d0216e26fed40f1b054c8e6eb8e8124ed4eee7d38d870f4641bc6734ef19dba1e747348359208a03bc7788c652776360a902c7bb22a2481420f93229c6f38dc3cf8323213d53469e19100a18f1e843d8879b0f5a4f943d791bb0f46431c77f94d11cd6421441a8e711f22) (ReplayFast.packedGroup 6 0x1ec419194650ec61d7472682551dfe46ec650845b06861ebc78f907f1cf215249e2879d27ca1eb401c934ea0ff09540e881a5033e1e8496e946323ce1e7481b87ac9e3f0d0c3d88d81289a3bfc8dd8ca1264e0dc47e290990f42399496e94630f5a4ecc3ce54659b02519477f91bb1942095478f907f28aa1e742a487a125ba4d9283fcd8128ca1ec41918eff2376328412a8f1f03a252ec3d7902120fe16cc9368e171c3e45d472593c51d9a1eb278fc7bb087e0f541e683d10f621ebc191907f0e76385c84a8d871b323c7c7f9546584aa3604a268eff1942519422683d507a21ec43d7832320fe40842d993e71c9240ac70f915d278a482c9558edd204e42643d093652066416c3ce50999d363f246bd9270a7cf0c8c70b5465883e09546c08eff23763284a5d845b1d7e1dec2d99465278a0c8c1a193e71c2e392a9f3c3231d9a1eb49ce93e721313b363d887af1b023bfca1691070c423b347498ec69b031e6c3d851bba3761e6c3d851bb994246ec6c087af1c6a4f147f487b1213a1eb4191942d28f936062a287a10f6242743cd8e00a37739548dd87ad1b0237c47cd83231ce61ebc8ca859326da1ec4a218d191d2649b2739cd811c6a0c8c9e2834306e639cc3d0916f1c4136063cd87b0a37746ec3cd87b0a3771ec472a8e35278a3fa43d7919526da164c6f88f9b1a321cec8dd4d198b7e41fc2ec8e4d0f4a09549e051bb9caa38d49e28fe90f5e46542c9944d194246ec2df85b91cca41fc68c91771b024a6496d51bb9c6a4f147f487af232a164c18f9199273a50a496dd2db1fd93886a018e2129924d92630ccb7296932866508e5518c24fec1918373264e46ec3ce93711d2a1eec842843d203a3a4c7ab501d8f624074735876b0dfe32dc78a50859caa318474a87bb295e1e8c8dd879d26e24c3c8428ded04aa32849fd832306e64c9c71a920b1be23f3c22d83e507ce428c9e594d527821e84966941f1a753a568dd879d1caa318498790851bda095465093fb06460dcc9938e352416107c74a8fcf08b60f9c8518fb529aa317ca504fcfa6e24bc41ea81b11aca3f243d793c120423f3c2e04e959c6a5134191920b27f64c3c74a8fb507ce116c9788f2126c93a56a0780e8a377318465093fb289a0c8c1b993271c6a482c8dd87bb208a42428ddce5518c24c3c8428ded04aa32849fd944d06460dcc9938e35241652bc3d18f452122375c054941f29aa086c9d485bca1231ec49f8910318da1e8484887ac98c31e6c3d854458f760d64a224ded9bda4c3c3cd87b09bdb42143d24e538f4a17d4729917aa10b3954a5387bb19421ec43cd944d1c6a37c49fd8eaf2642504c3d183231b22397c1bc8373264e4bcc7da83e726e63a4c79087030f5e3adc3d690851bae3dac2de879d1bda05e465250859d26038c636818521094bce3d18c9d25e532862208337067e1ec43cd944d1be24c3c9fd832319421eec63087a51d5e4c849dc87a325e63ed2650c7b10f36513419193fb08920d0ca5787a3276a3d14072879d27661eb4020926b1e621e82630cdf10f620d0c3d787bb28da31842f08eaf20fe397c3d14c6186460d0c3d7833f089e110475f940f18c21e749b8902319424572630c323012e4c749f887ad27ca1e82650d40f1942490c63080e8a71b53549214e538f4a407ca0894cc9f6f43ec3d14ead9d5a41149be80b7006203aaa00d30f1d5e47e270acdaf1c2a370c704890b018224329e9cdcd27a65002829c7511f75395672a87b920a64f1473c87b0a0a7414c1918e550f721ec43cd944d01c63edc729938d0f4a414c1918e550f721ec43cd944d01c639c47db8e53262e3bfc8dd8e950f454e3673887a10f621ee49c6931724d6431a829c0a70f3a02b404c8dd71caa1ee482987b10f364ba43d7824d0f4a38d4a538f79a58e1eea974c7b90f36408c810870322ba09347e387a50bbe37c2829c7b1041a3b7c72a87b90f36521c82987ae9cab395477f92e91f363edc3d083231ca61ec49c6825b1ef24f147ca860f1fde1e8c8e285f50c061e94908937b01c607e4935946d0f5a3a0c22d521186461eec76e8099015a51b48de4fef9caa3bfc9748fb70f42394c7f793210f4a3a542a492109fdf394c7f74e5584b639543ce92e91f363edc3d083231ca61ec49c69317244a3cbc73884a10f5a4cb43d78f79278a31b479680ad25e21c0437d87031cc63f0473e8eb09ef33de471a4f2d8f624f143078f2d21114cb69f183431d6e39e272ac7b1014e3edc1918e53262e31b47bc8e34a5d33edc3d083231ca64cbc12d919122f61ec49748f951afa50dc7f7938d0f361eec8588e55265a3b4c1fb83f90f5e4f6c84187a3226a4ae407180e90ab6157477f86fb1f3a15242d7926b26f61e749ea903d1cc21eb474692450cd245243109034a03b40743d84fb79ca63edc12d87b91b2e09343d2919126423fba7dbcfb71b2e500c7db8d97289a48dc1918e570f3a416c6964fb79f6e4fbc1918e5324521ec47cc80e3015a37727ccd44d1f323372914ce531fdd3ede9e28f791c6948de9968d972806365ca2693ef246e0c8c10680e2a7df4fbc0bd8d2ca7df4fbc7db87bb2452488c0a380370f3a517401f8033246e44241918edf1b96170c8b5854f074e0eb48038cef23b230ec67553ef9f6e1eec9f787ae9f6f48dc9748fb71be148a69e292291ef3))) (q (q (ReplayFast.packedGroup 6 0x95497890991caa4714a578fa322763c5ca00919907ca1ebc9098e491b46471c3d8510d819a3bca6f2cde51d5e1e8a96cd2d90f3a00dc7a280cd1ed14b663d6861f2046457498092d925124d748864de59d5e379287bd4d506e6324478890f702be3e9c6398f130352073c9c98c3d1d9e463c16b846d1b8252626f2cde51be24c847cd85fb1b221eeca2693c525e63cec3d091771a3a43ea79dc7b10646152429e8f3b0f3a3d147d89101261a40d4981827d0f5d4bce6f28d5d289a4f146f893211f360c8c2fd8d9125e61eec84c94d51a2241ac6f3925f276a0f9c90583731db610649938e931cd635cc6c48d6f1fae489489c879d208a31b26f2ce551be24c847cd85fb1b221eeca268323278a37941f390faa84f0c8c6eb9177284d3b2697885911d921ebc38487b09bcb499c8808dd71bd61702764d44d06464f1484c83431d921e949f0825507ce40b47d193c31bae47146f24ec9a89a37c47cd8323278a3b2475793210f7636443d192f3258e0f9c87d5099a1323ca438287b09e533ca422593651e5242643b3876b088609543d287b11c6a4f14227832306e64c9c37f91911d261ec472a8f9b264217ec81c87bb1cd63d241ec8d99268252fa794c7b121321dac72a8f290f3a4dc42dc8eff23821d9ca2687a125e232843b7935f278a0c8c91f8e650f5a07440e48c3b1aba32dc3b08cf92766368c1a18d8f1cd20dcc1588cc91c9247643d291e519d6390474b92a09e5342646508f2923561ebc38187b09e53328484c92f11e52054c0e480650f5e1c0c3d84f29994242649788f291c9e01943d787030f613a5e7cd93210bf63a5c3dd8c751b0d3ca672a90990ed616fca6a85b919424bc47dc876706463ca43d68f1f233a1ebc03283430f6207246f8940308b61be437f8ef9238a50ac3d1519da1321c0c3d8542b9f3650ac8ce841924aa44ca78fcf1f1fa93ca697887b10e063ca278fd0990ece500a7ead0990ece38d484c8767289a0c8c3b58e550b72375c2248373264e424284cc7b121323f542248e551e3e46646a4902d211e4f1498294d51bae10f43cd877b1be24c1c7cd9337294142663d8879b1c693f567ea8e790f613f563d88fd50eca513484c87a504aa3c7c8dd8ca1299e38a419193651c2e3cca714ce551faa1d9471487bb1cbe1e8c84c8f1f299e170471087a50f76107ca6a832304aa37c47cd94b9288a37a4a508e931e9a3d8c8a04e299caa3c7c84c8fd50eca533c2e0944d06464f1439d87a504aa46ec65093652852385c7998e29262e39c4a234e298646385c9b294d50f4a09541d694c91c923dbc6cc85991b0e1e8c7148423237e3d348a74f3386464f140718c6d262e44fc1d681811e661ebaa67c3231bae45dca13cc6d262d3a163d287bb083e4c74a07946d1d093f5678f8e550b723f5419191771bae31b498b87b09fab38d43cd87b0a1333c7c72a90991d0e1e8c7ea942721f61eea7eace551e3e42642dc93710f3a4f148bb8f0d0f421eb4191919d262e1ec284ccf1f1caa1d943b6875d21321e8c7ea85c10646533c72f93810f613f563b28fd51f0a397c3dd4fd59faa375c3b2944d0e7a1d749e283231cbe425407487bb21624c849da8cd11d1142663b28eae9e3f3c7c84c8ffd246236049b09191299f39542fa85fb0f461eec72f94cf0ef53ff673c87b098eb31d463c9460a133360471a8d8123223604a268323278a42642a4879d1e3e3e6c99085f50bf636443d193bd0f75426684c8f1f1b02513477f91bb19421e847fe8e4b0f3a01948d59463006e4e2c2278443074e0eb46ef91d918ea4a0c8ef9039064645fc9e2920b06e648fc7a28c7128ad392e6508d811dfe39b43d68f1f1caa4dc41918e4b298a4f148978f710eda16f2725cffd0f4239549b887b11b020c8c2a1855519423bfc73687ad1e3e46ec725916922d649b401994cd0f4642d40af93730db64d9480c909307ca36948924f71a2fe176c7b85373a2fa3dbc78287bb26e6112c21e93951a864e8a725cd8128f9477638c91dc9ffb32846c08eff0f4239b43d687af20423ff47258f1f0f620c8c9d986690f3a441ca3180371ac6187474983a7075a377c8be8d7b1d16361c8f091d322fe45dc8ae9075233234742f1877aa3a73e6c99085fb23a64b5a83ad44d199e3d141119094a3c31e8c2fa859723c241d48b08ed09d1736647458ea71f5542666c08eff1942111c22683d50f5e408484c8e6d0f5a3ebc81f4fab9b1235ac7d54e4b9e3e360472a8e4b088e11341ea94650eba1d8c2f085e50b7a42648bf91770f41392e65091bb1dfe360412a81d11e3e392c3d78e6f064641fa737ce9322ea39ba83fd1bb1b023c7c72587af204249b43bd85e12321392e77f8ca104aa07440d2819f047208d411f94550f3a4dc42a483430f42116c1f290ad25c53c7e77f91bb19421e9412a8f1f07ca111c725907f28aa1e742a487a125ba45ac6749018a0ff32848dd87a51e3e111c77f94bb0f6211243d79021213241fa78fc7a528ca3c7c3d882551b023bfc8dd8ca11b9a472c0e9844d07aa0f4472487af1b464f4c73c9271278a35e46928fc89e3f36043d883230f4a51943b18e4d04aa3bfc8dd8ca11e3e11341ea83cd21321e8473687ad27661e748f1946319c200dc951805b1b72056ca4a93e91e2542663d787b11b0239e49e28d2521323f1278fcd81289a) (ReplayFast.packedGroup 6 0x2b9c86c90e721ae37ec6d5511b9d2649ac3d093a505360a5c65283751fba411498e8c651dda1f4c88d4d338f6e39548cc8d9b1a6634d484c93c51f2a429c3d085971dea1e74a1b87b7064634d46998d9b23324254a148ddd1ce24c3466591551a46483a853c7b706464e749b287ad1d26532484a90a71bb94e6e75f834327361eba80fc41f1e05433e6d490ce9ddf4da46ec4db3a7ae38f2876d0ed1b653ad63dc8eb51dde393440b901ea6d7153c9b885b89aa71cec3db941f0f71321e837948b22f5319e84c87b698c31eb4138803905960c8478d510b8b8a4cba6abc323006e5134a018d5722b64fc49a7909f0f5e3afc04b80a9221631827c6c379261240ca8fdd0eb296247ea65cc3231de21eec80c8d91212a3db41f387a327ae17d465c8e3d1c8a1e946c18d471f1a319c8c39283190e06b49be4d4f87ea0e9c80c54138f761e8ca6583f907ce3d2c6c891009de30f949bf91729f2f16e477f941f0f321eec3ce8f9727d645ec7ca8037064635147788d9d28263afc8ae8cd51a9d355ea0f8e909ab350648ae4f7d8f3a00dc7be8d771e563ed27fcd3c51ff138c6a268e3527f638c43db8d591aae354c72a8cb724e2375c8bb85bf26d6038a829c7b92256414a67fcd5f19fe400c7318d5f220e34848ac50cf9632524c8678ba121e6381c6ec8e03232e3b5c8604dfd8f4a3c6498a9445248533ce52587a10a8a280c2a592bb1b92296c5318ee921a2439486590d320ce27443d1900528ce27e47718a571d4242fca488af721aa1eec76b892525523a647d294831b5e2c4c6e38dc31b7e49c49ad944f1b460d646c38cf32299335e7cd91010f4641bc66b8dfc98ef31dc780541f9c6a4ca6a2690991caa4f14994941f276a20443d88e831be23abc8e294af0f5a3e6c3d28e850f3a4dc49e68ef527963cd48d293911d7e03fc8ae4e8586461eec76e87a5288a3dac74253b5a65242649da941f26523b2419190991caa4c3c75791c5295e1e943dd946d04aa42bc7d4919907ca39248e083f519c61e746538e4506d6336c672541fa652513419193c521321e848bb941f261e3abc8e294af276a1e943dd944528da0954857940f1a3a03a47a68f34a76b3abc8e287a504aa3e8aa0fc7a11d924f14a0f93b50f3a518ca64947ca76b1e84a0f8e55289a3b2419193c5276a4d3c99390891d2650a48b4931ea76b4ed43d0941f07aa1ebc1e88811079a39548bb93291d920c8c7388041227e1eb477f8faf0c3e39d481894bd2372516c749942922d63ce4a6685bd2776403c858859b243a459c6c28d3d22254ed63d0941f07aa1ebc1e883cd22ee3b241918fa7276a1e747168db91ce2010489f87ad1f5e187ca2d9030a83f20448bb932921324c3c75781b11be24714a5793c123f234748d253b5902251343d0932906464f147a29043043a4ed41108c9b24163abca0f53299d920c8c9e287a326520f541e683d10f621ebca0093b50172482c6928f3107ce3ed43dd90710f423e9ca68803725c9534672a8f3126521ec49e283230f4620441ea87af28024ed469280b924160f9c7da87bb20e21e848bb8d1d29aa466465b931f1a8e10dc764879d29a215548a78f6f036238b2798d3290f620f543d793c50f4650049da8d2506460dcc1e883cd1d923cc43d08fa7207e4b9677d8e9321113cc679891eaa8034ca41ea87af0f620f441e6944d1d920c8c9e28f4501ca37443ce9401207e3cc49d292e4a07f1e8402087ad1f5e40faa00c7b10f46111468e93cb1a4a53543d08fa72802536a994d44d265237943d193c5213239ec12a87a527861eec2fd9190a7874f141918edd07f23db2994c7a306464f1499493c30f763b741fc8f6ca78742649e287a3265239ec12a87a50bf64642a68c5fb232139ee1918e7b29a14ca68bb87a3265251347648323278a42647a280e50f3a01043d693c306e64c9c784935d0f7650049f087a50bf64642a00c0410f5a1e8c72a91991a3a40b49e58e8f196e53542aa94011a5d4d76a2683231d924f143d18f450f3a039402087ad2786482c019803f26ba03a48bb932921320fe476d8d1d205a4f2c74794d51e96153ca00846319ee42d487b4d2fa54e3dbc6d28d2e9db73c0c22f8edb08c6352a784c7b1278a51341918ec90f463d143ce80e500821eb49e18373264e4d74074917726521ebc73a90311e12187ca0b8cf71a263d5c749945a9a27513419193c50f463d143ce8e5526ba45dc07280410f5a3c242aa8eff2046344c30f93a52332347497094d51d1a500469c8e930db64efc80953299d920c8c1f29329075a3d5a9e1cebf068640dc3d8532987ca513419190990f4237949da920b265244049e1879d050240d29e1d3c506460dcc9938e55238250a439687b09bcb1e8419193c51caa3d149ae879d23821524a1491349d93513419193c5213239549788ec91bca1e9412a8e7b2786484c3d19267220237447a2935d01ca1e7467b91ef07ca0c8c1d68f5699ef1e743d187a504aa33dc68e902d2796535477f87a123d2500698781771d8133de3ce87a504aa0c8c84c8e551d6a44ec2118cf723df1e848e08549285244d267bc7a30f4a3e9c67b83fd07fe361c7a6930f23dd484e6f292130f4245dc3d887a128020f941d69364a8031e9412a92f1213239548e294af1f4644ec78b940123321ebc7248cb71b46471a909cde50f4a)) (q (ReplayFast.packedGroup 6 0x43144ed8e93075a41644fd8bdd214243247138a0314b6295ca478ee91d42294c86d90d7239e43bc83390e52922318c6fd947b15e252145838aed164652745818b1f1c5e380479087af0dfe4b1c98880a91c0e37fc85e8ff721d950ee3cc944d064650ec9e28f9f018652bc3d14f9fa63a1eb40728f4500663e7aa1dc7991c6949de85791f9033e40329c6c3e7271a34728d2cf9b20de17d48d2938f0f4a0cfc7da932b84aa4caa968c0c525a14c7698e87af064249dc7ca8e811e3251343d887990f361edc3dc917b1f363cf4a1d917526ca4cc468e51758f721e9412a87bb080e45d48fc901e9e7b45ec7cd87b71e32425479c8f3d07ce34749eb94d50bb61e9412a8dfca6634d943dc83e70f621e648bd87bb1f364c847d093310f4a1e8c7c4825525bd49de93b8a4b26c627447e68abd1e462a3401a87b7258a3de407180e50f46375c06385f50b2e533481e91992162425293bce550f6d4d8e9b18035263a1ebc3db92c51caa3de41d89277264603943d180c722ce45cc8cc8caf0b7a4ec4a6a8eb90f623c64a43860f2651459e3db916724b245ca8b3c56f22ce42c479c4fcd806a27b44f592171f9a1e943db92c51caa3de407180e50f46375c06385f50b2e41a468694cc9e472e749628f230f46420c301912d0f61420e84191fb258a3c8c9b187a3006a038c6eb92af204a1edc5fc8e55283e3f9483987b90f62376483b91f517ba381a957c7bb1e461e8c95780e30f621e6c3dc8edd1a8a4ec43ce8caf195215246438f029fcb302c84c8c08a1074d8c7b492c521053d7676b87ba9ed32e441ab8b8ea1073c8c3d192af006a038c9d890831ed2366c3ce85491eba46be76b91af0f7547ee8fd92c10f4a4d6486589251c66469c7d28e192192296c869906713f24d8c01a931d0f5e31246238c4d189e3f9496980c3186230cc0628a6313723ba486290d11c4e439452b8af51d42435485f94911c4a36fca5894a314a643bc87494851c1e527457f93a5258a3da2712c0351bfe4b147b451fba196249471991a71f4a38648648a5b21a6419c4fc8c49188e31346278fe518a2370c70889db13ea389c52b90dd21a2439457a90d523f6280c96980c31866298c4dc8ea1296242fc70d94911c4a51ec5788a5321de43a4a42949f1c1e3b94a4e90eb15fe3b9c704921526d64664a1492f91f7d4b4e01a92c501c947ee4928e33234e3e9470c90c914b627e46e18e1113b627d47138a5721ba434487290cb21a6419c6248c47189a313c7f28af521aa4d8c98e87af26ae4f7c86c90e929225214a3d8af1293e383c772949d15fe4e948fd92c51e8947ee0618c3314c626e48fd4e339216031c48652c597f21edc962892526c64f14719942518162af490a80350f621e648bd93eb0f7640945ce92d31bb2335c7c5932107f20fdc22e87a50f4609549548fa5273638549b28f0322ea47e270ac7bb07f21e8c80287a504aa485c5318a8d08ba0fdc76b8a4b263a2ca43d78c51188e313c8cc83e707ca101c77b935b1c921e749e0901723f216f42df941b2012152c2a2916517ba4c4450194411c0e274470a539b8f4a09543dd92d30f6e00d490491f927360cdc8ba81af1c921e747b58cd922e548263d282551e0646641f28fa31dee39240de900d03861e749e0800d241216f27c5c7bb0f6e425479c8f3d23320f9c77b93d70f3a38f48228f8b1f69335e3dd87b7240a0db466b90951e723cf472283e727ad335e1a9932108be1e94781825523320f9c66b8ef71f6a039c04b879ca84b42643db4e338f721e6c3d852c5a78a38d29b1c7a126c61e8c96283b10f6d4d8e9b193c50f4200d498e87af0f6e38cc1d88c3301ce375c78c93fb284a45cc3d89199278a1e643cd917b27d61eec3dc932107ee0f9c68e906f20024e329b1c7a1006a4d8c71987b6a8bf51349e2945e9d733ae47cd86030bb6528476287baa63b4c743d852159caa1eda75bd17b0bea1e643dd919929954c7698e8ee10f4a1e6c3dc87b706863adc8bd85f50f464c847f493eb1caa1e643dd8c511892311c6278035209643ec7a591990b7a4854982531d8f6e513419380350596500c9a74f79864e3c8a719ce330f413aae6518c9b283e1ee473c8eab1ef14ec601a92af25a20392883d0531b0950669f5906ca6f335f42fc917a98f331e494152bda57a1e8a811c3211f2a4f143db941f26e24d949e583e70f421ec402090190f3247fc76e87baa8eb1edc9e28fe90f5e4e743d083231caa4264a0f87b10f321eec87d87a328ea4c4c2a48ef526e2408c8e087a526f2522ca6a825522ea407c9b78ebf067e4574a0c8f891a6a3d0c88354758f6e507c3d887990f7643ec3d190991da63a4c93583a5278a3fa41918f950f3a51d49d8931d1ed60fdc84a531d8f3a4c7488c916d052631947ee53b1a1323bfc9d892ef291650faa3ac79d157a1edc72a8a4b1f2a507c3d887990f7643ec3d192a91f4a4e743d09005196227444e189db13f651d452d90cb14c63ba486d9067278a0c8c7f487af22362bfc5fc9099181640946ec8ed31d2649ac3e99335052640d46fc8d8307ee42526fcc79d012e37e498e53358f3a016c02a87d31dae2f741d283ab124a2e74191837306ea4cd47ee833f208a0d84756935b26324d5498e8c4f23b2431482f8c6523fa27ac7138e251dda381c7738a5714a60a4486190eb1d42) (ReplayFast.packedGroup 6 0x16f498f93a7196e47743d78ff919d61eb46c6924d0f7e443ca6990931ade35b436d9146a21f3d1c392915aa28f451c8878d31090a454c6858d3d1a0e441a82dc7a71caa1e843d8879b1be23dd468f94a71dae4e5c7ca94371afa4f140f381e913a60c8c5ce8a4b21963f94651943b157a466439d926d275250a49d6939d17f241641d6818520b638049908cbb0f46298c3d68afd1b2a402c8ff934f01c603947348ceb16562a3419e91eb25fe32b46388d8d1dd6280c79392a5209a419c6208c451bf637fc49e8ed89eeb529c3d38e550f421ec43cd8df1261e4e5c7ca93c522ee079c0f483232132328c7ba926d285206146a04f758f621e6c7ca93c5287616f49d38cb729aa1ebc7fc8e6919d61eb41ac8f7519f23d4c36d8fbb24fa39ac2ee94a1264e1e9407e93489c4f1e9c72a87b10f3637c47ca93c5213252bc3c187870f46397c821931f1ec23eec3ce8f532125529e55e87a71caa1eeca538a8d0f421ec43cd94af14ca292c3d2921713a61e8c8f994672192296c77490d121ca432c775906713f24e5c9588f95124a43147138a571d4242fca488af721aa0c8c65190430f3a37c4303930f286e35f49e2917703ce07a45ce90991fca2fe490d94c1233245bc2de93a71ec232dc9b590930aaa53543d78b2b1e2a280c7a98ff91cd23eec93e87ad15fa38e4a5093d92172520c6378cfca9832af43d38e55294e2a343d087b10f3652bc5328a4b0f4a485c4e987a323e6519c8648a5b1dd2434487290cb1dd6419c4fc939725623e5449290c51c4e295c75090bf29222bdc86a83231946410c3ce8df1278a079c0f48b9d28764d949ce8e93030a416c70087ad269e4a6c952882329822cac61b8a031cd6520c3c28b909947328c19187b69947328c3d390a9197e1ee49fd879b0f61328e65f87b90f4e328c64d8353197a33143dd949b0f2e52bca5393c51f2a4c3c3d194a129aa3f7c1b98cc3220a49b49d4879d04363bd407281850f41330e3dc8797278a3e54a6a87b7264e16f46eb937121221e72882d1052751326e3d38cbf0f721ec43cd9397278a326c6618e690f5e4e9c38191991e424d92661c3230f6d326e1ba83230f6d328e3d38e550f6d32fe3d38cbf283e1eda65fc7a7197e1e643d84cbf8f4e32fc6518c9b0f763ed4661920122f645446718c83066e50947818ca319363ed4a1d8d091926374c98487b71bb64ee41f287a504aa3924080918a9987328c64d87bb1f6a0cdc90583230f6d32fe3d38cbf198647448bd8dd3241545ce3db87a71caa151471a8323278a356c8b98d69263e3c349734d6986463a4c93651738f4e39543ce8ef723320c8c74991729ab7356c3d192d10f7235a42b68e9328f24ebc68b9241282a3d5c8cc936b0f3a3e843dd91450f5e318437193670f2e1e9a8a2c7b920424514748541586461eda9d7c7b70b7e46649d754798f6e39543d34d5b8f6e356c72a87a69ab74b443dc87a71ab61e6c3d84d5b9ad24b443dc8557248215b46f88e350b8a17042df9361211e356c2c994791f8d45164279144a5a31edc74992d1282a43e488587a307f244f2885c56d282a1edc3d38f951caa45ec2e28e810b815056968856d0ae215cc74994149f3b3e7482054158f621edc3d394b71ba61eb47d09173282a1e8c8859304a1f346641f490f8a5a31eec3db87a7283e1e643d852bda00a4af2a1dd43b0f613e7e6eb8e8101d53126a58904ea87350e43d05449a34e3e944e190c513b627ec8e78e27289138ce72a941f299a414c761543ba8761eda6f9cdf31e0550eea1d87bb1c661e6c3dc8c49278a3e546e98f9f1dba4b4419f83e72416425498ec45f1e0531266248a630f4638cc3cd87b9157a2e745fc943b0f7639547f2931d15fa1eb46c58c51189a311c627917b1f3641bc2ff85f50c021e9477087af16523ea43d089d119820c8c80291151c1247dc70583f51c8a336c79c4e0b9496432c5468eeb20ce1e9490b94672192296c77490d121ca467c7058fa51386276c4fc87b9288a09543dd8ed724ee0f9c1f2935b1c923fc48fc93c129624ffc982904f2756152c6ca52778f721e9412a92770f753ea63dc917b0bea1e9412a8f9b0f764e3c1fa8fa924ef49dc80f4fa98f760fd43dc85f50f4a09548378f9b1caa46641f383e5080e3be472490171f5247e49e08fb52836428c68e920522ca1e74a598ebb241251029c7c7b922f617d43d2825520de3e6c3dd938f1c8a4e447d4819f19ea4a8c80c53918bea1e943dc8fb507ce4e42624ce330f361ee4a1d8c4922f6495c616816525fa00cc77d937f074e030c3dd83f90f723c041198ed520de46943d2938f07ce08047da52fd8f760fe419192fd03163ce2616ce330f361ee4624917b28761eec1fc931d0f5a1e8437292fd185a30bc7388f010b9644e2624cc511892311c62793c51f2a374c8258f9ea5fb1eec1fc8e55064645ec92b90951b2246641f392fd1f163a042de85c91e9538ce7198e349863520c7034e33a83e1ee4a2683231c6650ec81287bb263a2bf43d693c51f3e030c6188c33186a30b406280b70f46298c57390a10f423d7c3729128a143513419193c501c642846eb941f0f72395483b86e506463b1c89487af1d563dac3ce8549257d428655e944d278a507c3dc8323269e4c9c0718925234e3e944dc89c325923b5c5ce8e551496432c7f289d31df6)))) (q (q (q (ReplayFast.packedGroup 6 0x1e9c9cb8189173a39743d88c6323060d6472a87b9283e51d43d68cc10f3a3dac87d8f95124a183c8128fe517f2376468483231d262af4960942d04aa407c770946d215e1ebc5949319037a070c1e88dc31c464c44915854b002637baa16d2c114c6292c4e887a3200a519c8318a5b1dd23e549548fa51386276c4fd8ee314ae3a8486b90e5239e524457b8afd2196436c833919f0f5a24945ee87b11dae1ee4a169411260250e4a669069279234cc6b08dc3218a37148fa94b1291e4e847038a530abe30faa16c7a30b2e49e43d88cc10f3a1ee4a168f951afa502ca0e8c7b1e0639c424c8343067e3bcc3d791631ae2155c2ad8e631efe471c6af8cfaa4f31ee475f9279283a3c0a631c7a722f6400c87d87a2a0071ee483785f5249e49da72ecb9d23060d640c487a7272e1ee4651920108c611c42368f951e0640945e9892506860cfc3d78b291d324d6c6e18e23957a1e9c72a8a4b13a23e5449291a71f4a38648318a5b219638444ed89fb1dc6295c86e90db20ce50dc6be8ed71fca2f745fc90fb28ea37643d18a630f5a2bf4703900528923a8486294b12922435ca478e2321ca294c58a8b131b8e39748cf90ef0c92400c631928d290a152c72d9270a30734240c489d10f4e39541918ed7272e1ee4a0f8a4b21963f946518abd23064094902920119023e549058b9d06ea39a4492833f18b62ca474c81eb17ba469c0f78fa5236e2fe487d94751c323b3c6ec87a314c62bf46419063191a323c8028bd314b62c4c5738e071dd2520c86d90671bf5460e3cc87b0a40b3424191920518b60dd2902d0251a1206244e887a71caa0c8c76b93970f72292c8658fe519462af4902917b1afa50dc7ca920b173a0dd47348925067e1ebc5948e9917ba469c7d28bf921f651d470c8dd90f46298c57e9063200a512452d89c3218a524477489db291e436c4fd8a5320ce3b8c8778a5718c63a84a4290d721ca467c6418bd32306454470390b107ea42dca458fd92596379493b94cd0b5a4a247874c839906324c0f58ecf236607b2902c7b9240a336c93b85f51f6d34269cb87b90f4e4f149f5949b22f634249028cdb1b6649dc87d92f69b670f9c1f284071b65342668487a7278a526c9f593970f720db462587a504aa407c20f81a307ce31662038c989897342462587a71caa4f148bd93eb18b206249cb87b9283e328c99085f50f4631f466d87b103d643ec75b81ef07ce0f948e091b51f6a1e748c98f370072480c7b6911e98fb1e9c9e2917b26424fac9cb87b9207231f41f383e527ad31f63d393c522f617d487d87a29a131e9c72a93c5293640948bd93eb18b206244e88ed7272e1ee4a0f8a4b21963f94651943b157a1ec45ee8b9d17f237646848c5318fa31fc64191fd13d626e49028e071b92519c1ac836d14b627e47718a5721ba436c833906d0f4a2a2c96085f51d6e43448d487a314ca47048728fa51d42270c85f89db292227d4a3d8af7291e435452990ef21d25214579949f1dca43ac87a8e1b29623fc49aa8d8307ce43ea836c7b9203e107c2038e449a131e9c9cb8c5927d64f14a4d917b02521e9c3dc943b26fa481466d87bd19263424836927721f64bda836c40720d94e5e3d393970f361ec26f7cdb11bdd4e5e9cb87a7194651349fd90990f7652bc3d18c9d1bae41dc3ce87cb1f6541de72a907727f60c8c77b8ef50a924f2c82b942919a6329489a87ad26a24c9c16587b120f63dba64ec7a7289a39549fd8e35272e0c8c0718c6d030e327477b8549285244d264ec7a721321eeca57944d0f464e5c9fd83231946499c64e8e35193e1e7498d87ad21224f9499393490f5d42663d38e551dae51344928df127f64e5c1918b9d2132292c8658fe519462af43d88bdd1c62466439d93ad17f21e8c5318603255217d480290251f4a1e945468dd91962485c77590c920ce296c77490d121ca4ad482b89d11f924dc477a85491982535ca5c85c50b8e4a7c57f91f51d2645cc89b890d0df2467c7038a031ce24a5c7e394971afe2ca458a9482a0af06249b24fc98f3a2af43d38df10f4617d45468a6314964014a2692a91f4a32c43d292172192296c77490d121ca27e44e185ff0e762f743d88ed71c6a50dc4928b9d13a2276c4fa944b14ae3a8485f94911f924c9c7a190571d261b948b9872918c21eb45018bd50f5e2ca401c8e071c263c6c13b935aa0af1e747b590cb1dd6419c57b90d517ba1ec45ce912920ae50bc63d8eff0a7a49c45018e7123ea523c0758e0714a643bc87494851c1e4d4c3d79443235a2bfc6b692eaa6a71e747b5935326913f263ce92b50f461cec39e91990f6251347e486f90e06487c63d87af1ce239a4032835918c252e4735926f20ae35ac77f915f1e563bca630ce930dca31827e4c7a30f623f1c7e48e9b211235e474986e5253231ec7319271228231842cc90731ce234ac858915f1f3e41046a68dd4a56b1ec43b492b521f938c63d3944d1caa4fec71a93970646426465191c11c621e743d893a70f5e39a4822903306b23d148488c6d264e3d1c9a4915b1aea02e437f8fff0f454e5e3d383232132328c3d09397278a3e543d8879b261e529c7138f750f3a40cc65d920b1c7a4ea475f927c9eeb1e9c72a87a10f621e6c6f88f751a3e328c1919397294e389c9878f95286e35f49e2917703ce07a484c943b20b6) (ReplayFast.packedGroup 6 0x434487290d52876068c0cd8ea5173a16f43dc93c5025245fc84092a524924cec8d08ea115ea42fc585949116422bc48718b07163a43846db8ba121e6494c7efcc0917f2486a847d3a70f613d063d180bd04c23d02a57d4af25e2456c8478e34a95f355c3d294af049a32dc3d892f11fbe1ee48ad90210f5e4154a0183731e8e4634a698d651b1152be3d892f11ca239343d38fdf0f72456c81087af079e0f4c82a8d570f6e39542de94d5280652bc8c887a31f36488497187a128b20dcaa57d40328761e94a578df10f763e6c1b993c1059a4ab4929519fa89a1e9a86ad0d5233e3d3c57a4d579aae1e9c72a87b69aaf1e9c3db8e351aae1e8c2cb8e87299a17d4719908f22ee45848ad8d750f4235747314d57a89a0c8c71a93c50f72355c8f991c126821e747a280c90172496c3d88e0d1cd20dcc993918d250a42446c48717208a1eea8f9cd5714963e3c50192c123523e94a2689252562370c7088dbd20c6296c1918e35173a4f148658c090f721e844e98ef923e645dc98f89db218a2af4a5885bd196e4b84a6689fb268e523c5328a5714a63ba4a248ea121de436ca4890d728fe419c872948515ee383c86a87b11c1a3c7476b83f91cd23fe47be87ad1b42424c8fa9053204a2f74a5250538f621eb436d832320a61ee43a5922f0bf6399c7928e2b1a6e361278ec7b90f761d2c9178e510dfe3c726abc7af274e1ec27c6c3231f193e3e3d387b71caa4dac3ce8e350f721ec43828f8f211e378c6ab87a0a4cb499495887a29fb33f647038e1d245652b4a278e04a72f4e5c3db5431a862038a9cbc7a7272e1ee4a0f8d090f761e643d84d098f4e34240e09397038e328c89d87b9241a4dfc3d18c870b1a47229bfd0fb19471e9c68481b303824e5c3dc8e55194646641f3936b0f3a4dfc3d191010f760fe47d387a5083e098c64c51018f4e526c9e28f9522020c8c7a24fa7a6fe1e8c3d38d091caa46649b5879d0382071c9cb87b9283e328c1fc8fa708363e8c87c87a10f621e649a1939928323eca87cc7a71caa46649b5879d07ce151487c9305220237ac9f58f589f4f4dfc3d183f90f4e342472a919926d64e5c3dc83e507ce06fc0e28ca31f4e1e842a290f9247a4c146eb94d5220237ac78893eb1ee64e1c65a4fa7a6fe1e8c3d38d091caa46649b5879d272e1ee41f28ca31f4e39749c78dd320854dfe8cc93970f721e9c72a937f0f7639fc726841f1ca539fe9bf87a71a1239548cc936b272e1ee41f381b30382071c6518fa31cfe1ec478b9343273239643d787091ba6391c8fc93eb213e47fc68e8f971ece1eb273fce5523324dac3ce81b303821e842a290f9247a39fc9828dd727824fac9008323233631b49689136a6ff1e9c9cb87b9283e1e643d84d098f4e4e5c3dc941f1a121eec3cc87b09a131e9c9cb87b9283e328c684937f21620fdc1fa83f90f464d941f383e50812360c80187a7240245ec990906f26561e92801d3c51f2a183c80187a504aa107c7248dd129aa453c62f925c9ba3374468e50038f4642b42cb8dd19ba202ec81e537f9ba63ce2684c7a7272e1ee4a0f8ca31a121e840c287b10f324dfca65900306464edc84a5003a72e1e9c900900322f54ede3dc93c51f2a47fc19f93b6a6ff1e9c9cb87b9283e34243d087b10f3206140bc83a726fe079c0f48807194650ec8cc83e70816101c72e938f278a45dc9a780e301ca34747b68c5d29aa1e8c6c18fb5237a165c80080bf087211143d2914d1c92324c0e5914f18721ef29c7c7a7272e1ee4a0f87b10f32328c900938f1f5a1e8a72ec7b9283e1ec43cc8f951d0248049c794131a3934267498a030f4e4e5c3dc941f1caa292c8658fe519462af4191818913a2342472e919907ce0f9420391c117f21e745ce87b117ba1e648128dd91fb64fdc1bc8373237a4d6c1b0932718b64d548d48ff11f4a384470c89db20c627ec52d8ee314ae437486d906728121eb457e8f51226a423489c8eff0a9647d495d8e0727be435c872919f157a27449cb87b907ce4d6c8d48fa50f4e39548cc91c126aa3fc452593571c3238444ed89fb1dc6295c9ef90d92922418c52d90dd21ae43946518f5106463b5ca0f943b1d3244543d78ee121561e9454590e920ba52144928e3f1f2a037c63f8ed522f544561f38e990f4e507c3cc8e55233247043ce89d106463b5c5258abd222a3cf449293bd20ba1e8c5468a8b0bea4ae42ad855d26f242b4770917b0df63e72a04d40905323cf46a24fdb97f21e9c7f293970f72507c3d88799204a37645ee8e5506460f9c1f28407173a46648e0879d1a1206247498ca3157a0d0c21c87af16523f6c2a5853d23ea381c95e8e3d229a0dd49008c5b1f2a530c98d91030f4633cc9928a8ca57b395452592bb1b92296c4e892bd28ce27e47718a5721ba2fe47f2941f0f621e648128dd917ba47d4703834316521ebc5ce91c10f3a0c8c76b835906ba3ed41b5935b26aa46a47f88fa51c2252c49ef935721ae4364872949119be00e49a78f3d9f2a3a0479e4cdfa8f6395452592bb1b92296c86589d1257a519c4fc8ee314ae437486d906715ee435487891c10f3a50ec57e8cdf23260edc8d88df515ce2bc4583949d290a43a4a3f8a8d14ca298c985932524cd39763d393970f72507c72e87990f6139765018e5d272e1ee463187a524ee107c9274c639946)) (q (ReplayFast.packedGroup 6 0x42ba7c7cf8f0f5e4e9c3d84f8f8f4e1edc72a8f8f295e355c3d2908f0f423bdc3ce939728aa16e46eb87b90f62318473c8db128bd423e9cb908f0f4e1edc72a93fb0b723e3c77c8d570f4a52bc93d87b11aee1e749598f61212632dc2aa919f238248cc6ef916b274e1ebc4e98b2b0f7216f44928a031812491c6298c5720363e6c8c8501b957a2a343d292171b92406c3d38e551496296c86990671372519c4fc8ee314ae437486890e521aa01646c78b9d29aa0c8c84d87a314ca3e0c76091852562101c06d80d901722fe492d921b06e60ab41588b13224248d4a41509b9e2a53543d387a50b36180c84d87411fd64f148b88e4d1cd20d6ca5091d51b363c94675508fa56648cc3db87b1274e1ebc3d38e5527f616f4a6a8d570f4a423c4068323248e099c6c9946108de426c9e28e68a5672af46ab8a8d1f1e280c3d292171b92406c3d387b71caa292c52d90d320ce3be4a57927b0f6235dc3ce91c113a648cc4dc946713f23b8c52b90dd21a2439486a919f124a4acc85f949122d62f7474993fb274e1ebc8958e6d15fa1eb465b85b90aaa47d459587b9173a16f4a6a908f101a0c8c60487bb204a3b5c92382671b26518478292a91f4a2fe44e18dd913b6381c4fa948f14a6333c67c8d8922b639448be8d7f1e4a4e1458a926522fe4924a414ccf9dae51ec8788b9d0f4e535455e934d15e22c1c591936921c652148d190e9174243bc6db8a63249243841fc8233199e2c7405c8b13055a4d2a919c7b722d62f741d693fb1f1e1e9c72a8ef91aae1e94a57927b0f624e9c3d7912b233e35dc3ce91c11cda2bf43d68cb70b7215548fa89d300b2363c5958b9d157a2a3450192171b92406c5258a5b21a6419c4928c0924661eec8128ed7248e314c62b8c8b02ae058c0af8c89291240549cf89bb14c636941a9909327922fe49a68dd91bf630c2919c7b722d63a4c3d38e551f1e3be46ab87a5295e49ec3d88d770f3a47047368afd27f616e42aa93a70f5e01646c785bd29aa32dc78a8f61212648cca5d915721621d047a087a31f0e057c75254bb8f4e1edc72a93fb0b723e3c77c8d570f4a52bc93d87b11aee1e742aa8f612466424c8e08e6d0f5a52ec3dc862d1b0a3c947dd4d858f4e1edc72a93fb1f1e3be46ab87a5295e49ec3d893a70f5e44ac2de8d850b361e8c0af92469f771eb43d387b71caa16e46bb879d1ec2424c36d8cb70aaa3c549d387af225616f47dd8cd521fe455c3be9190a46748cc0b487a2a1ff1b6c3ce862d1b0a188c87f86351cd545ae9fd8f8f0f4e1edc72a8ef91aae1e94a57927b0f624e9c3d78d770f3a47048cf916b225639b457e87ad196e16e42aa91f513a61ee45ce85bd157a2a3450192171b92406c5258a5b21a6419c19189251812491c0b1815f13761e8c53194672552166c77489f91f4a434477189c321ca295c4ed90d5256627d485f948f2922294c87790e9290a383c5fc8f39235e456c8438cf9278a39a4a5594351dae3bbc81251af97ba3afc79291af1b0a4ceca4e8e0724363764812909b08d6482a895c7b922563eec6a89238a86b52ac3db832308d63ce2a55cabd1aae2a347c78a030f4a485c6e487a70f6e39545258a5b1df252bc93d87b11aee1e748e0919f22d64fec9d387af248e057c5318ee921a2439449289d302c626eca3389f91dc6295c95990bf292251ec3d192a91f4a270c4ed89f5291e294c87790e9290a383c591901b21a6419c86a90f10b7a166c6448e6d15fa1eb42dc85550f722e74a6a8cb706461eeca558f151ec2180ca1a8fdf1fd645c49458e4d06b6366c79294a119d73e2491c52478f6e1e9c72a8f8f1df2355c3d294af24f61ec46bb879d238239b457e93fb0b7215549d387af00b2363c2de94d5196e423c406832328763a949238ddb19d639a43dd8c731c8231bc78a91871c9a3d947e58f409d4b1e9ca1d8f8f274e1ebc02c8ea50f6e39546bb879d2382274c2dc85551656355c3d28b9d157a2a3450192171b92406c5258a5b21a6419c8cf8323124a315416492a523ae325c9be8ae70f7637ec7b091a1268a519c4fc8ee314ae437495990d1217e4394a48947b15e22c8458390e3163a43846db8ba121e63f7a8ebc37d1cd24f148eb53fb8f6e0c8c9fd909ea11f1edc3dc87b1211e45dc73c508f9f1e1edc84787af0f4e3954a578d570f4a16e48f3939728a9479e7c78ef9295e479c9cb81d0a3cf4e5c7c78d570f4a06943db819f233e423c3d78d8f0f4e50ec0d1819b1d4a2e7472a879d2382274c2dc85550b7a535465b87b116563be455e8a8d1406485c6e4901b1496296c8699067064652bc49287b924f6479c3d68afd210249f48ad8d7524724d7c67c9345278a4d34a338ceb1bf627e47ef8ee314ae437486890e515ea2c2c87892b3217e52445788b071646438c8d18ba11b6e438458e8b13254a0abc15680fb06f631cca5052b39d42437c5318a5325624314a47508195fa1eb43d3943b1f1e355c3d281a303361edc72a879d2382274c2dc85550b7a535465b8b2b0f5e280c90b8a4b233e0c8c49287b91d7e44ac7929265234e3e9470c89f91dc6295c8408ceb0f763c547b087bb1d7e1e940d1819b28764acc7348e2b23e2515c72092a718e231bc3af94a11f863d9479f5081957a355c5468f8f14061e9490b8dc920361e9c3db8e551496296c869906721ba) (ReplayFast.packedGroup 6 0x52bc7ae87b717f20f9c1f28dd9222e41748d48dc31f4a38446de89f91dc6295c86e93df21a242fc872949121aa51ec87893bb13a24d5c874948515e639147d087a314c64014a589079287a2f749778ccd24594bbe9cb82550f3a4a4c5018f5d242a292ca1d92ef1b0e478ca56933c9c8b0f941f387a5278a526c3dd841f04aa4fac2038e451932067c94153bb8f6e0f941f387a5278a526c3dd841f04aa4cbc9f593971a9e4eec7248c5928814fb67c793710f3a3a046eb93970f424fb43d8879b0f32374c3db87b90f7645dc9f893151a9e45ec09880e728c649dc2038cb8a05b485478c90090a8a40b48cc85bf29aa47e47cd94af1bae1edc8bb8c6d226d3e6e3d28255284a526c8bd87bb1f36107c78b94a1202e1ebc0dc91951d664ff4898833f24a147e67c787b90f361ec2816cf8f205a1ee43cd87b0a05b1e94a1282550f6e40b4a4d917b0f763e6c9d3901f037247e2816c7b7295e3c646eb917718da44da78cc7a51f1e485478c93c50f621e6c3cc8ee11ba61ee43dd87af04aa107c8168709232a3bc42a2923d0b824db475494d51d7e0cfc9b7915d27c63d0c7c44ef19f1e1e943d88ee10f5e40b48ca87090f361ee43cc87bb083e09543db8f191ba63e549e29215272e1e846a78ef11c924d0c8cc8d1d1cca4dac9e08f970f594d0e3dc93c51dba3aa484a9343276d40b67c787b10f361ee478c93c51ba61e643dd8edd0f4a107c12a87b71dc23e5481687a11a9e3bc47248f8d0f3a3a3c75490af1d7e4bc481b4e8f8f4a392412a93971a3a0f9c74794d5259e4dbc222933718be46f27c6c7b71dba4e5c7c68cbb1f72111484a502d94061e947c787b10f361ee43cc87bb083e09547708f19205a3aa48578ebf25e240dc7b5879ca06f3e3c3cd87b9206e1eb4a3a90229ed73e3c78c87b10f6e1e643dd879b0f721e9412a90af07a20f3420f8ea9067e4f146e98bdd17f2302c8128dd91dba2af47ca8a8d173a3dac1fa935b24ee381c2338bd29ed7374c84a535b9d3224947ae921514960fd41fb8d8726b63daca5693f113a140b650187a51e324f147c787b10f361e646e987b717ba2fe460590251bb21ee43dd8edd083e3b8459487af157a3e544929217151a2e747ae92151496466481693cb07ce0f9465b8eff0a961e7474c93112866340c8d38e070f46298c4e88cf31f4a36bc1fb935b1b853c667c78f190f361ec278cc7a529361eec98a87b904aa107c78b87af1e321edca22938d1d524e9c93b833f23f20f4467183f524860da48a08c791c89340e1f283e704aa3e549e28f8f272e4fc404b87b10f32340c3dd94b5083e3b742228cbb24f54f8ea1287a5203e0cfc3d893a725e2107c12a93e30f5e48546f18545205246549b68d3f1a6a35627aec7b11f1e1e647ae4f8f9f1e1ec2a54c7a5151a485ca544f8f8f6e3e3ca0f8f571be1507e3db8323283e49b43dc4f8f9f1e1edc19194292116507c3dc94430f5d422e3db941f21161ee27abcf9b06463e3c8cc8f5728060c8c7348f8f2332507c3dc8323212a3304845526d9f1e49b474987b718ce500c9cb91991c0237c471a91290f5e2cac7ab87a5151a385c72f8e550f76180c5324e179f1e466470b87b724da0eb4724944d1b1e39a46a993451f362f749ce8afd0f5a2af482c8e371d26319c6048bf927523b7c5ce93971ab6432ca1d87a314c64aa43018eeb1f4a1eec81290672592270c76b835306c211949888dd9219227e48198e0714b61e7477494d721a23624872934d21aa2bd458590f1254a2c8487191a3174236dc8708b1d160e2bc4a4890bf1d42295c771944b1406276c97f89d303164d3a952d2a52912364a72ac7b7157a3e3c6ad90cb151a3bac8338f9b289a0c8c8cc8e170f4a395493683ad1c924e7457e8e691aa650a4a0f9129268a2e7484a90b1242e1cf47f28bf9124a4ac472f91a70f76486c7d28cb12192296c77490d121ca435494d89d31e2a39ac7f693270eb648647e84f15924a4ac48d38fa51386276c65889f91e2a1e146cc8b91267e49a482793592962410c6d6529b9cd25134a1d818b030605f494d934f23d64a1497f8c910e42364c9c94cc186463e3ca14941f280644a43d28cc11e8a38d2660ccc10f3a1e84a2683231f1e50a4a0f94032252354c9cb853d24e24bd474d8fed28ee30dc6b787bb261a4114a034f45a89a0c8c660879d1e8a1e847c79199284e4a3ca5b93f90f463e4463694d50152351a7abc7b726424252845d40321163a4c3d683211f1e46647ab508ba89a1eb4845832124d64d3a9acd1a71f4a270c4ed8cb113f24d647b48dc31891351e6a391cd29413e3e7c7941f0f6d49ee3dd943b04aa478c93d81d100b6066c9be8e3d06ea45341348c931909524e5798e0f1646438c76b8da91632524c7de8b1f21c241945cf8bdd0f6236dc8678ba11bee43cc830911ca4c338648318a5b1dd243745328a57200a3b8c4e19260a6d31eb457e9368a0bb4ac481787a2a95b52b4a27905ca5270f3494953578f4227449ab51378f42151489b4e1b9c363b8c52b8ea121ae473c872949128f62c84871935728fe43d4a4290eb15e63dea694cd291a4e3b0c2de4f0b8a8a52bc78593f09ab73b7c5255219862a486289bd1371ab64122930c9db13f543366aa8dc7240e433470d92609aaf42c484a54af86461eda6acd4d50b6235629d3c7b904aa))) (q (q (ReplayFast.packedGroup 5 0x3a049b8879d21f61e8c2fa8597216e45ec93c8f03286e50449b08343067e50348c087af18f639c4075910d267235c42ab8e631efe471c67f53a7a74e1e844e8921720124b0a9d3cf8f0f361ee49d383d125e2407c75f841f04aa3b843db8f19299617d48bd8f95206e374c6a7879d2686392290bcf8f0f361ee49d383d1203e0cfc77092171da62af478c92c123523e9490a8a4b219652bc87d8e990f46298c80285f50b2e4c4c96489c322f61e7486489f91f2a296c4928f0b1dd2370c4e890db224e52c486294a320ce4d1c5298a5721be43bc86b90d921ca524486a947b2586375c8788a0318da44da878d0f10f4640147c7879b1e3217d48bd8f95124a43149608dc3296250dc90a93130b2e298c5ee8b290f5e4de455e8799204a302c5fc8dd9173a3d74525947f290a383c5798b2321c63f647618d011b3a15742ad8d8323ee4d547029492a5873e3c3cd87b9157a3c6477087af203e43ec53192151496485c96091a91f4a1e8c96490c914b63ba44fc900513860cfc7698e990bea45ec7ca89251b86449c9a38a57218a52c4a518a5321be435c87290ef21b25244a3d90cb21b6419c86a93130b2e2f7459493a70f3240946058bf91bb22e747ae92c320523a8c501854b28fe47d4a428e0715e6520ca4f8dc71c0a49c4a278da320193c2e7c794af0f361ee412a87b71a9e3c2c724ce491f193c665ce8f5d1f1e485452590cb0f4a2a3490b8f191bae3a048049371124a1e749f694af205a280c6e48a5b21a6509470887b10f361e6477087b717f243ec3dc8c0b274e3b4c8128b291bb21e8c5318abd203e2f741e8900525523ba4833833f1f4a434488b905d13864b248728dc313f2435489394b11dc627d4a548a57290a3a8485f949128f6383c57990f11646438c6f093f113a241e47ec943d1d86381c6ce8bd5262248ac6c187270a96067c0a28209002646248a14de18f4a1ee420f825527d637841fa92769c233e3c3dd87990f6150967c794250f761e643d85425a84a3e3c90a8a4b21962a343d292171e324fb48168a031b92296c86994af26e21e7474089252012375c5ce8f5d0f621e6c3cc8ee10f6e2fe43dc8c0b204a1ebc59493f107ce376455e8edd13a2445c82e943320ce46a46e187a314c63e947089357200a449c9648ee921d252c44fd944921a2521483c949121ca36a4a3d8e0f15e6435458f90f116464dd47178e1b1c3a371c7618c7b1b3a39c46a254259e324fb48168f8f26e23a044929009173a50943dc879b0f6150963d28255284a4f14a4d87bb083e3c5c5948c0b272e1e7494992151496432c54692171406372452d90d3157a419c81281310252) (ReplayFast.packedGroup 4 0x3bfc68d4ed39e323b4c9e2917b0bea43ec3d14ed39f1e1e6c76987b90f6e3c6490a9397274e1e84a658d0f0bea165c8bd92791f2a45dc736936521f6374ca668e932992355c84a903d25b21ebc1a1931d1cd14e9e7c7879b1da63c6490a94af274e532c2fa931322f61e747ca8cbb21294e9e9d390fb0f454e9e78c93a726f23e3c90a94af0f363b4c3dc87b70bea4c4ca66906922f61e746b08f95277a38641ea83431fd2318475a8f0306e634cc6e29471264e514a70ccf8f0f363b4c3dc8f190bea45ec7ca9215295e4c4c3ce93bd274e4de483494cd1ac238646cd833f1e064aac6f98e4d28e23a4ca289453a8a64e8270ccf8f0f361ee455e93a715163b4c78c85f522f63e5490a94af26261e749de8a6314964b048d48fa513a2386480289c313b627ec9a38a571d4242fca4893790b2e40a4501906314ba432c93090db21a2369c87290d5124a41a4a668d610f3240946058bf91bb22e747ae8e99218a370ca4794b114a643bc87494851c1e35549388e3b21624504a3a93689aab2ca43d78f8f0f362af490a8a4b258246a47d28e1913f64d1c52b8ea1217e52448318a5d2196498486d90d11b4e439486a8799204a302c5fc8dd91eba35548668dc7240e386a738ce710ad603ac8869338a6f33e3c90a94af0f363b4c3dc93791bae)) (q (ReplayFast.packedGroup 3 0x5354a0983f91f423db4788925702f63e54a1852c19f1e1edc3cd87b91da60f941f39199157a3c6496091a91f4a485452590cb295e3bdc3ce9397200a17d42cb90ad259251ac9f98e8722f634a46eb8a03124a152c9e29177282240bc8318dc325763b7493389d114b64d5ca468e7124c2436c86b90d918f6419c8729491281a4354a3d8ee121e14e5e7c78ed32332485477b879d295e1edc3cd87b907ce1e6478c87a3272e3b74a198f951d02495c9138d1ca72f1edc3d183f92332485477b879d295e0f941f3939728764f149f5917b1b2243e47d08f6d1b66489c9eb8ed518ee0d749829039191639dc673900d1bb6) (ReplayFast.packedGroup 2 0x7a71f1e3c643dd87990f613c663d88f191f1e48543cd87990f6e1ee4769919925821e846e98edd27d64cbc2fa93210f46504c80c92031b223db468e904725a93b7696087a11da63e3c3cd87b90f6e1e6478c8dd31dba427c8568d1d0f46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000100000000112100000000000100010002000000010100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000100000000112100000000000100010002000000010100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000100000000112100000000000100010002000000010100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 64, 97, 112, 128, 176, 181, 184, 188, 224, 248] 0x100000100000000112100000000000100010002000000010100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 32 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)

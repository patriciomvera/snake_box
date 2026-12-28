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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x3205c0a813)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf8dea3d2)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd159b244)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0x10315d) (leaf 0x128e4a276)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xb7d68236)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xc214424811) (leaf 0x10f617268)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe45c124e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x145e84286)) (leaf 0x2023f47a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1422744c895)) (leaf 0x10e18d)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x105603262)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x12581a)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13365f27c)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xc357f2fc)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11be3026e)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x14a864)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 20 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 2 2 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 42 6 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(bitC h 5 1 0 (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 37 4 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x19231c24847)) (.fork (leaf 0x15226444809) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x18210418821) (leaf 0xfddf425e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd5da4246)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x12d6534a4)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xbd5732e4)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x114e22442)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe9dcc252)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x150e9a28c)) (leaf 0x1fe3ec778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xb255d2b8)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x10ae0e264)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xdedb624c)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13a66d280)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xca58d240)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12263d272)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf4de2258)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x14e86c)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 22 2 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 45 7 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 19 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15226444887) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xfbdf025c)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x123896)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13c848)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x11c888)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x112e1e26a)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xe75c7250)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1458da)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x2023fc788ef)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x108e0a264)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xdc5b1360)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13f84e)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc6d8630a)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11f637270)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf25dd3b8)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x10817b) (leaf 0x14c868)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 28 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 15 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 6 4 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 31 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1ca38c32863)) (.fork (leaf 0x13a24446885) (leaf 0x2b3))) (.fork (.fork (leaf 0xca12422805) (leaf 0x101dfc260)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd85a9248)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13065927a)) (leaf 0x2023c4778ed)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc057923a)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x11862926c)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xecdd23a2)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1488e0)) (leaf 0x2023fc788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xb4d622c2)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xe0dba372)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x142854)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xcdd94242)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x125643274)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xf6de625a)) (leaf 0x20230450841)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x150870)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 36 5 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 4 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 17 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 1 3 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 41 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 20 2 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x13a2540e815)) (.fork (leaf 0x3105209411021441004) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xfadee25c)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd259d338)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x129e4c276)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xb956b2d4)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11161b268)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe5dc4250)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x148e8a288)) (leaf 0x1fa3d47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23a4688c9)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xa212422809) (leaf 0x106e06262)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xdb5af35c)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13466127c)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc4581300)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11de34270)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xf15db256)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x14b866)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 34 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 2 5 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 43 5 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 12 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 37 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0xc21742884d)) (.fork (leaf 0x15626c4788b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xffdf825e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x124898)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x13d8ca)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xbe57523a)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11662526c)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12a824)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x106a0b) (leaf 0x153ea028e)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x11a884)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10be10266)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xdfdb836e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13be704de)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x121812)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13a8c4)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf5de4258)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14f86e)) (leaf 0x3a05406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 4 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 29 2 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 26 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x15229c14827)) (.fork (leaf 0x1922a444885) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x10613f) (leaf 0xfcdf225c)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd4da2246)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12c6514a0)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xbbd702de)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xea15429815) (leaf 0x113e2043e)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x129822)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14685c)) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xb0559232)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x109e0c264)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xdd5b3364)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x137e6827e)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x120810)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x139842)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf3de0258)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x14d86a)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 21 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 35 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 0 1 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x15229444885)) (.fork (leaf 0x19a27446885) (leaf 0x2bb))) (.fork (.fork (leaf 0xca13422805) (leaf 0x103e00260)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xd95ab248)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13165b27a)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x11e88c)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x119e2c26e)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x157ea8290)) (leaf 0x54028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xb6d662ca)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xc214426849) (leaf 0x10de14426)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe25bd24e)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x142e7e284)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x122814)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13b846)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf7de83ce)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x176ee62a2)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 36 7 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 30 2 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 1 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 41 7 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1a624c29813)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x153876))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12e8ac)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd1d9c336)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12964b276)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb85692d0)) (leaf 0x1b22644b819)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x110619268)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1288a0)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x144858)) (leaf 0x2023f47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1e23a4588a9)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdadae24a)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x133e6027c)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xc3d802fe)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1388c0)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xf0dda256)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x15e6b5294)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 2 3 (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 12 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 37 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xf21a42c849)) (.fork (leaf 0x13623c4688b) (leaf 0x15787e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfedf625e)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xd65a5246)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x12de544a6)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x11d80a)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x115623444)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xeadce252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x104177) (leaf 0x1478de)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xb355f2bc)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x133836)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xdf5b724c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13b66f280)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xcb58f240)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12363f272)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf55e3258)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x16c6d129c)) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 10 7 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 35 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 58 0 1 (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1c628c31823)) (.fork (leaf 0x15226444885) (leaf 0x15587a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xfc5f125c)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xd45a1246)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x12be50278)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xbb56f238)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xba15429845) (leaf 0x11361f43c)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xe7dc8250)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x14ce9228a)) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x119802)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10960b264)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xdcdb2362)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x136e6627e)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xc7d8830e)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11fe38270)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12c8a8)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x1656c3298)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 21 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 3 2 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 15 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 44 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 51 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1d638c35863)) (.fork (leaf 0x19a2744888d) (leaf 0x2b7))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x102dfe260)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd8daa248)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x130e5a27a)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc157b2f4)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13783e)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xeddd4254)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1576a7290)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xb5d642c6)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x10d613424)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12789e)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x141e7c284)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xced96242)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x126645274)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf75e73cc)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x173ee02a0)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 36 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 4 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 1 5 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x16e25c1b817)) (.fork (leaf 0x14e23c44887) (leaf 0x1548f8))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xfb5ef25c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd2d9e33a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x12a64d276)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xba56d2d8)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x13583a)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xe65c5250)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1ea1e43a855) (leaf 0x149e8c288)) (leaf 0x1fa3b46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fa3b46e8cd)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x1921a428849) (leaf 0x132834)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xdbdb035e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x134e6227c)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc5d84306)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11e635270)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf1ddc256)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x161ebc296)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 34 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 2 7 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 122] (by decide)),(inc h 43 7 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 37 7 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 6 2 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15a2744688b) (leaf 0x158880))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1308b0)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xd7da8248)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x12fe5827a)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xbf57723a)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11762726c)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xec5d1254)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x10a177) (leaf 0x1546a128e)) (leaf 0x2023fc7e8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xb4561234)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10c611420)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe05b9370)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13ee764ea)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xccd92242)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x124e42274)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x12d82a)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x16fed829e)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 11 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 17 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 26 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xfa1b41e82d)) (.fork (leaf 0x15226448889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x12f82e)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd55a3246)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x12ce524a2)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xbc5712e0)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x114621440)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xe8dca252)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14fe9828c)) (leaf 0x1fe3ec7b8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb155b2b4)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x10a60d264)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x12689c)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x140850)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc958b240)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12163b272)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xf45e1258)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x168eca29a)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 35 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 16 2 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 7 2 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 52 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1d232454889)) (.fork (leaf 0x19a2b44e88d) (leaf 0x2bf))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1318b2)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd9dac248)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13e84c)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc257d23c)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xb215424819) (leaf 0x11ae2e26e)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x12b8a6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x15aeae55a)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x11b886)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xc214426811) (leaf 0x10e615428)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe35bf24e)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1438d6)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd0599244)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x128649276)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf85e93d0)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x152874)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 5 2 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 30 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 9 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 20 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3a06c0a813)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf95eb3d4)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xd1d9c244)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x128e4a492)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb8569236)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x10fe18268)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x128820)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x146685286)) (leaf 0x2023f47a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1622b4548a5)) (leaf 0x15e23c4380f)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x105603404)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x12589a)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13365f4bc)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xc3d8023c)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc216424819) (leaf 0x11c63126e)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf05d93b0)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14a8e4)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 2 3 (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 42 7 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 71 [67, 87, 7] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 24 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 37 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 5 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 30 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xc216428849)) (.fork (leaf 0x1922a444809) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xfe5f525e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd5da4346)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x12de54278)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xbdd742e6)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11562326a)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x14785e)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb2d5e2ba)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x10714b) (leaf 0x10ae0e41a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xdedb636a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13ae6e280)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xcad8e240)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x122e3e272)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xf4de23c2)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x14e8ec)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 10 6 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(bitC h 36 0 3 (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 13 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 19 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1422741081d)) (.fork (leaf 0x1922a444887) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xfbdf03de)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd3da0246)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x13c8c8)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xbad6e238)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xb215429815) (leaf 0x11361f26a)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xe75c738c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14c69128a)) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023fc7e8fb)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x108e0a412)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xdcdb224a)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13f8ce)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xc758730c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11f63746c)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12c828)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x14c8e8)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 10 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 3 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 28 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 44 5 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 25 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 31 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1ce38c33863)) (.fork (leaf 0x15a2744888d) (leaf 0x2b5))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1025fd260)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xd85a9350)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1306594b0)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xc0d7a2f2)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x118e2a26c)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xed5d3254)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x156ea6290)) (leaf 0x2023f4788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xb55632c4)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x10d613266)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12781e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1428d4)) (leaf 0x2023f47d8f5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xce595242)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x125e44274)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xf75e725a)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x1736df2a0)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 11 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 36 5 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(prev h 4 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 1 4 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 33 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 20 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x13225c0c817)) (.fork (leaf 0x12e23c44887) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xfadee3da)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd2d9e244)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x129e4c496)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xb9d6c2d6)) (leaf 0x14226444819)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x111e1c268)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xe5dc4386)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x14968b288)) (leaf 0x1fa3d46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1e23b4688cd)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xd214424809) (leaf 0x107607262)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xdbdb024a)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x1346614c0)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xc4d82302)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11de34466)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf15db3b4)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x14b8e6)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 21 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 9 7 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 2 6 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(prev h 15 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 37 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 31 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1aa34c2a853)) (.fork (leaf 0x13a23445885) (leaf 0x18c711620))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1005f925e)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd75a7248)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12f65727a)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xbed7623a)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x116e2626c)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12a8a4)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x108177) (leaf 0x153ea053e)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xb3d60234)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10c611266)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xe05b924c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13e6754e8)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x121892)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x124641274)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf5de43c6)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x14f8ee)) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 22 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 11 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 4 2 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(prev h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 1 1 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 19 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x820f41882d)) (.fork (leaf 0x15222442809) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xfcdf23e2)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xd4da2342)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x12ce52278)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xbc571238)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11462126a)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1298a2)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1468dc)) (leaf 0x2023fc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xb0d5a2b2)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x109e0c416)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x12681c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x107169) (leaf 0x13866927e)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x120890)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x120e3a272)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf3de03be)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x14d8ea)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 21 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 10 4 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 35 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 3 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 0 2 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x16a2944a885)) (.fork (leaf 0x13a2344280d) (leaf 0x2bd))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x131832)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd95ab354)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13165b4b4)) (leaf 0x2023c4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xc1d7c23c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11a62d26e)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x12b826)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x157ea854e)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x11b806)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x10e615266)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe2dbe24e)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x143856)) (leaf 0x1fa3ec768dd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x122894)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13b8c6)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf85e925a)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x1776e72a2)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 11 6 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 36 7 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 30 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1322540c815)) (.fork (leaf 0x3105209411822042804) (leaf 0x1538f6))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xfa5ed25c)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd259d244)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x12964b494)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xb8d6a2d2)) (leaf 0x13225444819)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x110e1a268)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe55c3250)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1448d8)) (leaf 0x1fa3d4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a2334648c5)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0xd212423845) (leaf 0x106605262)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdb5af24a)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x133e604be)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc458123c)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x11d633270)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf0dda3b2)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x15eeb6294)) (leaf 0x78070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 21 2 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 9 6 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 34 5 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 2 4 (by decide))⟩,(up h 76 [74, 68, 12] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 15 2 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 37 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 5 6 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 31 2 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x19a32c2684b)) (.fork (leaf 0x15623c45883) (leaf 0x1578fe))) (.fork (.fork (leaf 0xca13424845) (leaf 0xff5f725e)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd65a5348)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x13d84a)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x11d88a)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1368bc)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x105177) (leaf 0x15369f28e)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x11a804)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1338b6)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdfdb824c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13be70280)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xcbd90240)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13a844)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf55e33c4)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x16ced229c)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 10 7 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 46 5 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 19 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x620b414825)) (.fork (leaf 0x19226444885) (leaf 0x1558fa))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xfc5f13e0)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd45a1340)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0x10915f) (leaf 0x12c651278)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xbbd70238)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xba15429815) (leaf 0x113e2026a)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xe7dc838e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14d69328a)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x119882)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x10960b414)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xdd5b324a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x13766727e)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc8589310)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11fe3846e)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xf35df258)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x165ec4298)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 10 3 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 3 3 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 15 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 44 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 31 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 51 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xf21d434865)) (.fork (leaf 0x15a27446885) (leaf 0x2b9))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1035ff260)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xd8daa352)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x130e5a4b2)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x11e80c)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1378be)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xee5d5254)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1576a754c)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xb65652c8)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10de14266)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe1dbc24e)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x14267d284)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xcf597242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x126e46274)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf7de825a)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x151872)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 11 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 36 6 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 1 6 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 14 2 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 33 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x14226410819)) (.fork (leaf 0x14e23c43883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xfb5ef3dc)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x123816)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x12a64d498)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11c808)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1358ba)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xe6dc6250)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x14585a)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x2023f4788ed)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x108609264)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xdc5b124a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x134e624c2)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc6585308)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11ee36270)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf1ddc3b6)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x104a07) (leaf 0x1626bd296)) (leaf 0x7e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 34 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 15 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 25 2 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 37 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 6 3 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 50 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1b634c2d853)) (.fork (leaf 0x19a2744688b) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1015fb260)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd7da834e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x12fe584ae)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xbfd7823a)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x117e2826c)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xecdd2254)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x1546a1540)) (leaf 0x2023fc7e8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xb45612c0)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10ce12266)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xe0dba24c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13f6774ec)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xcd593242)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x124e42482)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x12d8aa)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1706d929e)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 23 2 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 11 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 36 4 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 4 4 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 1 2 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 40 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 33 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xa213424845)) (.fork (leaf 0x1922a44c889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x12f8ae)) (leaf 0x3a06c0d019231862088))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xd55a3344)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x12d653278)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbcd722e2)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x114e2226a)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xe95cb252)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x15069928c)) (leaf 0x1fe3ec778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb1d5c2b6)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x10a60d418)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xde5b524c)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1408d0)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xc9d8c240)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x121e3c272)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf45e13c0)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfa1d43683d) (leaf 0x1696cb29a)) (leaf 0x2a04c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 10 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 45 6 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 13 2 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 62 [58, 54, 30] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x63e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x104e02262)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd9dac356)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13e8cc)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xc2d7e23c)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11b62f26e)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xefdd8256)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x15b6af55c)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xb7567236)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x134838)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe3dc024e)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x145683286)) (leaf 0x2023f47a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd0d9a244)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x128649490)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf8dea25a)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1528f4)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(finish h)⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 24 2 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 11 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 5 3 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 30 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 18 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 48 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 2 1 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 42 5 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x363462689851306254c4aa8941128624d448f8dc9117e234447088f1120223e447d80d909461eda6e4c943128226144c188b71172036c25287b69b8f36fc6e389809b7f25cc6c789749b8f371c6e08dc512de25c44ad895d1b7e240c4918c4912a6370e4a088111285312662489389b7f25744ad88f9101223ea6e2cdc11b8a24226e0cdc1189a23ca6e0cdc11b1a238a6e0cdbd1b82234a6e3cdb91b8d36f66dc8dbd118136e66dc8d8b115936e66dc8dbb1b6a225c44c888f1122220443688670fce21a26e3cdc71b7a37046e28c4d1b1a2564624893912ae250c4a088c111a6238c47989091246240c48288f911f623c447088d1117e22dc45c80dd09521eda624cdc51b72362c6de8dc11b1a313466c8c491b6e241c44b8921115a24ec460891d11a6240c47188f29b8b371462688f49b8b37146c688e49b8b37046e288d49b8336f46e088c49b7b36f46c588ae9b7b36e46de889c9b7336ec6dc88829b7721ec6c4887c9b6f36dc4944dc79b8e31346c68dc51b82362c6de893d127e24a466c89211892241c47a88e511aa2314457889b1b6f223c3f88890989324a447c880711f53366494890f101624426e3cdc71b8237146268d8d1b1636e44928927121e244466c88af118a235447288f5120e242447c88f311c6234c46088ad1892220c44b80b1111d312643d8c4910f933666de8db911362274448888319b221f26e3cdc7189a36346e28dc11b1636f46dc8db51216243447c88f511ca235446188c5116e22bc44d889d111e221400e886710d937066c58dc11161362e4528d8b114d371e6268dc711ed31364748d9511d5371e6c68dc711cd363646c8d8d11b5371e6e28dc711ad37166e28dc1118e232445b88b1114a31344534dc79b8e37144654dc79b8e36dc45a4dc79b8e36ec4514dc79b8e36fc4464dc79b8e370c43c4dc7987a30ec4324dc59b6e37044594db79b7636dc4504dbb9b7e36ec4454dbf9b8636fc43b4dc3987630e44314dc19b6e36f444f4db79b7636dc4444dbb9b7e36ec43a4dbf987230dc4304dbd9b6e36e44434db79b7636dc4394dbb986e30d442f4db99b6e36d44384db7986a30cc42e4db5986630c442d4db19b622fea6d9cbf91b631f245fb4da59b4a2b926d7cda515c536b66d28ae09b57369456f4da99b4a2b726d3cadb1b4b1efc56c4da3801220d40054da1801220cc0054d9f801220c40054d9d800a20bc0034d9b800a20b40034d99800a20ac0034d97801220540054d95800a20140034d9380021ffc0014d9180021ff40014d8f80021fec0014d8d80021fe40014d8b80021fcc0014d8980021fb40014d878f961f043ee4d858f921efc3ed4d838f821f2c3ec4d818f7e1f243eb4d7f8df2002a6bec6f7001535ee37a800a9af31bcc0054d778de2002a6bac6ef001535ce376800a9ae31bac0054d6f8dd2002a6b6c6d7001535ae36a800a9ad31b4c0054d678da2002a6b2c6cf0015358e366800a9ac31b2c0054d5f8d92002a6aec6c70015356e361800a9ab31b040054d578d7e002a6aac6bd0015354e35d800a9aa3002c35c80089a9f002c35b80089a9b002c35a80089a97002c35980089a93002c35880089a8f002c35780089a8b1a440034d438d1e001a6a0c68d000d34fe34580069a7b1a240034d3b8d0e001a69cc685000d34de33f80069a6b19f40034d338cf6001a698c679000d34be33b80069a5b19d40034d2b8ce6001a694c66f000d349e33680069a4b001c33580049a47001c33480049a43001c33380049a3f001c33280049a3b001c33180049a37001c33080049a3319440014d178c9e000a68ac64d0005344e2a980029a2315440014d0f8a9e000a686c4d90015342e26b800a9a1313540054d0789a6002a682c4d10015340e267800a9a0313340054cff897e000a67ec4bd000533ee22c800699f3115c0034cf788aa001a67ac453000d33ce228800699e3113c0034cef889a000a676c44b000533ae224800299d3000c223800099cf000c222800099cb000c221800099c710a40014ce1884e000a66fc42500053376207800299b710340014cd98816000a66bc367001133561b2800899a70d8c0044cd186c20022667c35f001133361ae800899970d2c0044cc986920022663c347001133161a2800899870d0c0044cc18682002265fc33d001132f619d800899770ce40044cb9866e002265bc335001132d60048333001532ce0048331001532c616b8004995f0b540024cad85a60012655c2d1000932a61678004994f0b340024ca585960012651c2a7000932861528004993f0a8c0024c9d8542001264dc29f0009326614e8004992f0a640024c95852e0012649c295000932461498004991f0a440024c8d800a0a3c0034c8b800a0a340034c89800a0a2c0034c87800a0a240034c85800a0a1c0034c83800a0a140034c8184ea000263fc273000131f6138800098f709bc0004c7982d6000263bc169000131d6087800898e704340044c7182160022637c109001131b607b800098d703d40004c6981e60002633c0f100013196077800098c701d40024c6180e6001262fc07100093176037800498b701b40024c5980d6001262bc06900093156033800498a701940024c5180c60012627c04f0001313602680009897012c0004c49805e0002623c02d000131160158000988700a40004c41804e) (q (ReplayFast.packedGroup 6 0x36041c082bf07693bb677687ba9ecf01e47b2c08b1b013d8e3da80411d2e007c01183870fbe36027b0cf6107961f427b0c7610eda1f3c1e387bc9ebb3d743e74f5f8f9e1d6c7aec6fd0f2d3afe11882390f861f143728ebe9eb7099c3e24e439c8607427acc7d10b8e1da43d54f559eaa1f946f64f57873e1f327aac7b518a6317c0104f5381d61eda7a8c7c51e9e0b641348cab064d3cc642587c51e9e1ed41728f309e9f197c13d87c29e9b1ed46298c5f007e37b27a5c7bb1e7a15bc0c487bc9e930c1c71a4f479e1a3bd471d4f45860e0c9479f8f438cb61f127a0c0bb0fc602f279fc27f06493cf60d887ba9e770ed441b83b29e731b9c79bc3b30f993cd60e787bc9e671c343e34e779cee1f3a798c7c5046a0992797c7b9023e048c3da8f2d882a148a795c1f305de0f9a794c3850f993c9e3e282791e4b08a41324f238f8a099c414826a9e431f4410583971c693c7e07187b69e3b021403b8d809e371eec2b185d70b4d3c6673880b89e2f082c0fe820d0fa21ef43af87aa9e2b1f443af85c70f5e1eaa789c24f0f853c463db84b7107e12ea787c37307d13c3638f87191b0d3c2e1c183850b1d3c260d787ba9e0f1cac3968d869e0b124424b87d49cb713dc72d4f03885a10cc3ea4f018f9e07b41c183ea9dff375404485989dfb1f3c0fb838307d93bee3da84390bee101a77cc1dd1def080c1114ef58e461c746c34ef3903a0faa778c11b09da1ee2777c21104063af4776c5630f793bae237858e9cbb1eec72e85a69dd311bc27485989dcf06b43dd4ee58f7213f42ab852a9dc70fbc3e74e8b8d3e3a2a76dcedb16fd3b6676c8bcc9dc33b6c5c04edf9db62e0a76eced9179d3b6e5bd8d9b16f93b665e48da117953b5e3e783c503ba0faa742c5311d093b163dd820b1d893b563e782db07d632b41944ed386060b6c1944ed184161eec105820304221ef4767c5630b493a7e74f8b929d9b3a7c5ca4ecb9d3e2e5a764cba306222e92763c5c30b8e17243dd87d11d8b0e5c0d64ec385ce0a6a760cd9f067d3afe3e386570e1a157439e4ebd8b761ef275dc46308ea360a75cc1b50f753ade35286a30f9e0bec3e24eb59b320e0414d4eb384a61f0a758c49b01ae1ef2757c3e70f9d3ab624f84a11b053aae15e82b11b013aa616187c29d4f0ae41568d809d4b0fac3e74ea38a0e04cc3dd4ea1828e0dac0b34e9f971e36745c84e9d8f72105474dc4e10a593a663e3855d0db61cf271cc53b1c713a5e1a8833e9d2b05d40ef81989d270d5c37387b89d231f1c28e84eb09be3a3e39f873d1ac635bc6c34e8d8f6a022408f801e9d171c5c3c74e898d2e1a6c6c14e878f521f42742c52f1b0d3a0e2b187bd040637aa740c5630b2d39fe6ea846b08ce39f60718e7b80ae1ed273cc5630b2d32563e78c951cef0e041f34e7598a239ac64a83229cdb367c3848e6c9a831f443d28d410f55331e6638d849ce70a0c3e387070e7939c601f841b0f6939be2af87c69cdb181c3624e6b864a0c8c6508ca51b0139a639f87c69ccf180c3224e65820a398e1948e6190520c92678ccf11b0534c66988d829cbf360c2b384770b4939767198e5b8a0a361a72cc47d0b49395e20f85229cab0c8c729c2ef05d61edc21e87c49ca300ec727c089017139361c1838f1c971e5c3e74e4989ce13746c34e4787821db43e84e45827e390e0a38d849c831ef43b284a10b7538fe6ea80830b2538f602f87c49c7710143e84e398a7e050c6c38da11b0938de15b82ab1b0138d620187d09c671eec27b85650b4d38c6274846b0b1d38be12a87c29c5b30bc61f4d939b262d6a715cd9316b138a66c98b569c4f364c5aa4c49989228aa712cc491451388e6248a269c4331245124e1f9892288a70ecc491441371e6e389b89b9337244d24e1b9b92268a70ccdc91341385e6e4899e9c2b37244ce4dbf9b7e25fa709cdbf12f938466df897a9c1f36fc4bc4e0d9b7e25da6e2cdc512d9382e6e2896a9b8337044a84e099b82253a6decdbd1235381e6de89189baf375c47f4e059bae23f2626cc4d11dd380e62688ec9b1b363446f4e019b1a23726dccdb9119d37466e888bc9bff374445d4d8b9b1622aa6fecd8b115136ee6dd88809bf736ec43f4db59b6a21ba6fccdb510d937de61888589beb1f2c2ba4df38f920f326f8c7c9074537be3df82609bdb00943da4deb8f7a0efc09f818d03a137a60d987ba9bcf138c2c74de58416080c3dd87bd0ac61652687cd131a1e1f1c3a287070dfa378e27a84ff1b0d37860f5822299330c8c64c83269bbf029404182b30179377627d850d1b0d376e3e1822904f2093a6ecc75f0f25364e5a88d9316a5312650e8d91143d37166e089551b8a31226e9c0a701521eec6c0847f1b32360a6e0cdbd1b82374a6e2cdc11b8a248a6decdd71b7a24026e0cdbd1b8224126ebc8f911f6375604387b708e602343da4dd3923e24d449b8cd9123136f66de8c4d11e136f66de8d8d11c136f66dc8dbd11a136e66e88db9117d374645b88b91b9701843db843b00ba1ed26e3cdc91b8e269a6e4c9991b2e266a6e3cdc71b8a37044ca89831b9e372449c89211246243c48180af11f137266df8dc71b7236f46c68dc1189a26546e7899712fe37344b589531b9222fc4688dcb11c223c44824dcf930a260c40789289b9b26144c1895b102625726e5cdb91b7a) (ReplayFast.packedGroup 6 0x3c2c83850eb9ce210647c187b4a1d3026c0528d80a1cf366433850e583fa082c3de90e38ebe1f42870cca519563e9a86fc1fd04161ef46ec87d0a1bb1c9439387d4a1b71b9439e50d98f9a435e1cb9078a0b7359c82d4f578f72396c295508da11a3d5a86ac4671bcd434e29887050a993d2e2b18f4a9b7736ec44a5029a05228ba868d0291461433e8148a32a19b29fc54150cb94fe2a12864ca7f1501431e5538aaaa18b2a9c55650c3954e2aa2813d027157543068138abca17f409c55c5025a04a2dd2811d023173940868108bc4a03f407c5ea501da03a2f727f9cff318013ffe7ff8c08a033406460c50bda05228d285dd029146d42e653f8a86a16f29fc54450b594fe2a2a859caa7155d42c65538ab0a15f2a9c55950ada04e2afa855d027158142a68128b76a14f40945bc50a5a0462e7a851d023174142868108bc6a13f407c5eb509da03a2f7a84dd029147142668138ac2a12f406460d4dc99b9226da84acff31805424e7ff8c0a9b8f371c4e84e579cae1ee2848cca3193602f2847c5610be542361cc87cc9d3700f40248e9b0f69422e1bc837b1b094226388870d1c7a059a843cf95039d42163e390838cbe415a840ce9320e141fe39e816f0abe1ee283ecdd508de02e401d87b4a0f713a43da5079876a1f32749ce930f8d41de20c84230f6a41d604080b898d713a482a87b502a23d040408c6b017203b46208c4f0fa541ce3dc85251a02148a838c3b10f99382e3878e0b0e7941be141827920b21cf2836c55d0a4541ae39e87c6a0d310543da5067883a10443ea50659b96015c25a88410965417634f905ca0c7372c02f84b0a0c3359c6c3505f811e360282ec70d0f31416e6838d86a0b31c343e25057820a0c8a82ac4e909c613b43da805702cd414e72d852ca0a31d242c7504f89323af2826cf0d2066412e2b28598a0930a0c3a388451f79411e2b28592a08b1cf43708f0ca0871f441df87bca08333cc67a8ebca07f03ec04180b8a07b3cb43dc503b8ac616626dfc07b1b7d316e62d8d80a073124c24c8d829cdb13bc7365037822a059c6398022a06b1f1402d8f26a06713ac26f8f0ca063047c3da502f88121ed2816c20d0bbe1eea815c7cd06aa0ec2705c55b0f8d37163e282e11f4e37e612b825b0fa536d61de84029b9f1ed400f87df004536fe08981830331362e0688d809ba30b0c05c4dcd9cb6169a6dbcdb71261371e6e38dc99b9237346de8dd7189a36346dc8dd11b1636ec44a888f1b7e26444c18e07016a243a6e6cdcd1b8236fc4c88dcf126137366df89931c2626446e689669b6f36dc66c8e07126536de6db8dbb112a362c6e88db91b1a31346eb8cd9122936ee6dd8db51bee215c42a8df910ce1f844344dbf9b7e371470489431282382c4ad881112b940a60b98a2ca04f409c3de8ab7040a2ad2813d0270fa22adc2ee8ab4a04f2adc1088ab4a04b2dc46cc8b72a047408c3db8b9b05e22e62811cb9b1d6e2e62810cbc11b3e2f0a80fcbd30f8e3a4c5e8501d97b2368c5ed5019a0321ef480e87cf182e391c60a501d982a305c80c901b8ece1ef280ccc171ec230527f9cbfd1fe61f3c3a68bfe9fff30146038fff1eaf3d5c3e84fff9ffe1f3266ec2ef05e23ec2670cce119ba1f52802cf292009324620c84e90a4532663db80e501c6200c19183271932324480bccaf1b01405657385f915d1404e009800d0fa5404604f80a10fa5403e2718522a01b047c0b3500b80f2022c7d050098f76328464f81aaa00f16943dd50058f160f9a7fac7bd0b863fd2801cd9d1b0540062b481890f753ffe6028399180d3ff625284a71f5d3fee6ea85989ff3309c6144ff79dde1eea7fac5631d793fce5fe8f2917fd3fc62b18f929fdf07443de4fd981063f6273ec5950b2e375441d8e7c9e8709fc7a14fbb82e63eec7d94fed9f6621143a34feb86de36127f4c9bb0a0e26f27f3c5030fa93f963e38e931f993f8e3f480e49fc31f1432488470c8d3f7e16e82e91b013f761848fc09fb71f5428184110a593f6602280b89faf101c3da4fd58fa23d5c7e54fd385821f32717c2510fca38ba749ce930f993f466c58dd09f9f1f3416283b49f9b1d143e34fb58f6e015c7da4fcb8f561f427e4c2c106453f1e20a84069f8b2b9c3048ae89f872be457d823f048a1f4a7bbcf770f8d3efe7df82db05ce3e846c08fc185520c927dfc32706460ad47d04fbd9f663eee14187c71eee1f0a7dcc47708f6360a7dbc0591f6b024478f4fb38e821f1a7d8c7930f9d3ebe32487c49f0b1e9c3e84d3f9a7e3e127d6c7cf05b60f9a7d5c38f07063ea63ca87ce9f4f1f1413487eb04d93e962e385cf0f7a05d43dd4fa3812e01fc7d0c303060e36027cfc5a70f753bae2748eea9f3b04147cdcf831d4e3e667b280a501753e5e07f82ef01cd3e5606380cd1b013e4e3dd85c30b4d31863de81cd18c207427c8c12f025636127c7c3e90f9d3d967a080b910023d927c6c39707653e2e0ba81890b313e2631186290fa934fe10a85c90f7934e63e28d391a7e192a7c3c4c905de3c7a7c2c5d10f753e0e04d807901813e0634086831b053dfe3d9870f0f1d3df616c830306593dee0698eb11b013d5e7ab87590f753de613287c49eef1d1442487409eeb0b143e64f73826a36127b8c4bb0f6d3dbe26487b71edb015c7b5c2ef01c53da63e680a50136))) (q (q (ReplayFast.packedGroup 6 0x36ec6de51819b764602813cdbb204d38066dd8e00a15b36ec8564ee19b763b82765cdbb1d95408e6dd9022a14b36ec852501f9b76407a84fcdbb213d40766dd901ca13b36ec84e4e179b76385a7f9cdbb1fe542566dd90949fa336ec7e84fff9b763ffa6dbcdbb1b6d460e6dd91829c0f36ec703518f8ee215e28c6c319062d462e1be835aa3130df4131518787520e9a8c2c3cf060137063b785769b7b36f46e051819b7a252a8c1cdbd2305381e7039180a2ff381c8bf4fd19fa2251a7ffcfff128d36e66dc8946a3073f444a651819ffe25328bfcdb9129936de6dc8db69c3b38746115097a12e3082626ce1d184136c65f78db0a14342845f350d1a1a22f9a853d0a71899433e8678c4ca2fb429c5d6517ba19e2eb26c9cb3b1b2542f659d90bca0372ce485e4df7961e2c8a6fecb0d164542be5878b249b4b369457b50c1a1822bda85ad0b5215d3b7e76f90aea15742d48554dff9dbe42aa6c6ca4b14c1383e5258a629893280c62450a39406428a6e3cdc713d5384e6e389e89c1338247094dc19b82383a7e8cfd1125936e66dc892c9fff36e47ff4e03984a30a26fdc8671bf5375e4348dfaa12721a48495021a0422f92854d0a91bad31368548bae9c0b42a45d45025a04a2e9a6ebd025175536e66dc89149b7b36e46de4fd19b723f4284bcc13212d38766089096a033303c80c4db197ea36c26d9cbf31b6542865dd90a0a1a32ee485050a796d2429a867cb67214d364e5a78d92a17b2d346c94e2b969638aa85dcb491c5538a65a38e28a1372d147144e279686389a861cb411c4d409e8138afe9c03380457750279c022baa6d2cad71b49430656a8da49b5f2b4c6d74da995a236ba6d6cacf1b5936ae5668daaa15b42b46d44da7959236a2700ce011b4d42b67008acaa15f2a9485750ab954642ba858caa12161426654f90b0a1672a748594edb953642ca862ca992189431e54b90c49dc33b8486350bf9526431a700ce01217d3b867008a94a16b29f485a4edf94f642d285bca79216d3a7e53b90b6a17329d485c4ecd94e642e2865ca712195433653790ca9d973b2c86650c994d64332700ce0121913b2e5368e019c02293a811ca531c03380451f50a59c02290a624ca191891428e50d8c489c4b285c7124ed9942a3892711ca131c453b765088e229c43283c7104e1f941a388280fd01f1c3d40a65048e1e9c033804814501f9416380670089f0a13f27d4700ce0113ad40764ed8e019c0226fa84ec9c31c0338044d64e179c0226c270dc98f1c3538664c68e189fe73fcc70b4e159312385a700ce011c293fce700898a9c2725a47094e0f92ce384a708c9651c21425684a8e0e9c1b25847074e019c02383284ac9631c0338044a24db79c0225226decdbd1b6d381e7038db69c0338044954fff925e380670089129fa3380448b4dbb9b763f42716cc2d1c5937ee42a8dfaa127215c6fd4db19b62424a6d9cdb31ffd36c66d890949b6736cc7f950a1a1424272810d02120394286850909ea043408480f50a1a1423b72810d0211db142865df90a0a0432ef481050a7a14e428a854d0a9214940968129022a14f429c76550a9a1523b32812d0251d3d429e8538b8ca15342a45c55025a04a2e22853d0a71dbd42a68548ee0a04b409476d50a796de429a854cb6d215140965b590249b4f2b1c6d350afa15e4262858d0b1215542ce85990aca18b431486050c7a18e409a85fd0bf1522430a864ca6921913126624909a9c4b389485d4e239c4642f2710ce21219d387e70f90d0a05340a45038e1c9c2b261c70a4e0d92be38326dccdb91bad38067008e049b7336e46264e019c02380a6dccdb91b19380670088cd1bfe224c6fe4dfb9bf637dc4354f619ec2406a8bcc41f084645de6ea80b8a2eb3ca43e75173985630b47164f639b3e3d8a86fd0df0f9d3a6e0228e9aa0ff41fc3e34e0b9c161f1a75fcebf0f8d3dbe2658f6e9f0f132c7c34f979f2e1eda747ce8f0f8d3a0e0f88e829d23147c74850eb883e43aa83ec46720f941de20f90769e573cac3e74f2f82323cba74bcd9f1d2d3b0e6cc8ec2a2e3372c21f516f9d260d62670cd1119c145b61d887cc9e773cec3e6516b9b1200c28b4c1d30f79459e0e687bca2cb365c088516383561eea8b0c3ff0fa1457e2df87bc9b2336442aa515d8e8e1f1a6c7cd8f0981456e2db87bca2b316e43de515784a21f0a8aac3b10f99454e3d287d0a2a31e8c3e8514f896e1eda8a6c0230f69452e01087b4a293168c3dd51478b7a1ef28a2c5a90f75450e2d387baa28312cc3db513f8f1e1f3a6f8d08d1be144f66ce8692a277191c3e251399b461bea89bcd9709b544d66ca845a9ba702746e951339b421b62898c61d0f8544be20087d0a25b072c3de512b8c961f12894cd9f0d89449e3c887cea24b14ac3dc512387721f32890c3b70f99447e1f687cea23b14943dc511b8a5a1ee288cc5230f71445e29387b8a22b12d43db511389621eda888c4b90f6d443e07287b6a21b14a43dc510b81ce1eda884c0e90f6d441e13487c4a20b366414d5103803e1ed2880c7430f8d43fe30d87c2a1fb18643e1505b9af2416a87dc7c704fe09e439e86df0f8538e60a68e38a1f305ec2b987baa1ef1ef46838d090b7943d63dc852d1d3a106c05c50f38c8a1f12878c08921df00f405c4e479ec2391c3de50ed8f9a) (ReplayFast.packedGroup 6 0x204407652639ea61fdc885526189c213bc6c38f0d0db63f3292fc7b9223644643708e5aa22f446c4229116a4bb3c347e6525b85921f0a92cc0b92106491c3e15257883239c43e19255859202e2929c2e105ea3602928c7630eb647fa903d0e5041a481a927d0f720c1493627584df1b0d492e3dc86fd0e0e361c26f8f56a3eb010c8fa52498cae48d2923c7b91ce200f483d9118a48b43a40605137a1d202f2685cd071a1644da921c5091b0d4906487847d122148be52a922ea47f365c845523d8f7643a479e83a11b0148b624e922ca4771d7c7d4523985b2360291bceb70d421edc91ac2ed0f8948ce79987c4a46337746d19156a45f43348638daaa45b3dec24a922b9b36360a914c0451d5602e2913c7cf0ebe392a912ce492249488e38187151b0d488681687d0a00711fc8018d80a4231444908520da41a1f3a90fcb2904ba2c9a90ec5ff21f944de8ad913709f23c1290dce3902cd48666e5805f2281485e23084711b05483e3e28df9241e207c7ad52159e9e3de2679cc9f1e79393e3dc91f1223a1ed47388e4e9a87350c679521397462e9418283091b0148462878d86a41f1f148838f79044a37e2906c75f1f51480690087cea41705ec0ba915aa4131064886520782f605d475e5205a1ba17647e54df98142027c6fc90e8a4072fac8458be8a40343947d451ff8fa247f610187bca3f7020483d858ea3f302f43f780c0a3ef127424a8d82a3eb00dc3e951f39c7e020483d51f18f72449441c911ca3df1ed401e822900b63a328f6c7bd02fa47ae09f8feea3d31bf43838e5a99eb452467a9142a3cf36c462651e595ce08ac57451e393de05244f651e18452016c88151df8422088a8eec56509be165a8edc0890f693f9e27e8fe69f2713f42818f049b731eec3de8db90ac6416c7c9515d8f8e35e429e915d0ca61f528ecc7b71f2a442a73fce7f08ce1eda8ebc2271d81475629f853b1b0d474e11291049c5f38bc3e14fe3a23241cc7f151618fa208448b051d198a2328c6c051cf88ce11ac73d87b6a39b223c02388909c7b28ec8008a3c9a732ca459391b50c4a1f528d5cbeb1dea2fa27c8c9bd026226ea84ec0ad015636028ddcf4320d5455e7518f7299971ee409a8cc51996447421091569e4b1f1402d8f249edf250c0678940a36b2ca43168b2699332bec1218af89e4b3c943e24f879e1a3f52681cd051a06451a7f1cd591e1934c66a9906aa36346c47e64cf399e634c28b1ce5b2239471e26487b705de132c8e383d30f9a458c3da8fe300ae32c47c38c531c2e38dc1948c9f20f1458e3e391c706ea1f341e9916309921edc2358c99236a3dbc8b6835523761f0a8e4c74f1e19326623587c719323d0c8e383750f9a0f4c8b184c90f6e0bbc2658e471f0e443c6298cb11c6e0ca47b791c90b3242742f685e51f223a4c1aa9079211a0fcc7438cb706e646ac3e184170f8a17dc81790fd1a7233ec7c04f919c6e45b284ec32922aa3a4c83590790f620fcc3e84f6f89921edc17784cb0f72157420a91191d2646a43e887b11edd32663e6916309921edc17784cb0646326402b87b508d646d28d3c2ab234d46ae65882ef1c8e385c03e8093235642743e88f911d0d472e8468f08a35f3d0c8d74f6f8f9a1f1c8e287c305823f247a1906b1d2645b28e3d1c70ac21f1a8dac4c90f6e0bbc26582c10f86105c8db8f87221e32c46298e36a38f1f1c3e6916309921edc17784cb1cfe3c2c75787b3238e1ed47f18057236a3dbc049807d196232643c48d811c6e3d0c1948c9f22463a4c83551c789921edc17787cd0996458c73f87c71e163abc3d991c723961f0c20b91b7221e32c47c38c531c6e0ca471e91c90b1e1e248358e9322d9472604a91c920f1472e78582c12055472664f8d80a38f1ee48e284150f8644641608e9322d947163dc86e51cad470e3e886ff0e12361c7868e691aba3f2a8e0c39b1e6d46fe37f8d86a37b2e8c8048ba49e0f2fac7838be8a377105c8dbcdcb00be015c8db51b99b0e15ac2979146a36f3f5c2fb87c4a36b1edc73f8fb50b1d40263549008a3672fac3948be8a363212c73451af9d2641aa8d6cfc90f8546ae6c08e3706120ca28b1c4c922c61edc27487b501023dba8d4c32907e6448a8d3c329193e448a8d2c22d2209468e1948823064d3e5e32b87c49fc713243db82ef09963f8c7cb51a18f623c347d9516382de1ee26dcc7bd1c8e410c6dc4c9b845e3602804c6a71b053e468c990430b8e1eec3de8f9103fa071c8048329193632748b1519f995a36028cec30d06261f4a8cdcb290c4e2c9a8becb0b160e406c58f8b1b166a2cc485d909b16ca2d8c8be8e05176a434271ece3d0f6d46661ce8f36a087170c2e79042a32f3c343e84e3d9e86195c71e8c98a32b372c2a48166a3270eec1e191918fa2171c3de4db98ac6451a7f9d08d20f1385e03e80931b0140761ce9078a13b3e8471b8328a13f10d43ea501f962a2cba852cb151655408e5768afc9b4f2bb45814ee19dc2369a85fd0bf1b4d432e52890caa19329448645029a0522902765c9d913e542b64ec89f89c0326bc4e04e15935e271a84ad0951c2938367068e14a04f409c70090ad1dc33b847659023214a407c84f909d203939f673e87b6a13b427470b90951fe53e5e2648f96a12b36dc84a4f7f9efe1f3a6ddcdbb1b7145fe6dd917e9b7b)) (q (ReplayFast.packedGroup 6 0x487c93d90df8132360287bd0e503fa43da633ce7501753c663dc87cd0f9e1f1c7378f1918ce1b9483f865f058a4a34192822321be1eec72187d107f644fc3a690789c871f3c9468f770f8e1ee438c9033227e1d2493b4c679e321ee473787cd0f8e319c3db87cf0f860b241118f1721be1eec89f8fb10e9a1d249288c6b20f2396c7ab8fcd211a3c6c81991fea4730b9491c4f178d3e3c5c3e251d78f7a475c0ba8e429ea3051c7f7529584623a5a8ebc37123ad3c663dc8e6f0f9a1f1c3e78f330e0e1c4437e87c51e321b9494a91e924ee492c8f8911d0f6a39c402d8e910e66185c89982c50eaa3d4479f87d1060e3d92748c7c71cd23a4481987d1251e088c8fecf1b23f94a563e792950f9a1f1c3dc8f190dca1bf43838e6f0f764a3c3e882c5044607f4872820d20a61ef43c39237210639a48198f0d249e4a6e2b5910d22f2164294ccafb10422be294bcae704762ba294ac7cd0f8e1ee478c86e50f9e39bc94a91e9058a393a94ac7cf0f9a1f1c3dc8f190dca39bc3dd928f0fa24a548198e690cbe0b14111928d20a54a563e687bb251e1f3c3e387b91e321b9437e87071cde0b1411191db03fa43941069053221a48dc9279293a10639a2948c8290651476e738841923b602e2947c20b044535060fe82229e333c641115285a50a1ee28a9c4df0b313fce4a1849b12813f765228a54a05b26f491889ba9e331f343e182c90f9e3ccc3dc8e6f0f8e3c646ea902d0406082c3de87bb23d23f746f28f1b0e9a3fca7eec7bb05921f143e387cf23de065c7ee521993de38e44f6502d8f9e319c3db87cd1e661f143e182c91e2e3c646ea87c70dfa1c44383870f0f7239bc3e8902d20a61eec90c904d22a63f743da8f4100b63504635ce9320e135063dd87b90f8e47a43e88711249639a43aa8f51229235049354fdd8f7247a48f88e9322a9454e6ea87d10f9e1f0c1648f170e9a325c91d8eeb0b1e16548ee87b509da15a43f1822922a609e41a88f12a4331f3c3dc87cd0f8e39bc3e182c91e661f1478b90530f7647a478c819722aa3a4c72751538f7a1f443e38d871e1a36843aa827922a63a840a89219225a3f747bd4ea182ce3a8409f8d84a0a71f4481687cf0dfa1c1c3dc90e503fa48043a690530e5e40cc6354f1784f24a32635cc6b20f1414e87287d1205a3f5483c4f198f9a1f0c16487c70f9e1bf438387b91cde02e4738803d0f6a3c6410587bb0f7213a48294f198f861f3416480b9007a1ed43dc8e71017a1f1c3e786fd0e0e39bc3e8902d09d23c6482987bb03fa069479c910d21ef493c87b8f171ad6361a946d2370645475e1a883890242475a945c90f014e24427f6cfed0f8d4a265948827164d39b63708e6ca50f1f446c38f0d0eaa3f2a633c16f18cd46be38c8fd4a5072b9c2ff8ae8a4ff1b7c2fe91289bb337643e7527b96522c9c12f82590fa549ce1a78d84a4ab011492a51b9a3721ef2829d0530f71319e3e682c518ce49cc93d80fb0f8e1ee43e7927f0e9a1d249418dd501021ed427491af04461ee487292510f764a167ab85990aca42028d7d27b0f9e3ec491b91af0f8d4a0e3e7927f0e921d34633927b01f61ee405c8e7125063ec4111915521ca494474991630f754a0e3e39237235f415c8d79154a4ff319c939927b01f61ee43e7913f1c9648dc93f5281873a3cf293fc7c70446415c87292511e861eec83591dd21031b6c3708d8698ef26f46ee89ba98cf1f3493d87cf18ce1d343ba8c77058a01dc04280fb1e661f141768223065241e47d08c9f211a1f4478e902d060a3a1a635c7b9034a3f5405d924f1ce2443263bc2c50e9a03ec79987c50f8e1c443dc80b91ce20bb4111832920ae455463b817104ee3a4c635911898cf1f341628c66a4e3358c78d4c678f9e03ec79987c50f8e1bf4383927b0f72319c042808100ee1ed427482ed04460ca482b8fa104f209fc3e887c3205a41dc3729277221a39a43dd81fd21ca493a933cafb04822be2633c7cf01f63ccc3e2805f0f8e1bf438887070f7202f405c8e7118820bb407682230652415c633926718ee05c413c827f04ee1dec3e18c6b0fa61b9493b910d019639a43dd820d249d499e3e787c70dfa1c1c3dc92670f7649c48f484df2102447293dce6f0f713c663dc90e524a21eec93b8e5b0f86446c1648f18a4d3372c91b9268a4e749cc07d87cd04460b1493d87b901f61f3c93f84eb09d2137c2c592791c961ed491b925121e2361c3e190850dba41aa93fc7b9010603ec05c8e7124f61f3c88c8e9324fe1d34838527fa4f61ee404180fb017239c488c8e93017a1f3c79b81a50f8e1eec92f92511c9549f68ec87bca4f739bc3dc52798b1644fa93bc7b91eae396c93ac83d223549ce3e682c524e5499e3e790e51f5149ce3e680fb24e6088a840c6db1b0d49ce3dc808301f602e473887cf24e61d342c58e6f21024462939c0fb010602f463480b918821ee473887cf1e661f141bb805f1cde31dc0b887c70e0e1bf4939877b246e499c076832920ae1f4413c827f04ee40b43e18c6b0fa61b94065910d249e39a2939c7cf0dfa1c1c3dc927109d2137c7d491ef1b0e43943e186dd0f7647a488e52718f9e1bf4900925f0f7548ee91d87cea4df37643e7526d96022c5a935c47d1ba549a62578f1ea4cf48dc041805f01da0ca462c8fa107f60e2c7e752659e3e) (ReplayFast.packedGroup 6 0x1eea829c2f105de44fa91ac65f0cae48d419152bd8ac63ba2883c38f0f9939c673880470f71475e3e3870f24b93ca679487791c8e3a9272cce590f7536e6738803b22393c561ba8fcca11f119c2ca4cc78f6e40e48a752c1a5821f3a8fac75f25a131a663491f4a43b1f0c20c921c99a333446634e9188de13a42cd52c5846617e43e152d3965218ac59350f58bea439a704d0c31c4e429696a90a4a59f1f3481582bb259d370e34c8dc78eca3ec287cc18121f21ef2709cdc91c2627544e98dc7137620644de4dbda50636f44ae895b1b86382296acb3d25122cfa8c1cb85058e2e1a934c7c717c64adc5f04dc99b9247364d48ef113554a0e44892830f8647343dc8423111d4a0e4488049111d371e4e68dc69c13460470451e5a3ca4a0c3e14f4f8f72105427291189bbf1f1c95b8ddf03d61f347a787c702de1ee493486e50f861f3438687c505824ad2934c7c7256e377c0f587cd24d23d3e3e782fd25830e0c75752698f9a05bc3dc817324d21f1c6ef870d0e0e1bf491b87c520624b048398d871ace39a47a782c5064548668f192190f7931967868e68a4d305bc3e392b71bbe07ac934878d05fa3abc1c187cca4d31ee43e38ddf03d61f3c0b681710f9a020c91b870d0f8a017c78f84ad01da49a416280bd01724a341948c6518b239c46208277195e32843e98d81189e0e2c8829089046e08d47788fd6a57710647eb4ddf8f8e4adc0f5816f0f72377c95d92d10e1a1f148c18e930dca45543e682c10f854aee6ef8d7102de1ee40b992bb0f761f1c95b81eb25aa1f1492c91e923061b9484087cd0f861ee404191ef0592138487a518382de1ee495d87bb0f8e07ac95b8ddf24b247a40b991830f9a020c969911c9bbf05bc3dc87c71bbe4b1474986e522aa1f3416487c2a58b377c0b787b902e64aec3dd87c7256e07ac3e692c523061f3c88f92c90f8a1bfc42587091cb6449488e8e91238e410c84752c58f721eec95b8083258a066478a87cf223e4b243e286ff10961c248d88f571cb6137c82a911d1d223a3c0e28db89e2b1ee48f482c51c9d4b163dc8ef1023e4b1488c4ddf9f561f3296acf330f9e0e0c3e652bb8f8e4adc0f592bb25aa1c3c38992590f894b5695d8d710f8e4adc0f5816f0f724b54968870d1ec243943e282230f9a377c749872f0dca420489087c31b2e42341cd83971e2a475a6efc1eb0f8e4aec6b8816f02e64adc96a92d10e0e1c343e290e504461f343dc8ddf20624b047979073223242246c38da11ace39a47a782ed220d49164129120a20f05cc79787c500be441c7bc8cd7248a024427487b4a48b066427481770f6a3afc6c24ddf8f8a017c0f5816f0f7205c40b9816d1bbe020c92292bd057e4b4c05e90792232067c7788198a48b020c3dc925305c20bd40bc924509da066296ac16f0f724aec3e381eb25aa1cbc37287cd0f860e0c3e7870d1ec243943e2822305821b943e187cd1e72414c84683971e294b560b787b902e64aec6b887c7256e07ac3e6838307121f3c38687071ec243943e2822300be4b5481892c11e5e41cc8448d871b4235ac6b38ea10f7a1d7c78a83971c764b2c66881771b094b563e383830f9e1c343e2805f257643943838389071605bc3dc817102e605b46b892b71bbe020c95e92d524a639c40bc809b223a4b2c1d780bca57b1ee495e87c325a644748398d871ace0b1494952c782f24b1a92cc7cf1c8e0be47c74e958dfe41848d852bb81061f1c95b81eb25761c3c38987cf0f8a4b241c187cca5771f1c0b787b925761f3474a8e930dca455416087c29d2b3a543e6816f02e649643e392b719f61ee438687c505f240c47d4858b22313a563e692bb02de1ee43e38e951d261b948aa82c10f853a560f587c725764adc757870d0f8a017c932816f0f72496481886fd0e0e05cc79792c120e6446474a81992112361c27487bd2416481c6b387b51c72088c7348ebf24294aee7d587cca4b3020c3e381eb02de05cc3dc925925aa39c43e68ddf1f564abc88c8ef10332162c0bc92bb1f514b5605c80c1191e029404d90e924a60b8c3e28f330f9d49660f5816f0f7205cc04187c7256e1f347d58eaf0e0e1bf496992af223a41cc6c38d67058a496473452d39ce20b1405c509d921e427448852d18f9e391c88f4e9d9cb63a72967c2af1b014b36573823315d14b2e72d92caa5831ee4892911d23e23bc49605087a10e1ef2960c7b500b24b02965d2311bd1312e78f8c4b22154b263e782f91d5d4b1e04d8f3ca58b495c3da525b8f9a3a4c36e925b22a94b0e05c80c1193a31746c0503180be105481892c0a3071c343e2805f0f7247a488e8f2f2583107c3e184152581381e7038cd923054b063da8091257f108420a87b50452440a95ed20f23f14aee17182f71b014ae63e782ef1d5d4ade1ba87110f9d4ad613c82ed06454ace20f87c299f71f3c1c18f2a99ef33dc67d8ebca5631f3484882b31e6d49163dc91252232396c73892450f754abe372925b18d54ab691086fd21ed48861089220a55708ac3e152a99d264462953c56d0b293c660b78f18a4e70d4c93952a58eea4a1a78cc1051e3149d63dc927522494a8e3db843708de444a950cd271a5a40e294fd08b1c7540de81b87b4a53b1eec2ea90838ac63972829d1ed23ae47061a691c09e7f0d341c98f36a3d71ef40c291ea9c87)))) (q (q (ReplayFast.packedGroup 6 0x30464e8c589d571c4c3e352b7a56e1f1a7c1cf831d55342e01d8e7122313cc695b8f309a033404685515d9ae645726e4cdc913cd481e6e489e49b7b36f49035381921e2444945926b0f7548de91b82fd0f9d332e0978ccaa387212c8e15383882a4e0a74ac7091d2943de91090f6a4c349843e35045a08a1f1a98ec4152639469e8d387cca34346843e35355a6aa1f429b0d3610f6d4d7e9af87b69d4f3a9c3da4dc39b861f3a8edc41f23b5491e0229246a4af105492b4f3f9e7e1f328ddd2b723754226387908899e3023c6785263a4c61eda8cacef1232946c68d887c6a70f1ed42329386a6eb1f3408293749977335488f537ba0023fba6e8c60122514dd69ba815d02b205bc0b9815b02ae374477887c5058a4dec9c78e9319764e043dd9119271a39c430185f50c0218143e18f57206e0d3499653818f7211d46cc8ef121d24e0472b8fc70f854e067a0932f0f6a180c9c24fc788ea36647788fc71e16386c83c8079242f0e746c0538da71a11d474987c5102e485c3e187b90d363bc488c9381248e4cbc87380c31f8e1d443a7811500f24b3a9c6c4751d261f1440b92170f860d343dc8cbb0d36366477890e90f764e0492390e70ea21d3c83c8f571946368c6c08d8518a204547e380b8a42f1ee49ba8d9902ae3bc43e29217023e11d46e8938d020a088c7a0815b02e61f1c32b938f21d21eec81d92750f7a13dc282820327154e3e16d8f8f195a0ca29c6c1731cad485e68e8d1b0f6a10e490b92baa6f74dd4778937aa71746fc3e8904522014dee23a937aa08b214482253898f7a080c1df8fee9f8f1ed421c8fc6a703205c9c05387882a4e12876c65b2201445e88b87b8a7031f0c9ba82c71a4e11d4778817327023a4c87653858f6a10e47eb53838cb64c729c0c105058e4464923848d017206542c7537fa37e4df6880885120d54dee785916ca6f30f0c88f51bf8e1246fa9bbcf0d236137463a584751de2163c23a87c51de2065408c811f0f721ed49b284390c061f0c7eb8415083604146e853759de21f3c9ba84750e96163a9bac7cf0f8a1f1c386869b1a3a346c7788119023e1ee43da8439242e180c7eb90f3082a196c082931c9f8f180c7e353738e1a44fa9a9cb1716324d4c589537185b60b9c874536f9df61f0a86bc7cd058a435a9b6c39726cd4dae162916ca6d31f3c38687ad1f61420e84187baa6cf1d3483c535584264d529b2c7b508de106477d536386aa0b048aa536188de10e48895015a52e40543e2535f8992119c88951d9a3b21eda9aec74d07ae3d84725535ba04a2eda9accf611f5148fe91f8ef4a6574cac6ef535785821f0a64ec0b9193a0302678c2bf0716441269bcd3719e245129aac3971c754d4e5889299204547660f091d8a5f34be47ef8323064e0c0c71b535199ba0c6c7b08e34a69f44c442390fea69b1a547d84d8b8192362a9a5ce8522b2457c3b185711b0d4d2671590a716c64d1e84d8e2925aa2cb27dac7b703ea3ed29a2c11d025244929a1c7bb0b863ee48a24dc78f9e1a546e3534186120c148048d951b013ede7db87b699e73284679533f8f9e488c6c3875b1c954cf63e682c522a94cee3e3906b267349249414c5998b2360299bc2c3064535966b28d691f9534de8a18d3722894cd68c187c6a6671edc78f8f5305ee3e52998cf4306494cbe73880baa59f3a4c3e692cf06a20d347ab932d9b463612995c70f0f8d4ca64a189411fe63dec3de4eb192863ac44a05327976640868108beca64b1ed46eb801921254856487809d1221386670c9214a64739c405c521da1fa4874990c23b0f694c7e54785b315194bde4e289dca62727bc29989ec9def075c77b50a796ca429c7029312a6334c6457d4ea7806a003c8a651e5a62e479475392f6a63b39c420c87c30586319e63380b8a6371c3c3e353198c262be298bc2d906060c9a8f2cd811d4e0b941915297a52e47943da531580fe3602989cbb521a148464de9211137541d601d9074a62313c423785909c7b28ec51e8e3d0ade1ef2987c56b0b2d4c361cd9120a61713f42818f891cb54ab642792aca6131d2c7dc530795f6183c57c53058f76158c8a253039a2a4542980c2c12055455e8ab89ba9f2f0dcc7cb87c6a5ff42347cf52fda0b63f5297dc50722c94bd617490531f2a1d2c97a8fb8a5d34ba47a952f985564bde1838324a5eb1ef42b18e40a5e711ec3dd52f18f9a0aac1ca8f36a5df1ec43e852ed85d60dcc96052eb892612647c052e985d23e52973d107070644fa971c5c30b8e4b8a972cf430f8d4b8e3e890d90f754b862e185c725bf1eec96ec3970fa13fae1b48feaa5b71f347be83071b020e3486c52d99d124452668cc6f19a14b5e1c88ec29c3700f487480c2989300f47cc50278112030a941c65f06453bce3e78ef31dc545f61818328a3073d0c1915269a4d2460c8be50a9a30642a28e6d1cd2506409a709ce131891428e70990a29b774a0c6dd517fa50645fa7e8d2831fa13ffe9418ffe9b6f4a0c6db4e07a506381a70ad1cd1c29425694190949b7b36f470d5181a5064602867d183219d429e8c190a6a14349a48504e01a39a3802868d26921a140869349020a2f7460c8bd4e05a3063812812d18320493b8694191cd1dc148568e689b2a40f47344da4dc99b92273a905c2ed20b2414a949c4ad1e3d4b2e9108e5b21ee) (q (ReplayFast.packedGroup 6 0x27dc58289ef13da32649d64fdda7d238f452689f71c46291c52c8ecd1db636b4579926915e236ac8638ecb219a38847ee4fc59f8a4b343da508f8ac6423aa0dd1bf0f8947868f087b4a83327ec4fe89ef13ba14fc63b89c4a82f396c82d8d7322013db63db80811ed95056233858ea8270bbc0765411a5a6361aa07c77925a150363e787631f61502e6bd8d771f95412e26f904aa6cb1ed42749364a8131ef42b190391d79501e0f9810105de39fa9fbd3f722e550166eb801b2125500e0f7810105da39faa00c4a10f794fc623587b508da119c22f8dd500ae39fc9f88f52a7ff0e54891529996162c7c5908b1125322c129fed2b722ea1dfc79553fb9f0243d46c153279c0a40945da9326a7f303347d08d811c6b0e5471a53f58f7247a49fa5021a04245cc6d993f7a032307a9fac17322394fce6ba8fb0a7e30324720922b1fbd4b261b992c8a7df4efc3e251ff8eca1d748ff53ed8f721b942ac84e31cad4e7e729939ea4ff1d24279927ea7d71f1c32b870d20d54a7e94f87d0a64317fc99053e996be4b945ae53e78c1a44ca9f2d22121ca3a1a9f1d1251a1216629f0d08d1e6d325e64b90e901754f7e9dc87b4a77f4efc3e753dda76a06629edc2d906060cba9ecc1171b094f5e95b877d25a14f562ae85f2a7a710e499653d19aba35ac8865121a11a3a4c89051d3857a0bd48e953a78f6e444c9d38f10a79f44fc6b88fa8a79b1f3c7d4884d1c954f2e32b928327930bac3e253c79cba17ca9e2c16f0f7143f620f90fca7872c0484d8b1d16614f063e38657220243fc6b691bea77f07c47ea53bd877e077488f53bb9d2645529dcc7b7010207cc78f4f439d6e3d0c19151fd841647f28e8c0b923a202ea8bac74d22e94ede0d280bc9ddb08241008eeca76b0e0c3e64ff784163fda9d9c48122394ec66bc8d75228d4ebe3de922d225943d674490f4a75b050c6c253a381fa4e8c05e4ff58f7a170c2b18ff51afb35f48af53ab89d648c29d4c2c321e14e9e34d9038a74b37b43f2914aa7471edc177910b18b20ca29d0d2b70e1a3e3a9cfceb705de4d7a9ceceb70d3e3e3a62cccaf194231629cdc27906454e660b985f298d30c1c19451f9a3f231a405c5397842a08443dd85df0fa14e567a1865723594d3e9a787c2a1c70e5c87151b788da43d277dc2b922094dbe26485f2a3cf1f4470191b323cd461e1fd8c6d1be2085c8c38218a13f10bc84f4fc7a56e3f1a976d2ed0f9d3f3e3e88e8710a2454291bc58f1e161d343e74eb79d6e48dc3db519f993e467a97ecdcb1d6e0384889502b9d6e3ede72982ef22254e3695b871324ea1f12931ce4522d33fbc65891689ca32c4c94c8b10996f1b943e15107a3d21eea72ece5d020e1f340b987c7220e32dc3e2858b02de1edc0f587b922323944041926324ae1ed49c68fb69ca31ee481887b6a20f1f34883816f255e1ee272ec1731cb93f567ea87cea4eb49d43e74f4da56e1dd49684fd586e649d61758eae9b7f041c2f492a9a442088a72ec7cd03d232dc3e281070b1616148838e5d044613240b787b925524abc3e34e5d8f9a041c9108e5d02de1f1c8e287c3058209e46df82d906453976083933d1d2605bc954c7cd058a4aa488c87c31ce24cbc13c8e750171413e3de8765209d32de0f48cb6a5bb1d8c3af92dd1cb945767ca8d810f7a03243af85c71d79323e9b687d0a71b32a4685938d191e02e265bd1070b0a162c2c68cb70e9245740b99274a49f1f34155901ca4eb49d408387cd249e3f543e18f4d058a45547288e9309921f1c3db870d0f664cea7a6cfd50f86041c3e682c525531ee48aa91db25513f5608387cd058243c47ea915520f2132474983550f6e1f1c88c80570e1a1ecc7a98f1f20d63d0c192811f193e3d347ef524f820e1f341119221249e1f0c16090f12056455483c8e93211a1f1c88c912509023b4480387d103fa43943d692fd228d493e08387cd249e05bc3dc82c523b5493e0b787c7249e1ee28aed1070b0a162c2c68cb70e9249d408387cd0f6a05bc0b987c70f723f5492b87c3249f1b9488c4fd58f9a0b048aa8e9306aa1ee492b911899fb3d8479a4ced87f61f4293ac7cd058a455483c80830f6e1a7c8468e93020e49d4799822302de05cc91087c70f724e4c8928ced23b6336c3e18cfd0f6a43c426184811da2401c3e890e503fa1eb48a38fd50f7a493c687915c99fb33b43db81070872105498e938322824cbc13c8ffd19fa069498587baa4eb3a4c083808f00f613240b987c70e1a1ecc83586571e861f0c7359247017532de2c6858b0b0a441c65b911f1d5e329c3e782ef0f6e05cc3e6810724ea3f3c99e82c51d264e4488c83551ca24dba9c8ce71265e4e4462880b8a4eb1f340839275044605bc91087c71b7e47149ab4cb7a20e1f34083858d0b16161465b9275044605cc910816f0f8e47143e182c11daa36fe3dc87cd22aa41e4749908d1e5e4e4c20a84810f6a401c0ce839d03324c5604b9314996f1f3c3e68fcf267a0b1476a8cb71d26330c16283691b0a36fc9c8939306aa39443e187b51df61edc04182ef236e3c7a9c9c17322314e46738932f0172328c82f538d9a164e32848d091056641e26a1cd431d0d4e2e9c587baa3230ef41e29190a71711fc80352758f9e13243db82ef03f2471c75252cfa57e1f0a7e3cf9720d54cb61b987c4a71b) (ReplayFast.packedGroup 6 0x420296ac6e109de44626c9c7c70dca4faaa1ecba326822e9294ccb1f25322c4a710ce212879430e8618db320314d363ae934ca4a7494c993ccb101d951567838d8728aa36c2704c7c5167a4b4c86150bba17650aa6d4cda9285d341e58b8d06a68f4d1c70493269fff4b947894d899b1246726d5cf61210d4c1e4fb93071b5533666c68eca9fa33f4466c8ffea8af515ca175281814a4a0285ed0bd1b264b5459a5349a37a4d227bccdcb1ef1321e6428c87010a48a2920d2411b06243c23f89109957429c6558b26a8bf27dc70f545d8f8e3c347bb50c39b4e4d4c58e8b33165a4d1c8619327a85a50e49935203a406365c8d5545b8f8e139c72484dd0db6475aa2ccdf7196536ae3de8a8d22be431c6d55457a13236a2a23d447218d4c1e98390cca8ab4b4c8535069823e41a2a21cdbb2885512e641944aa213442c3fa9108a8a700f43da4e9b8dc2420472d8e9aa8a31ed40928ebf2205513e7228d8507923fbaa20ce0d2881513626f85970172342474d5061a0d639a4839911d1ade1c1c83052c7a58e1eeaa25c2b3226d4b363e28b3f24f6429a708ce112599335e66b8d84a8931d5c9c54f539ea638026b4cd6915f5511e866900393ee4c1e70f8a54a6934d249838d82a42b243c48880a924293d461e18f50a42b243c4889241242a400aa21ce0d288545f616e917ca88b27746594dc79b8e42faa21d0bf288338046e3cdc7219150fe7f98dbaa137426ca164d8d9c1a38028adce8522b5433e9f687c2a80708d475a537ba6f61ef27aec7631eb9501ea0394030f8947362cb87b92232446c68490809c6b1f441df8e34a80350043e353ada16636b26ebc9ef028627b2a03d4070f8d50ee69c90a69b573b2c6d590292876432458390bf1bad48be917943aa39f0e741578f36a81b061c6c05173983e45ca62fd43d1c42478c7654dd796423f7a849c7b52126375c00880150fa53f7e6d38b1d26a6341e59b8d06a80b50143da4d079b264d2269bcd9f1b0939068619438a60b401c6b59304a8633b6c6d6cdad2861457e4f791d513d9387e70f943c9ddf3b6c86391ff9b5a36aca1891fe9ea736ec706530f89be4c3a829c7cf1d6e414c4299126a7e336aca1d53d9824e4f628ffd43b214d3dbe7b78940996742b470f943d14aa43348598dad2862429ca1d8dab218b431c8628a8d2192478c6e3cecb20514e969d287b4a80f07bca035301a6021f3273fc7cf0eca1a548935407a80e040473f8dc7196647fc3e887cf04061ef410587bb0ac64884080846b0f6a119c236845f1baa015c9f88f531dde457c720877324a2360c69b8fb91b36341c7688fdf1a5635ac6998c5f1b0e503477884eb1ab6354c7aa8ded0f72011c898540d8f6a165c08f816f02e63d548e287c29b8f32cc8ff87d104061ef410587bb0ac61f3c3869221020211b422f8dc71b0634dc7dc8d9b1da235ac73f87bd0f9e119c6ea8eb705d2482ca0687491b0e473c6838f531b16457a8ffc7cf0e1a04043d691ff0f7a1d7c66e8e7ea3ff1f3c3868101196607f473f87bb0f5a4884236845f241633742c091ff1b063ee49d64e19a11a3ce29d6c757200d32ce8e78cb2a02b40549d64fdda02a3f729a9d01526a54b369668e189c7b38f496690152399425696690949c1b4b347064da5a02a3692811d01520454fa69f490ce9b4f40546d3517ba7d245ea770ce3d259a3b82860d015218140a671e9028a147428c71e8d8c9c1f38f48518e0ea87b38f4522543ba02a2bc2a1cd3e916c137266e489fe9b7b36f44e554379b922802a1ace3d148d50ce71e8a48a8634054579542fa02a2bd2a16d3e916c550ae9f48b64a85336f44e44cb388ce375465982ef02023c7aa13c6570dca44029e1d1750706165a659ccb30f9e1ecc08082229967473c2338dd519660bbc0808f1ea8032fc48f34cb39966119c6ea94011d6e040478f520796362c0459b9206a4db041c8e38222a4570aec9155307a60e49b29ffc2af27fd457683590731d2a4472a00c7cf1ec21c347d85245a48a41e27b7c9431ede500297ac393069a448a760c37f06a208c41b781251d814d4637f87090e721cd47ab4f558f6a317c7aa522b845e3ad29a1ce5b268532cea038cb30f9e1c34080922b1d6e39fa915c7cf0f6611ac3da846708da117c6ea8fb1227e45d42c080570f9a3c7c7a982dd05d248ac9fc87d126a21ef48468397072a4b843dd92f5200d4fe63e880c727f14d469a89078a4571d74915915ca5d34ba478f508ba5c239143de4cb381f6088a807d00f0f7132d665a8cb302e6422c88052698fa217543ab8fcea0bf01ec82f4e8b9d161f3a853d3e916162c1c5908b352176364c853926916c639449e1506da0da1ee2a12c90f101a24428abd1571379481e58b9349a7d24d229c6c70f2719384e9728eb70645382680f8e08a6932ccc9a44fc1860e3f027edcfdb0f7137366e687ba9f8b04c428087b8a14737248518fc50f7a384c9898a049f8b37248f190a29b9336f46e489c91f8a1eec9038f9113a53f166de8dc91392481c94bcfe913a9405680a87c3252e3f143e250a393fe428aa11cfa1234550862fe8fd6a83f09e465b91baa83b09dc13e87d29b7b36f4966c985020e260a64dcc9b22054eb69f48b1316162c7c3e18e3d149a406c9348af1166a36ac85d90c7214e43345b18a55213629145988e1f1636))) (q (q (ReplayFast.packedGroup 6 0x51c47b0875f0fa20e5c7a38d97253d41d60809075058a1f3283ac7bd03ca41d492a52638f721b9420f9060a0eb41d438692b50f8941d608087cd058a1ef40f2925520ea05bc3dc855d0f7a07943e687b324c63a4c7f2834d06a241ac8198e4525ca460c3e892f928e2080c6435263a906498a8cecba3233a2e9283ad2630f9a1d248ba87b320ea1eec0b787b9058a1574852948328c23d5c7f283231aea51c283ac7bd03ca498c83a858d0f9a45d43d98f8b249e05bc3dc82c50aba42940fe906b1b5650b283ad2630f9a1d248ba87bd0f6641d4a03816f0f720b142ae92b10f764a1480091af20f140060b787b90aba41d4a0392630e924ac43dd92850b3215948e287c30f9a0b143de900103ca33f4a2e947105d23d843ad93f8a8bb498c3e6874922ea1ef40f287b3266a517483587d11d2646a497a93ff1fde421c8d28e4499fb05bc83a87b90aba1ef493187cd058a501c2cc900103ca1ecc67e9335277641aa958c16f20ea1ee42ae91c50f86498c3e682c50f7a501c2cc90010e9245d40f287b322da07f47498fe527c641ac78692e523061f447e08daaa0eb1ef40f29234a4c7498c3e651d983ca014c06580ec9e170ca41918c7b18da1f4a698cd3128bb4684a2e92e5188f3f243e152638f66482c3de81e5058a03f40b787b924c63bc427487b500ae020407680c50196415c194925518f60a040b6803d274a1f4c62380c2a4c705bc3dc855d01fa0b1493194070f66482c3de858f238a020c3e18323256a4b943e2906b1d264294a358f0b07164dcc8ec52638f7a079407e9234a1f343e40cc52e9a56a1f12940d2810f7533f6a3880df19f936aea3882e91b55463e8c785e29fb33f6478e92e8a32f1f1421e854c9fb30b74066910e9fe33fc43dd4e5f9cbe1eea92ac7cd058a1f0c99c92350f6605bc3dc855d083e1b948305483a2ea4552643cf6118c148d63d987cd246a0b24643948324aa37540418081010a1ed47ec87b90aba13a42c793bb0f7213a42c78749246e1664164924727c6465c3dd92850ad2158c3de907126ce47441a68351235e498a8cbc749059245b49b691971fc93f6697282c9008a39d405d5255a906321c97287cd246a0b243d992551fb245d4a3c83229fb30b2463552558f9a48d492a87b90aba0b2492380b8a2c33bd48b05483a90648d2643c7cd246a0b243d99483190e1ee42ae8fd91baa020c04087b509d248dc635906a9fb31f3491a948305923f649dd82c920ea1ed401e80b8a0eb321c3dc86e11d2615743d990750f763a4c16492b1017a02e48528e9b28f249f478b91a306463ecc88482491aea316475a8e4aa4fb51e43cc913f25ce1d8c1c08eeb24f941d664387b909d2157416487b3017245b405e92571e6e51e41cb87d120ea3c5c8d1832323424424124944d19e2316283ac79925ce1d6c8e64fd98f9a520c64387b90aba1ecc8354c8785921ecc92a8c8706aa3f6483a8dd500ee45543da917528f2163c2ca8d0509e605cca3354838f9a0b2438692b50f8952062b58598a46b05bc3e687b90aba1f0c37287b3058a48d483b9060a8ff40043de4c9b9c5a326aa3ec2130fa151ee2b18594a8f33adc1f1913ea8ef1eb43e3545d8f8e1eb4a2e4e9d8f723a748b152278f9e1eb491354758f72447488c84e724613cb679687b8a8e7467c196546fa8de1ee2a38c2ed0f8a1ecc3868cdca8df1b94836546da2aa330c83c4d7f9afe451aa35c7cd05563cdc64f8328a6c74d8c3e654698dca4d5c852546786460ca49728fa123421f4286dd0db0f854fe69fc8f34a8cb4dcc3e25463a85e1f42810cbb32041362e2558d8aa7f7360c23493fa9c5b314c07654599b525162a00d4011c59479e8f38e2c9ff33fe47164e039c0638b2a30d2e520fd50d675b9126a6974d2c3de5433a6820c92a17c75f0b8e3a1a69bcd3723a950b69728322a85727eca1b4e27938a36f28abc2c921e138a63e78765224d318e63193a4a03f407c714521782f2485a6d3c41f0dca4462848d0910f99425684a8dc71b4d38766c89066a033406470e4cb199623e3a9a9cda726a5481e4e987b913ee42b490391571b19458e8b187b8a44b3c343ad8fcaa7e74fcc91253ffa7fe1f32852ce9322a9458e8409162a35f080c9cb9251235e1f42912c7b91cb64892714ce2921a22ed48548e41214a389a712c7c3211a4912850c483229145ee15f838b20f14d6e7028e4126b645ea9f4d3e9214145ee8bd90a0a1a34fa48685439a2f64342713ce27287137266e48e24a86f50dc7124ed99b923b62700d4371db136f66de89e29c2b36f44f05429a8522782706ce0d1c29425684a8e009c5738aca154e299c5250b26d7cdaf285d389671294329db33b64a194e239c4650d276ecedd2869362e3db8d8b221534066848d00a7834f043e15399a732088a9d1d3a30f6d4b7684692dca0c341843e34e9b908a3a6aa27d44f0f7945768ae87c6a387470c3e3545b9086516a87acd1b21e9461e64f9186a71f4e3c3e752ad8e0e4ab274ace950f8d4b5696a87b8a39f473c3e6505385de414a9f2c20b27c94bd697a87cca36f1a0c8db4f559d6e0bfa884d1090f6d49fe383927ea48b49143e64c5398a63d529ddd1752775474e04291d2a00b3adc8024f4da2ea3d329b9c7cf0d3e4dca903c9ef029a27b2933c7c31626499c903545f94aa2774a2f52298dfa) (ReplayFast.packedGroup 6 0x27dc70f8a5b1d9a42e45328a5720524a2c7a94dc78f7a2a3c8f18dc6a6b345d41eb93589e471f1413c8f22a8670b9ca19512b8f6a1f14329870d0c423ebc8958dcb258a440a967c41f259d49e6a1e94429e1f0bac78752d9a5b21eda7a8cf510f793c8e3e282eb1e49335e3e182c11d8236143e387b125ea1f42a21d17f1c2238544fd8edd14b23b3476d8dad138a27744fb8e1f14aa433486393f1160e3b6452e8e9f213236a485190ab21822c2c8579299217a499c7ef9329288538d668e919b287a429a96cd03925b148b691689409f430b9c16d87d11f4238d46c05037a06e335c79152bf9d263f9468b906aa5fb1ee4a34906ca03f2ec480f4fa3858a415aa32d2c725c23e943de81e303314a0686390c5151e50fc6c64cc59a06443287dc70721f54da63e7869f26d14b1e1c187cf258e1ecc3e34fab802e459280bc7c50d3e444a679d38b01794b1e3e383830f9e41d43db91751e8a1f149638107099217bc1628cf30dfa405c7d58cc50646319c16c8e71250205bc74d528187061f3c1c587bb226e43940c7928120bd331616292e504f21f0c662816f0f71331637291db02de418280bc3830f9e4b1c83a87b7058a17bc0838e131e2e1f0c80b86e523b605bc830501782de1ee2679c383258e1f3c83a87b70bde33cc0b787b899e70e0c3e793f925cd4b1e11092c7032608749cc52c782de4b1a69fcd3f1f421f442e78fa50b8e33cc80b8f34a58f0e0c3e790750f6e4b1c97385e70f724fe616281051e2e436e70990daa58f34fc2f383830f9e41d43db838b02de4b1c2e78fa50f764fe47b08fab1d6e0b1408292811e2e0ca470987c3195a498c82f9136a7f34b1c2e387bd0b9e1eec7d28d3f03260e249fc8fef2116051c66282c51e6d4b1e3e883830f9e1bf40b792351a7e45d47a287c50f760e5c1c58105258e4a429adcb31213638ac596921326b54f563e392e504f232dc734500d80b640326f4c41f20e531de3db8d1f1a4611746635211a42231dc3dd8f910f713a8e0968ea30f71336666c8328a5f334fc97c4cc59b0a49cc66287c70f7237a42e793d4a84b50946dd4f458f9e41d43db87b326e55076414941d061e0ca28d2c325061e469294ccb0b25314f6e95b870f0e1a1f140ec8e4500b6059a91ac7cf246a1edc74d87b9058a4f6c7a28e93277634c4a324f4584421ee42ae87cf246a1edc9ed8e9b083e1f0c26482c50fa23d147d1827920b34164a304fa38f9e1ee4162841f0f863c5c20a87b5064a0c8c7d192fd23d2396c3a4913ea5fb1ee420f87c3082a1ed43e79125268a162497e92bf0f8a1c3493c4f458f6e1ee474d841f0f863c5c2ae936f0b861ef42e685cb082a1ed4264846726be453c82590511b96337c9428d8720ce3bc42718da10e42076473491b11f9a4b947a287c5256e4c5c75082291ec54f6e74d87b9058a1f443e792350f6e15747388105017202ec62893db1ce63ecc08280bb1cea02e2739c2c51ce2041405d80b90f9e39cc73a53db858a39c408280b91baa20f484092af27763ce43e1904b07164dcc8e887c504f24f6a7d9cdd5058a1f3c3dc9051250a20e43da808b25221f149b9870d190e520a828c4eb20a139ce3dc91db1c9e1f0c7398e5a9d371ee42ae91631d3549f616d8ed6a2c71ee426f84eb22c53a6e3dc855d24bd4696a0e87d3210f0c2c1925291858a3e8494891e49efb3df43e25479a2ea51e29ffc4c908ce453aa2cd0c128b146a68048328a7f334fc2e785c723d61eea8ccc7cd0566466289ac56d2269356e6ad8d86a8bb39c424580b89e973d2c2ca4cfda11a3f3a800c41500821ed2823c4df208d4ac62e193d4a85b05147e14dab9cba166a7c5d175276a163a9a1d175276a51eaa38c7cf06fe3aba8d3d3b50b294f1e90992669ea73d4c7654fc984f23f22698c415083e1ed43e180411bb540864fb8d8d13bd422e1cd908aa04b2fc45d887c31626326458d8b0116622c5c84d8b2d1c8242a45da93e9280236c47648c4d204a40828e3d1c7208617ca83dc6e51f8d509ea1387c6a0eb41d43e34e7d9fc239f489d523b9d6e0be491d4fb59ade3772877c2c921dd47ee6ea808323f539f611987c2a46b41d43e350138316075297cd2e11c75336662c80bca19743348658a6720523fa466c5441858a1f326d2c0ed2216015c9b24daf9db2297474f90991c2a27ec76e8a591d9a3b6c6d790a31bfe36946d68b0b215e38344ee89f71c3e295486690c727e22c1c8538b211fbe4b4c85f921128813f063da917d1f820c9497c8e17061e404c9d251538ad6454a871cd971e19482e6d08e44a53f04540928d849cbf137c9f1507581fa1f341629074a5e742341cb900725e6397a92ac30506124ad678e9136a0eb41d438687c5256a07bc92a507582e641d43d9816f0f724a7c90590e30f76170c2b181ef0be648d426494071cfa166c7da907aa1c71ecc83a929f24160c8c643816f0f7245b49ae90e31a62501c0f792349a6341d498787b32416163c27592e50f6608746988fed0fa20e5c7a350e3a2da39348718f36a53f05bc3dc90750f6645d43a4874b253e1eec2e1856303de17cc9e392350992501c2cc84e90f6a015c8d394710ec61d949a151a786460ca48878f1f190e32bc8d38e16a53f1d248ba929f22d9321e74992e520d54a7e74990750f6608748358fe526764b943e1832306a2)) (q (ReplayFast.packedGroup 6 0x38b481f8e71223644648b191e90dca31ac9dd87631afa1f0c9e1859b23e6449c25580371d6e312c785503fa07e3fec05c4e2d8f7641d40b787b90f7a04043e381ef255205cc3e68c9d0ac647147478f290f8645d43a4874b26ce4eec716908d25ba3cbc88c903d09fa401c8a38ebd083a40c480087b508f23ee49748ce31fb602448954f29a80e166a747d4072075327664e8e8f1e51316e3e384df18b648a47f64e8f8f8e1f34747948d193a07ec3de87bb02024aa40b98d63282e316c3729357a6ae3ce2747c7bd193a1f3c0f790750f9a13a43da87bb01f6088c95481730f8e52346b18c5b0dca14543e18f1b1d1e523a62dc7c718d2213c8804d638f761ef42b193b11ac53a3e64e948d282e501c1628e8e9af31b9488e4e8fa91a1f1c83a8c9d09be13ac3dd87bd0ac63ce49b38e8f0b2a213c6bc91010ec6358aa0bd08d09d61eec3de856325ba450c8a38515282d32760b787b89bdb26ec75189bc9c2f351c6a69210a8472c1c7394f2989d21ed4794808101f6015ca1187c70dca13ac3e781fb291a1ef43dd8ef12552385c17182f71bda39c40b98d7180761ef42b187c71b72458ca0b8d709bdb37b464e8c5b0181385e3dd87bd0f9e07ec07d92a92846385c72384e90f6a020402b87c70dca52342b192651f1e35f495b8d6302e6440270bc4e90f9e1eec17787b5010203ec02b87cf03f61ef42b1926525523af2794c4e90f6a015c3e781fb0f7a1eec2b180fb01020bbc7b692651e524aa475e4f298f9e391c7948ef3276a423a6b8d147276235c488052a98b864aa2a11c7cf0f9a1f0c0fd948d0f7a1eec07d82c9284613a43da8057291e05cc70b9175276a423c7b64e178f9a13a43da948f214a385aa11c16f0f7145f616481fb00ae00f404080c301da48ac62c4e1789d21f3c3e38ef11e56385c95b87d12066440270bc7b51c2e0b043f2917c9c5b088c6a992449e3f4e9463a81989c2f1ed417791a306060c1c70b8f1f1c5a508c15a8ec325ae45d48474c6982e639a28bec7b522fa0bbc6348e17193552363de87c7291a1f3c95c8e7b0e1a0bb43e24e7ba4921f0c75b8dd90fa21f349728ef1020205bc3dc816d02e20b042748e7b210d37663e787ad1bb14ae63e692e502020b14191548d82020bbc3e387cd291a05bc3dc548d9bc24b9427487b5291a52643e153f382e64fca820d0410f6d5216a4292b89a0334043de4cf788c633da9a6d34d0f9d3d767ae87cea2f745ec3e64f6f9a3a3dbaa25c7cf1ec23ea292fc7cf0dfa392a8d2ceb705d644fa991cdd526454e5e3de93970bc137d63dd87bd031237d2940d43f25015076a0e91a4a57341d495c4d0189ea340294ac14f252933de68f8cf6a4c7498c3e35333a6661eda8b1d16324bd3f667ec87b69b1737546c54db59b6a1f4297cc5c725f13c3e78787cea207440c3da4f8d9f1a1f326d3cda70f71506670a9418a1eb347c87a4f519ea21ef2a2ec10728b9503e8ba940e99133224a2553bda77a1f3a7b7cd211edd357617793349bc30bbc9ca50718f9a0b248384d53a11a3c6a6bcc7bd0f76158c8a38d791d7a162c0f591011aa637846ae91d502de1ee4274851520aa1ed478d81610122448493293b5286935766b08d5d1e3535e66bc8de09ac713ac9268d63210535e66bc9271249a05bc3dc52719ace49c292cc77d24b14a5e70a92971c4d526e2ac91189a6f053469b5499858a4a0a83bc2c520ed525e082827905864a328fbc58f1a0a1652912c4f7244a396a7b7cf6f23ee1edaa2cd0b128b14ba67dc869525d1445e3dc84e9222d3f063dc855909c63d5a94ace4502a64a52843d0871f8152569108203209d501e2339406a927015c02d87b726e61f12a48c34d06a23912a0ad4150b1e501ea0387b6a21f1bf43838d86a0433b3485c8a6714aa3fa48108e1e9f2b4ed42c95333a666024c70b8f9505c6443aa47c08121dd445e20a9116a8bf3834a2f90ca9d3b1ee420a92d51d3952363e283731e4941661928e6320b14e1e3da8603270d4d6e5988ed914ba50a44fd8edd14b242dc84c8da91d9a3b6c6d69299166e42ec70790ab21822c2c85790bd26b6407c64593291c7947068e087cca4c304143dc87c720d63f349728719263a498488c548b88ce454a6f4c7b90dca37a269bc1431a6d52267398fdf1a0e42fc86490291d9627bc4f6814b027a3f0a6becd7d1d79521e7698f649a6b33d48a48d351d11521683a81f30f9d33c6162838119b13b8685f8ee11fe62a3aa1dcba5287548b69168942995b32b46538328a60f1ef4816915f1b1a4c1a8ffd3b5149947de4a191f712813bde0828ef6a007341c6d85103846a022c881543fa2fe38444e289dd13ee42b48f18d8d287e1ef2859cedb21662a3486691e32005341e5848b01163e341a940d42922fe38444e289dd13fa50dc52e8e9f1c46296476690b11b52387c52a90cd21664a048ff544da6a62ccc80f4eb5846a022c8824fb3858a4db2739cb1d16363944580532da65a3e3a7a8c1e71ea13d8e2d7854ca87b3b24a1e87d0a61b1dac75e542f983a5002654cca922cd3b8e77183f1285e079c3de52738f9a49cc9868d849d430b7c1f8501d8f9a0acc80e5135a14e5002820c7bd19ee331c34c8d8299ef1ef467b904122694c5e1aa87c30f8e0b149e55135a07244d26dac3031b693d4e8c08e111c2a27ec76e89c513ba) (ReplayFast.packedGroup 6 0x4be683a87b705823c5a839c2c520e548f63e387b318c6498a839c7bd221e1f1c3d987b920e61f0c631909124c639a483087070f1220e48ed91791ce21ed4987859528f602e4819856f0f7601e404587d1247a0e5c1de8f46a0e71ef483a87b70f8e1ee478b907310721ed402092f9256e1c3479152f9a21e1f1c3d987b920d63f3497293b11dfa1e643b18e4725f21c8c9264efda2ea4b8a9d8d0750f6e1ecc9b78c66a0e741d43db8f170f7a443c3dc9073223a1f1c27484eb0f6a4ec495b870d1e454ec63e387b30f7a3f346b38d870ec61e648ba857d25c64ec2887d0750f6e1f1c3d987b90dca1b6c3e182c52776429478b92c7261e493488787630f3133263e68cc91dfa1f1c3d9816f0f7208840b98df91b721f0c37282c526ad36e63e387b31b720b049ab4df982de1ee477887cd02e6088477e8cc9246a13a43da84df09d61f1c0b68171043a42049268da11bf21f0c64791751e8a1f143e18ef109d21ed43d982c9248e525c89f93db1972376a6fcc7bb0f8e1ecc3dc8d930f8a016c6fc9061223a4b946ee82c51cc60c8c65282e521d23b9c75c839d281937e63e28da10f8e1ecc738841f1f3a510464282d9265e4a0c6fc8e99256e4f6c75f8f5a991f3bc43e68173044205bc77e8cc9246a1eec3dc924d1b421f1c26f908109d21ed483a87b70f660b2478b8e971f9a44fc8198c8e9d2f1f1c3d992b727b63afc74b4db9a0ea1edc3d982c51b7148d683a87b70f8e1ecc3dc92350dca147c3e18e9b058a36e69dd8f17279d48d683a87b70f8e1ecc3dc82c526ae48d42e7936f0f8e13a427587b5249a396c38f8db91cd23bd69728c66a6af1f1c37e906b1f9a4b946ba928d1f6133263e68173044205bc3dc87c71dfa1ecc10f821d199242443e193570fa23bd48ba83e1258e13a43da8ec109c60efc83a87b71de20b2478b8f3f26f639140b34ef582e608840b787b90f8e3bf43d9821f043a332484887c326ae51a43dc84e90f6a137c27587d1077e1f1c3d9817320d63f349728ef51e8e4d541ca83930f764a5427487b520ea1edc3d982c9248e4a34a4384c926be4ac48ca8c611f7d42463e386e518c641aa664d3570fa20efc3e387b30f723bc495b870d0dfa1c1c3e28cc921221f0c3728e6920c220e473887b500b6440c26f924d1e8e36841ca93db28a20dfc03c8ea11b01424637e8ef12121332637e8ef118c61f0c848c4e9249a1ed46d08ec127b54d5e3dc93570f8e318c3e18ef109d2137c3da8ec12122443c6d093daa1231f1c819909109d21ed426f8c630f8641d43db87b31f9a42043ad8cc922ea41749994cc9a5ca332466c8f24a1231f1c3d983e121214d5e3dc84eb09be4d5c95b91a09dfb05bc3dc8221043e05cc3e787cd1dfa1f44a338e2f1d5e336666482eb0f8933263e387b128d240cc8d84e2f82e6087c110816f0f9a3bf43e894670f8e1ec43e787b91de208748ba92c706fe13a427190330f6a4d5c9728c630f864ccc42591b1272a3f9475b83d505824dec79c8e2f02ce332472253339e461ed29abc4e90f6a1f1c81984df09d61ec48d08e690dca1b6c3e191bf1e45519e3e787b90f8e4adc1b987c528ce0f749ca84eb09be4682a33c7c70f721f3c3d89091a8d240cc78a4efd8f9a1f3c0b787b9043a088410f8173077e3bf48ba93bd1d4a054c0b084e921213bf60b787b909d21f3c77e816102a60efc3e6816f0f720874110821f02e61ed48488ea51e0213ac26f83730f8a1f1c9ca92b7077e519c7a39101284e4d5aa33c381256e0efc1d7839507260e5ca3393331fd61eec630818b2686423c0ea8dd519b142463da87cf06e61f141b492b7077e1f1c77883dd21221ec4a348fa118c213ac26f90131f2e509c9e48f471fd642341cb818b002e1eec97d8ff0a0271ed43e1901319ad42463e783bf1de241ec71287c320263efe7df94692375404e62990129dfb1f3c1df87cd02de1ee43e38ef1043a088410f8173277a3bf47c7838106fe3adc27484eb09be138c3da909122121f0c37293c91c8a41548ca816726be016c3e2917b1cd245748198f471dea39c41d7912f194a47428bdceb70be21ec488a8fa1058a034c7a08c5d03a94f263e38da107263d1c88091bf279144269bd81671c8a0b0479f537b9b96015c0a8935f21de37542ca91410b664dea848c7b51d6e1f1c97282ef18c61f0c8488dcb26be43bc81fc0791f7d42461bf81671c8a0b0479f4c63858a4f2a62bcc5718c535be6b7906a9c4b1f343e793bd20f63fac3e18393248935fe0a281669c7f39c409b93929c5b082c1018c9c9f2b45d47ca4c9d81f63272635d0ef0f6932763dd87bd193a31ac71687cf03f61f349548e3f22ea1f1c2b18d7f255e05bc9c98483083e38948034d7f82de1ee2635c7c71c7e32743dd8c6b0f7935ee6bd8d7e98d745d43e68c6b212240fc3da4c6b82de1ee281fc563207e43bc3e192af02de41dc9c950918ac640fc957816f1ab940fe6ea80830b3138fe64e87bb0f7a158c2cb87bb0f7a327471687cf03f61f342b193b51c7e40fc848859b255231ac7808e471d7a12ac6c591091b3245ec15f8ead211a33ca635c2ef0f9d40fe64e87bb0f7a158c7944d5d8f72495c9c952c98f9e07ec9644ea98cae3aa46ae4dab9b561662716c7cd058a05cc83a81010f8e1f3464e87bb0f7a158c0f7817102da05bc11192a90f72))))) (q (q (q (ReplayFast.packedGroup 6 0xc1477187d0a32341d43db85e925c646448a787bd1ef652448b3536f82de1ee43e38cc9044205cc3e682c528de4dbc892546f8dca42949dd87c3258e3d629b7c7cd231e1f1c0b98221199205bc16287b920da343c71f945d19b6455483c936f265e02e4a378ca31baa02243c493e320a23f3478694870fa14dbe0b9822102de463c3e690750f6e1ee4243848b26de48f420e92df0f864be48a7911319be1f5495f92b71e663c8aa37c0b9011243ba8c7c7cf02de1ee43e38cc90442087c0b987cd231e0b14a3787c3192a45d476087b723f61f343db948f0f6a1ee492b93a29d834b1c8ba8ec11dd637546354c9582e6087c1108cc902de1f348c782c50f721f1c9578e3f192951be3e687b928de45e47388ec11929463e3e6816f0f721f1c664918f05921f0c20f946ea31f05cc10f8221043a33240b787cd0f9e1ee43e3918f27321edca03947f1f2a4abca428f2d05de05849ef53998f9a1ee4a0384c91d824abc79687b50f9a3b0483c87cf28fe4e642cc92e31f4a410c3de87d123da38928c7c7cd02de3324a03918f27264294760d2c7246d463e8c787b70992087c3e6940702e6088410e8cc902de1f3c3dc87c7083e10543e187b51d823e2c9cc92af22aa41e4971912519861ef47a88d85252a3a8c8b48fef238e1eec9158eb8a31f05cc1108cc902de1f343e787b90f8e4714a0387c3231e10543da82ef22fa468a8c7c7cf02de33249c98f8b214951fe2b7947ea7471ee49c990a527760e048fd93a2992b1f348aa9079192a4adc6438c66992b02e4757911f192a329c8e853978f8e46c47888f0d19fe33e42d59397231e37d298ed31d0f8d410e82187bb07360e7497087bd077e1f448c99191262a4f64a3252df8b9a174c96f545da2ea4b1c877531d843e0884664816f263a1f3c0b192fd0f721f34162945d0f86107c8bc8e7101723e2c9dc9078a8bb087c1108cc902de4c743e7816325fa1ee43e682c5264651748779175248a3d3c3da804125820b9c16d939f23a14b060b28eaea7730b1498e8221043e05949dc4f4f8f721f3c0b192fd058a4c8c0b98f4f24ae38fc0b293b99f5a32548e8545d844233240b787b9043e4c743e7816325fa1f34162932302e64b1c9228e3f28ba02243da8f4f02ca3eb49c8545d82c61f3c0b787b90442087c92b945d01721ed424393b92056059496053b98f6e0bbc9dc50efa0e6163c6ea8e3f01714c8ea3493bb258e41cc9919236a5fb1ee49c9946f0f9a1f0c97e82c527764b1c83992371baa43bc3da8eeb1ed61eda98ec16f19920884387931d28de4bbc7b6531d8e1e05bc3dc8cc904424c7441e92e725df1f3497c87c2a63b05cc0b78cc9224a336c38781630f661ee410e8221043e05540ae907f1f9a343c972931d0f6a4bbc1918325251a416c3a491a51efe44a43e283db27960b9c96287c300824ec46338dcf1a7e505282dd2e520ea1edc9468325224a359c68b870f0f66416c2a6843d1e0639543e284c51efe3ec49f993991ec21e843dd8efd18c24b6c3e852ef858a1f32973d0750f6e1ecc3dc883d0f9a1f0c16292e728d13db683a87b70f661ee49c9946f0f9a1f0c97e82c525cf4eec9738eeb0f6a3d662c794151baa43ba6b8c7b923b651ba9cdc2c3273541cea03858e99930874110821f02e605bc66487cd0f7a41cc6b882c50f9e1ee47ac84e91eda1ed27acc7cf0f8e3d6497792a90f6241e46da9175258e0e04874936d1e954aa67ac93990f721f1c97784e909d6137c3da85c725521ee43e38f390f9e36d47e3922b1e7a3b1c6388ccb20161f0c631841f212239a47da911ca0171f443e3803d1e46030c8d8900b22c1332e83d8feb2376332a915c7cf01664dc4874922b1cee41ec3e14fc78f9e3d04624937121d21f0c7e38e769eb31f3c3dc87c70bd217c42648f591e7213a43da8f4126e20c8c8dd8e77271e43a27acd08d072e1f443e784e909be40cc3da8fcb1eb23d04723908126e23c547c74d718f7a1ee43e387bb193a170c3db82c51ae24e647fa9343211a49ac2758d631fe23d6472d53438f7235c43e382c51e721ef43dd85c30f9e358c9a191b127dd3fd63de85c31baa128c2b1945d1afa3a6a6b8c7c7193a1edc3de87bb0b860b143e787b10fa249ac83c8f3922ea4b1c775947b211e1ed42758dd5017243bc7388d7118c61f0a935c7cf193a1edc3de87bb0b860b14769908d09d6158c84190071afa1264935936d193a1edc3de87bb0b8613ac84185631afa124c6b187c70f9e4d0c9df87c50dfe3fd4a1387c29feb1f3c64e87b70f7a1eec2e18ed309d2358c9a185631fea1ed485293bf200e126401e87c51ba61bfc876903f01854bbe970839725de17ca8f7c71b0e424932839c7bd20e647bc3dc87c70f661f0c6c987c5246a1eec8878ef11e8e39a483088391ce243ac3da805b22061f1c3d98d930f8a40cc94887d09e8f1ee43e387b31b261f1491a87bb221e4b9432e8655058a4a3494182e505b243a49b68f471e8213a43da4f47a0ea1edc3dc84c926de107c8a785c51d8e44742858f04a6db3754a0380bca3df48d43dd910f0f8e1ecc97c82c923de4b949b68dd5280e491c05c536d8f8e443c16492f90f6641d492393b10bd24b848a793670b5a3ea28f7c2c90f721f1c778906b1cd241843868707107239c43e291e123de37548a990330fa20e5c9b6944b1e8d) (q (ReplayFast.packedGroup 6 0x1c34786908902e605bc0b8816d02a21ee427491fb18b61ed464492e51e620b147a092b50172027c6208dc49e4f213c3e3523ba0ea07bc95287cd26564adc0808d4102de377c94781731e661ef43dc858f23ee1f1c3e887c5247641447188f0d00be1ed462d8f2729321f0a995d075254a03ec3e681ef02de4a3c11187c70fa24ab40b98f330dfa1f149958e710f72501c88d911d0b0e15eca44925b24994cae6ea9407058a02e2952c0fb254a4cac42787c6a54b03ec9528c9d03b63762952c7c70f9a1eec37e92a51baa501c07d816f02e6458c73882c501714a9638687c500be1bf4383884f20ea38b49108c9d03b61eec95b816f0f724a948258ef120aa13a48409287037a1ed49fa92591e324a1604092cea54b1bf4383884f20964a942c7520f81f61f1c427932b0dfa1c1c6ea920f0f7605cc0b79284a41f02043da907501f61f1c427932b0dfa1c3438381ef256e05bc111920f259605cc3e186e524114d7620a9118a41f0b2483a81ef01f64a3c3e887c500be1f1c0b782231a824b2c103817302e21ef490793bb2249483e0428dd50f8a41cc2c8923b0ad6483c840932f221952260f7948920ea03ec81587b500b202049ae8f1907c633c4076535da6ba4d649958eb725261652815c4e902de1ee2a44c7ad0f8d400e76e8e23140a4c4c4fb531997e21f1c6a793192356400a93ed27d0f9d3c063e7817f03723c0417382db1b0134a63de85630baa3af262fc9dd13be27547f48d8c998715b42ca53838c021d3c873544583e603ec6ec4ce799921f4410581e9044537f63e88cc9041607a41114ee1872e1f326dbcdb71b1a3b2c81490c91dc135563e79127109e3ea28d3d175234d4ff6a3487cca72b36ac8a74de1820a376666482229f6f3adc7db53e3999205cc89287b921de4b1c2cc93e3044648843e793670e961d248468eed0f7a158c2b687bb04164ab487287d11bb23f3c75b91a89ddb088c91082031a821f443dd92258f5a48929f1ccc904461ee4963859902e64f8c8778a4d224a446477685a10416299c3e88de10f5a4ab43a4925c9bc3332456290a3044607f45468dff2182082c3e887bd22ea488466d89d30f7205cc60e93bf0f8a2cf4606907922aa493ca00908d034606944dd932f2852107c20a841d0f862c4c1a88de117623b549ca92b70e264ff49eb8d55237e3abc8028a050f6e256c7e792191ada13fc1738e01265227ec57d8cef1b0229748c08edd1bfa339c35593251d3e384452c8d3917463f4484c89c51d9a36346d49444a72b21443da817322024e541738d8100f2386a6f0d1b11d2a344c392906b1bc2384c677c7b71e0a3c448a084c3213d3bb666482230f724b1c2cc8eed28fe05cc9f190ef22ea449488c87bb14ca167c2b385630b3a3b4483c8a8f0f7a1ee428281711992088c9108ac502e633bc9c187d10e9248929c1c7d10f7a45d46648223244205cc9df8ed50f8a46c48df8f0d20d6367c3a7915525ca4f2c9c1939519860c943e182e71c8a327c8048d811d0e391ca07912d02c2056c6294cef949a274c3dc8fe92852478ca158a5d1d3e42646d490a31bfe43044fd87d10a0a13f48ba8cdb10a21e0c6068bb11daa30749df94010f8a2cf48df942722021f0c58992e51bc2194c709938319de4e546fb83250f6e256c3da82e7193e4ca40208d81230247449928e111fa227146c689dd215a317c7118a5b14aa3b348668edb218e36b49f89299160e34a47ee94891a722814261902a9a531f1427e8ba5237a1ab43a78d292616427c89d4cc982e6087c110821d199205bc3e387b9231e17ac3d887b30f9a1f443e782c51da64c8c836945d20f2455486c8cc3072a1eec87c92c7207616643de8deb1fd64ef2963cdd5280e38fc05c50f9a11a417c9c884831e5e43e4803532382de1f1c8c78cc90f9a0b143d987cf0f621f443dc8221043e51a499193bb1e724b1c9e192fd072e51fc0a887bb1d024e228c7c16f0f721f1c6648221231e510476087cd0f6a0b14a37544182de332411094411ae21f0c16187cd1e5a1ed41108173199205bc8c794411ae21f0c98e90f1023e1f1c8368041276217a483a87b71e2e1ee48928d0f28ba501c9ff911319fe337c833915520f24b8c66192bf1d2e1ef298ec1730442463c98e87c71e5a1ed40b78cc920da087c9b794411ae21f0c02093b10bd241d43db93571e2e1ee48928d0f043a43bc9b38749290645d43e692e31cb60d443dd908b1f3210749af940727c616648a7939719f2337c8b88df51b8211027ccd32f1f32067c8b44d718f8e41b43dc841f1ce2319c16287cca88305cc0b78cc9224a1f1c836918f04424b9483f8e690dfa1c1c6b38d871a1251843e194410f7235c48bc85989e5b1f341628cc902de1ee411087c702e63cb471f906d08321f0c8c78c6728c3518413c9232a6df463c0b787b926de1ed46ae8ec1a0ea1edc3e68ec1214a4eec9638eea9d830b143e64d5d8f9a08843e3936f0f6a087c0b7817319923cb46ae8dd50f7241b420c87c3231e41d43db8ec1058a38fc10e924522aa330c1a88ca31dd616649f190510f1251fc7e68c871e1a4ec43e892e31bd6513a651c22102de1f1c664906d02e64dbc3da8f2d231e0b1499787b908321f0c83a87b71d824914651908d22aa087c6ae8dd525f238fc10e9391011e46449d88c8720b232b476992b705b6) (ReplayFast.packedGroup 6 0x1f1c3e18f5f28b61b94a4d5055820a48040f48dd89c43387c7108a0526263b2a658d0091cc543f687e87c2a2fb07b48cc4f2b83fa07647165041a0ea1ef466387772081405e83a8e7d1b96016c80b4c6d85ce0e4475754138b023af292acd811ece027405f5199820a37629ced39d1cf9438e3e3839b072e3fac87187d09c5b04146ec54459d6e4adc1f2913e993b0b143e64e87a0ea256a73ed0750f6d324664887b8a0d3202c0cd848f20d206627f0cfe11cf940ae3da929f18a541d683a87cf0f9a40ac3e34ea983fa37628fdcb3f0c822cf2885d37d25ca0c8a890c6e526f9352e3dd8d4b1aa238cc8908f569fdb3f74a00502b82de41d481581f305de3abc8ba8fed01f61ee488591fb01d9442e0f980fb1fda40ac17790750f723abc02b87b509d23e2c6ea846f221540ae815816f0f7140ae81580fb06e61f1475492b71d0e32743de94451c5a1f44910817323324df437292af0f860e041ee82c923823ce47f5908d1b2e468c84092550ed23f3a815c0fb1fda07cc81587b50102015ca094feda88a38b43e880fb1fda31b481587b51e5605cc81982c522f931b60f98c6d19623fb4a228e87193a081c07d816f205605c43dc87b520aa313c1628f0a98db41d417b8e769e17020487480c300660bbc7854fed858a3fb2795c16f0f714666a0394451c5a1f440b9937d1f164aba7f6cfed20ea46647954cb1a0ea0b8c6585199870203ec0f98e87193a41d49c790e91f1632be6ea940701793fb67438c9d288a38b43e880fb256e0dcc3e28ea91fda21440b781730f720bbc9be942706523a4c95787c3195e46641c0838318da4ad27f6c0fb06e61f147548e87193a511471687d11fda05bc3dc4feda56e05cc83d8fed0f8641148e08d971fd53a1e0b982c502de1ee474380fb288a07f43dd8e2d0fa248840f98cfb256e0dcc3e282ef1d520ca49be90451abe4eec957917d07061ed40b08eeb1fb133eea2287b901f641d40f98cfb0f8a0be4964805f1f1e45d40e091fb01d933ee74380fb288a07f43dd81ff1c5a48840f990751d523cac9c782ef19f63e3c1948323038231ec6af8f1d23b236943e18c6d23f145f695b83730f8a0bbca13832922fa1f0a743cd4f1aa23a1c926816f0f713a1ea2281fd244205bc70ccd511a961eec3dc8f571c3238ca652d1a91f9d32ae9098cab1b0131b68d18e3122fa1ed2718d1751c61357e3e88c9f06123ce49be91bf27421d547238fce9f930bac7e4535ba84650a48bf8e11138a27744fe943714ba428c74f90b5218237dc8539213264a36dc9ad4fff85ce39da9add35326b539f67d78e7d1ffd3a0e7418d849e0f508c78394551b62357c57d8d069e471f141b98f229f0f1eb47c3531790364cee16287c720ea3764910933b22ea4eec99e946d20f2423498b92e5064a0c8c63683fb193e32943e88e871ec21de487292510f7637c41d283ad230a46340b98fe50f3e0c5463f816f0f723a6c9308f190f6a3f8c20f8e710f863acc64982291ea93a1e3e882c525ca0c941918e131bb248847d88e8705ce1d2c9a05317858a4cec9dd907ea677376491082c50f8e41d43db933b0f7a4c5c676907f0dc23ce4372908d0f863c5c3cc90e524a2420a676d2e51c260c94191913f0f320f8c3af8ced20f14c5e0b787b8a6770b1499d933d28da41e46ec87c71d26080c3e882c520fe4b947098325064644fc3cc8c9f05ce0f6c16d93cb262e1d7c6c087c302e649843da8f67007a030c62c8c5d252a44b274dc55d1d3639c49d8533b858a1f1c83a87b7267644fc7098f170f863d64372907e9eb305bc3dc533ba8f20e0c6ec82030fa20b143e390750f6e05bc3dc8eeb0f6a4cec7ac8cb727c54cee3e390331f760c8a83ad0750f8e1f340b787b902e607bc99d932b0202088c9108e2d0fa21eb48298d8b0f7652643ad916320ee0b143e1832328c23ef4840879d1c65526683a816f0f72362c3dd932b267604043e381ef0f9a088c71687d120a61eb40b9949920fe3fb49fe90451c9a47726c5d32b267641d408087c703de1f341118e2d0fa2414c3d6922102de1ee40b98d4121ca1ef4725949920fe3fb474993fd208a3934a3583810ad616546c58ebca46f501c91b549982024b94a4c91aca67745d483a87c726761f0c922908d19ba32740ed87cd0e9204049b182c104461ee49dd817324423bb48a1857d22494cee83a87c719ba32740ed87cd2656040411181731c5a1f443d682c527764cea66ed07503de3374080928e99bb1f4466e87ad0f8d337699590750f9a07bc080822321ca33748ba816f0f8e1ee4a34907f25ca5264623532ba63603ec9958f270f8e1c343e2805f247645d40f792a50f9a37640b792af255a05cc89291f1223a3bc494287b4a65705bc3dc4f278f8e1c343e2805f24761e243a491751e4e41d40f7932b1e3203ec6ef8c5b0b32483c0b787b8a41f41d40f78f270f8e1c343e2805f18b64a943e680fb251e1f44995920f191239c49939253057e0bd48e991050f8608d499086e5205e3434786933902e639a2929c2c5226d4c9e17093269913322405c80c1057e026c92990e898b741d495287cd01f64a3c3e887c70e1a4adc0b9816f0f7213a481987b518b6523c04092e51e620b143e1913724924384195523b9e4e41d40f792a50f9a4cac95b923b01f6377c947858f23ee1f1c3e88ef11aae))) (q (q (ReplayFast.packedGroup 6 0x7c4162933d020a3cdc9dd8383070205943e38de7271e1b946af91d128a61f0a654c7bd078a32a476b53c59fd24f1273ed17f1c2227144ee89f71c3e295486690c727e250a44fd8edd14b23b3476d8dad1db2297474f90991b522c4c73e860324f13a362b18e8d1e514d1688e9345259d388e74d8f0b228145363da805b2299397e72f87b8a15b428c8568e2314b242dc85a8e1f14aa42e4a2c4ffd8f8a3ff48798f891ab5437e05190dea6630264735516b848e45aa6b3cba5060a2e8a8decec9237a1f429d4c4132239457e7f991811c2238344ee90cd14aa38846c68e1722be3a14502945ea78b40b43dd548194ce168453250c3a31a1f12710d0ad1c4145ce9a98e40a7d313c46af858ea1531f0c114803d04f20b0c789530385d64e6a9b0c7cf1d364d8268bcd17260539065968e4121522ed49f48db1189a380c8b98ec92185500e05290e91ece0afc17994029cef0bcc73b4d038f7a340ca4054218f6a13cca1052558152495262bcf411ecb02a47b252c39fa236329b0c7651f5151d67389474a8c74024a3153578c1618447824f61a6fa1f1a723ce471ec21f3a72ece5d0f9946ee97290569d1b39743e6530d8f7a3c2c9865027a11a02e406181a51016401a72ec58d1cba409c74691bb232e3acc3e2854b03d245d47ea8105267546ee746902702de07a42c5917523761f3c3a49356a37705948025257858a41e2746c1e9204e162c8ba8e8d0f9e1d243e6816f26ad3a367468e5d24ae1f148dd93610f6a047c0f491750b0a162c77f81990f8e409c0b9816f238a1ee43728d9320f6342c0828fad18da4b0a746c7c31cba495c3e291bb26c21ed42c691971b9600f4746822f023e07a48ba85850b163bfc0cc8c57278a1f1c813817302de4ea48cc810505864ff416d9221018644948d88e1b1b02359c70c8ca1237e4cc483553a982de05cc01e81e90f8e466408282c327fa48849d480c323064464892848d20d241ac70c8e94a37707a43e3902722ea3adc082900502de05cc3dc93fd20f646ec99b87c2a4af495c3e787cd02de07a43a490270b1645d49abc7b90f9e1f1c16281051bc251a40b993572596449292bd25703ee466292bd25724420dcc0fb87c71cba16342c2858b22ea4014a07906302ce05cc10d816f0f7241d4101820b0f7a451c3dd853f0a7642047ab87491fa941d63dc858d0b0a162c83a8e5d232e337c3e390270fa2352c75487bd228e14fc822853b0a72420488c912519d6336c86e8f051f0a34547344d4b8f7216342c2858b20ea45d43e68d4b1f96423416290789f971f4481385851f9647246a19006a4af047c3da8119032a1f1c2c5917502e6086c3e687b924ae4ff488c50278f8e07a481387cf0f5a1f443d9874b0f9a39742c6858b22ea05bc3dc82c528d241e486c908d0f764e4c78f8de11dee04149108ed1208211fc9974f1fa04e1f3c3d687d10f9a45d472e858d02de1ee416290d90f7641e41ca946d22aa51a43c091971b9616142c5907519be1dfc3a4874b083e33ac20a87c30f6a0d4408f855f224a3d5c6d18d851e3e4c546ce92f319fe3f9c38d910125ca194c7be50278f9a16142c591750f0605bc3e382c520f242343dc946903da378408292211daa38fc9c993910906105480387b5034a409a743c54d1faa3acc3e24e7d9cfa3a1c9ad4db79d0e36dc73e5075a0ea4e5262fce8718bd33be83a8ceea8bf3a1ca2f53d3a7a639f29c3d3871cf934d669a8e7ca45b48b473e548ba91639f2810ce8720415256a4a8e7ca60f3a1c9834c77a0ea31da93cce7d1d0e49e29b4d3691cf933de67b8e7ca7f34fe473e52d9a0ea4b62940ce7d1d0e4a027a9ce871ea550fe73e8e87287d510e73e8e872885432e74390ca9b5f3a1c6d752079d0e481a9b9d3731cf936367438d8c9c1b3a1c7064e119d0e38426e1cdc31cf93a2e7458e7ca6cb4d9473e508fa11e39f2a04d4091cf94fee9fd8e7ca1eb43d473e509fa13e39f29d3d075274d4ebe9d78e7ca6eb4dd473e5385a70a39f29b0d07526c1413e8278e7c9d633ac473e5311a62239f2994d3291cf94af695e8e7c998f41d46635113a0ea444a748ce911cf94a869508e7c9fe73fcc73e4d019a0239f278bcf171cf93e4e7c98e7c9c7b3a1c71e50d5a1aa39f2832d0651cf9417682e8e7ca763119c73e507da0fa39f281cd0391cf93ff67fe8e7ca0c7418c73e4eeb9dd639f2774cee91cf93c4683a8f109e0b3c1473e4ebb9d7639f294ac42b1cf931762188e7c99db10d473e4f55885e39f2649c69b1cf9453e83a914e9d133a2473e5141a0ea4502759c43d1cf9498634e8e7c9d371a6473e4c7f8d3e39f28c6c4391cf9461621b8e7ca3f3131c73e4da5898639f28ecc4691cf93c7623a8e7ca593210473e4fd988c639f26afc46f1cf933ee24b8e7ca08b124473e52b5894a39f2785c4991cf9526e2498e7c9ee341d47b85115a0ea44528cbd0752225444683a91109c934b941964d659aca1d4c899534b8fa21d249b3856b1f0d4a8e83a92a2a5d74bac73e532d9cfa346c68f8eb70d3a3a2499652518f721f1c73e8e930f9e0b1479b931b020a1b943d687b30db61b843e187d11e2e3e3489387bb1036088c8ef83fb24a2080c9a58e631c921ef42da9196a8b71ee41628105292e384c3e387c30dca156483050559cfa3a2c3e287b9020a1f3c82a949719ce) (ReplayFast.packedGroup 6 0x42648a08a591b524b2476690af12523b6c9458dbb1b5a36348538e21245d34b66968d2b1da1497e2b1925f2075436e68e8d1b1d761652893d31b224d489e3e787c70e1e15643d6922721b649ba767c7bb0f7a4c24767511ba23649448074ef78f9e1eb49b04c6d8f8e3974636936119921f3c3d687d102de1ee40b98ef71f4531b663687cca76b27744fe4c6d98da1eec95593b521b2339c3e84c6da76a31b40b787b909d21ed43e3857f09d605cc80092ab199207a49a281051bb2392c77c91df1ac645f43e28f2325da0bac3e1928323b644043c29060a2fb1ef43e3917d23fa373437f91010ca6327432c8f92a2fb423483c53458fa205bc3dc8c6d09d21ed427584df1de205cc80092ab276a07a483c946d211a1f1c9a2810522fa37f40448e4f244206642829225230e4bb4a0d5345a76a05bc3dc92ab20f21f4463684e90f6a15fc26f8ef102e640048199344a30f48840b6937d25ca0c948c38c9f1e01489691287d0a68b42340b781e9020a45f46fe80892442401c7cf9027090a120c01e93c10f861f149e5805b25da4d147b04c6d82e605bc3dc900125564ed466481e91cba04148be87c718da446474892c71c7e44942cd87bd28fe3bdc3e8907927224d7479787b501124f729c8c7c7020a4cbc05c93911cea49f48838f6098db07a466481050f764a3c3e88ce78f7605cc95593b519ce41e4a36924f18d944d63e887c70f5a303460e8bb1226931b60f487cf276a31b40b787b925564bb43e290010f8e397498a87b51cda32349ae810522fa417c9db535d8f7213a49ae4c8d8f9e32146468fad05b64adc8718ea521da51ca98ac7c70f9e047c0cc809700fe4c547d682db256e3a949be919f1c9131b63e781771fd631b47d6921699cf1eec0b787b9255607a467393b5255a41e477884e91bfa1ed2673c7bb0f8e39749b087ad020a339a956d2ab276a400486c87d102de04148be81730f8e1eb498b92ad224937f68be8089033a4f727d1c7cd0f8e1f3c3de8fa30f5a1f44427816f03d2332495581051bfa37848ef87bb0ac63a442758d631aa644047a191270ec6493472d9163260a120c7274d539e7214546a94e918ac63a443da8e8d0b36455c65b92c6a0033a4c95593b522a94aae16287cca83f0b143e65445858a1f327afd423214e341c8cd92d315f62be46c186151b0d32763dd85631afa420a6a7c2c50f99497e72e859aa6131ef42b1908f209e4c22883d2ad220d392e40d928ea79b07749c687c69ceb04149728e74a8973754a0380b8a2ef138c2c790d522ed3caea0182c5020a3d029b9ccd1036d4d863e793610f7a4dcc79587bb020a07646ec92210406332478c8e47289605cc0b787c7279a392c92f8eb70f721f14383939b250e1f0c6a786e524954dce3e387cf26e61f1464e817302de1ee47af9445283e415a7afd3610f7a33240ec817302de04146a087bb0446080c3e88f5f1d3a1ed43dc87cd26e61f1495580892002458a955d2ab292641cc77893610f7a07649b987c50f9e059c69893cf24be1bf46ba8eb71eee40d43e14d31a49a458c6d0841f058a39143e183511a614d163dc91e902e64d12800c415083e1ed43e1811f20024782857d0af1bee394458453619f4605bc3dc4fa39f461f329fcc20b1c593e8e7d187c70f9e4fe48f492b7255605bc9b081e9199248343e8817326e61f147ae913f28963c6474e87b529264034967807f25e24474162841f1a621f0c1a88229069a400481b52f18f8a3a4c37292f10f8648e481a52cf9d3a1ed408f87c5259e458a89fc7c726e61f1489f82c51cc944fe3e387cf27f21c1c0b7936103d2332490687d11eba44fc9658de0a27f3c641fc8de0a7f31f3c3e3817327f244fa7d1d36103d2332490687d10f760414947520d82e61f1c9b987c51eba4d843e7875f241a392c38381e902de1f347d18de1259705cc10d92cb1e2e1f0c20f8d789f471f3c66487071d6e1d7c78c82c51f460414a4b8de103864f543e1922125961cbc78691db19894d8666487cd02de1ee43e7817310361f1c9b98f5d0f8a4d8478c81051bc20b14a258f17251a3adc3e190fb27aa0ca437292cb07f21f44819929b1e194d8666487c71eba05bc3dc87cf26c2423ca03907329161eec82892a721023ea487b92611b0543de0b787b90f8e206c082924d251e37643e8922121ca43dc8198d649f53423c3dd8cc9280e206c7d4920120aa041c1115055a29e16c42ca4d0b9d26342a955c7cf0f8e1c3c3e68105262d4906920928b0f753c5e1608f16a6434c8495552d99d664b6264bcc97017135864a189411fe603543de50a99d261b9485450db8f8e1e1c78b90da9ee726f44dd8ded1ee5379e16280bca4a349443dd8de70f9e1f346b085170a2a146c749905526d63424911945b22da45d49f487b51f1a1f4495787c521521b8c79f933ea55f1f3c63f92af1d15516e16287cca6d71f342cb917526d541563e68de70a2e146c79f87cd24a21eec6f385190a360b149dd9054a4a335846f387cf09ee488c3e685170a32146c16293bb24a23a2c89f945b0f893cfe16293bb24a14abe42991269bcf379c3e685170a2a146428d8e930f8e4abc372917507060dfc3e182c91f1a3cfc9e191cd0f76368c7414de79bce1f34a2994690f8d514e8ba838321a9379e3e88de70f9a041498d87c70f5a4c5a6f3c7cd1d26)) (q (ReplayFast.packedGroup 6 0x1f146f0820b03fa48843e887bd0f5a1dac785915918da4efca388e77246e3bc490d4e779992378410587c70fa207f46908d1d24421ef43b5940918da29346de816f255650dc70b87c505d6299c7858ebd28fe36740f883730f5a39dc84e8bf1181a30748f38bb1151a08241038ac5140a2cfc6928929020a43a48598171235202ec93d8fcf1886472a90dc3731c6248dc3da84eb00b6486a6f0d43703e23782a1bd4370f7a07640fe8de0a86f1f343e78e170f8a3474692943726c23ecc0828e4b25024aac3e89367211a32c49f24fb3820a1f3ca1b93611a4a347470b87c51f660b143e893671cc64234a3154378f9e50dc0828e4b0fa21eb43e35437a86e1f3a6dec1051b7a1f0c70b87c504f234f43e682c11f920c8c3e78eb70eca449c8ba90d90f8e3ec43e84dbd9a7a385c3e28dbd16221f347e48e9b0eca1f3a74dcdbd1622385c3e28fc90f9e3a6c744912722ea4d8c9f687c69b7b36f43e3816f27d942ae0ee8d409b7b36f40b787b89b7b3a2474d87cf19922b1469e93131ede4604708928b125236ec7068dbd28563e444fe900314be383c8eb8a8d215643046368a4d14b242dc84c8da9215e385c3e287c728061ed48c28d5f09e234ec5948c1d17624af420c86e50ab250843e68c0d02de274c88693bf14ce33245628f6f230238447068dbd1f2227f470b8b3f1a4a34748de8d9d07020dfc87493c5246236347628feca8073a2474d87cf1c2e1f146ce92ab1e82500c3e64e899a7a385c3e28d9d1d121ed47cd87e325563d04874823505ca3bec8ba8d450f9e3cac3e64d459a7a3a243da8e170f8a36743b291271e561f328ebc1dd1a813a266af8e889d6b0bcc75a4d3d9a7a1f327d8c7cf0f5a3ec2a3bd47723ad3ec63878fb09a7b1ef469e87cf03ba07f48cc54718f9e0bac1b694709a7b1ef469e8d451aaa3c8474d8ea90e1e1f1a754c1fd1f6207748cc4f219e421f443d687c69e4345d495590d89aab3a6c89383bf0fa21f1c38787ad0f31351669e87c71a8a3a6c38787bd03fa35548ba8f211f62077470b87c505d605941f84f218f5a1f4416290d89aab35540ee91989a8b1f3c3de81dd03fa38b269ec7bd1c2e1f146ce8d3d1a8a3c840ee8ea9020e4a8c8a787b5280e3caa790c7cf0eba1f4479082c521b13c863de87cf0eba391c7908d451a7a385c9aa8cbf197a3de40ec8ea89ef3041c190831f1ef244529aace470f9e1d743e88f210f7a4d549b9917526360e5c70b87c51b3a32040c48187030a4c443da8f491c6e48e479b8e93198236146668ccf1f4e4b9465a4c819c8e1f3c3ae87d11e421ef49aa8c8104260e5c0ec8dd91fde3cd463c8cd1189e06dc0819010a6e71ef41098397032606441c583891fde3cd462c93729d13461478591409bcf1f347148de6a86f1ecc3e34e179c2e07c4a1b87bd03fa38b2a1bc1f1199204146a094370f6a3a246ce817302de1ee43e38bf1255650bc3e68f9d1b5a082c91087d11c064c348d9876b1b6230346268c1d269641727cec7c703e23e74082803d0fc61f0c89b907b1b263ffaa17d2ab286e1ed40f88d9d285e04147168e291e8150be3e38e891b5a082c3e887ad181a50ba70bc7c71c2e1f3c10590e526d21f42744cd211a4a3a246ce8d1d24ae385c6e1820b03fa1f443de876b1e160baca1b87b50f9a3caca038cc72282041c31d913d288a46a27c1c03d1f0631226e1c7cf1b861c343e34dc38f9e385c6e1820b0fa21eb43e34dc39b864d34a3e87bc9c2f0414940c81b1bb136b6a038d211a4a3a24663810703e2376292bd2570fa2082c40d8e2ca167428c7b791811c22274c70a8e0114ba42ac8608dbb1c1a3e444fe900314b242dc84c8da9215e349468e91bd1d9a42cc6d69281214e26f44dd8e1727e204d486392d913de34dc4f64fafa13e3eba6f4c7b90f9a36841cd91c11e721f0c32b8de926fd331e68e8d21198d495e92b81f11d0a04147544e8599921f340b789d30f72495c0f88ac50f8e31b45268e85167a466c6ce87bd1e161daca1b8d290f6a299c8ad81071b7e4a3c0b982231d7a2ec4a3f92ab1c523d0424592c320f23cec79c8f09246e4eac88e52c38f6a3dbc8c08e111c2a380452e8d251a3a46f46ce908d073a068c7e78f67137646a406189c505ce00f44ee8d81162227f499292c32159456e6908d251d12367468e8cc7255604148cc8caf1c5306947b454379a4234947448f0b1cff46346af91409c471ed48c6860709de3f5a7a4c7d104163d2292bd2571c461ef43e687cf1e661f1c73f87ad286d388e0ec81fd1c59495e3e7936122ea1f343e3870d269a1f441cb9256a86f3ecc3e852d98f72274ca2f4f9193ba277c4e98f911b193a166648a05167a3a1496c87bd02be04146a052d982be4b640fe815f1a4234947448eb31e16450496c922104161f443b5930d0b0629346948a67158a05bc4e98bb1286d3a165028eb31a4234947448e171d0a07640f887bd0f9e3c2c38b8e230eca38a43a4858122b53a165028e85020a376296ccd211a4a347496c81071bb13a167c887b91c2e26ec4de8eb31a4234947448d1d2442082c0fe81a10fa21ef43b58f0b25b245648a081070a823a146ea94071b3e030492894749db70e0c3e654379ede46047088e27138a27744fe943714ba428c74f90b521823acc8cd8d211a4a3a2468e91bd0f7a2a3478592d92006) (ReplayFast.packedGroup 6 0x5bc4e9942913f63b7452c90b7216a2cf45d882c723b20f8460e83df07ba05cc9ae8ee11fe6423c98787bb14ce16548d591c11d9a3fac85894051e5642bc7e893ad1b1a4a6476590c5217a40a49f890c928462c1c59b90bb274e4fe43e853a797e2476468d93831ec24e9c7888631263e2ca485f8b3126a63902770cd47058e05cc95b83dd0f7a3be608291bb1df23d843e8523f82de1ee29c1c7c7020e460c0b98f609a8f351c1b987c49a8f3b6c8ba8d470f7a423c3dd91d91a3a346c68f83df07a632f41ee92b719264fec9c190e70f8648fc10587d11dc205cc7b08fd326693b868ba908f0f764adc65e83d307be4764649938321ce086c91fd11102e6041c3e391130c7a3d8488087d1247e3b8471d4d4787ba4adc6a382030fa24aac6e8c1730436442a6a3c3df233135268ba8d491a8e1b849268dd09bd73844a1e51eb83fa47aa6cbcea5077e1f440b787b902e61f1c95b93fd255646ec7b04e41a1363902752c1dd1fd6501c3e3836f1c8a3a940b9816102b6365c3d687830fa2080c6f58c6d0b29365e0b787b903ba0dcc3e287c7280e365c83d93770f861f4410193891df247b405b8c74a6ef1f1c63693fd20a24ddaa26c6e11ba141c674986e520e21f0a98bd0c11f5e41c29e6c1051eea02e28bbcc6d223705bc3dc92ab020a05cc88d8e7122ee512c8ba93cd262d36de8bf89c513ba27dc70f8a55219a431c9f893291b024c9471e8db7289945ce6069172999333248554e41981a3902a38d4711cf936dea388db6a60f51c49835279a8e249e26e3d4711b8d510ea389442a04b30348124dafa8e236ba9f8d47127e150066069400996751c46594fdda8e23f7280ad4712029479e60691e69a8333246a0537599924dd2947ccc9251d3c666648f189c7b51c471e4c4d981a313284ad471212942fea3890be9df3332477c51119992088a634cc6921b151de3a49476a73b4e749d791109b3b46c46ce4cb19cb241e2a19c39d0f9941be1c987cc9cb30e543e6549585561f32768c3970f993ebe1a887cc9aef0d343e64e1187021f32860c37f0f994fde15f87cc9d1f0b243e64f5fa37a3d7a7fed2b51ff932ee65d87cea217442c3e34cf799ee1f3a64ecc9d0f793e1e7c387d0a237446c3dc4e8d9d1a3a3a9c1cf1d270546de64991b69be7391c6f95097a12e4fda80ccc0d20314fde60693f6a16b51c485a90c09dbf51c476f90c09bff51c46ff90c0a2ff45fc7084e079c0e38428c0d1811c2142c6a3890b0a8af51c4a2b53ada8e24eb2a18d47128614ea63dc8503275147be3e384df249a46fc88091ef1aee3eba984d22104064c2476851fd8f764aac6368105250248841018ed123fa1ef42ce92bd292a1ed47a0938b1cb23aec6c1874b0b2939e673c84e32139364e8469175255641e28e2cc7f238a1f1c0b98f330f5a364c3cc87c322ea4ff483f906f286547169b487c6a86750cc99a54798f8e1eb4386947927fa41fa9ddd28124424aac8ba90790f8e0ff47c384df1aa21eb43a5908d1f9e05bc9dd91c519621f140b993eaa38b07640b991c49963348c658537d8f8e4df49728e131caa3d8c8a05185a30a4aea98bd2ab22aa3a4c83c87c7020a31b43e684e3255605bc94093170fa24df47d892e51c26465c88d8e710916319a98bc39704061eec81d87bc9f631f1c082937d25ca384c72a87cf1f621dcc98b51cba80e472a690cd211a3a36f4a0487baa8ef51dc3e38f0d1c963a1c3de87cd0f9e45d498087b90ab2138c16093bb248a423472e81051f921f14759871321a61534880910b03e20594940929d1c26503c9108c43282616bc8e54e8799921f1c3e687cf22ea4c043dc855909c60b049dd81dd271a3a1c88092e5020a46ec8eb8fc90f761f147e08ee52232196432992c7248e449429a8cdb0faa3edc6d28c669c9705cc7254fb39f66299a725ce4b0f8651dc3e787c7020a4f2c78693bb22ea44040f8938c9c970b143e6511b89c6446aa09d413228151de3e682c5277605cca3b4fb3835229928e5c4e30b31310e0829371195d3bbea388eee9f8b26f47e289baa1671dd47a681f10f9d33f69228e7719f9349675b82eb21e542760b787b8a3d331b45265317820a4c5c3e6533b820a4cec3e65143a2861eb43e351438f7642342ea85632286041440d87c723d24cec3e6521b8f7a1eec2ea8ece99d7449488c8ceb19b6481291bd2f7288d4a86910820b04063b443de92a1193950263de85d5281150b609d942c9cef1f341cb9244a8e333245624da99e3a3f648de4ee9a31a3f5aa23c7bd151e478ca234c75a8fe31d477493a499ef07744a0922d03820b9c75253798f9e07749bc4d239a4633da858d0b11b514ed670a8e0114ba3a7c85b8a6714b23fa476e89c527693cae8c08e111bae50147e8945ea38b49dc3dd81fd1c594e1630193849f8b142c7e287d49b3b1f1473482eb237532ee7f58d851976059a959c7b90e1a441c79192b3223948168228cfb0fa248147824c69858a1f3298cc7c316224c6290ad28b242a1eea6f0d18509ca153270bc1f1041638b2a1bc20b1c5936f63e68dbd286e05bc3dc8e171bc21f0c3e386e503e204149fc82c50fa24f2c8198c689c2f37843e187cd286e05bc3dc8e170f8a36743e381730dca47147958c910f693786a1b87cd1c2e1f140828fc89b7b1f346de816f0f7250dc0f887c71c2e)))) (q (q (q (ReplayFast.packedGroup 6 0x49148468d09253a1f42684c7c3248a4bfc88f83f5233137864f78e53140a3b647f9918102de274c70a89fb1dba297c70787c70dfe1c2490889c513ba27dc70f8a5b216e42d47998c1d10961ee40b992ff1bc23abc88f92d1194e34248c68f5519da18e431f8b291d1a1eec5338ecd216242bc9fe912521fa41e486c94330fa25004659cde3230248444e289dd176247a41738d81264a3f446c68cb317462e9418f86ab0d5a33243ea8d01248543f61638fd321f9342679992ff1ca605bc3dc8de11d5e3adc96889ef140a3b647f9918113a638544fd8edd14be383c3e386ff0e1248444e289dd13ee387c52d90b7216a3074a038173222645040838da523f236fc5d891e927fa295489290b91cb61eeca40cde30f8e4a3c66491470fa250045469457290234248579431219a361c86385091ad64fc469c8f051f9e429c3558ba29bc345d476d90729ca705cc7298de10f8a3acc755854c9bc337848ba8edb21aa05bc3dc4de19bc24bfc93a4e5389c605bc3dc51e7a03e479a6f0c1730f8e1c3c6f084e302de1ee26f0cde10f6a4bfc2a68eb31ca605bc81a90ce9bc337840b787b89b6345d476d908ea1873abc9df8eb72185351e723875f1f1d430e8619112a5ff4bfc0b787b89953041c88883fb06514bfe95592ff0f7632a46a3924f02e636c43e892b7214a3d849728f970f864c0488c8e7126ba1ed499bc105266e4dc416d8f67018532a697f8a670f761f1c6d887d1236631b495581731952501c8a98a4d21463fcc8c08d47256e138c27484eb206628143da81f106d20dcc1b7916d0f8a2cf47b992191762493c93990a528da41e47f294271c4e3b644fd89f71fd61eb43e18b1314ba3b7470f9405183a4c0474f8a5914aa3f44a0089d3216a3b348668d8d21624eb476590c5215e4a6481493f1217a4324a118b07166e42ec8138595254e3d7c6cc93a705b60414880cf671c35409e27487b5255615f47168105248e488476a8f67204d4bfe9558d4703e24bfc83c81a91c594bfe654940724be351c0b98db10fa21f1c81992b706e61f14a1387c3260217542b192ab25fe440432993b30cb23c447c99145090644729d9c10723f2384c9d9850309fa33ba9d9d3b322894bfe749851525fe448a6a7d2210406358a6d8cbb11b6229946368a4d19523fcc8c087bb252e501c92f84e3140a380452e8e9f09d60dbc90c89fb1dba296476690b106e62cf43e287c722a646ac84792bd1fd23b24955817317e2351c95b8d4f2442080c5468d632862509c94c87c316264c0497a89d31fd63caca0290c71fa24fc46c6920328462c1c7658b37205242ec86490bf26a62ccc84b8db31c124d1c92690831ad2408a84bd097203230747fc8d932435353e0f891989b634aac6a390d898c33b446305273a3023dcc4e289dd1f22274c7e8940524e5480e90192191b5e36c26cbc7c727fa05cc7b04ca98f7a351c6548d97255651b2654cca906e61f143e887c7256e353c372865702e63d826a7cd4719521f443de83d906de0da43e3816f03ba4adc3e1924527fa353c17382db28da3fac72281731ec24d749728105064a058464f8d81031640ac8964ca9995241bc72c8ea49953351c630d2ab20f13a963de8203077e07746a3836f1d4a39141f28c6119520b9c6c04dc78f7629947f48dc69a8f3b6ca0391751a8e37941ef91989a8f351c76d91d906e62cf43e28a05247e0f8460e83dd22ea4adc3e89401197a423c8f58a651db645d48478a8f1c221ef4916918123fe05bc4e993b528ae478c7f4942913f63b7452c8ecd138a27748518dff215e27dc70f8a55219a501c82387c7287a4aac5d88eef25a642040b98ef8a8ab46f4a2a8e351ebe1b6c28287551b064f9c5894cbda3b20f8460e94010fa2351c76d94070f8e0dcc59e87c506d2281491f91ff21460f7c65e83dd22ea4adc3dd8a671ee647ac7f9948b1f1646042ca92a709d640cc71389c5237a486470089fb14ba3b7474f8a591dbe3b3485890af1bd22a34a1892ab020a44440b781731ba2274ca13908113ba2ec496990149bd333242d981071e2147ae6a387c706e61f141ef83d30f7a05bc8f5855f1fd64aac6f451d99a8e45d476d90d49a8f05bc3dc523fa47e3b6c8ba8d4721aa0dcc3e287c723b20f7c9878a051a3e347468d93fb197a4adc6a493c5265a46626e3cd8d1b8d4cb68ff815313da3b6452e90a302de274ca1489fb1dba296485b90b5151e515c85787bd0f861f1c1b98b3d0f8a05849ba83df07a64cb41b48edb1d2636641f08c1d197a0f748ba92b70436080c0fe87d128021eec53291b3208e3b34840943125a62ec4a35929920364aac9948b352306460485d89c513ba511c80a93f124262c1c8128feb031644b462993d31ccd4c3e8ff923f1db645d46a390d5140a054c4f68ed914ba428c0b789d3197a4adc3e383730f8a35249e2942913f63b7452c90b7216a347c68e8d1b27f61f0c59e93751d2647646cc83e1183a0f7c1ee8ff3211e4c3c71891810f76299c2ca908123561ed44e291cf1d9a51fc96989dd216227dc8578e1f2036295486693ad25322cd485d91990436082c0fe9401151a431c5d891a327e24aac6558b07204a3cdc7f581a31f55351e0b787b8a8233684a089024a47f47fc76d9175247e43545028cbd256e1f1c1b987c51a92486476c8a5d21464f146a386830f86) (ReplayFast.packedGroup 6 0x299c8ff90d5140a41cc27590c124323fcc8c087bb205a389c4fd8edd14b23b34a0385951c621ed46de8e17254e386c7c087c31e4637a454694311db229748518e9f216a42c48578b1325562ec4778948b03e205bc88883290646274c0b68171041231ec13c9093167a3f446c6945f218a4fc47dd8f3320ca30747af94009f7745d484787bb03e205bc4e987c702e636f48398e1725560c8ca0385951c621ed49538e1b1f021f0c7918de9151a1f4481984eb2182486486a92ff1f7634143d68f8e9c374bfc3e881f10f8e45d46d88d4720e613ac8609219211e1eeca4594070b2a38c43da92ab21aa05cc70d86e50a42420479c87c3020a274c791911119921bfc9108a8d1a0a3e1c7c74e1ba2ea423c3dd87c70fa243540f8940702e647fc502907309d6430490c8ed914ba428c5338e9f216a3fcc8c0902d1c4e27ec76e8a591d9a42c48578db11c2240cc77885951c621ed49558bb123662fc470d87ad183a5004082816f2222442c66483290646274c0b6817104121cdc5468c7b2862424c94c8fd1217a3634a2f8ecb218a40a49f890c928462c1c85f8b3726a63f7c599943d242638ac83287c5167e3c8c84d87c322e6107c93d921d006600348a6506583e24bfc6f08c931c7216bc83281669c374aac73492e5020a0c8a6d8c3e3183a500417382db05d61f148ba907309d6423c3dd8dbd280e4a9c2ca90d5140a38c43da8a6725562ec48ff90a31fe646048609219205a37a476c8e27138a2a3452e89fb1bfe3a7c76e945714b242bc7669431253242f46d88f810f8605bc4e989dd020a27dc70f8a55219a431c9f88b071c3601e49e38f669b6345d483984eb218248640f8816f22ea423c3dd90d5280e05cc17587c50b2a37a45468a6723fe28147f9918120e613ac860902d1c4e27ec76e8a591d9a50c48518dff1db2297474f9457215e27141f18c1d28022cf41738eb70fa21f1c819948b254e4aac71889d313ba27dc70f8a55219a431c9f88db11b4a47e4a1b841f0dca509c87a911d23621bfc8df91bd1bc6142469c9134a86f2ec43e387c3162644047af8b2925a6439c31790810c663d826d8cbb1229e444c2d78de1284e1f0c58991011ebe2ca431a90e69a0b430476d84eb205a34142b68e311b62299c7089407140a0f5c60e943723d23fcc8c089c513ba27dc70f8a55219a431c9f893b51c2a27ec76e8a591d9a42c4a188ed914be383c85a90af09d61f1c9558bb10fa2500481994270f862c4c8fd8b3d1ebe324c8808b2925a642047b093830c62444a880c7b51762429c5d18ba51ace0c240829100a3f709e482b4de193de394c5028ed91fe646040b789d31c2a27ec76e8a5f1c1e1f1ca0392ff1e661c2437f8c1d242227144ee89f71c3e296c85b90b51bc22cf48fd864325120bac88991411d5e3e3c5d8810724da3c2ca4d917523fe36c40e18a550f76299c54690b9288a4a3c86694572862431c19187d1280242bc94c93f104f242f459a94230f862c448db93489bc327bc7298a051db23fcc8c0816f13a638544fd8edd14be383c3e386ff0e1248444e289dd13ee387c52d90b7216a3ccc60e87b9280e4bfc6f090fd22ea47fc7088edb218236c4718859514aa1eec533856d1bd242e492690cd151a42c46d093ad218e42bc94c93f1217a2c1c8d58d8d1fa250149928d8519a63e3c6de8bb105b6484c6c08d9b27f64fe4933940099a738441dd8cd31762500459392131ddd46ae4f78e53140a3b647f9918102de274c70a89fb1dba297c3e386ff0e1248444e289dd13ee387c52d90b721fa47fc52a90b9216236c453390cd275a4a64a0387bb1db645d42ca8de9151a431c9f89423166e42ec5838e0f216a42bc85e8de11a0a46ac7998c1d17e23b2c81490c9217e4d4c599909b176246d48b98637165146d67298a0513de3fcc8c0816f13a638544fd8edd0f8e1bfc3849211138a27744fb8e1f14b643f48ff8a55217236c453390cd275a501c3dd8edb0f7245d42ca8de9151a431c9f8942326a62ccc84d8ed914be42dc8589299166e42ec5838e0f216a42bc85e8de11a0a42048d58f33183a2fc40b98bb122e62ca459391b50c7218948899141020e36948fc8dbf0b624a3ca4091c3223a1cc470e50fda88a41e479981731ca628144f7816f1fe61f1c37f87091bc21ee49fe90fd25fe3abc173911f194e493c6c0944525a2307476887d1280239cc20f90450f8539ce8aa86ff0f7249346ca8dbd17624ff43849211109639cc88e8b13162235b47c08105049a187c88883250bea48848048cfc9ce73b648c089d31c2a27ec76e8a5f1c1e27144ee89f71c3e296c85b90b523d2295485c90b1215e1ee49ae924d223a458c9928d6d14ce3f4457d90cd1b1a2c249d68ecb218a2c7c582902927e242f473990c91602341c59b8b17174642ec599901f063e408c6648a8d217d41167998c1d1ca605cc0b787c70e121bfc6f087b927fa28144f789d31fe6460490889c513ba27dc70f8e1513f63b7452d8ed914be42dc70790b5176243f476894010fa2423497f8eaf05ce447c653924f1b0247a452a90b9216242bc75b92d1280e105420e84110a264c947e8924d20663634a2f913323624eb48228a67218a4fc46c8879b0bb61764a1d4d919b2233f468c8ceea08b17542b185c11b2233f48228cfb1a32419a87ec7b90f76396c88e841f0f86)) (q (ReplayFast.packedGroup 6 0x467c8c08fd11ece3f3c01e8d951b5e46a4061937521be059c028919c9b4f1f1c0b9816f0f720bac8548ef89e4731a43de816f03ba4bfc3e28f231e1e016c3e181bd02ce3bc46d350a18f721eec8df86ff0eaa14148509162a5934b2463487bd02de1ee40ee919904061f440b98f750f8e1eb495983e31db646ec775926326761ed43e1870d1e454ace63487bd03ba466410187d10f8e1eb40b781fd0f7605cc7ba9079214a46bc74e87b525664cea964cc690f7a07743c187892675322e63487bd18da446a6dbcb1323d2510c6db8c8b242531a60f88c6902de1ee2634cc6d18d24b248fc92a721aa394c2d791caa54f31a408387c7254e4aac83c908d22aa4f5c6df8e1725fe369477884eb02ce444471c853f1f5e420c3e18c612796365c3e8511198d2041c88892ff1c2e36947788167037e13ac95392ab20f242349eb8c6d1b7e50643dd8ecf1ac6420c2b192d11af644e2a0ccc69020e444497f8e17140a36947788167037e2a3495392ab20f23ecc8f491550272274c7f9918109d6506476e8a591d9a50c485193b51dbe515c85787c718da522c0b98e9326ba4234a3693d71b7e31843e891f51ec23e1c7e792e52796442c60e911f24ea3eb419287c305ce500466a8b3d061a3ebc6f98d8507a23cac0a09189218e37bc9f88b272201369663492a72556455409c81731d26122c88c51f998d2041c0b992a725564554749813926ba1ed483c908d27ae31b48888dbf23f2369496492ff256a3dc4877903b2232449472b940f0f7610443e18ff719923c8c3e891591eaa3d846888d170fa93dc63e38e9325564a9c97f84eb232a06fc64e8c610fa247d47b09159279638e47d787c2a7af31b46348173020e44446df8bb123f236949648e1723d2428c9538ff323024bfc9eb8f712556455483c948b1d2604e48468fb313a64d7470a87b50f8e4e349598a05183a3abc88f92751f5a4ed475b82e703860fd43e28b3d1dbe493c5468d230fa250046f086ff0e1246fc6c094572422420c99290af138a3f444ee915f13fa400c8638a5927e23b34a188dab22823af47aa863f0c722ca465990a7224a44748de857d0912439a6d5ce9323f24b242d78dab1de2059c71c85391f5e1f0c20f935725d64d3a7b8c16f0f7131a66348ef11ee24a9c0f893b125fe31b48398eaf24ea3adc3e2914f1bc216bc2cc507398da31a47788f710f1241ca634d2a7255645547498f7103e21f1c0b9816f26ba1ed463492b3233131a663481f11c2e4bfc0b792a7276231b40b992ab22aa3a4c3dc8e5f0f8e059c7b88eaf24ea3adc3e29113198e31dc8a78ced0e1237848df85391c723ebc3e18f81083e4d5c9a74f7182e607c495392ff1ee21f4463692ab20f2436484687bb23320fd4984911ea92b52546584f7198da4a9c0f893b125fe3dc47578eb72226447c80287c502de1ee48fa90c325563c448aa90791d263f9495f908d07ee1f1c8198cea9ee340143e28c7f18da3dc4861d005167a1f1463481f1254e4bfc9d88a051c2e47a48518ff323021f1c3d68851183a3abc88f90c317623adc17387b5222605bc3dc89d32556509c9fe8e15276a4554a3687c31a123d847008faf21da50043188a5d165242d40b681712936059c65d81c9028237b46eb94051e5631bc6398a8d138a27ec7e893a528ae3b748578a5920423bbc8ce92131d4e00d4628916aa9371ee49fe92ab0f8a3c44a4d8f0b1de24dd481d91191b061eec7388d9b266d401695393bf200a1eb43e35005a54e4efc97f81f118da3dc4802925d1f6e05bc3dc4fb789d641ca7b8c1f1254e4bfc8fa87990e924976953925d02de1ee292ec7c727fa522c92e4c69a80e31a47b881f10a8e394a634cc6918da501c97f81f11ca640142d785450b2131a663487d118da501c7db9113229e07c4a0392a725fe394c757852f0a8616bca3b859098d34a9c63487bb1d1a4a9c63487bb280e4eb42a49112a75b4bfc636908f03e2401270bc16f254e4bfc3dc81f12762385c9d68eaf07e2405c7238dbf02e61f1c9fe8c6d2556397c828907919523e1a9d6d2a70f7205cc3e393fd26ba372c95387b903e2058c9d88eb725fe274c5028e1705b60b9c8898107250205444f6914123d23fcc8c08e1513f63b7452c87c727fa05b40b98dbf23f2369402d8b3d0f8a01540288e0114ba428c9da90b518da4aac72f9079211a3ecc76690b1215e493c6c093251fa24b649d69299217a33ec6308cc90412068c3e88a8d137647d48638d8d1f9e4fc47659423160e40a459b90c9217642fc9a98b3328f2122c88e5479a1364d4c95392ff0fa247d483c908d17e21f1ca3c8ce519d2344c68892051bc21eb4a138c1d0f862c4c7e1902323cd51e63e38eb727622ec4a3c92e50ca60c946c48ceea8f31f1c8d98bf128f2365c60e91bf22e6142469c4cfb99f647e46d287c50f763c6c74685051fce140c27e91bf0ca63ff2927d2ab20f242343e393fd0f8a493c64f87bb1e360c9474685050a0613f497291ee9c2f1ed495387b902e61f1c9fe935ca1ab07c497f9141200a31b486a52a7a54e05bc3dc52a79db64a9c8ba908f0f76385c6d852a7a2ea41cc275908f0f7636f4a0392a70b2a38c43da90d503e21f1c97f90c11c2e48643e88d471c363e043e18f231bd22a348ff81071e2216bc0b98de102de274c6828f8f0f5a41728ffd175211e) (ReplayFast.packedGroup 6 0x1eec92f87b5011639a48ba933d20f251b48a18df10f9e0eac761918b045e08f48b74e69a1b205bc3dc925f0f6a1f1c08292ab0fa23bdca3d93cb22f24fdc7088d9702e61f1437f91629adf35bc73450d9a1b21ed484e917502e652546ea94070b0e4cf468593cca92b05cc84e9175292a43643da81051eea4cf486b90791d2642349848c6902de521c3dc8e71007a454c88c911d1ab24a048fe8d4f25424efc9e087c4a61342748ba90d71eea41e484687cf261205bc8fe87b8a61342743e7917521ae1eec7ba9079211a04149849280a13b42747648bb121b21ed47f9918125563f6488d87bb14ca158c94b908f1fd2525c4948e79138a398486d8dd5020a281477884eb1c02449c74f8edf216a4884101820f151a515c85793cd1e8241f47388c41007a00e44e989dd13fa400c6618ecd28624e2c8468f3b1e6e486486590c727e2508c81c8d331a5a3a4c08287b522624d3c87f87c525ca016ca0e932123ca004c8a5503989d6360c81c904f261a35f460e8ff9249a4c64626538b8f76158c9c59039193942d60829280a237082c989c105250143660b787b9257a1eec95590d922ea3baa7c7d2b71d6e1e347c74f919f224c4a85bcf91216d432e7c890ca9b8f3e446e34c6d98da446a984cc6d26114ed67c893b4a147428c85a4edfa1463b7aa23cf91288d37fe8518dfea1b731b486d52d99f224b62a3dcc6d28f551c67c89470a92f31b42ca53079f224c1a93ccf9124f141466369050a2a731b48a9504798da411a847cc6d211d3f766368fdca07731b481d52bd98da4af271ecf911c7942567c89094a09b31b48264eeb98da3baa730cc6d0b2d3ad67c88a5499873e4452c51279f22297263fc7cf18fe449a7eccc6d1fb2330a9fbce1127ee3ad273ccc6d1cf137263e787491ded428e8518f9198da293262fcc5f1f221eea989d0a31bfe3b7c85b8a8ea4bf13a46af925ea16f3fcc8c090b7276a297450293131b9146a60b98e68a84b092c19251858f6a13948c250cba3023fa44e289dd13ee387c52a90cd2196509453251c5a38a46a48048e610f8931963e3908118c931fe63f87c5020a3dd4a4b8e130f861f1c372870f0ab23d827e9cc690f8e3f4c8ba8ef70fa204149408c6d280e37927e9c7c71fa631a43e7907926021ee4636940720a2206c9128e7721ca38b2912d3010f724ff463681731fa641e48469225020a4a02912c7bb18d21f3c3dc940720a2488498492250fa244947cf857d1ded439691090e503fa340c7c351e9a3d2510c6b38db698d331a43de816f13a61ee40ee92ff23323dd4082922103fa080410181ff02e61eec53287d11fd24b2460e8c8b140a05c43e394011db641e4a3690a524ea447c7579379211a1f1459e81bd05ce3c8c9ae90a10f6a365c94f92e52796059c3e18b1300a24672791ce330f713b6e63487bd02de1ee40ee8c8b0f8e3b6c0b98f2326ba1b9458987c3233207f43dd9175280e13a42c991170b3e3a748238e1125923074101940102e228143e88a6503fe08049108bb126061f14850918d25aa3f0c6f58c930c0644ec879873b28154b5663487bd02de1ee40ee8c8b0f8e3b6c0b98f2326ba1b943e19303167a1f145d8919903fa1eec8ba940709d2164c2b38b13082a4b548238a8f14ca47a450289d31fd250a48f189fb1dba29647669431214637fc7008a5d1d3e515c85792c9183a080ca0092ff1ac205148c089c513ba511c9f890a9270e3d7a981c105260542a63728b132152014459e816726ea3d7a791d17518d21ef40b787b903ba46640fe87bb1916501c76d9047218238449648c1d040650043e38171140a3fa43e88a6502e607fc1009221020a3dd44e98a8f25fe1ed479190a11b4e2cf482b8da31ec24b949e587c3162651fc8ce80511afd46763da803d020a0c945d891e921462a3c6ff94291c02297474f9457215e1ef48f189fb1dba29647669431253242f47e18b0516362cdc85d919d1a0e50e49f88bb5288e38144ee909b138a2cc47038b2718fa424a8cec1052426467403c9331018537ae54791e90f7a05bc4e987b91fd250a48f189fb1dba29647669431160a2c6c8518dff1c02297474f9457215e37ac91692371a0d51fe8ba8c690f7a05bc3dc81dd233207f43dd8c8b280e3b6c823817304061f4496487c70f6a3c8c7ba81052442428497f8c1d1c22430454790571b463d8497283250ca60f546d38ef1029e4dd42c9912522324d04a3f850309fa167424593af273a363c84f4da38f7a07746d38b3d02de1ee410187d1176247a48518a8f03fa29946ff89d30f763fa4a148a051c02297474f9457215e478c4fd8edd14b23b34a189299217a1f1c8d9940102e207fc10092211d261b9484093e10f86368c969803d166a42ec6e5942d02ce4dd46f5922d202a460497b542d951e1ef40fe8a6523d250a47008a5d1d3e515c8f189fb1dba2964766943125322cd485d87c3214637fc85790bd040206eca168e4512822c148129237a30248dc9f84dcb96261f0c7498eb7167a372c0288fe11f86502c582873b16363494598823321363c4c868831d176a2e8c70250579eea07743da8da7167a04149c78bb1183a466410194010f8e05c48f18a050fa207f453287bb02e607fc100922123d205bc4e987b91f1e0ca482b8ef91c8e07040de8c7b1d261b943708f391282424ca3593e10f86))) (q (q (ReplayFast.packedGroup 6 0x43640b787b91cea1ed495e87bb0fa23f4c3af87cf18d2357c8ba901d20f24c343e191c11c8e07c49408ef3281e3b540ce81a305ce3fac0ad81531bce360462a91649abf1f1c86c87d11fa61d7c3e7816f0f7239d43da8d5f0ed2391c98687c3292e15ac2d8908103e24a0498187c51cfe3adc7c78dd09ceb1f1c98687c321b21f447e9875f0f9e31a401e8f41289602e473a93030f8939d686c816f0f721f447e9875f0f9e391c73a93710f76158ca3d91a72166365a7e9d30d0f8643643e887c725563f4c082904d0f5a1f3c98187c524be1eec7f987b5007a3e0c7a080b9195a39d49b84ff3a1b205bc3dc8ff32302274c70a930d0f863f4c4948f1d0fa21f1c82687ad0f9e454470892151b76383462f89fd2006330c92f8a671f2242dc76690b1215e04143dd8cc9151a50f48ba8c1d26061f14a008173167a4c5c9558bb11626357c2748e6d292e4f1490c856b1b1a49e47ee8a0525a61c4c840937ca4bf45448ba930d0f8604140b787b92556497ca3d87b5007a512a8a8d0d90f8e4c343e18fd30fa241343d687cf02de1ee40b98105250248840f892ab20e241e476a908d22a21eec2b1925f0f6a491c62b9006a2a34c343e18fd3020a43643e387d1209a1eb43e79281244221449559079211a454499e8f1d1992069469180bb20125092826d30d0f86041486c87c702de1ee49558f1d0fa241343e7936126d24d9c3e29143211a398c9cd82e525024d049f2504da1b21f1c98687c302de1ee498187c51b3a05cc082928124424aac82691bf0e12137c8518cc91c3141363e3816f0f724c343e18fd326061f140b9810525564134370906b25ca319c738803d0f6a357c711504da61a1f0c7e9810521b21f1c0b787b925561f448518cc90f76497c3da803d18ce512c8269048a1473fcc8c090d902de274c70a930d0f863f4c98b87c70f724c0c3e292192856449c4fd93c5138a27748018cc3216e428c4948d9d1d6628147a990b1215e0414940922117623c745468d211a4650c492091bd1b062c2c6dd92d9218e4fc4a1191c524d21eec5338cfd260e45d4a00905d1839471678e91bd261a041486c816f0f724aac5d88b130fa247146978c1d15f6341a759d30d0f8605bc3dc93030f8a05cc08292812442138c8bb8eb321a646e26cec16f0f724aac3e886db0e3e3672683cd0728013c763e390d9261a1f0c78e874b0fa21eb482e8ef726061f126cec1731b393c7698687c31e3a45d474792450f9e4c343e18fd31b32041498187c5270a47440f88ed49e3b1f3c86c930d0f863f4c6cc8f1d292e158c3dd92ab020a4c0c3e2938518ce02ec97290e9195a1f1c9b8d37102de1ee495587d103e24c4c0b981a527423ce47b05385a61a1f0c78e816f0f7239c401e87b509d24e12986c1052619348686c87d10ed63482986d0d90fa24c3463494071dee1f1aa03d0d9261a05bc3dc940718d21f3c82887d10ebe4eea986d30d22ea36f478c90d902de1ee43e386e50fa24aac7ea922727961eb4705530da1b205bc3dc8dbd09c64c3478c87d11fb231fc0f88e6f233205943e392ab24421b949e58f610e261c3c380870b0f8a4e3c78782eb1c52391c6578f41265e46e43da918527a217ec6524dbda1b21f445028dbd0ebe4ea40b787b913a63fcc8c08e1512523c649458dbb1c1a317c4fe9003198642dc9868a8d28ae380489390a3215e32149559313244249fc7a0809b21d2069c0d081a5242639ac53389bb1e6e4b94766943f1d2650c470f8eb5219a431c9f88f330f8a2cfc731921f060a1f1c89a8f8520661c640b9907f21f63194883856b221a45e4a4b4f338fa205cc7998f60a4ff43645028dbd27521ed46af94970ad605bc3dc92ab0fa21f1c37287ad1dee4f2c93f8f0d235136f686c816f0f724ea47ec89d31fe6460470a89291e324a2c6dd8e0d18be27f48018cc3216e4c3454694571c02449c85190af1b7a32143e887cf183a07c4a00817302da05c43e38bf125021b9410492ab1faa4f2c8608f61240e4adc70f8eb5217250c494c90bd17624e3c7148de7192e32bc7a0932f292e1ed49b2856309d21f1459f8a67221a398c98190cd1622431c9f89423166e42ec9a485fb1fae40bc62e9295259a2e9490986ab0d5a31547e28ce11bf627bc71e909516322ccc8f352cda8464b346838c4515f14ea678c816f0f7245d49d48fd58f9e4a040f892ab1faa41e43e281a51e824d929d4d0d902de1ee43e8875f0e924eea986cf1903fa4a0263fd0d902de1ee43e887cf0ebe31fa78cd0d90fa21eec2b185d51e324c340b787b902e61f1c37293a9207613ac94e87691afa451c6b985371ec2197432a8f04a07743640b787b90f76497c3da87d10baa158c81d8eff1c7e3aeca2480c09e3305bc3dc87bb24be1ed42b18f1909d61b8c77f8e3f27993c6694e928103b243640b787b90fa2070c78c81730f8e1b946a68d6f283e4f2a6a6c16f0f721f1c3728d4d1aa21f443d692ab1e1e4f2c9bf87c49e3307643e78f190f5a1f1a94ed0d902de1ee43dd87d1253a1d54926817324ed321686c87c7020a05bc3dc92ab190a1f446418dc91dd63bdc3da8c691e8239a47b44dc999061f1c082816f0f721b94955917520f2372473487b502e63242734c08b017a06949404dc9a1b204140b787b90fa231a43e78dc90ebe4eea641d0d902de1ee49558c830fa2) (ReplayFast.packedGroup 5 0x449c74f9457215e2fc40b8816d250246cc4948bb11cc631b41758c591942281419189411c86511c13b8f5320364fc484994311fa24a6458394231b8e2cd459890bb213542f686c8e75283e31a40b692810f8e46cc0ec816f13a61ee48f18bb123323dd4082817302e207f45f887bb14ca3fa46ff942918da50ac4fd8a05224e511c76e8e9f27e2330ca2b8ecd215e50c494c8b07284642f459b8da10f8a2cfc98182eb1cc642ec3e18323210a31ec3728c911ec2424c3da8f4127ee316465089411c863f445988dc72137426c8b98c1d0f5a36749254da1a1b207640b787c71eea05cc8cc922103fa38640828e031b421f0c9e58f612896482c8df4da1a1b2380c0ec8c69233207f49108173020a3dd43e38da11dea3914a254e03a1b207640b78c690f8e3dd40b99199244207f470c87bb14ca1ee46368a05288e4fc47f48bb11c061b949fe90811e721f0c70886ff26064cec59e8c1d189a38d4a004e198f72137c70c4e35a1b239d48f1816f13a650a4a1591271d3e515c6ff90af13f63b746618ecd286238d43dc86e116264a64a118b37217642f45f88105125242049698f071ace36a49c091d123d251c4738803d09d23ba277ac1051ec2491c77a544ba1b24a1c0ec816f0f721eec95b884b0dfe1c248b18e5b1ce2512c82391bf18ca3c34840875522664d4469a9195232d368686c93030f8a07640b787b9233207f43dd8c6d140a29949108173020a3dd43e391b31b4235dca368c9927c2384471991bf26763074a00941127964482a08d0d91cea507c9438da10f8a46fc8f1816f13a61ee47f494292856449c74f945713f63b746618ecd28624a64634944727e2508c59b8b3d217637fc85790bd160e2ec458994111bd613aca26533b8f5a4ceaa23d0d9283e39d40b787b91fd224a44e991e3288e431c4ee90cb138a3ac47b7938122fd4a0686c820101f24a02943d0d9250e1d2c3e78c6902de07746938d9922ea511493e9199020a4cf483c81732442080c0fe91d11d2642343e387d11ce23f8c88e8f23248e4f049df87c4a50f05bca0f90d91cea1ee495589d3250e1f1c5d8917527fa41e48468d410f9e307463481dd125246640b99221040607f47d98cf717e2380ca0087bb1bfe46046268fe9138a31b479189dd140a511c8f193bf276a3d4c9f887c5167a515ca1890af1d5e3d8477c865705ce485493c4eafa1b21eec3e781dd256e1c248df8eaf1e1a14141738cf528a9350686c87b9255645d483c92870f8e1d243d6810503b24a0499d8d411e9a080c8d75287a1b21f441018105250146be3dd90d9244242348d78e33250d39d6a0f8a8ea1b31ef4a0fd41f020a)) (q (ReplayFast.packedGroup 3 0x7640b789d30f72478c85e81071b7e33240b987bb14ca3fa46ff9429285627ec8938e9f28ae42bc9558e19192245dc7018a051762511c76e93f119863b34a1893cb0f862c4c98192471dea2cf405d92b70dfe1c3438491bf183a4e3c7ab8e5b0eaa50042748cf522923d7c3da8d9924a94f2e86c816f19921ee40b98e190f7631a49e593651ec23d0495b86ff0e1a1c248df9163271e396c3aa8e711eca4522648c7c502de1ee43e38c910dca4c0c3e14c918f8a324498187c2992342f4083941fa1b239d4a0f87c518d205bc3dc87c702e633243dd8c910f6a4fdc7a093cb1ec22cfc5328dff23c6274c7f494292856) (ReplayFast.packedGroup 2 0x10d9250e1f441019312a50f4a1c9558ef70f8d4aae86c81d92556080c8cc52aba55639d498b87c30f8e05bc3dc90c120e23dd4082941ea5574aac86c8e7503b205bc3dc93170f861f1c86090712332041491093ca9ceb436473a87c718d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000100000000112000000000000100010002000000020102200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000100000000112000000000000100010002000000020102200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000100000000112000000000000100010002000000020102200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 49, 56, 65, 97, 112, 128, 181, 184, 188, 224, 248] 0x100000100000000112000000000000100010002000000020102200002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 24 ≠ false
    have hv : Q7.OrbitH7.ext p d 24 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 32 ≠ false
    have hv : Q7.OrbitH7.ext p d 32 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

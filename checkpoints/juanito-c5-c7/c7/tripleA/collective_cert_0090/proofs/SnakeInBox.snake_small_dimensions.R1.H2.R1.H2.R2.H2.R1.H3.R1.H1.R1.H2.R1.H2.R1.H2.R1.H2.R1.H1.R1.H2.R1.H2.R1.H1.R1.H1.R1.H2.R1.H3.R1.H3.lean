import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xe0dba372)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x13b66f280)) (leaf 0x10d1f7))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x10c611420)) (leaf 0x1de33c6388f)) (.fork (leaf 0x1f21e43a869) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x12d8aa)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x16ced229c)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x13a844)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1a62cc4b893) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xecdd23a2)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1478de)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x11762726c)) (leaf 0x1f23846c859)) (.fork (leaf 0x1021fc3e861) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1308b0)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x18c711620)) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12de544a6)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1722844c819) (leaf 0xd85a9350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 13 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 39 6 (by decide))⟩,(bitC h 58 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 26 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(prev h 17 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 35 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xe75c7250)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x144858)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x13583a)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021f43a86d) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x1538f6)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12964b276)) (leaf 0x1ce39471863)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0xd3da0246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xf1ddc3b6)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x15e6b5294)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11de34466)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x18e23c44887) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1328b4)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfa1e43a855) (leaf 0x1c237c6e8db))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x133e6027c)) (leaf 0x1e23bc748d1)) (.fork (leaf 0x13a26c4a88d) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 15 6 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 18 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 31 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 37 5 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xe45c124e)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x141e7c284)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x10e615428)) (leaf 0x1ae34c49853)) (.fork (leaf 0xfa1ec3583b) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xf8dea25a)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x173ee02a0)) (leaf 0x3205c0a813))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x126e46274)) (leaf 0x1c236468861)) (.fork (leaf 0x16a2744c895) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xefdd8256)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1576a7290)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x11ae2e26e)) (leaf 0x1f636c6989b)) (.fork (leaf 0x12621441803) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1318b2)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x2bb)) (leaf 0x1c23745089d))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x130e5a27a)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1b62744d81b) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 14 7 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 41 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 18 2 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(start h 5 (by decide))⟩,(cycle h [78, 80, 110, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xe9dcc252)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14ce9228a)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x114621440)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12f8ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x184f022aa)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12be50278)) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xf45e1258)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xf216424819) (leaf 0x1656c3298)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x11fe3846e)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x10a60d264)) (leaf 0x19a31442845)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x136e6627e)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0xdedb636a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 51 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xe25bd24e)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13ee764ea)) (leaf 0x1f23a46c8b9))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x10d613424)) (leaf 0x1e238468891)) (.fork (leaf 0xfe1f43d85b) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xf7de825a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1706d929e)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x124e42482)) (leaf 0x1c23746c8d1)) (.fork (leaf 0x13225449885) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xee5d53a8)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1546a128e)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x13783e)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021f430841) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x102dfe260)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x2b3)) (leaf 0x13a25446885))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12fe5827a)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13a26c4981b) (leaf 0xd95ab354))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 14 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 40 6 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 33 3 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(start h 1 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 36 4 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x129822)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xba1442680d) (leaf 0x149e8c288)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x11361f43c)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xfc5f125c)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x1816fb2a8)) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12a64d276)) (leaf 0x1d638c51863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xd4da2342))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x12c8a8)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xb215424819) (leaf 0x161ebc296)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11ee3646a)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x15a27446885) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x10960b264)) (leaf 0x19a32462845)) (.fork (leaf 0xfa1d432835) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x134e6227c)) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12681c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(prev h 28 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 21 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 50 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 31 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 37 7 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xe5dc4250)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1438d6)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x110619268)) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021f43d875) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x12e82c)) (leaf 0x3703005c8b61682a04c038)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1528f4)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x128649276)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x16a2744a885) (leaf 0xd2d9e244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xf0dda3b2)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x15aeae55a)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x138840)) (leaf 0x1c23746689d)) (.fork (leaf 0x3105209411821441004) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x105e04262)) (leaf 0x1822e450841)) (.fork (leaf 0x1de1fc3786b) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x13e84c)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 15 3 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 34 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 18 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 24 4 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x12a824)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14fe9828c)) (leaf 0x1fe3dc6f87f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x115623444)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xff5f725e)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x188f0a2ac)) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12ce524a2)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1b22844c895) (leaf 0xd75a7248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xf55e3258)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x168eca29a)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x121e3c272)) (leaf 0x116a2b)) (.fork (leaf 0x1a626c4a893) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x133836)) (leaf 0x19231c43847)) (.fork (leaf 0xfe1dc2b837) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x140850)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0xdfdb836e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 35 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 19 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 32 4 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x12789e)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x13be704de)) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x10ce12422)) (leaf 0x1e2384688cd)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xf75e725a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x14f8ee)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x124641274)) (leaf 0x1c237c6c861)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0xeddd4254)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x153ea028e)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11862926c)) (leaf 0x1f236464859)) (.fork (leaf 0x1021fc30841) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x101dfc260)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x158900)) (leaf 0x1021fc3e87b))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x13d8ca)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17226444819) (leaf 0xd8daa352))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 14 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 39 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 33 2 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [68, 92, 12] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xe7dc8250)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x148e8a288)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x112e1e26a)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1fa2043e875) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xfbdf025c)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x17e6f52a6)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x129e4c276)) (leaf 0x1d639c71863)) (.fork (leaf 0x16e2644b893) (leaf 0xd45a1340))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xf25dd3b8)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x14b866)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x11e635468)) (leaf 0x1151dd)) (.fork (leaf 0x15a24446885) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x108e0a264)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1ea1e43a835) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x13466127c)) (leaf 0x1e23b4748d1)) (.fork (leaf 0x13a26c4a81d) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 15 7 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 43 5 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 28 2 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 18 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 31 4 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 25 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 37 6 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1288a0)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x142e7e284)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x10f617268)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1f61f43d83b) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xf95eb25a)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x176ee62a2)) (leaf 0x420740c815))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x13b846)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x16a2644a885) (leaf 0xd259d244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xf05d93b0)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x157ea8290)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x11be3026e)) (leaf 0x1c23746a89d)) (.fork (leaf 0x14624c41803) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x105603262)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x2bf)) (leaf 0x1f23d45c8b5))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x13165b27a)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x17626c4981b) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 41 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 27 2 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 18 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 47 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 24 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(start h 7 (by decide))⟩,(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 36 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xeadce252)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x14685c)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x114e22442)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xfe5f525e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1568fc)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12c6514a0)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1b22644b895) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xf4de2258)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x14d86a)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x120e3a272)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x340580a012223044010) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x10ae0e264)) (leaf 0x19e32463847)) (.fork (leaf 0x1ee1e43b837) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x137e6827e)) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a2544681d) (leaf 0xdf5b736c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 16 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 35 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 32 2 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 25 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xe35bf24e)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xd216428849) (leaf 0x142854)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10de14426)) (leaf 0x1b635469853)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xf85e925a)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x150870)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x125e44274)) (leaf 0x1c237468861)) (.fork (leaf 0x16a2744a893) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x12b826)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xea15429815) (leaf 0x148860)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x119e2c26e)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x14622c42883) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x103e00260)) (leaf 0x1171bf)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x2b7)) (leaf 0x1722d44c895))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x13065927a)) (leaf 0x1e23b45686d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xd9dac356))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 30 2 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 23 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(start h 3 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 36 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xe8dca252)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1458da)) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x113e2043e)) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021fc2f83f) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xfcdf225c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xea19431825) (leaf 0x15587a)) (leaf 0x1021fc2083f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x13c848)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x16e25c49817) (leaf 0xd55a3344))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xf3de0258)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xc216424819) (leaf 0x14c868)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11f63746c)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x19a2b446885) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x109e0c264)) (leaf 0x19231442845)) (.fork (leaf 0x1ea1f43a835) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x13f84e)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1422744a81d) (leaf 0xde5b524c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 16 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 21 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 31 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0xe65c5250)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x145e84286)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x11161b268)) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xfadee25c)) (leaf 0x1161b9)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x17aeee2a4)) (leaf 0xc216410819))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x128e4a276)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x13a25442815) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xf15db3b4)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x14a864)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11d633270)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x106e06262)) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1de1fc3784f) (leaf 0x1c2364688c9))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x13365f27c)) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1422744d88d) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 34 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 18 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 31 2 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 24 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 37 4 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xec5d1254)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xa213424811) (leaf 0x150e9a28c)) (leaf 0x1fe3bc5f87f))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x11662526c)) (leaf 0x1c236464859)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1005f925e)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xd219424829) (leaf 0x1578fe)) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12d6534a4)) (leaf 0x1f23c474869)) (.fork (leaf 0x1722844c889) (leaf 0xd7da834e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xf5de4258)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x14e86c)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x122e3e272)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1a62cc4a893) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x10be10266)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x106a0b) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x13a66d280)) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 17 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 45 7 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 22 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 35 6 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 19 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 26 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 39 4 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x12781e)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xce12423807) (leaf 0x13be70280)) (leaf 0x1181f7))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x10ce12266)) (leaf 0x1e2384688cf)) (.fork (leaf 0x1f21e43a859) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xf6de625a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x14f86e)) (leaf 0xd212414809))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13a8c4)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1a62cc4d893) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xed5d3254)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x15369f28e)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x117e2826c)) (leaf 0x1f236464899)) (.fork (leaf 0x1021fc3e841) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1015fb260)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x158880)) (leaf 0x1021f43c875))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x13d84a)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b22844c819) (leaf 0xd8daa248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 14 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 20 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 17 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 46 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 23 2 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xe75c738c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1448d8)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1358ba)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021f43a85d) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x10aa13) (leaf 0x17def42a6)) (leaf 0x17626c1d81b))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x12964b494)) (leaf 0x1ca38c51863)) (.fork (leaf 0x115195) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xf25dd256)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x15eeb6294)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11e635270)) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x15a2744688b) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x108609264)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xfa1e43a835) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x133e604be)) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1ba2744d895) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 15 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 43 1 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [13, 29, 77, 93] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 34 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 31 4 (by decide))⟩,(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 25 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 37 5 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x128820)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x14267d284)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x134838)) (leaf 0x1b634c49853)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xf8dea3d2)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x151872)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x126e4648a)) (leaf 0x1c234450861)) (.fork (leaf 0x1aa2744c895) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xf05d9256)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1576a754c)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x11b62f26e)) (leaf 0x1c23746d89d)) (.fork (leaf 0x14621441803) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x104e02262)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x2bd)) (leaf 0x1e23b4588ad))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x130e5a4b2)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x17627c4d81b) (leaf 0xdadae24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 41 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 20 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 33 7 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 18 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 24 2 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(start h 6 (by decide))⟩,(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xea5cd252)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x14d69328a)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x114e2226a)) (leaf 0x1f23646b899)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xfddf425e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1857032aa)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12c651278)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422644b895) (leaf 0xd65a5246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xf45e13c0)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x165ec4298)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x139842)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x15a2744680d) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x10a60d418)) (leaf 0x1aa31442845)) (.fork (leaf 0xf21dc33837) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x13766727e)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ba2744a88d) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 16 5 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 22 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 19 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xe2dbe24e)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xd216424845) (leaf 0x13f6774ec)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x10de14266)) (leaf 0x1e238468851)) (.fork (leaf 0xfe1f43d83b) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xf7de83ce)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1706d95b0)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x125643274)) (leaf 0x1c23746c861)) (.fork (leaf 0x13a25449885) (leaf 0xd0599244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xeedd63aa)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1546a1540)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1378be)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x14621c42883) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1035ff260)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x2b5)) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x12fe584ae)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1762744d88b) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 14 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(prev h 40 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 20 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 17 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 23 6 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(start h 2 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 36 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1298a2)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14585a)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x113e2026a)) (leaf 0x1be35c69897)) (.fork (leaf 0x1021fc3783f) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xfc5f13e0)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x181efc2a8)) (leaf 0xfe1dc1f837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12a64d498)) (leaf 0x1da394718a5)) (.fork (leaf 0x1ae2644b817) (leaf 0xd55a3246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xf35df258)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1626bd296)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11f637270)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x19a27446885) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x10960b414)) (leaf 0x1ca32462885)) (.fork (leaf 0xfa1d42a835) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x134e624c2)) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1422744a88d) (leaf 0x12689c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 21 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 34 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 19 2 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 50 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 37 7 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xe5dc4386)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x145683286)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x110e1a268)) (leaf 0x1ba35469895)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xfa5ed25c)) (leaf 0x10e1b9)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x17a6ed2a4)) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x128649490)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1aa2744a885) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xf15db256)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x15b6af55c)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1388c0)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x3105209411021441004) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x106605262)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1de1fc37867) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x13e8cc)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1422744d895) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 15 3 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 42 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 21 2 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 34 3 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 24 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x12a8a4)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xc214426849) (leaf 0x15069928c)) (leaf 0x1fe3dc5f87f))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x13683c)) (leaf 0x1c236464899)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xffdf825e)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x15787e)) (leaf 0x1c237c3085f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12d653278)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1722644a819) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xf55e33c4)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1696cb29a)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x12263d272)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1a625449883) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1338b6)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1408d0)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 45 6 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [47, 48, 111, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 19 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xe1dbc24e)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x13e6754e8)) (leaf 0x1f23dc748b9))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10d613266)) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1f43d86b) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xf75e73cc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x16fed829e)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x124e42274)) (leaf 0x1c237c688a1)) (.fork (leaf 0x13a2644a893) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xee5d5254)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x153ea053e)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x118e2a26c)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021f43c841) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1025fd260)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x18ff182b0)) (leaf 0x19231444885))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12f65727a)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d893) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 14 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 40 5 (by decide))⟩,(up h 124 [123, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 20 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 17 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 36 3 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xe7dc838e)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x14968b288)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x11361f26a)) (leaf 0x1be35c698c7)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xfbdf03de)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x154878)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x129e4c496)) (leaf 0x1ce38c51863)) (.fork (leaf 0x13225c49817) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x12c828)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x14b8e6)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11ee36270)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15a2744888d) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x108e0a412)) (leaf 0x19a32462885)) (.fork (leaf 0xfa1d432855) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1346614c0)) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1ba2744d88d) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(prev h 15 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 43 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 34 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 25 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 37 6 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xe55c3250)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x143856)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x10fe18268)) (leaf 0x1b235469895)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xf95eb3d4)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1776e72a2)) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13b8c6)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1aa2644a885) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xf0dda256)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x157ea854e)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x11c63126e)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x18a2944a885) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x105603404)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x63e)) (leaf 0x1f23dc5c8b7))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x13165b4b4)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x17626c4581b) (leaf 0xdb5af35c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 15 2 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 20 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 18 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 47 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 24 3 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(finish h)⟩,(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 36 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xeb5cf252)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1468dc)) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x11562326a)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xfedf625e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1887092ac)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x12ce52278)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722844c895) (leaf 0x124898))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xf4de23c2)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x14d8ea)) (leaf 0x3205404805))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x12163b272)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1a625c4a893) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x10ae0e41a)) (leaf 0x1ce32463847)) (.fork (leaf 0xfe1dc33837) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x13866927e)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 16 7 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 19 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xe3dc024e)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1428d4)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x10e615266)) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1ec3585b) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xf85e93d0)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1736df2a0)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x126645274)) (leaf 0x1c2364688a1)) (.fork (leaf 0x13a2644a885) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x12b8a6)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x156ea6290)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x11a62d26e)) (leaf 0x1be36c6989b)) (.fork (leaf 0x14624c42883) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x131832)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x2b9)) (leaf 0x1f23645c899))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1306594b0)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1762744d81b) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 14 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(prev h 20 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(pinD h 24 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(start h 4 (by decide))⟩,(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xe95cb252)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14c69128a)) (leaf 0x1fe3ec7b87f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11462126a)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x12f82e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1558fa)) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13c8c8)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16e25c43817) (leaf 0xd5da4246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xf3de03be)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x14c8e8)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11fe38270)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x15a2344280d) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x109e0c416)) (leaf 0x1aa33462885)) (.fork (leaf 0xfe1e43b837) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x13f8ce)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1422744681d) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 16 3 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 19 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xe6dc6250)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x146685286)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x111e1c268)) (leaf 0x1ea35469895)) (.fork (leaf 0x1fa1f43d875) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xfadee3da)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x153876)) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x128e4a492)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1aa2d44e895) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xf1ddc256)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x14a8e4)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11de34270)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12e23c44887) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x107607262)) (leaf 0x400608be1782c050040)) (.fork (leaf 0x1de1fc3782f) (leaf 0x1f23a46c8c9))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x13365f4bc)) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1422744d81d) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 15 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(prev h 21 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 34 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 24 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 37 4 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xecdd2254)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14785e)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116e2626c)) (leaf 0x1f23846c899)) (.fork (leaf 0x1021fc3e879) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x130830)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x18c7112ae)) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12de54278)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x14226444819) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x12d82a)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x16c6d129c)) (leaf 0xb21240c809))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x12363f272)) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1a626c4b893) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x10c611266)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d434859) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x13ae6e280)) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 17 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 35 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 26 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 39 5 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x305e6098c170f2530ae3c38789185301a4325839d00de1922613c7ad0f861f145b687a69827304c606877e9827304c575876e9827303c609875e981f3094607874c984b1d143a38c1f983e0dcc3254c1f80960dbc3244c1d982a307441b4c1590522fb44154c1d983a306c60b88251026308c60a87c70f5e1ec43ce879101221e1a60acbe5183a303c6098aeb182e30344128c23104e203c61087fb0fc230543a6875f183e1dbc3bf879298472054409869f0f6d308640a88130fd21a943f54c1f981e304c5758c0d102a204c3f087e30f9e1f443e187ad182a1d343af876f0efe1e3c3c3878901960f6c3254c158fa21f3c40a88130e8a1d1c06683dd0c9530765f28c1d10212f964018be51009307660e8c1718361ffc40087e90fd630543c887b115c21f8460cc7cf0d421f42570cae10f8d30563f587e90f0e1a643c44c1b982e306c3cb4c17982e30343c04c17982e2bac3b84c179826305c3b04c1d981e3072609cc0f18261d3a607cc0f17c21cea607cc0f17be302c39287270e3a1c7c38786fb0dea19e437b4c1d983a304c60b8c1b181a2bac3f38ae10f8e1f943e887cf0e9e1d843b887810f2e1ec43c887930f0e1e243bf876f0ebe1d343a2874701a20f843254ae19836303c5f08c13182e2bac6068b6d15c230443ca87250f5e1cec3e4874f0f561d843c887710f01306e60d8c0d0f05306e60d8aeb0ee5306e60b8c1b0ec5305e6098c170ea5304e6098be10e79304e6078c130e55303e5ef8c0f0e212f7e3848bdf0e15304660887b6983b30746068aeb1836305c5f08c130f961f343db8b6d0f5e2b843ca87830ee61d8c3a9873d0e52304638e86810e3d2b863db87870d2e1e225b6c7b70f3a1a6c3cf4c1d983a305c60d8c0d15d62f8460787b30f6a1e743cf8b6d0e7a1d4c3b187730f061e543cb87870f021dc43b0874f0e762b84388872501261c72570c70915c21c2a5b6cc13181e1ca4395871f0e222db43854c1d983a30345758c1b182e2f846098c0f18161e643cd87870f061dcc3b187510ea61d1439e87290e561c7438980110dea1bea60bcbe1182e1cfa5f0c73317c21cd260ecc0d183a1e12606c77717d61de260ecaeb183a1dd2575c76717c61da260ecc1b183a1d9260dcc1b182e1d543ab87450e7e1ccc5758734983b307460d8758983b30746068742983b30746088730983b307460a871a983b307460c8706983b2b5456986f29837303460b8740981b3044606872e982330546088718982b306460a870498332b4c56886f0982f3034609872c981b30446068716982330546088702982b2b4456786ee982730346078714981b3044606870098232b3c56686ec981f303460586fe981b2b3456586ea98172b2c56486e8980f301c54b4c09952a301e32e8a9297f72fec4bf4c0597f625f2601cbfb12f530065fd897897ff2fec4bb4bfd92ea2fee32a897297f30024360800a97ef002435f800a97eb002435e800a97e7001435c800697e3001435b800697df001435a800697db0024353800a97d70014349800697d30004347800297cf0004346800297cb0004345800297c70004344800297c30004342800297bf000433e800297bb197c32b867097b7197432a866e97b3195c32f866c97af195432e866a97ab170c0054bd38b82002a5e8c5bf00152f3e2d9800a979b16c40054bcb8b5e002a5e4c5ad00152f1e2d5800a978b002c2d480089787002c2d380089783002c2d28008977f002c2d18008977b002c2d08008977715440034bb98a9e001a5dbc54d000d2ed62a58006976715240034bb18a8e001a5d7c52d000d2eb62958006975714a40034ba98a4e001a5d3c525000d2e9629180069747147c0034ba18a3a001a5cfc51b000d2e7628c80069737145c0034b998a2a001a5cbc0070a2600125cac0070a2200125c9c0070a1e00125c8c0070a1a00125c7c50100052e3622a8002971710ac0054b898852002a5c3c42700152e16212800a9707108c0054b818842002a5bfc41f00152df61c1800696f70e040034b7986fe001a5bbc37d000d2dd61bd800696e70de40034b7186ee001a5b7c36100052db61af800296d70b440044b69859e00225b3c2cd00112d96165800896c70b240044b61858e00225afc2c500112d76161800896b70ae40044b59856e00225abc2b500112d56159800896a70ac40044b51855e00225a7c2ad00112d3600482ab00152d2e00482a900152d2600482a700152d1e1408004968b09fc0024b4384fa00125a0c27b00092cfe13c8004967b09dc0024b3b84ba001259cc25b00092cde12c8004966b095c0024b3384aa0012598c25300092cbe1288004965b093c0024b2b849a0012594c24b00092c9e0028249000d2c960028247000d2c8e0028245000d2c860028243000d2c7e0028241000d2c7611b8000963708d40004b1982a2000258bc14f00012c560a680009627052c0004b11820a0022587c10300112c360808008961703fc0044b0981fa0022583c0fb00112c1607c8008960703dc0044b0181ca000257fc0e300012bf602c800495f7015c0024af980aa001257bc05300092bd6028800495e7013c0024af1809a0012577c03f00012bb601e800095d700ec0004ae980720002573c03700012b9601a800095c7009c0004ae1804a000256fc02300012b76010800095b7007c0004ad9803a) (q (ReplayFast.packedGroup 6 0x379e6f386651296131c4a44de9929635ec4a44de7929635e44a44de3941a2fbc5074de59bca196c6f186630aae28da6f1cde30c9628d414c8a369bcb378c3258a37052e28d26f1ca3719b628d26f0ca5d17ea297a6efca6f196629b26eeca7517f229da6eccdd90ca237743318aaf191e2ab26eecaad155e37646edc61d0ca137665578d4d155937066e0866105ca2a626e0ca991b8217ac3314dc3953e2a846e18dc79a8a19926e1cdc31b8e19826ebc38917b1375664b85f1190d374e4c084e9130537464ca899709f213d43344dcf805604da6e6c07d0102199a6d1cb27164a2c846d14dcb890e193a6e4cbf317b1371e54f82f11541371655e8abe9b872a7c64b8aa09b830bb454c4dbf835e19426dac0651b6936f610186669b7704740938bda9b7305f4175816117ad36c66d886649b6f09b46dac031014936ce0db81b5037219943278db18be236aa6d7c6651a8a36aa659c5bd196619826d6cbe1184936ae32286649b53260427889829b4f26544cb81fd040e199a6d2c15d02f9368e3258d8317ae017c06e4da18ca2059c05b81b09b3f0e941d48bd89b3b01240398d249b37191c3324d998bde32c26cbc6650c821b643234d9588b635826c9c6410cc935de325805f017203726bdcd7b1aed364631386629b1f141c2ca4d8d8cb608bc33d82329b1712ec25f86511b1305743274d8788b611640f34d859aea32f469ccd390106029a6c1c0b7017a2f5a6c0c6610a7e325c3074d7f8246046c5ed4d7d8b9217346a7c3270cc534e669c80a50d22353a6bdc1c9097a19426bcc1c50396194c6bbc4c10c9d35d603c805b015935ce33085ef0c2535c60638cd117ad35be2cc8ba50b292ba632d822b15d208ca6b6c11f0242199a6b5c4bb09c135a63278d37033a020408f86669acf192c06c869501b53596324835d0d8e0d626a2cd450bfa193a6b1c6d30bd1358668e85e90b6a357e2e28bdc9abb14142858d5b8456196a6acc649002e332c5868d5796b62f6a6aac4050c95354e330808300f20b845eb4d079a0e193a6a8c05b1a9f01b45eb4d4d9a960c5c3324d4b8c32188433183150ca13526116865a9a8f18443304d45992e0bd43304d4381be192a6a0c4110c9534fe3278d3708ca05bc3284d3d8cc215146934d3b8c16198269cc0a70cee02aa69bc19b0c9d34d618286609a6706b43284d3185320a3414985950a0a196a697c45909c934b633285f1097e1912695c1f1045534a632584010d920ffa693c6610b76182a692c0d70c95348e1a385c90cc5348611f85e89a3f083c32c4d1d8ba6173c5ee4d1b8b2a165c2aa856b17b134660cc864e9a2f0d8c1b386689a2b194c689c45909b5344620a841103c9343e1a18d0d836e0792685c5d50ba22f72684c5bd1a09341e22f86509a0b04e43264ce78cc60a1c6734d038a8a340613a865899ff065c3274cc399861932619cc330cc133f6324867b19f700543244cf199e2286a677ccef14d133e66788a1c99ef33c450f4cf599de29aa679c64b0aa60f341ff4cf1942e2fc450c4cef94ca2fdc5334cab888a32aa65cccb9145d33b665c8a3099d732e45194ce9947e0a6c5204ce786120c9a672c415081a02b2660c6611982182a671c4af0ca133861c6839f17b1337e0cf864e99bb124424a8cbb0c9d336e2b0855f0cc60a5432d4cd988a62f546554cd78a16141c66ac2170cb1334e09d864c99a30f3c0648650999f194c20584da999b194c20884da9997085432c4cc984261962663c26904c62f5a662c4b509c5330e2de813a998317ac1768662997f31fc3058bc90b722f7265ec26704c22f5a65dc15d02f932e65158bf3145932de0df81ea996b194c07981e099670b043264cb18c1e19825e8c5e917962f445ee4caf8ada2f62656c6430cc932ae2208bdc995314fc3074ca78cca18fc5db8644994b2d5c5ed4ca3806204da650c56717b1327e032864a993b124c2468653036a193a64dc1b50392310264cc5670aa6166a64bc5fb0be6193c17d8664992b10d42168bdc992700ac03580a499231044325804900c6035a647c30d0c421992646c5410a7e14e405280310cb1322e19c866499132fdc5ed4c87866e1992642c64f02460672641c65301de136a640c4db0ca531fe307866098fb2b1c56b4be997d227da63dcbe913e931e65f489f298ef2fa44f84ae195c222f263acae1117531ce57088b898e32b8445b4c6f95c222d2636cae11165307660e884a982b305441a4c6b982a20ca634cc151061319e60a882e98cb30544164be597ca203a631cbe5101931865f2880a98bf2f944044c5d97ca201a60dcc1b0ff9316e60d87fa982f305c3ef4c59982e1f72609cc130f51315e60987a6985730ac3c64c5598561e2a606cc0d0ef9314e606877a95d72bac3b64c5195d61daa607cc0f0eb93096612874a989f30943a44be197c21ce2626cbe10e6d2f7e5ef870e98972f7c3864c0b98161bf2624cc0b0df5311e56486e6988b197c2ff4c438b2a165c5cf86e117b131062718652987f006c3244c3d833a193a61dc1b5033930e628385e8986f05043264c358cc21244619c5f10c1930c60f28652985f087c1194c2d8cb207c411d820e97d327b45f489ee95c322bc5f388b09837305c3f18c1b15c1309e04280870c9e2f5c1d88bef17b1305e6098c17184d306e60b8c1b0f61304e6158c130f1d) (ReplayFast.packedGroup 6 0x31466288e5099e331444944e479222391a67cc90f1c8d39264868e4899ef242c7244e4b9212392a65cc9071c9539764828e5c9cbf240c72e4ced99da397a72dc8ff1cbd31466288e5a99db2404628cc5111c533ae4738c5198a2234a6f2cc5111ad2b864568ae098eb22ac63a4e37915231d2639c8a718e538d64528c7298e3228c6384c6f914231c2677ccef18dd37a644e8c6e98a331446f44cef913e3146628888299eb221c628cc5110d5377e4378c5198a22142718c85518a3314441e4c6798a22102635c81f18d531a640e8c689bbb37746334c659032319a628cc5118c93776628881a98c71fe46314e2f8fee318a630c7f518c1317e3f98c609b83370462f4c5d8fde317a628cc5118b937063f88c5198a21f4a608cc510fad304e6098c1098af315c6084c5198a21ee2713c7bd18a331443d04dad98a21e925efcbdf1b5931f65618c7c9b872b1463e4c4b8dc6312a712c6e51895301e6038e24981330246e14c07980e389a604cc091b8138ce7198e2e9bc337846ee4e339c6638c26f0cde11bbd38ce7198cf49bc337846774e3394b638ca6f0ca591bc138e671c8e349c7738ec71b4de39bc6379271cce3919d538ee71d8cec9bc7378c65c4e399c7228a271dce3b144d378e6f18a249c7338e467b4e3b9c7633e26f1cde319e138e65058e389c77282471d4de3940e378a5fec95d17f939067208e2a9c87390c71e4e459c8a38fa72bce571ca5396672c8de69ca339444928e549cb723f472d4ae195c238b263acc751c9931ce6398e4e98e331c47304c6f98de398a6f4cde9113631b2632c81718c931763f68c5c981f303c6154c5198a23152607cc0f181931466288c52981f303c5754c5198a21d6c62787211899312e6258c470df135366a68dda9dbf14f432c4edd8bd60bb43314edb95822b1463e4dfb9bf6192a708c1831c21346e64c8d1a997f32fc3304df3836e37ca6b5cd6b0ca533166628652995332a43304d4598520e82648c41d1921352e6a58d44987f138c3294d0f9a1e194a67eccfd187d3b665f982829daf2fe41694ed583621942769c1ab0ca13b4619986649d9f12cc3284ecd89c2194a5f3cbe708ad3b2e26f86529d9313743294ec789561942762c4ad0ca13b0e10886589d8318fc3324ebf8802192a75ec13f0c993aee09e864c9d7304dc3264eb78906193a75ac60d0cc13ace30986609d6312c43284eaf8902193a756c48b0c9d3aae244864e9d5312143274ea787fa192a752cbeb0709309e03d8c269d470cd43324ea18352194274fc3310cc93a7619d86649d3713fc32c4c45992e311274cc1e30ca53a5e0f486529d2b079c3294e938c161982748c1e10ca53a3e0f286529d1b0ffc3254e8b87f6192a744c4030c953a1e1ae86489d0b036c3254e8381ba192a740c22f0cb539fe119865a9cfb08c432d4e7b81b2192a73cc0190c9139de009864897c72f8c1ba4e7589fa1962739c4fb0cb139c6325855b08221002737c16308d2193a6b3c64b0526359a736c06b005a0292735c343068e199433085ed0c19323e6a68c8f0ca139a603c808317ad2fbe5f785209ccf06d40df86510c2e19926e3c5d70bb219a264bcc971b8d37f61fd8d5517322ed46fe4d3f88be34fa732cc1f06da08aa60ecc1d10c52f7e5ef87229bd337a44614e639bd22312730cde9118d397e48989169cbb244c48c4e5b9226245272cc93b127d395e49d89409cab24ec49e4de79bce253a729cde712a139466f3894c9bc7378c5084de59bca28e26f0cde114c1377e6ef8a709bbb377453c4dc19b822a6a6e1cdc3154537666ec8ab09c9f37a44644e4d9bd2232a725c91312353926489891c9c8f244c48f4e459276250a721c93b1289390649d89469c7f379c4a94e3d9bce255271dcde3142538e66f18a149c6f379451d4e359bca28f2719cde114c538c66ef8a729c5f377453d4e2d9bd22332715cde712ad38a66ec8ab2982b30544234e279b822a72712cdc31549388e60a88489c4330744324e1f8892110c5ee4e1d820e04345ed4e1b89ca138422e81ea992f0bc464b86609c33198429f84910c1d385e16c82db17b538561a6834b0cd1384e018803309f5382e32680971c1538463288083031a383e6c181ac9c1b19340568e0b83060502704c2ed05c6182a703c64b051202f406e4ba785c60bb43054ba58cca2e945d386429c0b17c46a34e0389260782700c5f10cc937b660f83691bda19226ffc07117ad30ee61d864e9bfb2df45ec4dfb8b3237de6fb83fa9bf3159c3324df787fe2ee46704df5836a079a6f9c1b50372199432785f10c8537c6332830b0ca135166a2832f0c8d37be282865b009237b62828d5d1bd707c432d4c5b878e0f345ec4c1b898a193a624c35b0c91302e0e084c90c9d308e10c82210ccd2f9632580b700be03625f0c649002619cc00b4c25882210540f04d778c9635dc06e8c2181822f5a608cc110f7d307660e8c15982a30846098c2b181a2bac6078c2517c22f7c391871d17ca20844098c57012e1e72610cc21182e2f944108c230f7d30865f2882318c6208461087f6982330445b68c570f8130466088bdf0e462f846128c0f15d630346158b6d0f452f7e5ef8c0b188e1b943718c490dea19d437b4be597ca306c62c87d10f9e316c3f486a10fd537a6460845b117d379e6f386511bd2194c4a581b91291))) (q (ReplayFast.packedGroup 6 0x387c328815d1b7d2d7e5af8e7c9f5b021c5eb4fa79f4e3a327d5c64b185201ac7458fa986d219227d3c44d1d8d3e966558f9117b93e8e65584671d613e866b88d329f3f17b47594f9d981619927cdc3b11b922f5a7c3c43d1f0d3e267778c5f18d2210c7c44f998052029c56f8c369f2f271411189c29df7133477d8c449f2b0e2c1cd8bd89f23194462d8f9117b13e4e32d8f731efa1abc6a44f9188da3b3a5c4c66519c63b145c48f1e9f0319941e38f8118b53e3e7c08bd89f1b213c6dd884c9f17268c4db89d31cc628047758c5514a2314c4ff8e61139a273c4e289c31366088c4ce8bd7132e08244ca4f8990ae31944278c5d08fa1e7c5ef4f8788762f727c2c505191a16527c1c26d1b693e0665085ef19593dfe33085311ae53df632d8e811ab607b47b94f7b97ae39a40b08d36974b19945d28d729ccf399c3314f798a5e14dc62d4f4d8a5e3d327bbc16302ba3b1a7bac16302ba338a7b9c08100fa308c7344f71950a385c5414f6f8c962f6462d838b1aa93db60558f691a7a1962733ce671b213dae29c8d8e9ed302ac33f80ac9ecf020c13180aa9ecb0dac7444f6398b619445ec815d079234ca7b0c3d107922f62755cf3517b52dee63788d89d6f3adc5bd8eaa9ebf2bac7144f5d930207cc4c14f5b8ca635e41a28e8e9b9730a47454b7796ee372a7accbb917b1372e5b88dca975b193c2fc8bad1d6d3d5e7308a5113fe314a7aac64b1b063a0a7a9c4bb1b1619440e48c3c9ea335fc6e38d049e9f192c1b4838f1d153d36650859a965b332c5968d1e985b00bc6164c43975a310a7a5cd790cc93d264408e1f10fd3d1e1c4839719413d16327831302ba05f417482eb1afe337c61e8af116762f5a7a1c1db19013d063258c5b1aa93cfe38e80330e3d342e5428d0b15053cf665985bb1d7200c432c4df18972130c6f84f3b909e04944264dbd83f636f2650c56b19413ce6045808917ad3cde3e880bf0f9d3cd64cb820513292e0669b8b5919bd34ae695865a9a5b199433085f11a5a178c6a34b8397062e047584f33885e10dc68e4f3182463872797cd7f19fd3cb62f88dca9e57139c7394f2982be05f2793ccd90ca1375e1cb8dd69e2f28fc78b8a409e4b2f7423184411d613c8e69d8bc919613c7e5ee8d1d1e3d3c8633085431a4d3c7e2f68daa9e2f15dc78b4f1d9676337a6e3c2bd05762f6a5c5ca850bb62a0a75dc64d17b635fc15d8eba970f2e1c1a68b8b069638546e38be69e370d041a486650976310278ccbd11a8d3c5e2ba8bd89e23269c4d18ee71e213c562da85ed1a8d3c4e2da85ed0c293c464dd89b713a227347318f0f9cc228044ff8eeb18a6294462a4f0d896a12fc6f84f0b860e0c44784c66509761942783c02f0c913c1613985410cc13c0e4d889ca9e0326c44e34bfd930e2662628cc51133d30064c3899e9ca339446004cf199e22ff272ece5117f933ae6758e5c9dff239472e4e5b99d6396a77ec8e51cb533be67788d49bd337a446a4dc190da22126efcddf11153776436888a98cf319c4294de5907e214a632c83f10b1317662e8c649c9b3934628cc511ca7394c678ccf119db33b4675cceb1bca33be6778cf599ea377e6ef8e3198ce38c26fdcd6f1bf5319e6338ddd182237026facdf50ca5303e2e4866297bf2f7c6074eed97be3bb2609cbdf182538be5ef8e2e9ddf2f7c7774e4d97be3932628cbdf18a1394e5ef8e5299e32f7c6784ced97be33b2675cbdf19d537965ef8de499df2f7c6774cf597be33d26efcbdf1bbd38c65ef8e3098cf2f7c6334ddd97be37726e0cbdf1b8136b65ef8dac9c4f2f7c7134c1197be3042778cbdf1de1315e5ef8c569df7133c3014ef98af2159277bc57907453bd6151808e9de70bf408c4c178c461802609cc13182d38be6098e2e9ddf304c3ec4ef198263bc262bcc571ddd3bb662b8eec9b5b36b43ea4e279c4e1f52607cc0f0fa93bc66d687da9ddf389c3ed4eed981e1f6a608cc0f182138a67148ab8980f2a2c6034aeb9512301a719ce331501315662a8a809c7338e45754c2b98562baa775ce3914913ba66158a4897d3275c5f44c6d93ae31b2773c9d518d93b964d589be9dc726a44df4ee1935627025fdcbfb132539065fd89909c5b38b44c84e479c8e390271fce471c7d33e667c8e3e9bb7237c47a4c4791be23da570c89515c1318e44b8ae0983b307443e4e219c4221f260bcc1718c5316662c8c629c5f305c7174dad9b5a1eea607cc0f0f75389e6078e26989b2aec55f4c4b8dea312a627c6f71895389637a8e24981b1bdc7124de19bc229fa71dce3b18192bae71d8a4a98a738ec5224de39bc6290a606cde3148d303e60787a29827303c6094dad981e36b2714caab1c5137665548dd8980f2a446034c09951e3022719ca571c65315652a8e329c73281471c4c2b940638e25f4c9eb17d131b64f48be898f7279c63d4e6393ca31ea63cc9e318f139864f08c7898ef277c63b4e4f93ba31da726ce4d1335314662889889c9b31444c24bfb92e22fea716c96f17f530164b68c049cab25ac6024c0392d2300a6f3c967180530064b28c0097ff258c6004e539ca62ffa5fec95f17fd31466288bfc9ca731444b04e419272390271fc9371c81390e49a8e429c7b24cc7214e4592623912715c92f1c89395e4968e569cb324ac72b4cf199e23962728c9271cb1) (q (ReplayFast.packedGroup 6 0x6f40da8aeea07314fc03980491a4a10347b590390b292bbe2e486630b96196c14983c50c92194433084910c9e172c32d85c70b8a1b4c29f86650cc617345d0861f05da2bbc2cd859d0812105c1db85e50a06141c2858eb30cb217b45ee842f170e3a1c62481f31cc92bbe32485cb0cb6171c2e286d30cc214fc2b585710ade18ac6eb8eb3196616d42dd85e517ba19642ca842f081a105c7438b87183e31247428d2503e605dc7328d491d7a08f411c8aef1ad92e8632486510b8e171436986610a7e19946c9856b0ae2159c2b78dd71e3e1104750842f1d0e307c1b28b7d170e32846248ba109e635745f14ea18bba181c6d54be39d6618cc6b14e878c923a1c5f18b869e3f3c7c3324be3882e14245f14fe58fa20f543e74b7d9d8a2df47584def9bde0b8c7f281eb1f3a37bc750864d1816019433084590b961714272865b052635f417682eb191e30bc6938e09197e19642ee8db504c636cc3288c25088235dc7624c2f8cc201946464fe59bde3a843268c0b00ca0d0c1a383490cc232342e48fe52066193a7f2c5cb0cb60a4c2e385c50cc201946468fe49873307c0704e6b868e19842da8e6a9fcb198433282ed05d638246938c7f0bca19642ce85951ece18ac31b84111eaa35dc5c45029a05219426f7c5c90cc540a66558eb09f0b351c36f8cb09d433a847c282e30cc13e1675082e31f0a07ac605848f0c9e06d43288cb70cca124c75084d309ae193403285cd205e17242e585c50b8e196c1498d4f05da0bac6478b891fc2307c02490290c9205f479981631b563ac42f68caa9e53041c7945029821e33645fb85ed1c3a3acc18790289f0b3a8460584d709b2193403281d7068e0d24330848f0b9a3dac7c28c8d0c9e196469885951ed200c46da8f671bde1794285807904d219245eb85c50b8e193c1a3866100ca32341a1866505da0c641748eb3192e17b45ee8bed085e40f40b88e0ca07b196c3278c85187a2f6c708821f19b2307c7404ea18b92198a5aacb55187940c60b88c3c9ff30a4c32d4f9d9af23e72605ce91181619841a38ff89817193474b8e910d5a19940328fc3068e0d2464685cb0da617142e3865b181606d432785f120620bb418c82eb1d6632cc2da85bb0bca373c5ee86590b2a19247b480311b6a0fbc2178eb91662336422981711b06387c7504c0b9f86172c32d82930b8e1714369864d00ca3a442e68e970d5a19946058651207a32cc2da902f1b9e32ac5ee864f0c9210bc2338cd91d9e307c7f0503d8ca2196c1498065069232343568665181640f4324802b0092042c7f08e77171207c432c85071fca30e281ed03b0cb60a4c0328c8d068e1ab433283691e66358c61c850b0cb23da40188db5207a193c0c68c2f02f230da81ec6650be20bb47594c2f84d200c432d8e69030206340be8d05020e371c1058c2ea077196c1498065191a0d1c35686651fbe349460f80490c923ccc6b18c390a1619647b480311b6a2bd46638b451cfe0bb41058eb31a0a17c40c6864e9e67174c7998cd8a07337bc32c503783e6196281ac289052239a2819c6630cc219942f882ed18fd40c6149866100ca381c6d18faf0cb20bb42dd8eb2a05f32cc2dd86591ed200c40c68d04a05b141c8138c38a057288c6818a20a053340c7ea50278c661672812c2f31879408e6de8ec2a043166436e859a96e73a2c5b98e8ca03f192c1b48d291d162ee47ca4f578c960da41cc8e8a9ef7193c14f829d1ef5401e4d389bb18da3ec452689a3200e26dc4e289c313a608947318bdb14023cd47ab4eeb934e26ec4e88e6318da28047758f1118aa262c5288bff18a639644ff8e5f1cc223a44e688d9136e31bc4d08889132e265427b8f48a00f2934803501d932e1ac44ca501b930207e44c1501998b63a9a80bc1bf1d1d40560da8e8ea027233c73788d09eaf267477589b318aa273c7ab4c279dde1f443e783d1184d404635181b2a01f1f441e787ce96f739644448b7b1cbd4036467816311a12dee5bd88e8a01728fc5209005853e0a745eb50099f623fc452689a7137631b48048f8b138a40144e15009949a3fc4803cfb11e2140161128bdaa0071e74042879ea00311ac7574c278f6e3bb4613879c9fff37046d68c5d1bc93ff64e286b313853fee6508598984f1edc7768eef0f3e1f3c6688c269b27364c2ef859c9ff317243314e259c4a0d446254ff788ce3b3a7fac62b0b3933264c084ed13053b0e76186af19913fce4e289c3044e08743334ff193f6142c4fc4fef9fde364a792cf250ca13fbe5e58cac9fdb265c10089949efb142c2838f7d0cb139b673686589fd739644ff8bff1cc2262c4e7899d1365309e1d68c269fd338941a98c4a9fcf0fe46924fe58c6216727f1cc891c3d2d465a88b6517b53f8669286a101c13f7e6a186871d053f761d68bd89f9b23a47e64fdb830202b27eccb3917ad3f5e4e2822513853f5673480aa9fa72fcc5eb4fd18f3a0eb43cf4fcf83de2f6a7e6ce5f1cb13f2e3278e691a6e0be45eb4fbf87a23efa7e4cd1f16a62f6a7e3c8db11d93c3e60089b913a6398c5fe89b5139e3c3a7e2ce1f1da53d367ca839b1e993f0e2e486629f8310cc3244fbf9ae20f247decbf117b13eee2da85f71a8d3ee669d8fb78dae3aca6e7c10b1b9d3ed60188cc701493ece02180470ccd3ec651f857314813ebe6638db49cfb) (ReplayFast.packedGroup 6 0x37be33086d7191a3aca5c3c5cd1fea2e1c2e485cb2072196a7ffc1611ffd40e63318c8f0526353a5c3c065170e40e42e68ff51bde172436985cb0b8a171c331865b05260b8c17682eb1afa198479086590a7e34ec65f8f230bca2bbc0e88e65083208ec7d48ef10c9210bc6548f2517ae33642298e1f1b413c9612f82a50d76167a577cdef0b92198c7fa85cb0cb60b8c33082ed20722e1c79086590a7e34ec32685dd0b8e3c8c63f8c971966171465f82931afa0bac3698c311f3a06fc0da8db1170632a45778f250c9a05f40bf803119a52bbe09681711cd234625c3d0390b9a3fd46f780650b921b4c2e585c50b8e198c32d829305c60bb41758d7d0cc219340aa8153191a32fc7918d27170e196281cc5cd1fea37bc2e485cb0cc6196c1498d7d05c60ba417586610c9a05540a990391d1e125c269848f092601947948aef060e339c6bf8bdb1cd20bdc67f4aef80ca19342e4866305c619842e385c51e3e2bbc0878cbb170540e603285c90cc63fd42e5865b05da3e741718661037e3a846f7864d02aa054c0da85c70b8a3c7c5c18aef1786199417582931afa1b4c65490390cc21b3c1e08e69174219642838be30b3d2e86018826d015d40e633085c90b96196c33182930b9a40e41e28ba095df171c2e486630b9a172c32d82e30cc2171478f8bc31d42199432682eb05da0a4c6be86d315de019432c8c8d19523acc6c98c970dae39a405580ad197a04c40b08d18995332a45a38c389b2719946c9850717c53d9e3ce8f390f3d3bc6778865a9cd726040fa89829c1f383c3284e7d99b239f42294ef1809234aa572cd2515ca3a0a7ffc0791a6d40260a3865099bb12d42724fa9983e34946958fa898270c0c69d5031814a02b45988af917ad32a61898cd90ca140b66e08de89feb3fd46f785cd14fa2a344098dc30c9a17240ab8663156a0d0c1a3834905da0c8c2e585c50b8e19946268661154e196c4ed8b8b1c5214fc81c8aeb0c9240b42da85e517ba16742ca842f0ae215bc2b3856b081a375c1e08ca90c6e0efc7438c1f00ca3492816c649068e19841a4853f0686199417582e905da22640ab8f3f03ba256c0e78c351d263acc434864f11f6125464b902d0bda403479d88e10cb226bc7a48bdd1eba2fb47f4842f107640c462b8c1318d6211442d8875111a38d446d88ed1972019466e4c1d982a217c43c88911c6e23744788c1d15c2376c67b8e471c5a315c6098c6b108a216c43a888d1c6a236c4768cb91c8639544c78ee518be31a4421885710e2222463788d911d2397c7228de7131a40244c58bff1cb2395c4908efd1e6e3ffc6f44cdd892a238480688991e9220ec60a885f10f2224471b88dd11e230745708ddb19ee391c716853f144633740be86511242058471e8e55131e3b947158de7131a40244c58bff1cb2397c47488d918de22244388857108631a462f87eb06d2336262bcc5716da3bc2813c5df204d40c609690309fe319245a1c1f11ced2e1e7b4865b05262e1c7348c1f00920c4c3248651085e3362577c65b052619340328f691b6a00c41348b87010239a45778313061e07bc10586511afe334c087810716853fd62e486631bde19342e5865b0526171c2e2815302aa055c7fa83430cca0d1c33080650b9a073c176831905d63fc47358cbf1a4e31fc32c85f11b6a098c3278f67170d3fc62e4866305d60c641768def0c9a172c32d82930b8e17140ab8ff5068619941a3866100ca073c7f8864f0be23acc2da85bb17ba19646da82631ece03847f08d830ca232ac2628ff69ecf307c0248649085e3d9c6c18cd91f8a114a7b3cc1f19b219427f8c5c90cc60bac18c8def0c9a172c32d82930b8e17140a9815502ae21a47fa8a8d068619945c58dc3189a2ad41a38aa71c522bac1a4866100ca17340ee895b039e3fc42da85bb0bca2f7432c859d1ed23d9c5c385731cd23dcc60f80491db219246c1842f19b219427f8cf3b201a0bac174831905da196c14989db1e7e0d247f883470cc240ac1a1866500ca1edc53e8eb3192e1b5c2f6902d11f62f7432c89af17da3da45c3808100fa021473480491f661e7c3248239085e388c470817520792d0e32d80490c92307c149830f16863ccc66c8d2117ee3f3c73f4d5d9a921abc7404e239eba22647a488131dda304c6358e2310be21e44488e3711ba23c47108ae11bb633dc7238e2d1076211442d8875111a38d446d88ed1972390c72a898f1dca2fb460f80490c923fa46088c6118d2210c42b8871111231bc46c88e91cbe39146f3898d200e262c5ff8e5919b2248a816c349068640b43324b879f263da27fac5c90cc60d1c3308065191a1932577c65b00fa3dcc7d982391cfd37be2e4866305c637bc57786611fea17243318b871d2207ac7ce8e090bce10642724e65883216525c3cb870b920b8c3314b878a7e19827fac4971d212bbe6f785c90cc60d1c1a486610a7e2bbc74b8497083216542f28e0895df37bc2e486630b9a0d241a18665068e19842e5865b0526171c2e2853f1f3a2bbc7358bdd1fea2e1c73285e51c113996330853f077e16527fac6610a7e198c1768e09195217947fa4b878cca19842e5865b2072192421786d30a7e364c2b585710ace15bc6eb8e87183e0da40328d2495df3e746f7864d0b92198c2e6834906860d1c33085cb0cb60a4c81c84910c9e)))) (q (q (ReplayFast.packedGroup 6 0x102c7a74ee995ea2f5a7cccf990c993146438887310ce3cec6f24b6f9ce62dbc74d4b579d661b5475a4b5996b22d5c6454c679cd2331c0534d438c9634946a182911b053f862ad859a9c733b9c4e88e631402273473089ff1c72272472789fd1c7638cc5288ce994a629346748de2a01b3f1c8068fe11c5e3fdc42d887b10ea224c71b88dd11e2318c6ed8cf71c8e38b432587e92082317c6348fc510ae21c44478e3511b6404c4768e551972263c772900f1c5622246338e4d1bce31bc4c688d9134e23a44dd8e5f18da40b45ff898b134631444db89b313a6273c7818e631cc2393c50089ff13fa3ba46298de314a638ca820ceef1dda40fc7b34d718fa21f3c8078d710ca132267a49007191140b672c8e5712463bf47e3902ca07f1f4466887ce9bc321fc7a4900716123222604cc09149e37845434d778f3a01ec3cf4c2598d23f12617c0eb01ea3a327d1cfa30ca1302e7348d369f9f07e43244fc79102111c43f50139c7a390c4918cb920263f1a635ca011c72314c6354d2187262f6281ec16702f93e8e7d18bdc9c4714bc29b8bd89ebb057c61e50198c963e5480c501ba0363d743244fb380c22f5a635ca5118a92b864278f8710993e262fa8614a00f220443f8ea9888e05243284fb99f721982756c64f1d5a1b647544c0794a2301c5278de09e73193c22f8eac9b930e9c1d58dc91e71310e23b817c96f33a2c5bc8d5496e32dc46218596994b2c246524f6f99e6192c7ca8f6f0aaa3a2a6b7ce8d16e635ba5c1ccb3060234ea613c02d1a713cfe79f8c26a05740ac5c190069e1f2e0c8158f0e9e232e0c8158f109dd740ac5c18eea9f1740ac5c18f8a9993332479f8f889c7740ac71d4e4d99923cfc7264e5399923cfc7294ced99923cfc6764cf59e7e332467a4e3199923cfc7184e219c422b82631ce2118c52f7e79f8bde9ddb3cfc7764dad9e7e36b2713cf3f1c4d304679f8c1098af3cfc62b4ddf9e7e33246ef4c6599923192717ce2f18d53bbe79f8eee985740ac6154c5199923cfc6284ceb99923cfc6754e39a05638e2719cb831c65319e79f8c669bcb33246f24c55970631526f0cb831bc13ba68158ee898a740ac6294de3a056378a72dccc91e7e396a678cf3f199233c2677cf3f199233ba7e2ccc910853fde6648844982b30544304fe1982a217a5bccb7918732ed45ec4f599dba0b943304d6f8b2a35bc2cc85371eb1364e019864c993735e433284bf0976193c64d8650997739bc0d190289e4b00343334fa98c96316c75f4c358cc214cc24885f918fd307617186629f2301241498d249f6f307c1b68ff99ff23492819cc970be2322a817c2891a9d316633285f11d8132965b28ca498330c1c5ed4f019ffa3c02737c1691cde1942710cc1510d23882717cf3f1c5e1fac3f48c1918b13ff64ec8ffd13b540ae510902b0cb23c14511502b944214f45114b838b9a29f260acc1519933324324864d1076044c41c4cc9907610e441c4f3f9e7e193262cceef18b13d767ae8cc90cb137be218842d02f940ee7348ba09de3172433185cb0cb617347788ff5053240e47ce86610b8e171436980651fce40ec3278def0bba16d46d98bdd0ca22e0c6558452a0773fd42e48663053201947f385cb0cb6173477890391f3a19842e385c50da606fc0da8f1f0ca22e0c5e18cab08a53bc67ce86611fea172433185c70b8a1b4c1a483430cca3bc45ee903b0bca40ac29f902f2066193c0da865119563edc2068d1b172a3e427dbc5c90cc6172c32d86510b8e17145ee86d300ca3eda817c5cb0cb617742e385c517ba19947ce8ff50b92198c36984910c0e193c76081b50ad619446558f9100ca3eda815c5cb0cb6198481d85bb0cb23d743268f3f135e21a42f285dd1966171c2e28ff50da63e742e4866306860d247788bdd17da3d24546866517162a9c55a8dc3189a38a457581d712b6073c14c89db0b9a29f43db8db500ca40ac6468dcf006209a48178f69113219246848eb90c9e23e42178fe91f0e043481985f11076213c2468ec111c215fc0b888cf183a0fa41fb8d1b08d60d3c1d68ea4983b204c3f58e8315ea307281dcff50da6171c3308f9d0b92198c1a18ef10cca40ec29f8c350c9e06d43288cab1f5217145ee85cb0cb63e440328fb785323f9c6928cd9009210bc324503b8cc2172433180650c9a323470485c90cc61984032864d191a0d0c7d4903b036a0bb47db864ea077171c2e28ff50da63e742e4866306863bc45ee81cf0b9617343288cab20763e462a985551f213ea633286611dba3ea2778c6651786174c2f68d610afa3b027d2cfa50ca13ea6330852f1ae53f9e60f8fe69ccb17c463f4ebd9d7a1a0c61b4e1b8c66165a577c4bb09c92e1e2f88e189feb3fd42e68b870c9e17242e585c50b8e198c32d8293207235f417182ed0cc237bc2da8bdd15de124429f8c7f0be2199418586510882119c70d8f9d1d61386e74784191e1a386a577c5c90cc63fd42e685cb0cb60b8c3308b870c9e17142e382931afa37bc2dd86590b6a2f7432685e505da40e47c18db500ca09d47b4859515de31fc2f8866506120c2c7d7865115ea11042338fdf07be3b1a577c5c90cc63fd42e685cb0cb60b8c3308b870c9e17142e38def0b6a2f742ee9039091e30c47ce8db30ca211042338eb09bdf1934171866105da01946f78c8d1c11) (q (ReplayFast.packedGroup 6 0x423e6b5908d05c605e4175817b05d2423c33084930a7219648498f4316c6314429b852f1a06193c3269095171639a45f984590b9634546dd865b03be192c14382d519c23d8c7388d4ea11f0b8c29f86609d47307c6aa4ee9850e196a7c2cf850cc135ae6b5865905c6198424982ed0a72349a6b5cd6b211a0b8c330849302f205ec17482ed1dd23a8c3268419211e424c018845b18d23b74658908719a619942088ca520ea40cc25a83431881424e68190929d473ba46b5908d05c61984249817502f20bac0bd82e905da3a8c22d8c69193636fc62081dd08323da4849809d1a0634ec65885b919863754208864d1f0e064c5a0864b1e723a0c03d82891f693a8e7748d6b05c610648474c9b896a326c6df508f8cc2124c0bc817b211e424a774c2e30cc2124c7748175211a3a8c84b8f9d08b2139284bcdbf096a11642724ea39d460ba46528d6b05c619840bd90970a7e3c14849509785c61984249817905da34ec330909719853a8e7748d6b211a0b8c330849302ea05e4175817b05da3a8c272864d08b6198464690909d4719842498f9d097e12d46998665068640cc7518cb1168214fc7b44ee99ad60b8c330849302f205ec640845b0c9a32348484d6ba11a0b8c330849302ea05e417482ed16c63d0c6b586590c9a3af47748dbf194a34b40188eb89a5b31443308cb31a8e40cc0ef8d129dd30b8c330849318a212d422c84e4a123193476e909096832d0459a8ee89ad70b8c330849305da14e46934fc188f200ac7e0508da11a1964171866109260bb433085391a4d42361718661092642347a18c5102f20ba41768d6b1a5a193c22c84e51e164252696cc8f1e1a34b42724d6b85c61984249908d1e8631446b58f0d08b213927a1cc5108b63d0a6b5c64f060e05e4174909496c7124c5b18d6b1e9542563268d7f1d794236171866109260bb484686590a72349a846c2e30cc2124c8468c6902f64254849841908b2326c27250978062193284ac2e30cc2124c0bc908ea12300c475c508f8cc2340c33f8edd1d71423618e831905c6198424982eb02f60bb4846908f1eda39a43278f0d2116424432c9093013a419c2088e82a1270294018864ca123198424985391a4d423e7848b4721161044741508d85c6198424983190832422c7858f0d0c9e05d417482ed0c9a35fc6c08c3ca1171394766845b03d542266588c972109421e33085f1196142163278e691a6d3f7601580a49b7703ac6414d6b83aa31442498d6b16c6194426481c90c9d3e1e7c38dba98d3074422d8c9b18812fee1cc802b0c912d8e62881d51d992d566528b5496cf2d9c5b18e9e982b23ec717885b182a21d44498e3711ba23c467b8e3d18c6376c67c8e5517f6263c7778c5f184a215c438888f1c6a236c4768cb91c56379c4c689a71dc22f7c62e8de51bba31bc46c88e91cbe39645ff898b134626f46368c68975f02145d78fdd0c9d420e2478cc49fd7334c0c180ac9ebf0dc47454d358cc20afc69a4b8b806202a2626c665189a2e2c7af4d5d8cb62d845b58d5c99b7336c7f5864a9f0f2fe47c34f0f983e3c3a840c3071c393c3e66d80d51d152da676a8b691a65396e6df8b471da9388680d8e211c5e3bb462f8c2510ba30544488e3711ba311c67c8e2d10ea223471a88db11e633dc71e8e55131e215c438888918de23644778cb91c56379c4c689a71dc2304462e8de51b8237a44758e5f1cb22ffc4c589a3137a31b46b88bd71cb63e5c72e8f111e1e41fe4d7901d135941f66bf8cdea0f7314426a8f9d1d1d3ece03b8fb2a0f30c2c6d84f0986120c4c784507780ca3da457c8faea0eb192c6da8269006201948258f690ca2381c6c18faf15f234ca839c6511956316c76786db1d8d41c67df81b51da930de74b818d186d3ede1b48fb6a0df14e468186590062029a836c5e3194d405e1a1901698670d0c1a38c330cc941ae1859028a0d336dc32c5067815a412c77450659fd63fd260ccd75198d3b467688ea305ee3062775cdd31dd53fbe7f7865099532cf46544f7d8a0a3df260acc1510f53fde60a88789c5f38bc7fb5063887204543244feb8aba0a643314c5181de192c20980f50ca53d361c58f4c9e8b0c447a24fb79f6e192a7a9c4bf1ea537f66fe864a9a1b34343294c3998721982689cd130ca53e467c8864a9f5701947d54b838062193276ecedd17052d5e5ab86609d7b3af43264fdf9fbe192a7f4cfe90c913f1632881b7061636fa627cc4f001e30325fec9b3136a2ff44d74c699dde317c6348fc50c9e23ec8018cb917be38ac62e8de718ca31444c68889134231bc4db88d913a623a47318e5f1fd631aa74ecea30d563a72657c569195d374e80d8dd30cb5418620885590b29417e326803102460aec66950518216414282eccb305fe3ee282dc64b081a3a2a82cc6530832415e32984b51d99415668c8c971d65414e7ba817ca0a305f40158e0ca09f194c20c8497190135e63328d79190d2e1e5c386609b9f373c326504d919e39bc468504b814a2cc40564c0b8c9e05746054f2f9e5e193a5fec9ad203a2ff25bec9ff18d53fbe7f78cad195617bc5be504981723082823cc7b18d627fc7308c791ffa2722822c147191130e62f7853319613cb6796864e96fb3b145be8c389b3b367432550438c92042c024802f03e201cc73b4c2d8c9a30b432c4f4f8c96) (ReplayFast.packedGroup 6 0x31fc5b185f10cca0d0c7478ef10c952d8e17682e30cc2423c3298c7f16c63cf422d8e710c9605e40bd82e90c9e3a4c69385b91eae19642e5865b20863edc7788e8f063239f279ece71211e0b8c3258e971de2194a738c2e30cc205ec7388f3d191a193279ece710b96196c171866102f20bac0bd82e91e7a1254239848d0c9a193c7b98b57196616e42da85bb0cb23da47f880311cd23ae4661845b1afe06341878e7c9ee73dcc1718661211e194c7388f3d091a193c80b86650bda181c0bc817b05da32747018c3706922f8c2cb86d10b39327622d8c9c986f123432784950c9a141c32c8f69006230da64ece7102f63edc84782e30cc21234327847308a6171c6558651193a3a3c683c3191cf93dce1718661211e194c7388f3d091a193c80b86650bda181c326849508de172c32d817905d605ec324802b015a39a41438c3702a605547b98d0717f63a3c7ce8c9d2052142c2e68d8ca053358c31485c720512fee17683210692363428585551d4b2f8c2ce4d0782f2423c73882e30cc2123432784950c9a1924015817b015a30dc2e5865b05d633f432990170cca17bc2f68c9708ea11bc0ba82e91a0e0c643278e6917e62f6404281cf187a3d8c6bf8ea517f20d542e38bdc9a0f17bc2f6846f1d1e32742e390729e7b39c42e5865b211e194c171866102f20bac0bd82ed0c9a31fc79e8665202e341c3278391073e0e341cc8bfb0bf2412c0568bd919fa2bdc7e94f3d85da0b8c330908f0ca639c43268c7f16c6172c32d817902f60ba474985f10b7216ec32786591fe23d5c79e8e911d1e116c0da8f269e7b0ba40bc82e30cc2193484786531ce20bb463f8b631d2617c43278f5702f6172c32d85bb0cb23fc42dc83191e7a116c0e78e7c9e7b3cf43264f578b76196464a843317f219246bf802f1985341e5b18d0708f2171464a4d078ca60d0c68690171a0d39c63268e7118a2172c32d908f0ca60b8c330817502f20bac0bd82e905da3d5c66b80eb0a722e6432c852f16f23c4c8468ff11aa942363278bb518b62f643288beb079206d46998311062635fc5eb8f1d18753c4e32986610a5e2de429c8659173203ac6288ff11e2611e46aa8435211a199433085f10a5e2e640758c5116f2355462d86510a7219646f58d4696f3154c6704deb99b631440188cc30aa6156c7c38ce11bd62de47564f1388e237f27f8cc1f06d23c1e7838ff0a11b2ed462d908c99af3d5c66d8e710b96196c847865305c619840ba817905d605ec17482ed19ae054c0aa8f131dba198463f85f70bf2039c2a9855519c22f6469384610cb211e47e08cd3192a10cc5fc864919fa3fc40f88adb161a01045ed86671b7a08e4665506b991e41aa789cc7f192e07640e6864f187a35fc7898665060e35f2789cbf918fe07640e68c510cc23c4c2f78cbf192a421423c8ce101e6326279ec6611e7a3a4a66bce7105c619840bc82ed1e7a3a4a7abc2ed05c605ec1758179211e194c2e5865b1ce23d5a681cfcf1ced3d5e62886611eae03cc69d85e50b293d5e62880eb0a723d5c32c8649005e07c47f88cfd183e3a2c1c880f31a062e2c2978af71ade338466b8bf31fb1421616a8c9708c611fc32890850b920c441438d4e9ce3423c32982e30cc2125407980f101d61234327864d08ea11bc62885cb0cb605e4175817b05d239c466d85530aaa156c67186090a72340c29785890cb22e2c7348f9308b607642f485cd0b8e35f467383130cca174c8394f939cd2193432d8ebd212a047c0c682d5061e3e4c7b18ea29ce319347458f6b183e19640188f571fe1338e1718661211e194c07980f101d61234327864d08ea11bc2398c510b96196c0ba817905d60ba41768cdb0ab6338c3288c9d1bd63acc64b8e711876302c69b8df51afe047c1878321068634cc3328cd11aaa307c7be4deb8c9a32cc2dd865900623ae466181d91afe0b546f54ce38ca6156c66d82e30cc2193c32682e905da338c7598cb30b6a16e42dd8659006232ac75c8cc30b9a116c0ec8d7f1a9e3364647831107ce3b1a671c65301e6156c2aa8cdb05c6198407880eb0c9e193462882eb05d20bb464b86071ce2338c190834303a6199461e8d371ae6047c62d8d55183e3df67be907597c6165a671c55b0aaa336c3298e951bea3e740df86651ae6316c6718c8f0c56353c2cb82d50a0e425432c4e718c9e07340ec8c3d1a6e35fc73482d5061e353a5b1c6531e2617dc5b186649b773144849c5050b2937ae1888d4ea12306d474b508d97b20f2432881b7061634ca5b1d0170c9d38060da81b71c02193a634c64f19be1aac68c4f4395ea34ca6b5c309050a353a5eacbd508a5423e17682e30cc2124c8478d3b1ad616ec32c4d6b8c9a35ac32782e902ea0bb417186610926423c6588c971e8631a461e8d7f17f204c422d8b631e4642340bc817b197e2efc8488c951cfa307c7db83710c9237ac73b4def9f6e39f2848c2ed05c605ec3308493211e19347a181751ad632c464b8c69187a193c1748d7f17f232fc5df845b1e4642348488c1f1bde39f2848c64b1e8605d417682e30cc2124c8478cb1192e35ac634864f1a6e2d8c175817b1a4a0a247344f4385c61984249908f02f23d0c84886589e870b8c3308493211e0bb42dd8d3a96c70bb417186610926423c6588c971dba35ac0ba817916c63d0c69b80971d71))) (q (ReplayFast.packedGroup 6 0x39846de509b98ba379284cc3950722172c84c909b1852192432d8049052603ac692509d9dc23ce284dc5c90cc5345668a865295df10645774d158832345279cc9db0cb62d347eb8f711e7137263ce8dc90f3d42663668653083211646404c0783ee39da696cce317fe26847be89b7133a274c6964de398a6378c6034f4b9da62c3c6994d2d93662cfa84bcc9b113231ba60acc151b513ce66358aea9f7b30044dc8bfd208f274c5f490469e6f1f3c8248f371f792c2e5848b0b1b7d393e7278cd09dd738ac6108eea9bab38ac610cde719c5374632c89ad1ba230827e6cf7d18de2ffc64d8fcca0931f4482487ce984326dc6104b0790d219344448c6f193623a4725901b1c5639646f38bff19c63df45834ddb98de326a60ace2718b933c67158e591bce2ffc6718cf09ba72f7c62e50459102411443f4e6b97fe3df2678cf7d18d5313e56d88751bea38dc7c988f119ee3bb462f8c2510ae21c44478e351d4623b465c8e431caa42144448c6f193623a472f8e451bce338c4d389bb18c6391c7168ee50c922f7c62e8de5205a2ffc7be89a3136e274c5f49047136626746008da7189e33c2826cdc11bd141b68368bd897f72fec8268e6b1ba630525bdd04d16f52ff66e98bfc984b39ac6124e2197f639ac8268e209c732fec71c502da09a40b2806ce6b1ba62fec806502b97f640aa788cbfb1e213bae8268bfb1dd53e2e5fd8f8a999339ac6644e4da09a39ac6e98e4c9ca741347358e5299db41347358cec99eb39ac67a4e319cd638c26efce6b1bbd31767358c5c9c83374c7204c2b97f630aa600cdd3180133ae8268e6b19d533c68268e6b19e138b66e98e2c99df39ac8268cee9bd341346f44c6398c641346ed4c47a09a318c6234c9ba09a23627becdd3131533465fd89fc9fef3fdc4484e2f9c5e21726facff711253a8e82688da9f27413446e4ce39ba62632842cdd3131d36f65fd89fe961b2fec5004adb9c5e216a7e0ca8d18992bee4db899d13a62bea61bc10902222f6a79bc7d11e6e30da756ca8d15d537ae1a18664960f269c7708c6a960b2c145838dbea11b0d0c1a38b870cc937fe02e8dfe9eaf10dc2178bdc98d72fec4d389a3137a27447318be918d63c444ff907f1ead3c4e0ae8b9980ca05f266bcf731a11357e2e38d5e9e4f2cbc59d8c970cc201945c580a90cb23dcc7e9c5391d653c7678e8c3c9cf739a45c54b3d8a72349a708c0650ca2057461e8d371816384459e80bd1cf52cfe5268fb1208d30864ce8afb9366411e5fd9046989710442725047939e411a5bec651016e34ca6d4ce2f18c63fdc8268dd317f6224471b88dd11e2311c71f8e2d10d2217443a888d1c6a236c4768e491c7a39544c78ee518ca21c44448c6f11b223a47258e2b1bce26344d389bb0c9a406c72c8bff1316268c4db89d317d236a44ce8ffd13662df280dd04d203530466088bdf18961f443e78d7115f630843254da99c5e3fdc6318bfb1ba641346ed88911c6e23744788e3f1c5a3b8c434885d10ea223471a88db11da392471e8e55131e26944dd8c6d0c9a3194438888918de23644748e4b1c56379c4c689a1136e274c7318c6b13fe39844e789b3133a262c5ff8e592037397c77f88f91bd23cec6f28dc09d873b0c32c4c639fee22646314ff79c5e21a47fb4dd39ba6196480d8da90cb538be7178e6b902a31444094da99b5239ac3244d9181622f5a604cbf118b5376655b8fb11bb2378c604506997562f62660ca3f195e290261bc3d90ca140764d389bb137a26b480e89a09f9f13b47e74b7d939a272463d8c7916f92fee4fd850b13f12e8678581491b7d3ade07985c90cc63adc5d08bfb0cc230dc2c885e5198130de61b90170c9e124428390690c99422e847817c97f70b8c2e4866297432e842e4866297430b8c5d04af78c9e27144e18fd7043a089c5ed8dcd17012e865d08af70c9e2fec2c680f321163a3c73386630bd61982845cba10cc62bdc32786650b1a422c32886171eb23642845c6630cc22fec75b85910b26163407981b50bd630dc6588d910c5a422a61bc4970c9a36dc61b4ba195ee193c5d085050cb52e865fd80f31d6e0a2c283850b0cb209b417582a5174239a459f8d7c97432e843264af795ee141c32c4af78cca3adc079864d1b6e3d645c34bfb869217243314eb78b2616347d54d979b2e193a5d6cbad1d6e2f6261bc5070cb1421e330848f210d380e3278d5b9cd23cba5afcb5f1ab53e0e0768f82993b03ac6464f738b761964018864c9ff3116c22c8e90993f307c1b48c9f1a493d5e4ce8e6113722732749c4bb1a5d405680a86529a0314f46804d358cc209c469a4b638fa21f3c738c0c120cd2dee32889211f8e2dea7afc64b0ab23d7a847c2e302f6198484786531ce2192c32680eb191a423c32982e30cc22d8c738864b092a03ac246864f08e60bac0bd8e9308b63d5c2dc85b50b763fe432c86511ed2381c7344f5785c619845b1908f0ca63a4c738864b01d6123432790170cca11cc0ba82eb02f60bb47598c970bda3d5c7788e8e9eaf116c32580eb0c9e0c8c18c81cf1a4a34dc61e8c1f1c22171c66c4e9385c6423c3298e710c9603ac7788e9696c739c4325908f0ca603ac5b14f3d8626353a5b1c2e30cc205ec5b18c8d0c992d8e5b1864c9ff3192c66c8c1f0d963fe25b1ce71211e194c171866105da) (q (ReplayFast.packedGroup 6 0x3d64175810b1efe192482a8e6917e63e546da5055815602b4680812f20a934f6330903b0cb216ec69e85431c1134f681d865917520d0433283492162193461480ed1a7a362c22c8c409a7b0d0433283490cc205f47ac8d3d1f0a029464b85f108b204bc3278f53187d40ee5d483410cca0d24330864d1f06125c81d8e6f1b162ddc0ae865108b23c6a5bbc661092e19943278b771e5a17c45d183b3076a367c75a8ca70bc63b2281dc661175219348588f83092e0d04332834918523d641758c3916ee05f408586491bae2fcc076903a96ef199433084971872193c84385f1097e0ee45cd8d4716ee41b47644f278ca234cc70780bd1e4e302a5bec651038e34cc5be80bd1f953e2e79c8f8b17b542767038fb49e2341245ef4ba99752077c62890b10cc2193461484591a263b2c2478d7b0c9e3ca47888d31213a0fd41fb80d3019e3dac6dd859b0b2a3d6419082e90632196432d850b0062410c740838b07363284657900502e242e482f8b66a00b05f469990630b8e179466c8eb317ee325c5b3cb6717b542763308ba918a23c44858864d1852077c689848f0c9e3ca422c8ecb1af6413c526909d0cb2141c2dd85971eb20ba41758319164a3acc0be8c970c6e058433290051c2e17a284ecba903be25643308c511a26123c47d90b111c22264434864d0c9e3cec56d88751bea38dc7c988f119ee116482787b720063bb43f58c5f184a215c438888f1c6a404c72a90851d4623b465c8f1118c6391c7168c291e523b2c5268dc3154e0c9417482eb156a2c940be905f1b1605740b08bdb0cca37144908b7b201638a47158bff18062a342e58f7d19c6269c84e4b2586320bac7ac866118a234c40ef8d13091e193c22c8ecb1af61edc074864d12b2418c08581710b96196c4ed8b25097634cc70780cd1e4e3842592c325156a0c6417582e91eb223ec470889910d219343278f3b15b621d46fa8e371f2623c467b90031dda1fac62f8c2510ae21c44478e35202639548428ea311da318c7238e2d1e52370c55386610cca37147b88e29151a2bac7c88b2516fa01e46088fc719be34dc62e811f192e0ca457b8eb3147e2c1c2da85b91242336460f8be49f2323ec470889910d219343278f3b15b621d46fa8e371f2623c467b90031dda1fac62f8c2510ae21c44478e35202639548428ea311da318c7238e2d1f96402c5918f971822383c62e8fc7160e24847c88d83183e359a788c661175231440ef8d13091e193c22c904f0c9a30a468085390a5e19645c58f110fd60bac7348bf31f2a410c2e5865a9e2319845d48c5103be344c247864f1a0230a432690b108b2413c29c86591716020c03c89af12b2238444c88691e762b6c43a8df51c6e3e4c4788c6311f633dc7238e2d0f6e400c7768f291d9629346e18aa718be309442b8871111e38d4751901311da395465c90851dca0c9417482eb156a39a48248bdf18ba37946ee8c6f193623a472f8e45205a379c5ff8ce31efa3c440be905f1b162f6c3328dc5201638a454685cb1e713c461928ab506320bac1748d7b02e2383c2e584bb0cb6276c3328dc51f2e3dc48058e291e223ab270bce171d3d42e63308c97030a330c7595057891e415a5d4cc290c9a42c43308c8d149a370c55388e118c621a422c8db507ea0f941fb83ed0fa2166c2ca8f6b1dde141432c89af0cb6276c174904307160e6c1c78cc119421edc3328dc506861b144ac8ccd1d962a342478d7b0c9e23ec8018f3b1e5242bc5ef8adb1ee22fcc7cb8c6110ea3e546128df51752215c4cb8871111e31d47c988f119ee391c7168ee3113238d4751901311da395465c90851f2224845bd8e2b17fe300c7be8ce318d62bac714832515693e4605e815d036605f4699844720c6114a6dac4590cc230a46da84971a2a10641a181d709ca199425d84bf0ca2381c7ac82eb1b02302a6dacc291b6a19247c885cb0cb536d661490b10cc211643268c8d1f6e346432885cb0cb60a4c7ef8d2515ca011c6da86590a0e16ec85c8d931c2639d4275835719b22f342f450b98c9a198464690b90c9e16ec2838fb708b202b457f817d1eb20c640c085c71d6617a42e28bcb1eae39f257fc0ad15fe1164330906308a62f542e3844119b22fdc70e8af51dae2d14175906695eb323c3628f0b1e3d36d63308c290c9a42c46468fb70b96196c023829300623da46da8af505d22bfc5f98b47168a33143278ed702fa3fac190820b041a39fa76bc4590cc2418c2e684530b8e111c66c8f5902e22fdc2da8eb31c3a325c2f68ed70cca0cac6b44cc588b2198424784b5198a0d0c0ee8c330cca16e468490871e6617c47c3819317462eb462c4d198cc2323470385cb0cb63f7c57a86590b7642e4327815d02fa3d641758eb320ce39a464b812f1a3142e633085bb091e3822795c0311b263dcc7958658a16f31745834dd39ba63792851d0a31cb942c684790b0a16b1e743cf80871f3542ce62880eb1d9942c62e48662967b2cf43304d6985ae35a2857cf6900f23ed2696cddd18de326c4748e5f1c8a40b46f38d2ca15b051c5ed4d1999fe1aa468c50ab99424082854c029010202b257acf6915ea3ed26c8cf971b223fca7cdc79d0f3e3f446bb8f9aa14f402c5f58cc0a143317485050a5a1423ef2851cde91df9428672e8de5209a3bf284fcc5f18c21fac8078bde9cc3) (ReplayFast.packedGroup 6 0xa4c64f4f278ca2193c0ae8f26993f423c7ac86610ca6413c6418ccd193e01943268d19191a19447918ca79eae33625d4c5c90c9201cc55386611b86371433289590ca622643318ab5068238a45468a4d1752125c249848f0f6e193443488e10c9e23ec0858c6320063cec7948b9905d20bac56d815d02c221d432889211bea3f1c84f8cf91c6e22346128e2d1f2638d442b88f11d4621c467b88ed16f638f465c8bff1caa38ac7be90851bce338c4d38ee10b96269c4d189bd0cb63e2c82189ac9753198c32486530b96196c1498c91190133ae7b88bed1a1539b668085391cd9428e71e8e54a1432f7c8504d998cc22f647118d989bcb31745ff8de51efa37044d190a298bf3fdc71b8f9315b63bbc62f8c2510ae21dc4468e351d4623cc3db8dad18ba3794439888918de326c4778e491c7a39548428dc11bd223ac7258e2b1bce338c6358f7d17fe396472f8ceb200623e25a0cb411da53bee77d84ca968700b45a14fff9ffe193a764cf591d922ea43298ca7068e19841a18665216230a43268c9d06922e1c3278ef702ba0c8c175817d0216192469e80eb1ea93a0e8168e4517fe379c7be8ce320553d56329864f036a057474b8f55025a3c7277bcba90ca603ac77b50758cc2141c2dd90749def2ea44ad90b10ca6329c1a386610686199476483490c9a30a477b8cdb07ee2b9474187eb173e370c64e8a8d154e0c9417482eb156a31344708c63170e23ec4908cf91c5a21a4326864f1e762b6c43a8df50ca23f1c4468c751f2623c467b8e3d1caa42147f28eef18be309442b8871111231cc75188ed197238ac6f38ce3134e3b846e48c291e523ec452683bb1e4219644d789bb11322dec5ff8f7d13463ef44db8e5d13a63bf45f48b3f1bd226cc6e0899d1bca3cd462e8bdb1c4e2fe465f8fe9021630e40be4fe59fca3cda61cc1611b9219843268c2907763c8476e8c391a7619644d78f731132330c75c8b15030605540578263198e41245f980b51dde375c5ec8da718be2dd46128c0d18293bde7648ba90ca6329c1a3866106861994614864d193a0d2477b8c511b763d4c2cd865b0cb23d1c8214ef797523fd43294f1192422b6c43a8df50ca23f1c4468c751f2623c467b8e3d1caa421484f8c2510ae21c44448c731d4623b465c8e2b1bce338c4d389bb18c633e47168ee51f6229345bd8bff1efa268c7de89b71cba274c77e8be9167e37a44d98dc1133a37947f68f1118b93b267ac8ec907ee336c5d4865301d6329c1a386611852193464e8ef71c0e368c7da86590b763ee4759864f192e06d47cdc2eb18153bde76483f70fd62ea432980eb185242c45cf87b7194e0d1c33083430cca370c1a48fb10c9a32745268a8d154e256c4708c6310d219444908fc71fee3bdc32788f90be23ee467c8c7f0b7616e47b98e2d0cb226bc44c80a5209609a471b8f9b16c63e4c84f8bdf199223c46128c5d10e233dc7178b7b1c7a21d45ff8e55111a3df48428e351dca3a8c4768cb91c56379c67189a7134626ec19282e9156a3cb48528c4c9def19447e389211d920fdc3f58c291752194c07590b119b634947418ca7068e19841a186651b860d247d8864d193a29345468aa712b6238419282eb156a313477b817d0216226485485070a0a196432d89db0062419a854c95b1242318c3288fc71fee21a43268f3b15b621d44468c751f2623c471f8e2d0f6e400c84f8c2510ae21c44448c731d4623b47248e3d1caa42146378c9b11d2392c7158de719c6269c77086490ca603ac33090a91e56412c0568b63182231746f2901b1b8239646f48bff1efa268c4de8fbd1cba3bf467688fb1fd23ee40c985b91b2a335a854c95b1242318c3288fc71fee21a43268f3b15b621d44468c751f2623c471f8e2d0f6e400c84f8c2510ae21c44448c731d4623b47248e3d1caa42146378c9b11d2392c7158de719c6269c77086490ca603ac85486610cb6276c0239067006604d40188f731ce63a5c32c89ad1f72415427581bb11f6020c6c88eea9def2e7c66d8661185205c47f58e091f72126424e8ef71df235145cb85cb0ac53b265d4865301d63fd285bc66100623dcc32c8ea58a0e3a92833c8690c9a3cec56d88751bea38dc7c988f10f6e400c7768c5f184a215c438888f1c6a3a8c4768e491c7a39548428c631c8e38b4825906718223e5c85b4feb99663dcc7f54ca78b92198a6cfd0a71e712e8e7cb8bd69ea714ec6c74ba997521b0c7a94b718f3e3e6c5cd8b709e5b213c7c3884c9e3716dc2f44f8b93b631b47b88aeb0cb6402c7c54b7798be309273ace9b0d8e39d261fcf9718d53d4e2e486629a7b0fb469e4f85821a38746bf82f71879427e776909e98d304b4634503b936638e26dacc511d9542ce330848f031612d48598f6c97532ea46074b2f9a0214e476150a3a1463ef2707cd7b0976383c78e8b23010604bc6058b2f0151374632c892115b621d46fa86511f8e223463a8f9311e233dc71e8e55210a3bb462f8c2510ae21c44448c731d4623b465c8e2b1bce338c80e8c6319f238b44d68ee516f62ffc7be89a31f7a26dc72e89d31dfa2fa46f48dc11bca31745ef87d10f9e0f5c1e98dd09a7b0fdc64c8f4c97532ea41a483410cca03b422c8d3d1b1636d41f68eca9a7b198469e8497091e193c8588c290c9a2ea4076903b0cb216ec1a0866502fa))))) (q (q (q (ReplayFast.packedGroup 6 0x46c7ae4dbd966a0cf2815c66520563f027c6c8891bba401c7c6909a961b17243314edf81d607aa63bcc7918aa294471d8f019c9e3c0463b4f059e0a3b7a71bc1b703d531d675b859ea07739ac4d0899d136e40ea668cbd7201630fa5a1cb430c9138ce330848f167930ae6158e3298ab30ac62a4c7798ee33426facdf518e93fde7fb8e369efb37d471b4e2f9c5e21da632ce2f10e92b6e56d887498bb31746324e519ca23df263dcc7b161931e663c8dbc980b30148424c039806338a63acc751f2538de71b8f9298e731cc7514e359c6a3a8a630cc6118494146828864c9ffb3ff43264ed19da219927c2cf850c9d41be29f906e96972d2c5a64e6d8a7e39b2841d0830ca5415e82b865296932d245aa4d6b9ad6198a6f3d0170ca5406e22d81589cab418c08b4fd58b92198a74ece9d0cc941767ac905c997b32f47ea4c9b9afe330a57dc659135e3fb457d4c6f90d22b6c43a8df51c6e3e4c478885710e2223c71a8ea311da39244448c6f193623a47258e431caa42143268bdf18ba406c7228de719c6269c4dd8c631c8e38b47728e591b522ffc7f68f7d17ae268c7de8bf319d940764dd901d135d31c66388c9a99db39745ec8e2519d9398e7318b0c993b395484250479366411a712ce250c9142c68588c9d1a461982635cfd718d540963278d7f204a2f6a64ed0b11a4632742e4866297473fb45d14bf597ea3d22821c4bf09c92d363268b4d208536b66d68b6d1c4d410e08390949d933acc64b8c84993b019464e90b10a7e0d0c3328f591f3e171432685cb0cb63b2464f865920863d5c2e386d3170e193c18c80eb1de237ba764d0b10b96196c1498c9d069214fc1a186651eb23e7c6af8bed0b8e171436985cd170e193c3268ec90bba177c2eb85d91a763acc5f18fe7092e325c31490270c6a165c6288417081a0ef47788d9d1d2e19240aa8f571c2a3a1c6248c1f1f6e2e7474280751fde02cc05d8d8302ba30ec6b68d37190a04cc0988b3916623b0c1748fcf17b6086c6a44fe78ae210242cb4aef88b22bba851d0a3210932768588c9d1a46198264ed0b11a4632742e48662993b0194858864d1eb20d0c64e86651f3e3f9c85880eb20ca42da692c3af1d5d3f9e85880eb1eb219341a480651fce0d0c3328d25193a3e7c36985c71de23fd42298e1f1b42341c3278fb90b763dcc32c904b16423ebc6c18ca91da53f9e8588d231fce17243314fe780ca42c43268f59068632743328f9f1fce0c8c85bd0b10c9a019464e8f5901d6172c2e2865b1eae410c32486591b3a16ec85b4fe79eb242c41a186650c9a019464e8f9f0ca203ac7fad0651fea1b4c2e38fe719b142de85883430cca0d241a3850720ea2f8c1f8859c9a4b19846468c1f1a4a42dc8258d4307de34c46c780e10cb22c846c14f9f8cc216d47cf4eb5868e19842dd8eb506920d0c33283470cc2141c70d8c9e9ffb3ae475e82bd1f0d42c6329845921612fa6083816502f931b66368be91ffa274261fc65b13b630fa590cb1f1642019c7da504f8b96196a692cc1f19b60fe469250b1a16217243618662a16342c48278660a163172433186c30ca642c433186610b8a171c2e5865b1906124c247864d173236d46484b998c9e019425d8d8b0ca22e6417583191c1d324632986610cc617142e385cb0cb6320c247864f0c9a124c03290b11922057417583191732383c76584111a31324603286530cc617142e385cb0cb6320c1498ab52162194425d8ecb082232443f58ae51fbe34943248c1f1e66011c60f86530ca212ec03286610c9a3234247864f2006124c79d88fb10d2238455387b71b86256444c8a8d193e19644d782eb00622bfc7388b991eb23fac7ba8eb30c5e3e0c7888c4c993f16ec2838d6299070a4c6668c831b3a327c3244f1b8a0e3c6a858c66521620cfc2e48662a163172433086532162124c24b848f17522a9c6e18dc50cca2ad47148f590cc617142e585c7151a0194326864f1e520ba47b88aeb05d6196c14989db0682293436287b712b232240ae81c716fa2e64831810b2026314476584a108a6307c1b48be51f21404e03286531f6e3464229841109423b2a644c95911f6238444c88690c9a193c79d8adb10ea37d471b8f9311e233dc0328f2905d232244468e35202639548428ea311da32e41758341149a2a346318e471c5a400c3db86511242427c7158c251bce215c6718871134e2dec7708bff1efa3bdc7bd8f5719b20da45924f7b8cc22fdc7bd8bdb0a6e367a592c959113223ec47088690c9a193c79d87b72006194484f8c2510ae21c45bd8bff1efa2b6c43a8df51c6e3e4c4788c6319ee391c71680651e520ba4644888d1c6a404c72a90851d4623b465c89211c56379c67189a71dc22a347b88aeb05d6276c1a08a4d0cc21fac59285370a723f948538659135e2fec79c8eaa964b1fac329865118a23b2c25b8959113223ec47088690c9a193c79d87b72006427c612885710e22dec5ff8f7d15b621d46fa8e371f2623c46318cf71c8e38b40328f2905d232244468e35202639548428ea311da32e44908e2b1bce338c4d38ee1151a3dc457582eb068229347bd8b2519b22e641b281612016374479c905f17b53bde1a08a4d151a19846468fb7194e3dee3308bf70b6a2f6c7598f39192e28fc520832d1ef542c62e48ba90cc617142e585c70cb6) (q (ReplayFast.packedGroup 6 0x382e2e486630062417c5ed8e0b1c1a40c46db81dd061e41847748d7c9c17172433181df03b6382c5c585cb198e196c143830f1679340629c8d01191a19645c581db1c153d363258e8d1ef233cc7458f4d1ede3adc2b590589e27124c60786609d5319448078fc71bc93bee3258bd90aa63ea26e9ceef16ee31944468e3510ae21c44448ddb11de32e472588f911d637a48018dd29bcb24847778b7718ca42c44468e3511e6215c43888891bb623bc7248e3d193a311c71f8e2d11d2392c7158c21134e3b8480e864f11f6400c5bd8bdf1bc941862829060971b2e345e58efa9a430e1c6905009a0123aa2850ceed16ee31944468e3511da32e47158c2110ae21c44448ddb11d2397c72c8e6b13463fdc4788cf71c7a32746318e3f1c5a269c770901d18da2bec7de8d7121412f267df87ce9b5701c47344c43a0c630a46214fa19f421942607c2e3181d2b86570864f1e76193269ac11d0c993f8e1b4838f1aa93aa67548fe296932d945a48bdaa013111c804501d934e40726d7cbc3177a2f0478f86650ba636bc69a86590a0e36ac5e48d629ceb19642838e74a10f1724331908f161941e664790789ba7374c6e04c55939a37047308de918aa3bf45288e5d210e38ea603c6490222301a843ce4f1802272278dc5d31e353e262da8f889e2b3c543304fbb9f76198282cc4110b3d39d673a8658a13b15a42b38c87038e19926e1caeb1c523712815d02b1b853f067e08dc2989b31346e14dc59b8a370a858c88d1be938be42b8e2e98ef3c0c63b50ad910221fc80390ac961b2c3485882e30cc1413e5ed82d5209d3b662b98ed8a16342c43265017a02e194a7d6cb430cb535de3ce879f1aee3eb26bccb35167635e2858d0b1213a41643288f59210e2c341718b870cca3c4c29f8d3121621994328830b1af93c4e62884191a194166843909d09222c3482c8f1305c603ac7fc4cd1935e269c4dd8c6d134633427fcd0b11ff233747788c309e27427420c8b0d210e124482c82e318a242c47788c3099a3402c6685087a10e194c0758b0d210e194c17190b11de230c259ec5cd0b92353a843c64f213a2c3424b9087167a19441888f13020e04348128d7b036a3b32812c64f1afe05748128c3d1eb23602789cf130c9d2cf6843909d161a42c459e8497063e0c6c18e841908b2345457784e50cca3e747c24b3da10e4274586849705c63d646c082eb05d22cf432c8459092e10643278e931a2a13943328f0b212a07447015087a13a106429f8b0d1a6242c46be50398a7241d284ed09d01d631445869039210e194c32890b11a2611642478ecb0c9e35ec0ae8f5905c60bac793831b063e0c4481a8b811c39421e84e80eb0ca6019481c86511b4a193c24780eb18a2344a60ecf731d71427658690b1213a194c61882e31de142760328c8d20721944586909d183a194403290b105c636947ac82e905d6193c7dc9087091e199465881b70616325c64390331ee6330c7b68ca5168142760328c8d161a40e43288c1d213940d673490351e793076032810d2162172c32d82930b9235f460e8f5905d605c4185831306221994843864f1cd235fc0569055026a335a84ec065191a2c3481c865105c605f46d28f5902ce193c2478fb91dba123c7198f730cb23ae484e845b199940e658690390ca603ac8588c3105c63bc281cc065161a172481c80eb191a42cc2e680eb00ca418c85885cb0cb60a4c7fa8c1d1eb23e7c7918ef10cca123c7c250b38b9a2c34032817d1cde0bac7ac82e3207203ac64685c9216242cc327848f096a421c7dc8f2320d61992859cb0d1eb201940be82e3216640e458680651b4a1724817817d1cde0bac1748f5905c603ac64690b11fd634c45d38d4f09a6323c758844118fa3bc476f4c7d83a231f47cf8d5ea05f2c34032817d1cde0bac7ac82e301d6323485884d909aa2e9c7918feb0c9e421c332906b8b723dcc835902f206140e62e48065161a42c481c8f05191a14e4628865920ae2e2c3278f291d76043481a85cd0062353c1758e691e120c3c7658d7f1b8e116c6824ebb80ca415c3278f29010600c48588db905d20a2475d85cd1a9d3aee784830f1d96116c75d5039a072193c24784b508b2310281cc5c920723edc82b8459161a3b2c25d8d7b0cca17348588d311f0b353c0b883071f093ede81c8b0d0b923144208810b0c9201947db9063216211642e5908308a6196c22085cd05263f7c6af8d4f1eb20b8c1758171168e16d47349054a0732c3417582e91eb201940be82e312b217248588459216640e46988ecb097635ec3328c7d19663dcc66990b91afe380c6a78b5d191531f63328eb3192e35f4701c3070612380a81ccb0d00ca369449088e118c60b8c0be8f59216623ec67c8e2d1f8e0ba455387b720063bb47948f3b0b923144208841b1fd61fac44c8869174e3acc5bb8ff715b6134442b88f1111a21c467b8e3516f638f44768e6b193a32e47158c21134e3b8481c8f9f0b9a31447378ab5216231f42e590290cb6276c28385930cb226bc8158ce720ed40e62e68ab5161a01941718aa7216231f46e28e2905d23ca43328f7110d222640be82eb1b4a05848058e6f20063cec03287b72162238454685cb15d6196c6739039197a41dc7588a4d087e3742600cc0117f938e65ed8fd71c713b3620c84971d99334657d8cd09ebb) (ReplayFast.packedGroup 6 0x14fc332864f19ce34e26aecbc10b9207740ed85c50cc2112c228866320c63c4c6ae8d2f1eda01ac7d5864919b60bb42178f571afa193465f8fbb1e122cac3274f6d8cc22c3469785cb0cb61734331817d1eb2362c3328ce71eda336c1458d6f0bca34ec646864c9edb05f46c586651cde0bac7ac8b0d0c9635f46478f0d0616193c3288ec71b7239a41e683c717e23db46908bd90aaa416a6aecb0d0822192a5e0c5c905c6198a637ccc718dd2f162e48663211e2c32609cf0518252ec62ca8bb10b2d34d64268d35109d2efe5df8bc515c12ef65de8bc115c12e964d18ba498df141c32c4fd39fa61982780c4591e0131866308c6e9f1740747c54b6196c2357280fc57d203d2e3631a8b8ca0873a848214e059c0a198282ecf0520b93a862478ea0994732cc6514f078c9201047834fc3864a3f0a5b4c651078e11b42208ec6983b32cc60e4fd38b763f4a62ad0071fae31527a1cc511e0a0f0c0524afb95f630fc7d94c619dda2ddc6308f430fd52f865f08bd6a1330e4484c4dd98c96156c82d5099a132192a76dcaeb1c523b6c6ec8dc49d23194c7488e671d2d424684886529e8736bc5ef502b8cb226bc8154de39ed61962780cf1f199d31e67818c791e02378a826c64f11f6400c77e8e3120992be657c8f429e8319446bd864f161a192c614806b00e219241b48d551f7e3d045b48d331e3a3cc47a2507d9cd241f2573c10702be05f26fac64b06e2335e32585591add3c7e24b8ea097932f243e84c4d89263a8280cc52f0a6e40627c7cf8f0cc9407e2b58587203d399e73386c31f85399e7e18f591cce1ab455381d712b6073c0e98349064a2a3455a908d189a3c7c7ac864d19ae382c17482eb0b8e37d26aec65b16d635745738e7f047208f43334cd78cc206440c7906f19ae3ee26facf590cca198443487e90c963cfc5bb8c650c9a3cb442b8871111e37d44788f9d18b234745f685d30f6e3ec46318a4d11f233dc7238e2d0bba3ee42978f050a7214dc646906f1cda19644d78daf216a01740bb8b0101263fa46ef8cf51f323af475c8ffd18e631c458c82bb11da23a40948cb91cbe04ac7218e451dea32746108ee5203a3d246368cef1dfa395c73589a3136e2bec8238dff011a265c5f98bae9e3f19943308f9d1e3e36c48008cd7031e2f4a581c4ef187d2f4e47c85b90b6a21a43f4864b1e7e2ddc6328e0b18c62f4c5708bdd10ae21c44478df511e233dc7238e2d19ae3dcc6598eb916062d3c2dd89af0cb216e43db8e0b10d21fa432582eb02ee373c82588991fd235c46f085cb1b5a22246e9865b13b6426c6ed8e4311d2327472f8ee51d0540067ac8fb90b02358a78fc6650c623e7433286610be232b42b38db10b9e3d642ee8fb90a72388c32c864d006232340bb906f03220eb42e386650be23c7c7fe90009ccf193c7ac86ad1f3a192c733834706920c841918fcb20ea22647c04d018a5e3402635c65b13b631aa83ac6610cca192c29f840d0b2a32647d28f6b1a4219646f68e8a9f03075c4ad864f036a192c7ac8e670d5a21a47c04fdb821601ac0158fdb02f93e061a386651c160c9455a8aa7151a31341a4864d149a3ec432587e90f6e193c79d8ea8965732348378b2b1cd13f2e32781b50c963d6473386ad068e3e747e54fa58cc219945ca852f0ad635cc2f78d1b0bc23b027e5c64b1eb2154c2aa86610cca17142e386d31f963e945e18f9f0b1235827e5c6610cca14bc2b58d730bde17747604e678cc6156c7334d018c963de47368c8d0c9230a41b48f6f0da23a9a705d08f11c136be3e88f610f9d343632980f3068a343281ec05d2079411e4d2899d1376411a5d2c9b9136e41fc4ce4dc3951a3f04675863d1b853ca62aa8f28a1032ad47e04ea1981e1982794c5351b1d3d066bd80711bfe3c247d04f139e261932829cb0d0c9630a41f19052a0b3193c0da8f449e2713647898b0d181e198482c810d09ae192c085864906d2172483184530cc6123c32785c720123d047458d290736192c1b490630cc23d640b882eb20e23de47948f6e9e83416426b8f13161a192c2e384d309b2303c330810b0c920da42e490630cc61734247864f19b6154c7a0838b1f2a388c7ac81711d42323c6a7834303ae19947cf8e7c9d43043483184530b8e402433185cd1d420d0c7e28d4f21023362750c6611d422e92840cbf7210236ba7a0cb0d0c9615540869063021619241b484530b8e4024331817105d62c346aa86610c963d648388f791e823ca666c85f50b6a3aca838d0710ca141666078661091e193c7898b0d0c96136426985cd0b92198c82c85550ab2196c7948c2900ba01c4035864906d235540b98f591c1634040df834319ce3f2a705c64f161a192c32881b51f7e3d146994d018cca19843258f6f1ef215ac2f78ec10bba3aca794cf13161a192c82c85590cb6155466d8c0f0cc2134c26c848f092e1724331864f02fa3ca46d281611a023d6417582e90ca2382c32c8f8106860d2483a86649f0305842e486630b9a2cf46478f7518b63e045f88ce717ad41667898c0f0cc2136424784970b92198c3278b0d0c963eac0be8f291b4a05847ac82eb05d219446808e0b0cb241640798d8ea0b33eac2e486630cc22c34325905920a219241b48f4d0cca0d0c65b50598b9a19840ee8c9f0bba141c6c78eb320b232f43198d6b0cc9))) (q (ReplayFast.packedGroup 6 0x37d63268f3b1b5e01740bb8c6120be42b2750cc8f1a9d38de60786611c6e3c54750865b0a0a37d2750cea1181e19847ac8eb90cb214e42dd8d3a990316245b94eb99d7219247508c0f1e2a32047ac8ccd1e0a34ec6598dce999b3c7c1758eb90c9200b40358ea1199a3c54821866506863b2c78684b5015235e41438d7c9d733a846078661199a3c54821866506863b2c78684b51eb23c7c75c8fb91e0a14e432c864d05d600c42e685c91afa339c66d8d791a8202a275ccc0f1eb23ae471986589d7332cc7508ccd1e3a3c54821866506863b2c25a8d7b1902193401882e91d7234148318b0b08a605c45d04e379d423c546668e371d952f061708e689af335ec734864f1e1a35e45e04f4584e23d126a6cb1119f9320622d8bc51901323e6478d4d0cc52c6678e864900d6042c7f84c7186920d1c3308c4b9602312a639cf611da941366aa849f08a52c761a181bf2111376678e86489d4b19842dd8ea4a0572ad4331865b13b60ba48155087a10e37627b2d0871ec93e967d28b1c97932f2458e4ded9bda2c72680d0871a01399e8438e669d23421c7484b6996d22c7280cd08720313c96792904c9beb421c6fa4f619ec22c72690cd2116393ca67948b1c9f433e8458e4dd39e4a374a77dd0871df53aa67928ea91639428658e8f25214137967928de4a0e341c458e4daf9b5e2c727c6cf251f19426e792909a98bb3c9462e4b779e4a2dda630cf2518c1317e7928c5e989f3c946274ff19fe22c727afd0871ebd2de65bc8b1c9e1f3c3c58e505ba10e416a710cb1d1e4a3882839d073163940fe81f8b1ca083410458e4d6fa10e35ba7f0cfe1163935c66b88b1ca01b421c8064f6fa10e3dba7d4d0871f513a2e8438e8a9e7f3cfc58e500fa01e2c727d3d0871f4d2dce8438b729f7f3efc58e4cc99e4a33227b1cf6316393e567ca8b1c9ef33de458e4e4d9e4a3932729cf251ca533d67928cf49c633c947184dfda10e37f26fdd0871bf5316e62d8b1c9a53421c6944d1b9a362c72688cd111639345e68b8b1c99e7421c6794ce599ca2c72666cccd163933866708b1c9d7f421c75f4ea7a10e3a9a7fec40f16393af61b88b1c9933326458e4f998aaa2c726efc55316392c062ac8b1c9a3b156c58e4f318d922c7278ec36916392cae1f98b1c9edb101c58e4d2f8da22c727ddc40d16393c562088b1c9e330fac58e4c13870e2c726aec39b16392f1e1c58b1c9e2f0e3c58e4f0987322c727a8c3cb16393d3e1e88b1c9dbb0f8c58e4eb587b62c727f1c3cd16393c061e38b1c9aab421c6aa4e8da10e3a3262ad0871d153a268438e88a04719640189022999f346c58e4df7a10e37dc58e4fad963a307c1b88fac9c6f03cc5e284b5097e194433283451c6d31d658e855b18ea3f8278fc5c9163a102c78f845909ca303c3308ccf18aa3c047f18d7b1d6a422476e80a11d713ad658e8fe31e02198c62a840b1e3e333c60786610c9a3ad432c80311dba3ae27f1cb1d210e3c043318c5508163c7c22c84e51af6333c326906302160434083864906d23f8c229849f1e9e3ad41a186590cca00c425f8d8b0c9e2e847a84f4f963a421c326810b0c923d3c66d845918aa102c78f84e51af6303c1768b3d02e20bac7844c55981e14fc3304c6b9e4a276c32d8fd7203a27447318ee7200e3bbc5bb885710e222246ed88e91cbe39647358ba518d6315478b8bc721352e865d08650999f2c7422d8bc5199d328e1a385390cc1335e8438cd69a4f19347898bc51a76349c6514d4b99b6323c3128d4ea03f0d24079908899af141466b4f8981e64222604d087163a30a46ff8c091d4d3c9684387e8963b421c3254add95ba2c747924d819e0a14fc0524d79897e35e27a2c02d01512e9e0da9088971b226471a4fe39fc6192a780cf010ca5328e65186589d973b2c78984e49e17194c0db83431d2932d61a48cb49c1302a434e80ac9ecb192c2ac8f64978f38946d64df1992e3f4a586c86910e13a6622d84591d31312e29f90929b97198c16a8ce696b3054c0e18e94a11342240f54b0b9afe193c6bd8f0d097e2c2c5ac4d3f8cc20bbc6a98d3ea1132f147474d4180ca35047d54f099e123c348444bc58c9a17243318bc51b96312c0ee81db161a172c208865b1be232347d58cdb1af937c66be8cdb05161652586c64b211e2c32625cc4b0c96423c5864c4b9896423c5864c4b9e26116c6258f0d1be207447ac81db178e358c6078e091e16351c2978b8c9e1734047044bc79e26116c62585c7178e076c2dd85b50cb2357c5f682e91e1619446808cd900620da45d386489e173c347858f1303b63c240e8864f1eb20b8c84782e902ba3d145ed8177190a36048574dcb981e19825e0caf917ad2f165e28c0f0cc12f163318bc703ba07440ed8f1308b62f145e08dcb0c9239b42f28e08974f042c7868f0b0c9e35fc6618ba69b973c4c3258c4b0822198c1b485cd0b8e17942ef8dcb1e1a3c2c7c4864f1c3a2fdc66c8651061605743328c85203e352a6e5c6631a9e382466d8dcb19193e2632583690b8e312c2088f0d1e8a194466c8f6f1a020bb47c44bc1a11e198a5accd7f17b6193c7868b589ab32d7c6ac4bc7978e17345e086610b9207740ed8f1308b6172c2e2865b1aba10cc2168c950c9a19242da8f5918263c6401785070cb1304e33085b51eb2304c69d8f151f76) (q (ReplayFast.packedGroup 6 0x37640be507f9d96194c0df85c90cc60d0c83f845b20c6114c78e8649021619326abcc971815328e65185070b3936ce78e8bec9a2331448104c5797823d125f6cfe31d4d309e0168c199832309a638cfbb18e12f76438887310ce3cec84d4ae185c6198283fcecb1d29340e60f8d029dcb1724847866295e7223471a4bb5976a355267aceff19ea37a257ecafd15e633f2770cee11dca41fc4d24f89837e3e2274dcc5b1aa93b6e2e48662a0333de480c8c2f1cda19226eccc2900d637646aa4e4f9392393c76d50379f7e3b4a7e7cfcf206d2dbe5b785cb0cb52dbe2e58b6e978b0a1c1898b3c96df2dbc2ee85e50b9a16ec4d78bc512b63d6474d8e0b113216e42da8f491fee23c463188690b8a2b8456d888d1c6a23b47248e471c5a2b8c4918e3d193a3b943288bdd17da276c6598ec30cb2054c0aa85c9156a423c17482e3154e315c6888c8f06220c2c6d98bdb1aae19947e0901f1d1e080c0ff817d20fa29340738ff31ae2042c5c38fb11fd2317a688cb6f0ca2353c66d8287051634440e681b51c02029470c864e9a2334442ca853f01522be47ec4c5785d22dbc2dd89af178a256c70588990b7216d47a48ff711e2318c4348adb111a38d44768e491c8e38b44918e3d193a3b943288bed0cb201ac0b981771fd2330c62b8b5b16ee2f6c42b83111fae21c46a78ee711120a1c1458ddb1bfe29344748fed16662cdc72589a5147e38ac4dd8c2113a2268473189b7139a39846298a5118563d940db8fc5194a0cf2571cb6f0b7216d465985bb1d8619640a981551d36116c8478b1919b2418c7ab8cc30c922b8c0f8806b1a3e3c1c73b82390cce05f411480e7167a329c8444d5782e205946ab8cc29d3717243314b6f9d96194a6d5c0a51b56029a78fccb31ee616ec76180a5014e2ce46ff4ca7991e3e7465d4d8998a22e9a6dcca41147e0a747d886649f673ecc6dc4f5d9eba193a73ac3451f1138de47d90a0961f2c3c5a84d85805636126bdc05d00f22e2a765c64d1eb211642e285c70b92198c6078f151d9635ec71b8e750c9e19842e5865b1b12057432884b9096e329c324806b02163c7c60f8ff11cee19640fc8c9f0a72141c2dd8b6f1d362e3c68b4f1f88b217142e38f150b92198c6078e370c9e36240ae8651194e19240858f1f00d6248447d889915c21edc8018eed16ee38bc7be8fc7111a38d44798cf71c7a215c8078bdf213621cc4448ddb11de32e47158c05188e33e47208aa7156a3b2c6c58dc51c5219940af81611af639d433085cb13b6196c5468cf3209a2f0c5ee8c95170a21a44708c0d1e4a394c5bd8e511802300c5d289cf203a269c4e98c7b1dc231b47c590b91a4e25647268ceb193e141c78189ad05d2417c71c8dc29e073984324864f151a3c0c7278e3b15d6370c5418c0705ba0b7c02280411b9a33fc7048d6d149a165c1508a3f18f138ee71d8c7699d7400c3db89af05d20bac675900b201a2baa7c5c5391c4626bc5b982e905d6162c5268f8a978717243318c0f154e2ad422c8f151d9636246c58dc51c5238dc327815d0ca219842e38a8d178616d46858aeb179e3acc6a38c4c979f2a342e48663181e2a9c55a84591e2a3b2c6c48d8b1b8a38a42e38bc31a162bac33085b517ee38dc327815d124223ec44c85c515c23c7c3db90031dda2ddc7178f7d0ca23f1c4468e3511e633dc71e8857201e2f7c84d88731112376c4778cb91c5630146238cf91c8219940af85cb0cb62f3c5e58bd1132e327c4d289af1dc226ec1748bdb1fae3c4c65f8589189b3de47464f138b96276c44c8f13189a25644708c2116f640ea826c6511e2a33cc22c85c50b8e303c653892111f622645708f1f0f6e193c8018eed16ee38bc7be8fc7111a38d44798cf71c7a215c8078bdf213621cc4448ddb11de32e47158c05188e33e472086611d962a342298cd9209a127c22085b51d1a342c7cc8aeb1a8e17d45e78bcb17a22f646708997193e16342c4857d16ea23844d289af149a3c8c5208c0d16f63b844dd8f13180625644348fbc9a8f19447e3900f1e3e1edc60785c70b8a2b8444c8d471d663c4c626858b0af625644708869149a29046f24ca78cc23c747b78ca71885362622c85c90cc638dc3278f15181e19847658d7b0b8e17147a086491e3a362465386511d72196464f8635179619947ab830b1cf9329e78e8f6f0bea329a7a0c06b0216423c0be4d898b96196c6078fd30cb22c643308f150b8e171422c8eb90ca23dbc621c52f1d6616d46534eb98b96196c58c85c90cc60bac17484591c6e3c547658d7b0b8e3ae483e8dbf2012114c83184331886362462a8f991e8141f63278311062641f273ac64f0cc200c40158f730cb2192464f85391e3a39d45e68f5708a6336470f865102ba396c7ac8df11f353ae625084a308a6310c6aa4ed1995e3b42811c65903e200b411d826d1a3d3ef671888991bba376c4748e5f1cb239ac4d18fbd1cba3bf46f48dc119ea2ef47a44d899c6e36240be4ce9860e353a63bcc7719d230aa7b2cf651f822a9c17185c90cc53d962e48ab49b0301ac0858b8b031605f26fac64d1e7606d40ae85390cb214fc018892305d2423c70582eb0a5e14dc6d789af0f6e3c143248df51e862fa45c58d811cd201e4041807d01e22fcc1898e5b18c23e847ca8d331102401c8568f6515da05146e390230cb5) (ReplayFast.packedGroup 6 0x2e5c62885071ff640846578c8706163e9a5d8cf770cc239d45d98c511bb22fcc5c88b93172e19945d880f31bbe3bec7ea8f09185242ac3248c570cb12ec673a8bb318a237645c88b93172e426477d50ab97222e5c6ef90aa9eef2ecc0798bb31eee196429c8c510a0e2ec27f8cb9117262e5c77d8cf318523fc27bbcdd91766193473a85cb0cb63f8c5c98f77184e30a45bc8ff1185d309e5d98c511cea2e445c98b971df53dde5d98c510c9a39d47bb810b0c912ece73a8fe31bb22fcc6ef8bb31e12192461386591bb239d46ef8f090c923f8c5d98bf30c9a36140158d391aea3c1478a8c2920962f5c1358661176a2f046508665068606fc74c8c6f0b2a171c64f8f190b762d5c5e88bcb085a33625e0c5c90cc53c5678a85c90cc53c565c98e75172237645cb8efb17e63f8c6ef8bb30c9a3c24324802b1a723c543308bc104ca35446724f15972639d45c88b971df63c546508de70cc932865f98dd91cea3f8c6ef8bb30c9a3c243248d8517222e5c6508d009e133c246d94c6f805635d46374bb59d96194a73ace751d96194a73ac5c70ca206d46ec8e750c923c2478e8bb51db631447658de717222e5c80f8665194240546ef8ca30cb22e0c7ba8bf31b5619440da8edb203e3b2c6ec8e750c923c2478e8bb518a240546ef8b91172e379c3328ca1194619647538e9708b610cc7b3866117e63c141348cc70b3a05b483885e508a62d5c2f68e1e9ceb376473a8f091e3a2ed462886511db63b2c0da8b91172e379c80f86651eea32846ef8c189ceb194476d8ecb036a407c6ef8f751cea314460c8de71bf139d632881b51db6407c7ba8ddf1cea3b2c7b386610b96196c5f98b91172e2ee478285391a72196407881f1213a199465085990a16347c66a8b531f560c447348c2900da35440488ebf166e2c246e3864c961319440da816b20e22c240d04e698ca20c442e5865b03e22fcc5c88b93015239a414782e717b60c6418d816b1d2a36346958ae91636307c6e68e8d162631ca7d5cf670cc219440da8edb203e2ee429c8f050b96196c32c81f11cea377c5c88b97213a199465085990a16347c66a8b5317e63dd469c80e71f5602a47348081051e0b9c5b08f4f185e307c7d68b0516bd2d863288f4b1da62f6c0a18b609f57377c7d5509d8b96196c7b386610ca206d476d901f177214e432c81f117e63dd473a8f051a72377c7d586511db63b2c785830b01ce19640da901f1eea377c2e5865b17e62e445cb80a91cd2020414782e7213a32842cc850b1a3e33545a98dfb1e9e30bc60f8fad160a3f226fdcf4b1da62f6c5898b60a13b3b6c5f98651036a407c7ba80a91cd20b9c1a1830b1bbe37645c88b93213a37ec746850b1ec2347c6998ed3161e0624645509d8cb2172c32d8edb17e619440da901f1eea02a4734828f05ce0d0c1858ddf17222e5c60f8fad160a3f24657909d1d3a06240ca8b491f892ee632881b51db6407c6ef8e751d963d9c6ec85cb0cb62fcc5c88b93172e3264332830b0686379c78580f101ce2ee4614859b0b2a32bc6fb909d0a163a7460f8c97162e2d5c65985070cb207c468f8e7919962b746634bb99bbe3afc5dc859a9eeb377c7b386611bb23eec29f8bb31772166a5dacbb518a939d6015864c9f932d7c285859896bf33545af8fc898332fcc6288d89194619645c18c18976742647dd8ebe9ecf172417186629bb33b6c1718dd89b1f336c1458d8e9bb33b2c6ec86511ece19945d98c511b8a194c0da815d154e19844ad8899172e2e446608bf3200639d40788a4d1bbe17243318ab51e160c2c1a18fc505d60ba47148d33162639a47a78ebf185205f45828f711eea2a345758e55025a37d40d08ed105ee2d9470e4e559caa406c779815a9eeb3b2c3298dd90ca205747b38665176631440da8ddf0b92198c1858d331e9e3afc614817d021619326a7c2d50622353a694cce917b5340629c85070b393d9e76586531bb219440da815d154e19844ad8899172e2e446608bf317263d6476d82eb1ece172455a8e69203e29346ef8ca11a0234a478285390cb219347a0906f171637d46288c291f823afc1858f749a5316742f28d579d663ee46ab4d018a7e3eec64c4f759ec234ca6eccedb0c9a37643328f7517222e5c6508ddf1fc6172c32d8b931a02314477d8cf31a5240846148c1f0c9219640858b429a03376433286611eea377c7ac85cb0cb62fcc5c88d0119323a947dd8659215e2c646044f759d96194c6ec86650c3e3f8c33083491eea314483d8ba71d8a11142e38b889eeb2e5c5c88b931df63dd47d48f770c913dd676586531bb2199430f8fe31eea3e7480f4fa9985205f4085864c9bb33b2c6ec8bb318a2377c5c98b91172e3bec614815d1fc634a4324817d02161932816ce3120593b466ef8b91172e32647684bb3a02e17243314dd99db63b2c80b8c511eee19246ec810b0c993b46768859a99d30b546744f779fc6377c6944dd99d96405c6288fe31bb23ddc765817d1cde405c6288fe31bbe3e9a7bbcecb202e31447bb8fe3176611347464f779d963f8c2e5865b17222e4c7bb8c8f17662edc30d8663202e31447d48d291d1a30a460f907f1d1e19645a1864902161932747c6631d96405c6289020a0ff3b2c32986630686172c32d828b0b9a353a7bbcecb0ca63f8c7628f770b92198c1a1907b20fe)))) (q (q (ReplayFast.packedGroup 6 0x1924332802b02163d047d8903905d20bac32c89af201633f42dc8c1d19863d247968153030e378c47c8f991a3a3b7469a8ab50fa2313a67ecd651dca238444c886920d23f846468c5116562d643268bc70c92042c8058f3f16ee31947be88f11db63d040158ebd0cb630a467e8b11181e199481c865905d60ba46318aa70f6e3ee47028f05173614bc6c08d351b5e23e46648bdf15e633dc4388c9d1c8e223c7c68e2d1c6a376c77088ed11d232e472f8e451842378c6ef8d1d1c4640ac5ba8e6b181a40b2805cfe10cca3ec45268ee511c230a43278da51c51378e8348ee51fc232346288b2b1ade303c5ac86651f6219345e386490216226452688e11852378c8058da51c5217947dc500ba0d23f846468c5116562d646078d6f1bc6193c2f28fb89bc7177c7464b2b8c9a2c645958de296b33b2c70a90691db60d0c3268ee516b23f845e386491e8200ac6468c511d7a196c614810b19fa2c4457e82eb05d203c40738c0f201636943278bc51f723c1429c80a90cb22b640f88f070cce08e468f8cd516a62ce458d904f17ae0a1c6c64bc59d9638543268f0b06860bac2dd8b6f0cb22f14663500b9c2a2f1c8348edb06861934324810b00563f846468c511d7a196c7a08afd05d6226480585bb183a2dbc32c85cd0b92339c663500b9c2a3b2c6b2864d1dca3f848348edb0c923d040158c8d18a23af432d8c29021633f458882e91ee20bac57e900b068639bc52688e1181e1edc546886920323ee469d8eb30c9e126479d849b1d52305c5758dc5188a18ec31c862f20a6166a80cce150ca233cc80c8f790b8e32ac2e68d4b1d8d2f1e7f09069191a314476d8bc70da638541a18d5d1e622b7c2e38651036e0c2c70a86510b8a2cf47ab8cdb165239846178e1f206d2f1e5e38f310cca3fec7bf85df1d193dfe5e386651ff6303c64c8f950bca35ca646d0691fc23b6c7728c29181e19346468f7f1b7219247988d5d178e33042e48ecf0cca3e7c6b28e1511321b4c56f89230ca2193432c8031209602941348d7111c2303c55387b710d2171c7a485cb05d22c348578da5036a0c4c8318e7c95bf171c6684ecf9d9641a476d86d31b7219243268c29191a303c6878de70ca2193c2e38cd11d2316d47dc4db99c2a3dfc32c8c290c9a00c405282691db63b94085817d206217246dc83430b9a172c673865a9b733b2c6b28e151dca2384434864d18523dfc32c8031209602941348d711dde2ddc63290691db622647be88f11fc2172455a810b02fa40c46dc8e6f1d22054c0aa82e91ed232345268c63181e2a9c3db86651f823e7c767815d0c9e23e47dc85f115e633dc2dc8cc318fe32747238f491e5a2b7c7c38cc91c5a374c4388ee11112376c4748e5f1c8a308475789231cb239ac2e58c3e9d5f3854332864f0be20c4c26281a5034e172c75790890bba196c03f832318b2308c76c4ecf9aca41a4607864d1fc230a464686651f3e2a9c76d8ee50b922ad47e08f7f0cb200c40528269021605f48188db91cde2264174904b1ed2293447087b710d219444908e291f8e13147dc818b0b72179447c8cab1e5a42847678eb516e13dfe76590690c9a3f846148c8d149a3b6c77288e1181e16ec7dc864f1cea405c3328f7f1f623e54324810b1b4a22647144fe19c2a3f8432790690c9a30a40798db70cb216ec60785391f713f8670a90690c9a30a40798db70cb216ec7728edb203e0d246078e751fb63e2432486651efe3e52714cd650c9a193c79d8c0f154e1edc4348ea90b9242025d5c30b167937165538d731d6637145d58e291fc22ad2579cf7d11e233dc71e8e43124632e47e38af311d92fd668e8ab4977b21a43268bbd1e7623e472f88e91bb622245fa8f8c989f313c7e050698b9219841718662a12f12347024bdd98ba2f726b2cecb12b5385676586529e3b192478e8e15085e3592725ce4b212e23a27fdcd1b1c4614dc6ef8ffa9e5319847118fd30a0e3ca483485969c9f042c7b7864898a7390c64e4e618da6114a731cf9917dd3e8e62a8f6b163219627cbcfcf1a3d3d6e13786611d96194c34e8b1d0c9e3d6c7cb83411e0a3d642e285c70b96196c1458d7d191e3e8c2da8fb89f2f3b2c6864d979c024222616ccb31859334678e8cd097db2fb480c4fcd91c234d4765895b10d219346d787b7135e196485088fb11f235ec6c08c609a6b400c85a864e961b318c7778b7718ca3df44788e3f1c5a223471a88ed1c9238f464e8ee1156a3f04526864f11f242d465c8bdf214238ac62e8b0d1a6a30847c68fcd20553a362c085891d1a320473a8bbb1b2d2b8e60e8ae3211a07646494cd199b210bc6af4cd7a07234bc7524ebd9d7a335a58fcc351a413dbe78e8f6e98973eec625509386120d0c59e4b019602424a593d01d174a274c6dc8b27163e196c4ed8cd11f2e398c4e68e6118a6393a58ccebd1632196a640cc811c453766216844f17c317a42da8d5e9e373c6c6af4f0f850e3c3c5f04e4f94a2393a5d9c07d01ce029a73ace751d96194a73ace75176631446ec8b9117262e5c7ea90991df53f567ea8dd91cea2ecc0798ddf1e1219245c98c5117222e5c77d8c291eee19845f98d531e8a19646918bb71a21348e5d980f31bbe2e445cb8c51172639d46ec8efb18523ddc3308f090c92348c5d882ef17e6354c7a28659037e34fc7f18ddf1722) (q (ReplayFast.packedGroup 6 0x385432690691db60ba46078aa7181609b42e48ab51f8219947378d2f1d4a293413482631ae21b4c4708fb111323e7c3db88691c8a422474b831902aa054c67d89231992193c47d8f3b200605748508f49215a16e47644cc99d9638546b288e118c641a444c88691dde2ddc6328f7d11e2248c71f8e2d0c9a3b6c74b815302aa0ba44d780311f62303c7cf8fe10f6e3ee42f885b918fe3d247968cc9111a374c4388e351c5622244768c211bb639244748e3d193a3b8481886491aee23e4801815d17be34cc6df909b15da37046f48eff1cb239ac5d290471b4e03140618c669aef35948508e5f1aee42d472c8e631cd62c0a818cd65135e19340188edb11c23f843db886900d6042c7a08f692062369447c90a11cbe1e7c85a8e5900fe398c7358ba5187e411c2778f071b4d33ee3268b19006239bc69790691db6302c3698665181e3e7c7f08adf1d4e192425284a700d6042c7a081f11cc23da48188da519f6357c3278ad916fe3abc7dc4e459c2a359432690691db60ba4434826904c635c47778b7718ca238444c8c0f1c0206d4759864f11f216e47968af31e923274722892315be06947a086489c8b359470a886904d2098c6b887b71ba606d447c88e10c9e41a46078e0118fe332443888891bb623a472f8e4518423bbc5bb8c651efa23c46318cf71c8e38b4770864d1db60ba44d7826d149a428472c879d1aee39ac04a8287174a411c5f48f3517b6399c6a74e6fa0d2302c3328fe10c9a39bc81e865916323bb47cc8c549ddb3b2c70a90691db619343328c0b1cde40f432c8c0f05d600c47768d7318ea0d2465a826d16dd31d670a8d6520d2303c55386651dda15ac63a8ab51f823e7c6b985b91e922e4c5ca8d991cde3b6c3268c0b207a172c1758bc91a6a0ba4745892311c23ec444c87b710d229347d28b0d1e7611ec71b4eed9aca23846318e8b124641a4332889910d21edc76d864d181639bc81e8659181e172c32d82eb1a6a3bb45bb8c651efa23c471f8e2d17922f7c62e8871111e2e344768e4905d23e347258e43193a3b847158c211bb623a47ee8aa71ee6041c6db85c9193240ac5ec8e6b1c4a39645de8cf49b6f19340bb8db6a07b385476d8c0f1fa640e41a48d969ee73b2c70a86651f62302c7378e8b124636bc7ee8f7300e241a476d8c0f0c9a196401882e9207a0d2465a826d1b2e2dbc759503d9aca23846318665113221a46d78eef16ee31947be88f11c7e38b43db8f7300e234d45ef8c5d10e2223c5c688ed1c9238f464e8ee10c9a3e347258e2b1842407463689af0cb240f46078aa70b92326455a8bd91f8238947188c61215a3cd482f88f91a5931866b28ab51f8229344d786591a6a36bc47088690c9a2c3479d8c609ee735948348edb0c9a40f46d788e10cca22646078f9f0f6e369432782e905d63ee469a85b91ee616ec7a48f2d014a19644d7826d1eca29346304fdd9aca3a2c4918e6f181641a476d88e10cca3ec444c8c0f1f3e2a9c32687b710d201ac0858fdd05d20bac6d2864f1f7241742dc85bb1e92408c2e48b0116193a2e70a8e6f20d23b6c60586d30cca303c7cf8fe10c9a2b7c7af86490cb601ac0858f41034a3a2c80f90391f4619647cc8b191d3539be8348edb18161b4c3328c0f1f3e3f84326865115be3d7c324865b005601ac0858f411cde3a2c8398f991cc6340c62a4e8b8cca303c6b98e8b1fd6306a839c5c720e53a2e3328c0f1ae63e9465985bb2045302e70a88e10cca3ec483488991fc2303c3268c5101e640e452686591632302c3288e291d1613147cc8fa51d35302e70a864d0cca03cc8348c0f18a240e432c8b1919323f846058e8b1aaa3e6478084a309523e3a605ce151aca41a46078aa71fc219945918ab51f823e7c60585b91e9232cc0798c511602196c3268edb2072196417482eb006229344708fb111321edc434892320f2193c47c8f2d21421e747e890b501323fec731850b1f2d41e670a8d65124641a46078aa71fc219945918ab51f823e7c60585b91e923b6c0798c5120721964175864d006226bc5268c9911c23ec444c87b710d23cec801815d1e82428447d85f118fe11ec7d290791f3236bc5ec8beb18c141e670a81b502ba32cc580865b1db63afc2ca850b0bc241e47b18fa11cc63f3c5964b239c2a03cc628864d1a3a3e8a605ce151aca03cc834866518a2193476d8c0f2072196417482eb163229344708fb111323f8455387b710d23ee47598d730c9e23ec7148c971c023cec801815d18163d0483e8c85164619248568f6f12463e848508e8917ea3f027f0d0691fc232346288b2b181e2f1c5c586651d1a3e7a5c5ce151dca19348348edb18522e2c3278ae71cea16d45fb8fe1191a314475e865b1656303c1a181bf1c463acc64b8bcb0b9a17247ff8c9f19ce196466382eb1cf5388e70a83431c462dcc2e482e919b634a25c5ce1520d216d45fb8fe1191a314475e865b1dca2cac6148edb181e19342fb8fb91fa63c142978659171600c417582e91d1a0d0c6408d6f19b6377c68e8f9519d2192461b8bdb1a9a3d02640ce15068631442c48581190230bc5f98cf31e9e2eec3288df306162fa457c8ed317b62f5c5b28b3b1b793a362da86650ba63a346b14bc79c2a359444c90691dca3f846468c51165603c40738a4d1db623846078aa70c9a1edc4348bc716b2) (ReplayFast.packedGroup 6 0x193c73a8edb20d2312c32d853f18a2303c82d8d551b0e2cb432c85bb20723dac7e985071b1e3ca42e3866517a217345d58d4b16d12cb658c864c9e1f336c78785950a162cb2579cd6511f621a4326864f1e762b6c5798c9d1efa23c46318cf71c8e38b47708b7b0b9239ac8154d559c2a19343278c51181e06fc33290391632196282dcedb203e41a4628905b1aaa3e648438e150c9e193462d8f610ca205740da8d331daa4164831810d1cc2171c80450878c9e41a482d8f9919b631446aa90871db6312c32d853f181e19345ca82e91e5e3acc05082eb1f7e16d42dc864d0bca32ac6678e610cca418c6748c9a9e5f38548348c4b0cb6193476d864f05d2325c2f78665037e33a404d8f2ea03f423c76d50699d9638548348edb203e0d0c7f08c0f0c9a3c146f386590b763f4c7dc8c970c9e3e2480b81bf18a22c8c5808f6b0cb6336c2e68ce919ce0ba41758d5a9bcf3b2c70a90691e0a3b6c80f83431fc2303c32680311bce19446878d0d036e3c2c6288b231602196c17582e91c162dbc7dc8eb31aae193c64b8dcb02ba3d746428bda9c173b2c70a8d6520d23b6c80f8de70ca20c2c1a18fe10c9a343c5918f051a1a31445808e0b18c6423c17482eb156a06dc5268f0b124622646078aa70f6e2a344348263013e02646b88be90f3a3bbc7b88bdf16ee317463288711efa223c7c68b8d11e2376c4768e3f11d239247258e2d1c8638ac64e8c211dc231a47dc85b90b764114796909b1b8237a477f8e591cd6336447c8efd1cba30045938bd702ce3e8266cce150ca20c2c0db834302ba3e867d08ebf19b62eaa634c64f02ba31a46d24de79d96385432690691db6407c1a18f051fc2303c3698de704c609a466c8fb91d66172c3278c970cb6405c0df8fff05d22c8c04c8cc71b963cba66cce150686193458c80310b7216d466c8cd10b9a17242e590630c92196c7a08ce715fa2f5a6f3ce151db6407c1a18fe10c9a2c646f38c5118aa3e646aa8c5b17e20bac66d8f5f0c9e35ec5eb83091af93d7e70a90691db63f843268b191bce31447af865b00623c146078fb90b7216d466c8cd10b8a418c57186489bcf3b2c8348f051db6407c6078de719263a443274f05a0d23b6c80f8fe11c2a0d0c32685390a6e14bc32c8b191e0a336c6978e9b17561942782cecb1c2a14e432c864d0686172c32d82e905d62c64018852f0a6e3c145f686511a1e06dc1858c5116463afc7b08d331da63d2c0b3817302e202a459a8bd71b96371c5ed8ec316b6334a59acb3516762ce419e8b51165d2fb65f68e14a03f3f8480f8f4320d23b6c7728d970a72196429785370cca3c146078aa70c9a2c6475b8fa305d60ba46aa8d1d1f7e2ad46fe85dd1c0a12342e382eb124619341748fc11f7e19947d88a4d1e923cb444c8fcc9bfb41a46078aa7203e3d0c32686651fc23e8c68e8ab51f823b6c77285390cb20bac78285370a5e365c75b82e9163235547df8589124637f47d88a4d1ac616e43048f491e5a22647e68dd908f13d0e70a8d650f6e41a476d8fe11dca407c6cb864d0a721964018852f0a6e19947d88a4d1e0a303c553886918a234bc7a185830b1e41bc36985c915e22ad47e090971ac6172c5f08cb30b72181432d89db177e3b0c7a48ec11b360bac59c8b19192639b478f8f9d191e34d475389231fd222645f98f6311f2388284bd0691db6314480f8ee50c9a14e432c80311e8634bc7f08d970a6e3c1458c8c9300e23a9c1748fbf20d23b9480f85390c9a3b6c1748f051fc2365c64989230cca303c55385c9156a3f0429785371f62293444c85c71e923cb42ee90971f99365e2da86650ba6358c2c785891f46193275bc64d1632324c6288e9aa03f38547728f0520d203cc80f86511d6e16d46494eb79c2a407c32880f31dca3c143328eb71ac6174c649c64d19261b4c56f8648a03f38548348edb203e3e741a480f31b2e3b942e485cb0b9a196c14585851d4232b27dfce150c9e19440da815d1f7e41f46994e7d8c9a2c643698e7d0ca233642168d5e9cfb38543268b190c9e06d40ae8f410c920bac174843320fa39f2772cee51815335e6078cd69817385483486651fc23b6c607864d18161b4c7378d2f1eda3ff471486590b763a9464f8f1b1f72407c2ec85d70c9e3f6c78e4e299d9638546b28e6f1a5e3b6c60586d311c2318c3328899181e3e7c553864d0f6e21a40188e2919260294053864900e22b7c32889231e7e3cec8018d8902ba06d484890410b922ecc6d5808315b630441a483191a6636fc0aa815316ee2ad481f8f7d17ba426c5268ea515da3f04478888f171a37744d78da71c7e23b47168e491c963b8c71e8e2b193a308480e8c6d1a5a23ec66485cb0cb53cfe6b290691db6302c3698665181e3e7c3268e291926192456f89230062029403888e118c63ec444c8fe1154e1edc434864f11f23cfc7dc8cf916ee16e42dd8e2d18ca3d24579888d193a38d477088ed197238ac61082e91e5a215c43888891bb623a465a8a4d0b9235dc8404cb59d963854326834916de32d2714c26d1c5239142e5865a9c5329343268b191cde3ff47b68d2f20d23b6c60586d311c219947d88899181e3e7c7f086511c522b7c7dc85f1098a3a9c2f286490b723d446b0859d00d6042c7a08cab19b217742338b7f0ade3da47f58be71a4a19a2722cecb1aca))) (q (q (ReplayFast.packedGroup 5 0x32c270dce1b1eb2179464b4e1b9c3614fc7ac90689c373d646878e151c3616ec4d786590b7216d47a4886920d231447dd8c4b06863f0c84685950b2e196c4ed8665156a193c47d8f991a3615ac7e08f3b182636bc56d8eef2162223442b8c4710e22e3444488f319ee391c73e88e102ba23b465c8c531dc235944348daf1dde215c4388beb1f62293458c82eb1e82226474d8e251bb6248c6d688e91baa426c72f901d19e231b45d18d2c9cfb38548348c51211a39f270dcf59192f41a470a853f1f76325c6078c511c3637aa64bce151a1e142c7dd853f181e34ec64b8e010dae12544348c510c9e23ec470834318e23f0c2838e751e76057463186650cb62ad432c8adb1876401c2f78fc105d242c44468d7f1a4223c41888cf71c8e336c75f8f6317de3f3c73f8b6b202236fa73fc65b05d235fc16a83231cfd336e6b2865b05aa142c5268cdb1f3237b46d78e9b124636fc8518b6b11323b846c68e3518d623b465c8dd49c37386c6b150079c2a220443f90071eb2051c6289069211a14fc32781b502ba0ba48228bdb0b72321464b8c0f981e3aca69dcc0f1a7532c66078cb09ec739d47b14e479aca391c7164eef9dde2dda629cd6518a5428e6b290a29bab35946ea4cf19aca33c2687cc0f154d31462e585c71c2a31446878ecb0ca23b6c63f8b1d0cca303c7cf8e3f0cb60a2c3698adf0c92193408590891f3a35f46478cbb00d6422a71fce15181e2a9c76d8c5118fe2c742e48ab51f8241a462586651a1e335c76586510da63e7c56f86491cca22648478ff79aca19947d88a4d0ca23f1c7fb8c47124221a48078eef16ee31944468e3511e638fc71688fb19ee38f464e8ee10c9a3cec42b88711112376c4778cb91c56308480e8c6d11c22dec5798e6b15ce268c57d4c7f98a2343c765865120d2193c63f8fbb196531fe8348c511a1e3b2c328864f0da6303c2488c7f0bee2b7c3248e650cca3b6c7ad85cb0cb63ee47908c2c9d97385476d90691d962e9c3328e650c9d343e29f90689d973b2c6874e65981e12447324c519c2a03cc7658c511db6303c834901f170e1994659865116de3c2a659d0691896196c3268edb181e1244790865905d214fc7dc8cb3186a3dbc72780310c92330c7f881f1163e0bac787905b1f3231542ca8c1f0a16356282dcb191d352dbe76d82eb203e303c834853f1f72193405080a316dd407e6b28e1511f63b6c44c901f11c221a4326864f1e762b6c73a90691896196c6288c0f154e416c6148f171826348457386491e520bac5f8810b1f6635c46d282871dde19444908b771f8e215c44688711c6a23b465c8e2b1842424c579505b9c2a) (ReplayFast.packedGroup 2 0x38d44448ddb11de23ec65c8dd50cb2193c4708d0f15e619245a5845b15bd399629f86651cca193c66b864d1c3619447dd8c0f1a7617bc24a8f6f1a1e1922658c53f1961343e6878ff695e7343c5794c7198e238527e0cd0f1f813d261a18e14992f0d2470a4e1b95c2385470d83491eb23142658c5f10922)) (q (ReplayFast.packedGroup 1 0x21a48078eef18a222647a48c9718e23f0c3328ab50a7e32c47e08cd70c9e399479d85b510ae21c4847864d1c3624844348651201e3bbc6328fc7111a) (ReplayFast.packedGroup 0 0x2b847ac906895c32b842e4866295c32b843288e1b0c992b865708f590c9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10002200200000000100021000000000000210000000000001120100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002200200000000100021000000000000210000000000001120100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10002200200000000100021000000000000210000000000001120100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 53, 56, 60, 112, 117, 168, 173, 188, 225, 237, 241, 256] 0x10002200200000000100021000000000000210000000000001120100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 58 ≠ false
    have hv : Q7.OrbitH7.ext p d 58 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 118 ≠ false
    have hv : Q7.OrbitH7.ext p d 118 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)

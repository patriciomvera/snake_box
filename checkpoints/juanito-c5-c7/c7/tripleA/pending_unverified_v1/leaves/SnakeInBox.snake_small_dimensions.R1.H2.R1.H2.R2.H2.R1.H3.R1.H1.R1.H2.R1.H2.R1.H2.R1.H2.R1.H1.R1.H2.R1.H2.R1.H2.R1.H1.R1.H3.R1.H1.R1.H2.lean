import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1ca38c32863)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1005f925e)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd7da8248)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13065927a)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xbf57723a)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xea15429815) (leaf 0x11562326a)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12a8a4)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x156ea6290)) (leaf 0x1fe37c5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xb45612c0)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x10ae0e264)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xe05b924c)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x142854)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xccd92242)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x124e42274)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12d82a)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x18a25444885) (leaf 0x152874)) (leaf 0x5a09406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 22 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 11 3 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 36 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 47 5 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 1 2 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 8 2 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 66 [68, 74, 98] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1c2374688cd)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x106605408)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xdbdb035e)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13f84e)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xc5d84306)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11de34270)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xf15db3b4)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x14d86a)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x11c808)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10f617268)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xe5dc4386)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1458da)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xd2d9e33a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13c848)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xfadee3da)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x15224444885) (leaf 0x158900)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 24 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 12 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 6 2 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(prev h 15 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x19a31446885)) (leaf 0x12223c4380f)) (.fork (.fork (leaf 0x1821041f821) (leaf 0x131832)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xd9dac248)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13365f27c)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xc257d23c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xb215424819) (leaf 0x13783e)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12b826)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x15eeb6294)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xb7567236)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe2dbe24e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x145e84286)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xd0599244)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1c220430821) (leaf 0x128e4a276)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xf85e93d0)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x15587a)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 71 [72, 67, 7] (by decide))⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 37 4 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 5 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 2 1 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 42 6 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 9 2 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 34 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 20 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xb1d5c2b6)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0xca15426845) (leaf 0x108e0a264)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x12689c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13a66d280)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc958b240)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x139842)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf45e1258)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x14f86e)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbc5712e0)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xa213424811) (leaf 0x11361f26a)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1298a2)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x150e9a28c)) (leaf 0x1fe3ec7b8df)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd55a3246)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12d6534a4)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xfcdf23e2)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x2bf)) (leaf 0x1021fc2083f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(prev h 0 4 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 39 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 7 2 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 45 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 10 5 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 35 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(start h 7 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1021fc3e87b)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x10413f) (leaf 0x1025fd260)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xd8daa248)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13165b27a)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc157b2f4)) (leaf 0x17626c4988b)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11762726c)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xed5d3254)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x15b6af55c)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xb65652c8)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x10be10266)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12781e)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x142e7e284)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0xced96242)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x126e46274)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf75e73cc)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x1538f6)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 36 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [73, 69, 93] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 17 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 48 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 1 6 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 26 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 41 7 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 33 7 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x119882)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x10760740c)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xdcdb2362)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x137e6827e)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xc7d8830e)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11f637270)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12c828)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x14e86c)) (leaf 0x7e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xbb56f2dc)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11161b268)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xe75c738c)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x14685c)) (leaf 0x3f43f07d8f21d43685d07a)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xd45a1246)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12c6514a0)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfbdf03de)) (leaf 0x388390660c818a30842044)) (.fork (.fork (leaf 0x15222442809) (leaf 0x2b7)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 38 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(prev h 6 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 3 2 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 35 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 21 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(start h 3 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1e23b4588ad)) (leaf 0x1a22444788d)) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x105603404)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xdadae24a)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13466127c)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xc3d802fe)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11b62f26e)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xf05d93b0)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1626bd296)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xb8d6a2d2)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x10de14426)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x128820)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x148e8a288)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd1d9c336)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x129e4c276)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x12e82c)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x188f0a2ac)) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,(up h 72 [71, 70, 104] (by decide))⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 12 2 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 37 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 5 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(prev h 18 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 2 4 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 43 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 9 5 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x11a804)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x109e0c264)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xdf5b724c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13be704de)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xcb58f240)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x122e3e272)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xf55e3258)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x14621441803) (leaf 0x150870)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x11d80a)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11462126a)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea5cd252)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x153ea028e)) (leaf 0x1fe3dc778df)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xd65a5246)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13d8ca)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xfe5f525e)) (leaf 0x1b633c668cb)) (.fork (leaf 0x15a2744688b) (leaf 0xfa1b42e84d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 7 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 46 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 10 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1d638c35863)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1015fb260)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xd85a9248)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x130e5a27a)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xc057923a)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13683c)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xecdd2254)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x157ea8290)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xb55632c4)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x133836)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xe0dba24c)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x106a0b) (leaf 0x141e7c284)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0xcdd94242)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x125e44274)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf6de625a)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x17aeee2a4)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 23 2 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 11 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 36 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 4 5 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 47 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 1 4 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 41 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 20 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1c237c6e8db)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0xca13424845) (leaf 0x106e0640a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xdc5b1360)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x136e6627e)) (leaf 0x1e23b4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xc6d8630a)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11ee36270)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xf1ddc3b6)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x168eca29a)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xbad6e238)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x110619268)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xe6dc6250)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x14ce9228a)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x123896)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12be50278)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xfb5ef3dc)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x19226444885) (leaf 0x2b3)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 24 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 38 4 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 6 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 18 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 3 1 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 44 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(start h 1 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1c236450899)) (leaf 0x15e23c4380f)) (.fork (.fork (leaf 0x10210418821) (leaf 0x104e02262)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12581a)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x133e6027c)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xc357f2fc)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11a62d26e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xefdd8256)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x14b8e6)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb8569236)) (leaf 0x1ae2644b887)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x10d613424)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xe3dc024e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x144858)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd159b244)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12964b276)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf8dea3d2)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x1857032aa)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 71 [67, 87, 7] (by decide))⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 24 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 37 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 5 4 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 18 2 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [76, 67, 107] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 9 4 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 20 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb2d5e2ba)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x10960b264)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xdedb624c)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13b66f280)) (leaf 0x10e1f5)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xca58d240)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121e3c272)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf4de2258)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x1706d929e)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xbd5732e4)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x113e2026a)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe95cb252)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0x1478de)) (leaf 0x1fe3ec778df)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd5da4246)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x12de544a6)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12f8ae)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x15623c45883) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 13 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 39 6 (by decide))⟩,(bitC h 57 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 7 4 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 54 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 35 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x19231444885)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1035ff260)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xd95ab248)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13e84c)) (leaf 0x1131ed)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x11e88c)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xee5d5254)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x14a8e4)) (leaf 0x4007f8fa1ec3b86f0be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x11b806)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x10c611420)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe1dbc24e)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x1438d6)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x122814)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xc217428821) (leaf 0x13b8c6)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf7de83ce)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x154878)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 37 0 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 26 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 14 2 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 20 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xb0d5a2b2)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xca12422805) (leaf 0x1328b4)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdd5b3364)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x140850)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x120810)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11fe38270)) (leaf 0x1c237c6785f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x16c6d129c)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xbbd702de)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x13583a)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xe7dc838e)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0x10817b) (leaf 0x14fe9828c)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd4da2246)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12ce524a2)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xfc5f13e0)) (leaf 0x1111c5)) (.fork (.fork (leaf 0x15226444809) (leaf 0x2bb)) (leaf 0x620b414825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 0 2 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(inc h 53 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 45 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 10 4 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 35 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 21 6 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(start h 5 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fe3ec5f8bb)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x105e04406)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xdb5af35c)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x134e6227c)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xc4581300)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11c63126e)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xf0dda3b2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x1656c3298)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xb9d6c2d6)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x10e615428)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe55c3250)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x149e8c288)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd259d338)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12a64d276)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xfa5ed25c)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x13222443885) (leaf 0x1578fe)) (leaf 0x420740c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 12 3 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 37 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(prev h 5 6 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 18 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 2 6 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 15 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 43 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 9 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 21 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb3d60234)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x10a60d264)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xdfdb824c)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13ee764ea)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x121812)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13a844)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xf5de4258)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x11a22442883) (leaf 0x151872)) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xbe57523a)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xba15429815) (leaf 0x114e2226a)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xeb5cf252)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x1546a1540)) (leaf 0x1fe3dc6f87f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x124898)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12fe5827a)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xff5f725e)) (leaf 0x1d636c668cb)) (.fork (leaf 0x13a24446885) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 1 1 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 66 [65, 68, 70] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 4 1 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(prev h 46 7 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 36 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1ce38c33863)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x130830)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd7da834e)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1306594b0)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xbfd7823a)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x115623444)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xec5d1254)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1576a7290)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xb4d622c2)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x10ae0e41a)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xe05b9370)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1428d4)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xcd593242)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x125643274)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x12d8aa)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x1528f4)) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 11 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 36 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 4 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 17 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 1 3 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1e23b4688cd)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x106e06262)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xdc5b124a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13f8ce)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xc6585308)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11e635270)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xf1ddc256)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x14d8ea)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x11c888)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10fe18268)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xe65c5250)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x14c69128a)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x123816)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13c8c8)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xfb5ef25c)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x15226444885) (leaf 0x18ff182b0)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 38 1 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(prev h 6 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 44 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1ba3344e88d)) (leaf 0x13e23c4380f)) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1318b2)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd9dac356)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13365f4bc)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc2d7e23c)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1378be)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12b8a6)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x14b866)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xb7d68236)) (leaf 0x13225c49887)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x10d613266)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe35bf24e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x146685286)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd0d9a244)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x128e4a492)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xf8dea25a)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1558fa)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 71 [67, 79, 7] (by decide))⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 11 7 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 37 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 5 3 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 73, 67] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 42 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 9 3 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 34 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xb255d2b8)) (leaf 0x13225449885)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x108e0a412)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xde5b524c)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x13ae6e280)) (leaf 0x3e83f07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xc9d8c240)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12163b272)) (leaf 0x1c237c4f85f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf45e13c0)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x11621441803) (leaf 0x14f8ee)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xbcd722e2)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11361f43c)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe8dca252)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x14785e)) (leaf 0x1fe3ec7b8bf)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xd55a3344)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12de54278)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12f82e)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x63e)) (leaf 0xa213424845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 25 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 13 2 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 39 5 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 7 3 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 28 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 16 2 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(prev h 10 5 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 35 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(finish h)⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x12a24c42883)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x10613f) (leaf 0x102dfe260)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd8daa352)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13165b4b4)) (leaf 0x3d83f0768ea1c83305606c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x11e80c)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x117e2826c)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xeddd4254)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14a864)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb6d662ca)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10c611266)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x12789e)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x143856)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xcf597242)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x13b846)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf7de825a)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x17e6f52a6)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [65, 66, 73, 74] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 11 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 36 7 (by decide))⟩,(low h 118 [117, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 17 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 1 7 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xb0559232)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x18a15424845) (leaf 0x132834)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdd5b324a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x13866927e)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xc8589310)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11f63746c)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf35df258)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x14e8ec)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xbbd70238)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x111e1c268)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xe7dc8250)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0x104a07) (leaf 0x1468dc)) (leaf 0x10d1fb)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd45a1340)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12ce52278)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xfc5f125c)) (leaf 0x3883906a0cc19031461044)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x2b9)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 0 1 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 34 [36, 42, 98] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 38 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 6 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 31 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 19 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 3 3 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 15 7 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 45 1 (by decide))⟩,(bitC h 60 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 10 3 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 21 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(start h 4 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fe3dc5f8b7)) (leaf 0x1622844888f)) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xdb5af24a)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1346614c0)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc458123c)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x11be3026e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xf0dda256)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14c8e8)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xb956b2d4)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10e615266)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1288a0)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x14968b288)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd259d244)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xd219431825) (leaf 0x129e4c496)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x12e8ac)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x15787e)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 72 [71, 80, 88] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 37 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 5 6 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 2 5 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 43 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 9 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 34 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x11a884)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x109e0c416)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xdf5b736c)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13e6754e8)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xcbd90240)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x12363f272)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf55e33c4)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x14624c43883) (leaf 0x173ee02a0)) (leaf 0x3205404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x11d88a)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x114621440)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xeadce252)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x1546a128e)) (leaf 0x1fe3dc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xd65a5348)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xd219424829) (leaf 0x12f65727a)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xfedf625e)) (leaf 0x19e3346584b)) (.fork (leaf 0x19a2744688b) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 7 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 65 [67, 73, 81] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 46 7 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 36 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1021f43c875)) (leaf 0x15a2344280d)) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x101dfc260)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd85a9350)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x130e5a4b2)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xc0d7a2f2)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x116e2626c)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xecdd23a2)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x15aeae55a)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xb5d642c6)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xd212423809) (leaf 0x1338b6)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe0dba372)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x14267d284)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0xce595242)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x10aa13) (leaf 0x126645274)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf75e725a)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x153876)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,(up h 70 [66, 86, 6] (by decide))⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 11 4 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 36 6 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 48 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 1 5 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 41 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x119802)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x107607262)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xdcdb224a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13766727e)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xc758730c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11ee3646a)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xf25dd3b8)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x1696cb29a)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xbb56f238)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x110e1a268)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xe75c7250)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x14d69328a)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd3da0246)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12c651278)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfbdf025c)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x2b5)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 38 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(prev h 6 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 31 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 18 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 3 2 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 44 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 10 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 21 5 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(start h 2 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1c23745089d)) (leaf 0x19e23c4380f)) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x105603262)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x12589a)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x133e604be)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xc3d8023c)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x11ae2e26e)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf05d9256)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x161ebc296)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb85692d0)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x10de14266)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe45c124e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1448d8)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd1d9c244)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12964b494)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xf95eb3d4)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x1568fc)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,(up h 71 [67, 103, 7] (by decide))⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 37 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 5 5 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 2 3 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 9 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 34 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb355f2bc)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10960b414)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xdedb636a)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13be70280)) (leaf 0x1141f5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xcad8e240)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12263d272)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf4de23c2)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x12621441803) (leaf 0x1706d95b0)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbdd742e6)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x113e2043e)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe9dcc252)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x15369f28e)) (leaf 0x1fe3ec6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd5da4346)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13d84a)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xfddf425e)) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0x13a23445885) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 13 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 7 5 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(prev h 54 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 46 5 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 22 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x13a25446885)) (leaf 0x11218d)) (.fork (.fork (leaf 0x1021041f821) (leaf 0x103e00260)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xd95ab354)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13e8cc)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xc1d7c23c)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x118e2a26c)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xeedd63aa)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x15e6b5294)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11b886)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x10ce12266)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xe25bd24e)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x145683286)) (leaf 0x1f23dc6c879)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x122894)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x128649276)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf85e925a)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x181efc2a8)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(bitC h 5 1 2 (by decide))⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 11 6 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 5 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 42 5 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 34 3 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xb155b2b4)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x108609264)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x12681c)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1408d0)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x120890)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11fe3846e)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf3de03be)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x16ced229c)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xbc571238)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1358ba)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x129822)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x10a17b) (leaf 0x15069928c)) (leaf 0x1fe3ec7b8ef)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd4da2342)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12d653278)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xfcdf225c)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x2bd)) (leaf 0x15229c14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 0 3 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 25 2 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 53 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 3 4 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(bitC h 60 0 4 (by decide)),(inc h 45 6 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 10 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 21 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(start h 6 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1c2364688c9)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x106605262)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xdbdb024a)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x134e624c2)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc4d82302)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1388c0)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xf15db256)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x165ec4298)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xba56d2d8)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x134838)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xe5dc4250)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x14585a)) (leaf 0x1fe3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xd2d9e244)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12a64d498)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xfadee25c)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x15222443885) (leaf 0x18c7112ae)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 12 4 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 37 7 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 2 7 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 9 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 34 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xb4561234)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xce12423807) (leaf 0x10a60d418)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xdfdb836e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13f6774ec)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x121892)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13a8c4)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xf5de43c6)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x18a23444885) (leaf 0x1776e72a2)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xbed7623a)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xea15429845) (leaf 0x114e22442)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12a824)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x148860)) (leaf 0x1fe3bc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd75a7248)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x12fe584ae)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xffdf825e)) (leaf 0x1b63346588b)) (.fork (leaf 0x19a2744888d) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 40 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 19 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 66 [68, 70, 98] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 4 2 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 11 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 36 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35cc45a88c511b135de4ad89590fca23f26bac95b12b224bc3f489309ae7357c6b18bfd1aba256c4ac89271252245448b890911e635c444988a5116a231446a88cd119e032c24887909ae3245c48a895b12b2222c44680cd09261e426b6cd691ada255a6b4c9491a72252a6b6cd6d1ace35ac4a28947125e24c46b488d711ee2fdc4938d6f922a1f9c48b4bf797ee24326b4c931125e23343f088ce9ad7359c6b588dc9acf359c6ae88c69acf359c5fe88b69acf358c6b388a69adb357c6b64d639abe358c44a4d5f9abe34d44404d5f9abe34cc6ad886b10da21844318853107e20e43df883a9adb35b46b18d671ad635745fe892d17ee24344958917122a225445388b7118e237447b88d711b2233446788c5116a2294449888b111a033c24c879097ef35ac6af8d351ac6359c5fe8d5d1ac22fdc6b288db10d623d4440890f112a23c445388d7116e231a6b5cd6b1aba23226b5cd6b17fa22e26b5cd671ad622a26b3cd631ace22626b1cd631a6a220a6b1cd5f1ac621c26afcd331abe2152699c84d1a66213a6b2cd6511f935b66b68d5d17fa35ac6b38d351ac6244448988fd1ac223d45fb88db119222e44548899110621bc6b2c8610f92218a5fbc8fd119a1f7c4674d6191fa238c3f188e49adb35b46b38d6b1aba2ff469a8d5f11f223ec47188e51ac2220c44c88a91172232446d88dd119a231c45b88a7112a22045fb885510d6026c4304bf7909a2fdc4274d619ac6357c437887110c6215463a884e9adb35b46ae8bfd1ad6359c69a8d631abe356c46f88e1119a232445c88a9112e2264445888310de21c44308857002a20e441f4d679a6a359c4424d3590f234d443d4d6d9aba35b44654d5d917a34fc45f4d6d97fa35b445d4bfd915a34dc4574d6d9ad635b44554d6b9ad6359c44d889d1116221443c8bfd10f535b66b68d6b113d35b66b68d5d111135b66b68d6110ed35b66b68d6510bd35b66b68d69109535b65f88bef106d35ae6ae8d67110d35766b08d5d10e935866b28d6110b935966b48d65109135a65f78bed1069359e6ae8d6310e535766b08d5d10b535866b28d61108d35965f68beb1065358e6ae8d5f10b135766b08d5d108935865f58be91061357e6ae8d5b108535765f48be7105d356e5f38be5105935665df87a51779353e6a78aba9aaf353c55c4d559a9e2ada6a9cd4f156935465598d4f8f3a2ac26a6c009100a002a6a5c0091006002a6a4c0091002002a6a3c0050ffe001a6a2c0050ffa001a6a1c0050ff6001a6a0c0090fd6002a69fc0050fb6001a69ec0010fae000a69dc0010faa000a69cc0010fa6000a69bc0010fa2000a69ac0010f96000a699c0010f8a000a698c7a70f3e1eda697c7a50f3a1ed2696c79f0f4e1eca695c79d0f4a1ec2694c6fd0015349e37d800a9a4b1be40054d238dee002a690c6f50015347e379800a9a3b1bc40054d1b8dde002a68cc6ed0015345e375800a9a2b1b9c0054d138dca002a688c6e30015343e370800a9a1b002c36f80089a17002c36e80089a13002c36d80089a0f002c36c80089a0b002c36b80089a07002c36a80089a031a2c0034cff8d12001a67ec687000d33ee342800699f31a0c0034cf78d02001a67ac67f000d33ce33e800699e319740034cef8cb6001a676c659000d33ae32b800699d319540034ce78ca6001a672c64f000d338e326800699c3192c0034cdf8c92001a66ec647000d336e322800699b3190c0034cd78c82001a66ac63f000d334e31e800699a3001c31d8004999f001c31c8004999b001c31b80049997001c31a80049993001c3198004998f001c3188004998b187c0014cc38c3a000a660c53d000532fe29d8002997b13740054cbb89b6002a65cc4d9001532de26b800a996b13540054cb389a6002a658c4d1001532be25d8002995b12e40014cab896e000a654c4b50005329e2598002994b12c40014ca3885e001a650c42d000d327e2158006993b10a40034c9b884e001a64cc425000d325e2118006992b10840034c93883e001a648c41d000d323e20d8002991b10640014c8b8006105c0004c89800610540004c878006104c0004c85800610440004c8387ea000a640c3f3000531fe1f8800298fb0f6c0014c7b87b2000a63cc3d7000531de1ea800298eb0f4c0014c7387a2000a638c30d001131be185800898db0c240044c6b860e0022634c3050011319e181800898cb0c040044c6385fe0022630c2ef0011317e176800898bb0bac0044c5b85d2002262cc2e70011315e172800898ab0b8c0044c5385be0022628c2dd0011313e16d8008989b002416c800a9897002416b800a9893002416a800a988f0024169800a988b0a9c0024c43854a0012620c2a3000930fe1508004987b0a7c0024c3b853a001261cc287000930de1428004986b0a040024c3384fe0012618c27d000930be002827b000d30b60028279000d30ae0028277000d30a60028275000d309e0028273000d30961368000984705f40004c218206002260fc1010011307607f8008983703f40044c1981f6002260bc0f9001130560718000982703840004c1181be0002607c069000930360338004981701940024c0980c60012603c06100093016000805d0005300e000805b00053006020800097ff00fc0004bfd807a00025fdc03b00012fe601c800097ef00940004bf58046) (q (ReplayFast.packedGroup 6 0x6cc3ca4e9189da3a4278ecedf012602b278dc6ab0d993c663ca806f1be13c5e05b80bb1a553c5633a8e010ead3c4e09681251a5d3c461c287a89dbf3b5405587d91dbd3c3e3ca818b03653c3610185b70f313c2e10082050f363c262dd87969e0f015c0694f058e7234c2781c08900da02d2780c73b0eb53bfe0608e451a553bf63668ce70d913bee0858d9a9df316d42e84ef78876156c2c04ef58f2203543ee80d69de71e3c1e7880d078d3bc640c87269ddf04fc0a082e09ddb0c6c2a087929dd71e5c0cb81ca9dd318a43178ee784c21e8a772c13d1a5d3b8e25687909dc301b476fc07f1a553b7676e83670f553b763b287a906ca1e6276dce010eb1301e13187a2987f036c3c84c31986230fc6038d2a9db31e5c769855d032e1e6276bc67b0ea53b5605687bb01613b4e0e487969da3079c3cc4e1f9c3e1ea26c1c793021a360a767c2bd05620ae43648ecd8c521e8a765c2b107013b2611382609d8f306c6974ec58f5607e419b8dee9d8719a432f8d2c9d831e44254880f094d3afe3c9817102f2306c6348d2e9d7b034c3c84ebb80f201ac6954eb98f2e15442df859e9d6f35f42338e1b01553ad612487a09d671e44254881309593ac61d282169d5f1c4c3878d309d5b1b2436586970d4e34b2755c329065615fa754c1c70f2d3a9e239847f0f5d3a963c88e551a5a11ec2544e0989fe3822751c5450f353a8626584c704353a7e6be807d0b113a763c784030bae0f1274dc7a9073e0d7474cc3890ff20e1a74bc7150e2234c2749c10b1d253a5610081f11cae15443cc4e93821a04443c78e91888e15fa747c5450f25382e3cb8e0b0b3d3a363c987010a5214e2745c1ab0e5e15fa744c44709da1622743c67b1d0b0a6c3d04e83838a1e5a740c78f0f8639fe00d878e9cfb1e842eb83e70c4a17d2739ce73169d39c67388b969cf739cc5a84e799ce62d4a73bce71173139d63c886910906129a739cb4b1a8a2d32738cb931a962e52737ce551a5a15542c44e278a52389a736c1f90f2e07e40f882010f3215442ce4e339c662d8a735ce3316c939a67198b669ccf06bc3ca4e658f22128c2538ce5192634b2731c7911caa34b423d84a49cc307c410c4e5f873e36343d54e5d9a8a34aa72dcd4905c139663c884870d26129a72bc5ad0f31395621c844d1a59394e0e687969ca31a743d482bb0f45393e6a18327050539363ca8329035d392e317862b1c93093c3d04e47868a0672722c48501861e62721c72f1c830e043d44e3f849a1e8271ec291051a34aa71dc3870f5138e63978e3787061ea26d0c7990f2e158c6d04e358a1a04dc3cb4e3396be351c5b04df38a5e37ca718c79b01ea085a632c79318ca31bc0bb4c6b872a31ac1cc4e2f831606da716c78f00fa045c00c4e2b8d5234b2662c6930d3634b2660c7ab0f121e1c6608cc50f5d38a63c387aa9c4f14946984d978aa21e640f88d969c4b35f4220843f1c47034c710c04d0f1d387e19383809c3335243818e189c3b1eac3c18cfb0f11316e62d8d2e9c3700b41f4878e9c3317843744e1787ee12b270accef1c2732446964e1199de34b2707c6a11a59383608587929c1737b4704c50b1a61381e22d859c9c0b0f343c74e038d421a443674e018e8a1cfc3cb83410f5537fe31287a29bfb0aec1c04dfb8f26047c0b84df986be1d943d54df7829a054c6974df58cee19d433780ab00661e826f9c531029e34c46a58d2e9be306c43ca4def87321eaa6f6c79709fe154c2cf4deb863a1c1c3c94de984a21e826f3c72f06661e526f2cbe317e534f669e8b2a9bc734f45944de19a7a2c9a6efcd3d16492fde5fb8a009bbb2fdc4ff4ddb97ee27f26eccbf713f5375e5fb89f89bab2fdc4fb4d6d9ada263a6b8cd7112f5374e6b889789ba335c44bb4dcf9ae225d26e6cd7112e535a66b489549b9735a44a94dc99ad225426e3cd69129d37166b4894c9ad735ac4a14dc39ad625026b3cd67124937066b389229ac7358c4774dbf9ac623b26bfcd7f11a536f66bf88d09abb35744614dbb9aba23025fecbfd116536e65fe88b09abf357c4514d799af222426dbcd79111d34d669a887e9b6b34d443e4d339a66214a6d9cd3310a1356e6ad88409b63356c41f4daf97ca20aa6d6c7a70ed136ae3d387329b531e7c2f54da78f3e17a26d2c7a70ad5368e3d283689b431e940cd4d9f99be1a3c6964d9d8d921b2c66f88251a59366e0da87949b3300843c74d978f320d740a6819903d136562a8855d1b27072c3cb4d918f2a139c2bf4d8f83de072a6c6c73d0ea9362e3cf878f0f4608d42f34d898a0614446984d878f4218a431787a3044e09226c2c10b1b0706140b84d818f2a01dc0d84d3d964234f45914bf793e634ec4fa4d6b9ace24a46b58bf69af7025404b87971a5611846a18d2c9acf358c6b38d7a9ad7359c6b588f69ac735fc6b188d49acf358c6b388d89aff23344678d7d80f61e4422580810f1d35ee4798909121635844764d639ac635744624d639ac62ff445a4d639abe358c4524d5f9af2357c4494d79911622346b9cd730f221014205878f00aa1e4a6b9c05100b21e3c20387929adb35c46b6897c9ae325bc6a089709adb35b46b58d6712d625646bb8d71121a23d447b88e311ae02644664d719ad235b46af8d6317fa359c6ae896b1aee25b44aa8d751282249c6b88893114a) (ReplayFast.packedGroup 6 0x353418750b783d61e6285ac1e50f3142ce1ca87aaa16316c43cc50af8ba21e6a69ccd39097942b62d38798a15716a43cc50a98b561e62853c2670f4542960b98792a147092c3d050a18f061eaa84fc4a90f2142762cc8796a13716bc3cc50998b061e5284bc5970f2d42562d08796a127167c3cb50918b361e5a847c5870f2942362c28794a11712943c850898c321e8a843cd470d1942166a084dea10734fc2184d7b811635ea840cd45051141fe1cb87aaa0fb0e6c3d5507b8c361e8a83ccd490dd141de1e3878e9a6f34dc02f507582ee1e4a839c1790f2541c60b88792a0df087c3cd506d843a1e6a835c2170f3541a610d879aa0cf0e243d45065894e1e42831c4a30f2141862558790a0bf0f3c3c7505d87961e3a82dc0d70f2141662c08794a0af15fc3ca505581b21e42829c2650f4541466a18282a09f09ac3d1504d84d21e8a825c0d50f21412600f878ea08f00643c74d198bea1e82692cd251a3137ce0ad8df2a08b06442b18796a0871e6465b8cb90b5d410608b8170989f1e4c7e5817102a605346278d2ea07f1e6c26385d0a07b1cac3ac503b8c2a1e8a81cc07d206f00ac0554df9873e0e943d587390ea93b7676e8df90f3140d604480931a5540ce6a186509f7f1c5c38c87ae9a3334647df4cd389463b8c6698cf71f8d34ee69d817e9a6734cc43450319a66219a7cdcf9b140940be7cd8a06a05b3e6c504502b94be298a814ca5f14c9409e52f8a60a04b2a145435023950a2a227cccf99152940867cc8a969f2f3e5c5a24f959f2a2db27c9cf93171d407e5cd8b9c9f233e445d2501d9f36282a80dcf9b1419406652f8a66a02f297c534501594be29aa809ca85151540465428a8ca01f2a14547500d9f322a62805cf99153540267cb8b46a00f3e5c5a450059f2a2dba801cf9516e140067c98b909fff2e6c5cf4ffd9f222e9a7fdcf9b141d3fe67cc8a9c9f1f3e3c5ea4d719ae226327b5cf6b17893e367c68bca9adb35b44d34ff7863e0c846974ff587620eac3d74ff38f1e1a542eb86111a5a0f1440583ca9fe300cc01a85f49fdf1e4c02b831b02e13fb66f383290ea53fae3c882ad01760362726c795035e39346f387529fd335f422380ab00521e3a7f3c4ed09ce1e3c3c9804d1bf53f96276878e99cf1eac6738ce90f0d3f8e27e84e51a613f863ca8d8100ee06ec0584fdf8e7a1d627eec7950b0e325c2bf4fdb83761e5a7ecc7951afa10f47d081ae9faf1cf43d54fd59c1234c427185209fa735cc02b84a29d233a443ca4fd19a3234c27e7cec1094e1e3c6b98faa9f9b020c6954d8f9b1e1e5a7e5c1750f253f2619c83569f8f32846964fc58d9a128c2538cfd1ca93f0e0f7821c9f8307bc0f987ab0f2e1cf43c34fbf996e34c27dec7951d5e3e8c7ddc5530b113ee61ae87989f6f325c72b4fb59932327472b4fb381d63ec603b80aa9f5f15442c44fad981634aa7d5c6291dd2089c3d14fa988f6120c6964fa789e638627d2c10902e6308400e4fa389de13847574fa1822e1e3a7cfc54f0a9208727cec3c90f1d370e0fd85cb0f2d35ae3cb8d311c1215942cf4db184a6095c3d64d5b86b60e626bbc5890f2935a63ca85890afe154c3958eae9a6b131c26582169af332646964f098f223c2406c80bf1a55338e3c7848918fe34b41e58ce3079d35d6704859e9acb35944824d6d9ada35c66b88d751ac635fc6ae8bfd1abe35e469a8d3310ce21846b4896712b236fc04f88e29aeb35d46b38d6912ce35dc4824d759ad225a46e589671aea24f26b2cd651ac236fc4834d659aca34cc4338d351af2357c5fe8d5d1afe35844744d339a66356c6d78829104e36c441c87b9107535a66b48d6b1b82245c48a8dc3125e1f9c4984f9b9f361e4c2a18a029f373cc45014f999f321e647cd879b152607cc5484f999f321eac54985c515213e6e5498f0d15213e665498f0b15213e5e5a08d4316853e563d48f950f222da415e8b6a9f2b2dac7288b689f272e2c6a48b8c9f232e846a68ba29f1f3e3c3cc87a917a637e45e84f8f97a63b745e84f6b9ed61ea27c6cbc71c022f227c5c18b03613e262198d2c9907320c63d87ae9ecb015c7b24f879bce0e027c2c13102561eb27c1cabd0bb22afa7c0cacb159a17cc2f887ae9eff023404787ac9efb1cf43ab4f7b8b3a1e5a7bcc7990916156c72b4f7787ce1e3a7bac2190f353dce6a38d2c9ee3155c0cb87969edf16243ca4f6d97ba2f7a749c10b1d261e527b5cbc11bce2f0a7b4c1e90f313d3e03b8f4e9ecf049c09187ac9ecb0c6c0ba4f63847e1eb27b0c129026634ba7afc3171a5d3d763ca81af1b360cc40c78d2a9e933d243d54f5b92fe046c4c04f5998fa1eba7abc1790f9e05da7aac0c9058e0dba7a9c9910a1a264a7a8c5090f5d3c8e3c98f2302ed3d3e01980aa9e9b0f143c74f4b83e207bc0f987ab0f2e3d2639e8f3e9e8f380479f4f4584961ef46f44f439a6a35e27a0c23b1a5d3cd63c8804d1e693cfe3c487aa9df71e540c58efa9e7b1e540858f1e9e772af42f18abe9e732b2c566823904861eb279bc33103613cbe7978f289e6b021475e4f338f161eaa798c1890a961e6a797c7a31022186a796c53102aa1e62795c7ab0f0a206c3c54f298c2e1e8a793c7850f553c263c8807101720362786cf0d1e113c9631586c89e471e4c3e081749e43151c2a2821c9e3f))) (q (q (ReplayFast.packedGroup 6 0x35cc87651118f420f94887c5d71a3144360c68d9aa217063478f51098e7a1e5a7c4c4431f11441e39585d520f144167008ea8a2073abc39350f58dfe34c286fcd7300ae01347a685d70f4539ae39587930f561e642ba810b213641d4298852f218334c475787391e7d30e661c8e529b6b0bec17a8d2e9fff2ecc38d8bb09a67373c6998dc71ba226247ff8dcd136243346eb8db51ba6262c4cf89b71ae2372c4d289b917ee274c7ca90c11cd6273c8028a251442437c51e8a39146a3e6480b901921c64074810900d204a431487a4e198e56386287ad01b1ff6354c5638ac515862b6456a8ad115de2bac5738d7f160e2c0c87a4f859d5e3c9a7b3cf671f0a34ba880c79921ff37cc84d50fd88a634b287dcaf90c022bda87bcadb15ae432487b50f98e721d627f1c04d00ae1e8c3c786ff1fc543de5778aeb160a2c0487acdd5205e2cd459990cb1aba2e0c80050f3828a34ba878cd730a6e4292877c7ab0b6a1e62876c53720e143ae6518d2ca1d31b2c6768d9ca1cf2b9457f50e595ca2bea814cac1159d35465608ad29b7336e46a8500ba0163542719ce332051438e5189028a04f38cc81350e19462409a801d003142d3e6e7cd8a16a1bf400c50e4e779cee271a86ec9ad138d357e73b89cca19b26b44e6501f930a265a6e6c98513393ff67fe8dcc9b8b37146e64db99b7239e673c8e339c6639ae7359003a00639c67388e779cee373e6e7901e9f8b3bf47e24dcf9b9e3ffe7fe8ffe99c712346714ffd9aca3ff27e1cfc30f3534ce69990cca06340c46af4dbfa06236fa6b1d0311ac5436e81890cc9b7340c46dc4e79a06239e2719d0311c6539ae8188e6aa00740c48014e71a06239c273bd0311ced407e818901e9b9f40c46e74fffa0623ffa7fed0311ff93d0e8188f429ed740c47b54d65a062359286cc71d0bdd435e38e870ca1ab1d242f650d386460582868c36b018d433e3b6876a9acf1db42b64d639ac6359a866cd63123d36fe6df90cc9e873d0c48d4f6b9ed6246a6afcd5f123543366af89209acb357c6b24f8f9f1e2f627c6cbb71f1940265da8f8ca00340045d75007a00e4022865d00716f536f66de8b7a9a7b2c2c69e4d7f961635fa864cb091afd431e56f8af2a18b2b74579500f95be2bd26a7cd4f1591407680e8ac8a02b40548074ff99ff2403a7ccd0151f31430e7fc8f98a18328a452050bf944e29026d7ca2914853e465138a4297ef275c5fb4e6993ae39a26b6cd6d137d372e6b689bc9b8337046e54d679ace3e426dacdc11f213d0e7a189009abf357c4804f6b9abe3daa6dbcbdb17bd36ce41c8db297fb20ec6d94d59907235626ddc83b1ab13e4e7c98baca01340245be4d5da0122de27cbcf9716ed357e6af88e89ac7357c6b14f439abe3d0a7c7cbcf1f1d3e365dd8f8ca0032e1480050079672401a6decb37200d34f658f8d3c9aff2c7469e4de39636378a6eacb191bc5378658b8de0a05f2c546f04ddf9626377a816cb111bbd353e5578d4ea03b2ab46a74d579556355a80dcaa91aad35565538d549ff72a946aa4d539546354a6a8caa11aa1403e541900e9f332a04807501194fe4042810ca7d2021404e53d9012a01b29e4809502394ee408a812ca75204536e66dc9024a01729c48124db99b7229ca80aca5d20293fe652d9014a02f296480b4e7394ae405a80cca55203139ee5299018a0532944814502b949e40a273cce792055409e525902a9b7336e48134e79949a36e66dc8a2e9c6728cc6dccdb9142939ae6dc8a1897ef27bc5fb4e6993e22fda6eec9ed1bb93e564f58ddc9bb727a46ed500593ce376a6ecc9e51bb1375e4f18dd8a007400c6eb4f9b93be375a6dccdb91f35400e4f08db99b722712738c9c91b7336e44d54e77935e36e66dc8994a03f26646dccdb91305373e6dc89869ba725946e94dd192c637427ffcfff1b9d37364af8dce9b7336e46e64fff9b7225826e5c93f1b953e4649e8dca9b9324ec6e44dc7927237227fecffd1b8d371649a8dc69b7336e46e24ffd926e36e66dc89189acb36e448e4d639ac635926dfcdbf1ac936e66dc88fe9ed7240c6dccdb911cd3d0e6dc88ea9a6734cc7a15031a0623d0a6f2cbe11bc936ce4138db29ab320a46d94f8d9f1a35647b55001a0023ff27c9cf931f2140068008ffe9f273e4c80f5001a00239da7c9cf931ce140065c490009f272e1c7c95007a00e400a804d00920093e5e7cb8f94a00f401c7345009a01239aa7cbcf971c65401e8038b5ca01340245ad4f979f2e2d62803d0071cf140268048e7a9f2f3e5c7395007967e401a804cb3d20113e5e59d8f96a01f403c7fc5011a022402a809d0132019408e8119020a04b40947cc50279492409a5fbcbf71ff537766ee901a9bb7376c80e4dd99bb240b26ebcdd7205d3e6e7cd89dd1ba937364ae8dcc9b8b24cc6e24d5f9abe35fa6dccdb91b79357e6af8d5c9b7336e46dd4d5f9abe2ff26dccdb9114236dc4328db49b6736cc6d7883ca17b379c3d44fc59f8a1e427f9c68f1fe539be737879499c732046714ead9c063ab2820d0410f253f6621f8fd89fd310fc7f44fc183e23f0277bcef70f293b2e76587a89ddf35247774e8f809a3a3a77ccef90f353a2674487949d633ac43cd4e5f874a397a641cd730819361e3158d86997f32fc6414e819d023662635cc6b0f5542ee6a382a8a173) (ReplayFast.packedGroup 6 0x49962ad908c9cdb33b4736520f85f2483a931c7930626054c7e552618d9a1dd4393525f8f2605340839072a4bb1b3440f86cea4b7418c6499064a4b31e442008ec120c633f48d6525789c63aba92ac79300a64102929c7910802111c831525198fe1eba927c5e120f13e963c78fa50f25464e3cb82c50586464a885c1072215432e56d8aef1afe41345bf8ad7245a2bac57c8af7160e096c6ea8d2f166a4464865524d8d9a1dd43934e6f8f2a39547378cd720ad48b65bf922ca497054c7b4524982ca276a918c319246145f675c917ca48f2b343fa8acaa48b2af411a8abea4873ea4845524180fa045c733523f8f360e8491ec1f920d145162708f6ea1972b448658ae720022c0c8a24e45a1b6245c48a84871c8948ee48b84851229457e81289cb22be40aa91cc99323aa264291bca110322284a8afd15f146948d64e18df3138136860e88da0a4672dcc5ba91a1858a0b0c695522fa09a482c5bf8adb15de35fc91791a124572be49158af6a4630bdc1968119228548be5bf920b245b413487b522b84b634ba914c8e3012a2392722c8fd1b7e39144714d37806234da913caf90fee2bda912c6af097e1b328e2c7970e7a427464e91c4a38f1c6438b84bf238d488e3878726a443383c3664d7b8f1e014c8384e4591fa36fc86d88e5122a39146bd521f82a2011c7e5521d9e4e1c7c368521b9ab20edc6d952198f2a044c7335217957a177455f5215a1461fcc71f52139c1e3b0c368521195f22bdc12e82550f59483e1798d2ea41b1e540858e66a4172cbc3178b2c9b13264c6c48990a413383c7935207959a08f456550ff8f32156c87f5205a0721e82901d0251666354c8178ac316062b445734d7b88b635ea900d0390f1d47fe6ac83b91b6547f689f84eb0f2547ee75e87e701b947e661f87cd20a947de69581931be147d614c87a09fa3410c7e851f3986e34aa8f8c4ef09c234c269bc2711a6d459e0189166a3df36d43d051ed8cde36328f5caf904b62bda8f4d0350161479e2de873d21254796471845b11c9478e81a9116a3a728d48e951cd890e47328f0ceb518ae34ba8efc18f1e31381e7038796a3bb02c47438d8ca3b71e5c8ecc73d0eb1475e3c9804d208147566c48d4d2249474e81590251aa546668cc8860a3a33a1c33580b11a5a351c81a51cfa35a11248c65181a06a46028e6ceff08fa351469651cb98ea425a8e4d0a10e461b428e3c4c50f5d47162308d2ca3871d043ac51c18bb640ca826cb730d622dd2633cc67209946fe04b8d2aa37b1e446be807d20c610043c751bb9c4e46a469851b99c1e38a28dbcdc30f553dce2308f731a5546d657c825915ed46ce148913aa363177468c51af9ae6015c84551ad886e112469650bb858242ea8d4c7991f5246a469651ab8f46461c61287f3180d46a62b490b0a34f0ed477951a58f56395c8548cbd218146763d5847b233a3ea28d1d19d1a59468656b8aeb160e375459a90cb20022e0c6ae8b33205e2c045818af915ee2b9c12c8ad11a562b341228aca9c2333f47084e478c5237d43644da19846307c1038da11c8e082a7f8c7910f2a042c03b8f351d7a366c3c7805703761e8c8bb80b1016a1e8474386270bae3fc28cfc439089a463472a519d9c1e1cec714519b8c4a19bc3644d3391fa2d540558d332333386c4315197a26e198469651958cca3c02612c7a320a63b9c11191869803301c7738c01184a1eb28c9cd2b206a063c76951918cc219ac7d4518f9a5a46363309130a31706440c590aaa31306440c58e56a30f023c0468db1206946161f083df1f7d460e5d98ff71761460688b8d2ea2ff1e446968fa9086e3b8a76bc0b122ee3b5c3d04e078ace381a8bec1f10f3145ee3378f24a2f301d47f29056a2ef02c43e380b4a2eb024c14680b0a2e719843aa8ced0d9d45be3ca87910cd619848b7517180fa045c6cd516f9a5a39548468ca1213d45b62019060a2d73ea43cc8d2d031611f47685169890e11f46965167804e1eb2711c43b1c4545963c7802b044e014c71651638f1e1e448b083f707fa1eba8b0c78f0f2210dc8308c9f20bd45462389150a2bf375c50d4c9da13a3274849515d8f2210dc1fb9060a2b741bc3f8906aa2b340247c74da58f321e540ca8da4a2af11d424087aea2ab2af41148abea2a7270c0aa89c0a2a311e43d7514f844e014c823514d8d6a38a28a4cc972291452e67e8d2c9ea314147a8514999223dea8a3c7970e8633bc84e5145a05e2e0c5998d5c9dd73cc43c94d959b2a3bac3cc4e259c4a10fc3c85143844a396a8a0c5310a5e34c289fc4f102361e5289ecd0f0ea544ee11190509e8b3d143d051398e5a1a542ef9032a26f383c88a51358f22100421e9062a267188c36451319c1e1b3a897c79107f6418423c84811a5936766778d9ca25b02a4733512b8c5243a2710c43f088238843c8512994223dc4509511b95f22bdc88d85fb0f5d3a5e5d98e971761449e4c9812f13213d8e11b8f629c1f1a9c70751259c6a3b92891c4e309e63aba890c0a31da53b263d180531d91447e3958752a23b245c05e8914a2372be43018af6a2332b341208acaa22f3b4c62f8e52a22b1b3c41086ca9d933b243d14c17982e3b92659ccb51966426a708cc991c21338e65c909c997f3efc65f8ce32159444e3c78f9d1022417a62dc73d1ef5307660e8c5aa1db)) (q (ReplayFast.packedGroup 6 0x1e8c8db81f51cae304c93887529a3b37ac3c992370f46015c7e587a91fde1e5c8eb878f1bce06ac68e854920dd36c67358fec9a3b01dc7f087a9057a1e4c3d1805701ba2ffc78386910d2e47ec1d2839f0f5637ac8db81d903ea34743cc8c130eae3c046d887391a2234c48a091a8a46f1e5c6f591d71fc201dc5dc87a9073e1eac7ff83a5179a2f5c6f28db71f1e40241d392371c8e34cc2a4906e9a671ea46f58fe1057a38dc76e80770d324154347878f074a49d434a839f0f5646dc0ef81bb1be23de46998d2d1eb71cec3aa52378f2e48dc4ed89a90f263d6c6b887030dfe36244d189b912b2466434c89311ac6374c4c5899f136a27547ca8a2311fa01dc3c79275012a23946df8dc71ba226244cd89b113a2401450f8a3f1b962fdc6d78a471ce6405404982bd20aa3cec936920b0f5637ac5d48de7065e0cc481a8f171e121e645368917246a408481889cb1a9e37146eb901f1436437451d8f9b1cf628dc806902b1aae40945638d55158a2b6c807919515c648b46a98549153d4656381860b0c1a1e3c1f3866f232a17dc3ab8ff31a3632e2619c08f011a40d46198c009fc320647f08f310f254a063d48edd20cd49fe55e822f157d49f62ca91d51b2532ee65d9112a4f707541c5525186a61d4a869d0d90e6e36aa82dc11522870bec8a14d2184523d326a6c0851ccd3e8602b83e31f420fac3d083e30f1e02141f683e3243b1e3c660c227208d4436083910c9b87370c8414ca3980e1fcc829513da35645da64ad05d192a3d327f0cfe1227a1ea46f5867520d63fb4935526f899e1b22935c7a91c82133c7674deb9bd61ea289ec8192279430686087aaa27b44f43d483a51fc20e9c33a839f1fe21e8c41186c90da2133c26084cd20de37e4935926f0f2d49ae8db87a91bd6475c3c9810b20e235cc7f887a303de1eac353878f0d423e24381867507c632e43aa87710f1e1eac8898f4d0bbe383c9358c9f075e0ea46518739198242b289ec8191fc21ea46f5839f074a0e9c8eb87ab0f1e19d489e8d8d0eaa37e47f687970e7632e42a4906f0e4a07d40f786d10ee21a847c491b7243932e68fe84e31fde34c437f87a2a43b1eac90e86ab0d5e1e3c1f187a91bd61e4c290854d0a7e1c9436484c3197234c46a68d210dfe1e8c02b82b91f9638dc82d8c451b462ffc1b68fef1832434c0af4cb9996e32ec65c850120be49448565273922e122c48a5279a152328484d4f37993e328c72b51118f4218948884c438f5632748dc51dda08a15446cd4e6b9d0e02aa7f8c79302163fba723d1fd1fce399a938c1910aea37c27f0c5491fc134768db8d1d1a42347c37f8f4b21521e8c15c9270a36f3c2c8db4fe190323f826e1cd7323f53f867f0807720d61ea41d38df51bd60e9483787f10f56370c3c9810b1fde1e8c72388230e061b447f881ef1b1a1e5a7f8c793021641d43d58ff10f561d543a987711cd53fc63cc810b00ee48346cd8ff1065e411424b8df321613f862a0879320de41ac3f887ab1b8601dc3d4831d074a3f840f787970e7a47743ac87a31bce0ae402b8ee99c6e48260ed8fca9fc341bc83587f10f521e4c18e91d70f1e0e9c1d287ab1b8601dc7f082b900ae3fbc7838fcb23f6037408c811b18462ffc9048c131dd2343c3a94ee98f320c746f98ee91a3e42a26d8cdb1188643440dd8f37206943468bb80b50f42386c3158d189b63301c829862f0fe61e841f38d189dd31e643d58df3234a3b743b18e371bce3c043ab91ad0e721dc469886d1235218ac7749033184b08a43d04c1398263a1c33780b101561e846048bf50062459c1378c2520a6081c6d8820921a20312904c7990f561bfc41187030c26183c8d28edd0ec638dc6f392090da21dc43ab52098f1e3a1c33080ab235a386c7a64fe1a0de41ac3f887a90f560e9403b8dc30f260c748eb878f074e1e8c37f88230e0649d47f091dd037648247f392790d921d5493986d0a4f31e3c22384030e061bfc3cc87ab1d0e19ac3309191015646942578e1b0ec61af488987211a5a328c85092778e96162a904c78f24ea366c6f8811b1bce0cc47f68759206a3a1c33091d10e72351c05591ad1c3649aa939c49724e53f8603b906b20de1fc43d483a70f260c748eb878f0f4649d438188230dfe2c345dc87ab1ffe37946db83a5179a370c5eb8f8f20122ea454f91dd1fc23f9c90491c5855a0adc81a5275a2ee49d4058520990461e643d590551a661d543a986d10aea1cb470787710916395a699d1dd0f563a1c33580ab1c361c846998e371dba3de49044d338cc21e3c6f383310eb2474439c843b24d53f863c783a7074a1fc403b8fe11a65477638186ff0f561e5c39e8d8d1c124774390866b1c3a4712699c07720aa304c3d58dc303ea34ca7f0c2ad056e0dec81a8fe122ee49d633b8e7c9a6736243c78f3b14da1e6490587ab209a2dfc03b8d331cfa1b448bb9175037637c46f383310eae3c24939c771234934ce3c980771d7a01140248a2d12621e3c7ad89db13522564743866f0cc202c47f087a115c6024c04a832f06623ce4472923523a23c2448b921b1a6549c602b91faa4df36343d5526d96ae3a1c5aa4ff1a41a379c1bd875b1fe24422935c78f0dfe1c0c88983b51a613c1e15c8f06a4d31aac3d7522d9d7a415402b8c430f462c3457b8f3b158648b2933c7410ea9) (ReplayFast.packedGroup 6 0x1e642a7906b074e15043c98cf50e4e18a436286bf0f463c9c18d8edd0ec21d8c71c8d3105721e4473191a91ef335cc8a08fca99eb1cec391870f0ef21dbc3688e57092a33d43c88d2d25b23de48ca52df81ee153c83752dda36e153c8374e0b8b9e382c8db8e5e9c17173c7058e5e9f1b0e7c1d28d8d0f55397e07b854f20dd382e2e787a901ee1cac2bd85750a9e41ac70588151cbd382e07b839f074a1eac6c6873d1d0e19bc36387a12446382470581c3209e02b401985209d971ea41d38eca9ba70c6c3d14c098116316a781cf031c7942ce859907f067e3022844cf2921121c0c37f83c11ba53f3e7e787909f273e4c7c64d719ae226ea945cd711371358e6b1928aa5b713ec3c7812109f21e5296cc2bd0f514b5e0778791099203dc3cd51cf886e473a8e8c66123a1346e68d87aaa4fb380493e52d5874a1ea2669ccd30f214b4e7d78794a58f4b1c3c85271a17a49c2886d10d0f29442e8858794a37b01dc8de51e7a3ce1e5a90fd21f0f2544e63359138a2e345c43ca505b862a416a8fcd1f90f2143c689f90f0a1db44fc8764e1989fa38628ffd1ff0f1d4b463969032a59f3dc47b452cd8e7a1d72901c79903e20d747b4528d8f1e100c7a650f58e0643d27dbcae715d23edc5714dd1a1b6371c6e8928d0f2e291c9148e7b206240346e28ffb1b9a4ad456289cb15aa375c5758a1b160e28d46ea902b2406401a965cce90eb13a763c7844707ce3a72964c5490f3538ae3528e2aa58f111c2019062a58b04343c74f83a48a3e0c3d152c39d7e314483852c18f22130c83152bf8f36133c95ec79b0b6642ba95dca11208a284a953c79703164a9a709ccf11c2642527dbcae1248e40a2671c7970e7a338c62d4c9399263eda6f1cde3200e2ccc95cd02f1bc2489c57e52b78e76199c3ab4c5b98b61e5a6b6d0bd1ad94ad64d889b31352449c80f4cb19a2a32c46984cf1a12633c484a52b381ee03ac07a925aa563061483552afa06a38f4056504f9c3602b2690cd21209d46563c880eb23293bfe48b891524763bfc3cc52ad91c6022c47252ab9ba24a32954c0eb01ee4192953d0351da546c668c91b1254b08d43c752a3826a34ba94cc9c30a562702803cb35200e357494c51358f22130c89a52a18ab235da94fc6610cd634b294ecfa90f3136a63d087a3045236a2921c791235a490a8aac79509ea111c82b5245a48a45543c7529b80e634aa94ccb83200144a65088a13225215743cc529793862704295815d0f314a562ac908e9b471e5c84a881b21213d560628f551b454a4e18d8e40a5232e0c7c68b811f2544968928990a51f04240a6817aa1bf01343c784ed21bd374e7048520a3fb35f48fe85791ccd2fde3cc8e798b6616d43cb83370f553d7e1888f5ea197418c9438ee29fe333148324d9d992236743654c019cea1e448d6917f0d2e418a92dd06524b6300278ec02b1e3939161c387a8a51341cc94490709a9b1e5408b8d4ca42f485c7224e7d9cfa3fc486550f79fe239f487b522f9fe239f49174cf399e6485c73c4e71a42e33cc7384dcf99e6485c6e74dcb9b962fda734cdcb1cd140c690b90309b7f485c6df4f43a42e3d0a7b5d2171ed5359690b8d649abf485c6798d5e9b9b33cc6e64ffda42e3ff26b1cd631ba5436e90b90da9c6733cc90b8e32a00f39f4803501f99e6407a800cff120013e4e7f88f929b7b39f46de4d5d9cfa35727cbce7d1f2d39de90b8cf31ced409e6799217204d36e690b8cf31b71400e90b8cf320054a366798988a51733cc4c54d719ae226926a6cd4d0f294a266348c1f1a5d4a1e64c8cf71a594a166be84471ccd4a0e70083490ea930063648efd0d9a19ac8a54cb99bce3b7471d4d1b9c1e34b43b18e289fe71e5c39e8dec97f741c483a8bfb18461eb275cd1b71d72425472b8cf11f5148b63c88fa9213d465603b90549aab1e4c0298d829a9f1d0c3ab526ba4d61ea2905cf2f0bfe17e43d7526d982a459a6d7d035015d466620190629a671eac39e90a0a3631e841f391b09bf7139c6fd4e47888e13b42c54d119ea24242609cd73081241c268ec22f0bb21e82879c14921e530261ac8d2ea3bb47742a887949e9f04140878d2e9b83174c81950e5a44e43926ffc2b91bfd35be70886ce9adb35f42be920ca08b065482287989b9735c46e589a91ada26443f789929ac7485c6b18931125e35bc6e05227961a489c5874e7d96aa19dc5ab4ff1975637ac5d44d719ae233ce4bf91fd1301485e43192170f420fbc430521790c600dc4304d6d934635b26e0d0db1b8145568aa92170f41337640c923699eb33d467b91a4a0b70cbc82d51bba3761e6291bd23719b949ae1948e40a46f3cc43c94cdd99ba48dc6f5906b0cea49ac7f687a899bb1ea491b83a50cea0e7c3d587931b1a1d4c3aa87970e763cc46f58fe1057a48dc33a8fed1c6e3b7466e87ab23ae1e3c1f185490e4241bc8db81ef1e4e33cc35c8e0f1f123ed42375235a2a648d43cc52378f263cc491b854920d548de3c98f310f523f8415e8deb23ae1e3c91b8ff10f461a6403b90551bea1ea473e92751e9e302471e8c451fda38da91bc7a9074a0e7c3d58fe1057a37ac91b873d1b1a1d6435a90bd1c6e3b743908f2aa46f1ea41d2839f1fc20af403b8deb0f261e5c91b87a300ae47ec06e8fcb17fe347471b8edd03c6304c2a4906e9827)))) (q (q (ReplayFast.packedGroup 6 0x485690a87a09cd335c473492bb0f32372c94c89daa57735c47348dcb22a627626b8cd631ae2267c95d87972516491689389a8a577358c6b88f53133d44a689492bb0f293e0e7c187a1248a3cec3d14e6993a639a298ec72b20ad4c6e6868d071c1214826b1cd6324ff256c96b89589e773cec93f878ea63343d43d153179a8a3ea28a7d14f0f1d4c5696b9130a62719bc3a95311a17a419a7ddc79509c23eea74ec78f09da3a72987c7990aa23ea472b530d8aa6368a985c0f105623892731cb731c562dd27dcc48f0f3148764ec91531395491e56d8aef15e22b849238ad4a5274a4c3d44e81863237da952c5dd254934863ca818b1e79461e597862f165941e6395907897f746cc81a4bf585fa4b6a959c1b7260e366a982c79715f22bdc8f5825504ba34bc7bf91169e13100c6e98792a28f451c64e8d2ca5b718ac3d04e238f2235f47114c6798ce3b9a89dc291056a44ea89fd13f25b61e4a97fc4ed08764bfa970c33125c148663ca807d24313a1e568902f15da2c026c7c35d20cd3a163398e84a2fb07e48be515f8f3229b494c915e9bcf1e4434c8c70a60f4c1c3c885490f3603ac77593070a920ca40d58331035a379c835837b06f21d4c3c8879b20d6337475e8d73073e1eac33a866f1dae1e847f38d8f1d0e40e43ac879901561e3c39e8e1b0f2e1504049809523a23fbc784843b192a156c3d190830bc218a41da8eaf0e4d4c1e2a4879b065206ac19881ad1bce4c1c3d19305256619d474380ab0162386c5fa8eeb20d641bc1bd8379073e30543d5866f0f4240e401887590f1e150439e844709da41d48388bfb0f2e308c6b9826f230e3482959c3291bce1d4a982d3050652379c3a95305a5ae4c1c3d185490f3606ac19881ad1bce03ac33786610f424c1495992530f1e089c33a80f51d0e00ac740921d015e35cc605906324b639546a38d2b186e392a959d3050f461e4c18d866f0f424b5c8b284471fa63bac83853058f361984981866f0f4203ac96b87a3260a35cc95984010f1e00ac90e52b38f461e4c18d8eeb20e14c16982858b1c8e139c8b28792a6071a4472a53058ae6334a983d3070a921e6c0758de7065206b41988549260a1e643a9879b1dd641ac1cf87ab0cea3a1c3ac930322114c162a4879b260a1eac1cf81f11dd641b272cc6290d914c1698385490652379c7758d8f8f361d64075873d0f2e4c260f7906ea60f0ca49838549034a0cc40d68de7261210fc223878f0d32363c3a98e870cc219bc72a87a11a8e40e498290350f2e39643d5873d0eb139663a986611caa1e6c1cf8e59093218a43668cfb1d2a3e7a72cd0651cb239d49598fb91da1363e3cd83a701ea3bac83553098d324c1c75985490f36418c98483a701ea3bac8354ce98cde1e82984c329035615243cd8de70c523bf4366875319fa46443358d2d0f323844650858b1dd6145460983791f3e3f0c8db90949faf07bc0f88fd70f2d3f0633a8752a56703d4959875322e61aec8c88e550f3234047e05307a60e4b5c2a4879b065206940d58331035a379c98487ab0ea63b6c3ac873d19d21e5c6c98d8f0f324b9c1bc820d18261b0c261866b23a233447314e6ba5ae11ac70d8e6aa6134b5c3cd839f1dd641aa983d2d70a921e6c19481ad1bce4c1c3d5839f1dd641aa983c7590e7a1e5c96b84c31dae0704775906e9a4f349c85851078e12441a982c0af22ee00ac96b92c70f1d4c0e33791d10f42156c81c878f09da10ec2c54ca388da328a980c705246d4bfe2ad858a981340d4604929ca4db45dc93680aaa5fb080c78587970b961eaa97dc797206a3b4a97cc44700521e3a96cd2d7042242ba951c1392545328e74380b098e310248315159806602ba6dbc7ab1b6e3ffc8ac4c698f4631a46388ca29d473a8c3c94eab9d561ea2728ce5125b21e4297bcd731ca2034483152f59bee41ca979cdf71ed2311485b52f195c6491c57052ef8f520abc7204cb98f5232e43fc9280a5db4b5c2e691b720d14bae2a28792a5d33abc70e529b810e4a6a973ceeb0a9241aa958c79b01ee4ac2705ce0b0a921e6a7bcc7ab0f2e316c39e8e111c5143be1ad836321dd389e6918e28a53b34ac81a809718b54b963c887a9055a41546228e38994f3b7471c4eeb8a8e3baa705c0f71c16173c2a7906a9c17382c07b8ca70f22150491b4ca78f520e7c3d583a51c1637ac2e780f70e5a1cac2be8575102e3f846538df91b1a1d543cb873b25ca46dc106929d03de42c484587991c4e3de2972c54f20dd4b8e6209052a5c30a4404182b32275329e3d48e0b01ee0e7c2e7874b0d7a329c2a7906e994f46dc39090a099eb1af4850529d9b1a1d543cb873b03de4a72713c7991c4e3ea4858881d215532968e681ef216d397e3378e870f4200cc05652dd9f7e1cec85052df8f563efc3d786ab2141382e2e787a901ee1cb4395857d0af615d4705879725be4b7433a874b0cde198435e87a11d0e40e472f878f01ee48f43d591b703de38a485087990e263abc68d83b50a9e15342a08793194a14b42d28cf521060c6c65387a3230a444a652c799216242146528489235314047df4cf5a282169483a9083035202548bb52df8f5203dc1d2854f20d54b763d480f70b9e382c3cb92dd247a1eac96f8754a47b0e7c91e52df8e761ce470587970b9e1ea407b872d0e5615d496f81f903de) (q (ReplayFast.packedGroup 6 0xa3c8f4535b8ce23c929acc7a3161e48448034f6795f22bdc8f5825d04aa3d9a9abcdc724fd4d568da9006a69f12749a74ec59b7e3b129a5c31326954d4e742866f24294d4657b9006a6634cc46a8534f8942380c8e751b98f56324c8dc534d901238da887d10f0f1d4d2e63490a4a21f00cc70d910f0f4143a63149137244219846cf52eba5d6407a9a0d34121d21d5a9a4d02b268f272c9a2d14b14694cc6998900a9ee7238c47280971ee5467e250849d1c06467a9a1c73d1c514d06330929f0f46367c7978cf90d99492e1b0924aa67f34b499ec73b0ea93d967b28792a67736fc6e3927f133626c44e590cd1386407c2d28dc5122e40c297ac79305e60be47a792f4a67330dc78b53378ae238e415b8c089bff37fc72882b10da14cd6707925c9ee7238c47291e5255a3dca999d2331a7e398a997cdc5265d2fde5fb900aa6633e6c870532fa016407c5fbcf9321c1365e93f8ec59b8e37244988c59a47640c2817d02f265542fe6e2901ea64f11043c793270f46013c21f8d7d217e1ea415c80eb1d7942fe2a4879aa573402c95c4e4f8466393a967d2cf0f314c565238593148930fe8258c3f1ca24c527baceeb0a923dd27c1ce37100e3c42626cb0f0f4631348f591831f053746809912aa557270c0a789c097fb43746a98f9b20fe438456b900b17f94a4683f8ad717f9474e8e9907e9f2f35747cb92909f6f354c834d07f1df32b5c6a84e8f98c6375c6ec89d922a643727c1d00720112ff65788d50a20f13dc8834dbb8f1e36ec5fe800f00221eb26a8cd5115da3e0c6f1cb071a7a378a88ed11d1a593a8e6a48d2ea05b40b4628515fa01a44ae7fd8f1499db270c8a089c09f031e845708f8115d64a2a8a5cdd718c53886806902525b33fec6a98f1525b14bae8188dc4a52b138494a4e259aa641fa96cd07f200d3c2e88e8914a61743346eb8c63146a40ac8098ffb1e2a401c83f8d531d0f40948118a6d21c2454c7c9d0dd1f354ae66a88aed1f062c0495c8afd265640b46ae8c5117063e5c5c08bb91f254c9e9938e870f524c2c7854e87a64e3a1c3d482b10f363c3496c8e2525d53a560fc879719fa3a52993d3271c423c2a857ccf91e513c2e2a08792a64f18a4743843f088a10d46be93270f563c2c85781f103f21e643cb855122964b5c23284631d7a30fc7bd8e510da233b4696848f1d2b33ec74a514b83e21e640fc87970aa23c2c3148445086a452c6cf866308ae44aa8a5c1f90f2e4ca43668efd22963a52857c79b099e42ba895d12b1ef53a1e743915f0f263a8c747879b1df241a2747cd7d087e3a1c3d482b122be1e4c7518ebd08823a3c3c7515f8f523a1c15880ed1c4944a6894915e9f073e0c7db527fa4fe4aaa8c3d12924fe3e0c8c38dd09cfb461c73e4cf3a25249fc6794e71a4fe39c26e7d27f1b9d357e93f8d5e9ffb49fc7fe4dc5a4fe3712814cf83205135467c18d509c6744a493f8e329b7b461c6de4e77a4fe39da813d27f2252409a6dcd12924fe36e280ecf832039400e93f912920053e6e8948f9a9cd339a489490be9f2344a47348f9098c744a450d507f9f062b0a628d187166135c66b889d29ac7358c4d0532d9ae2275273cd129143d49be8948a229e2b3e0c5624fb99f062b1a995d18716654ade8c38b34a57f358c4cf4f21a17a0ca48474d9d977236da751c0f10a8a1e6a743ce871c423a8c6ce92d7099e3bac8374d9d8f26111421a8d9d1e413a1e74392bf0f5210d4222843f264e1eac4048675256e44ac3aa53278c5235f4993932b1ca24b5c75e52bfa57e3ee26e5caeb15a22c1c6e552bf9d4638843c987a9074a3c8295bd2d7099e41a27dccd7d087e3ee475e80eb25913ee67438435088a394431493270f561ea41ae87991f721e5c95b80eb257d3ee67dc80eb1e294ade21a84451ca218a499387ab256e0e84834867524dd4ade72886290f3619d49374f159ca218a42228435264e1eac91f867524dd3ee672886290f3619d4937511d922e44747dc4e5b864a0bdc1168317023a396a77cc3a70f5139161cf87aa9b3b4cac3d5839f0f514cae31492211b3e198c89b4e879d0e10d49958e511b3e1ea46ce8e45074e03c477582209c8b35143d484cf087e35f47518ebd20960b441648e45217a3be478a92b71bdd3be61938f170f323be48578e791bdd367621a932b1b3e198c6a287a91ca23a1c267862908821e3c21f84451afa44dc88a90e91b3a1eac715932d073e3c4471d8c511bde41fc63190bd18b21d5c6978ec5064e365c79087929b2f1e5c0268d9720963dec78b8bf6a65b1eac3d484cf087e35f4751904b0eaa0e747228def064e0cdc78b8797257a1e62995d2c90f524cac1d380f11dd60882995ce870c5219d493753298d9a3bf467d8d2c9d4738847514e879d0e4ca43cd8445086a367c3d48663073e0e9c3d5913725ae3bac83753298f364ca41d387a8a65318a42228435264a1ea2993ce0f244211943685325873e1eac70786750da13a1e3cd80eb20d1314671d8c511e2143de3d585bd0e8e38a27e6c06f1f99401e8c38adb15ae2bc45828dd51a7a401c87b8b3325e23a1a991c79500ee366a990ce1d1a594c7e0c58d80987330e46c94f3b8cde1d4a892d12513254a2e5688dcb95ce378e8c38de2a5434a843ca52bb8f3606148374de39606378a8a4ce0f0f0245226bacd750f2d) (ReplayFast.packedGroup 6 0x15c15c831b1eca47ec06e8e3717fe31bc76e8c44a56f1e6c8db8eeb20dd37566ea92b6a037406c7dc4d9f8ef21c9a9afd071062e4a22913cad715a22b645788aeb1bc72b9c6f1521ba4361e3a7b5d1eb200d4a2e9848798989b2b6c5778d7f2306402456b8c4d15d634bc5839119251544765b98b750d661ab43d74f1593963c545fe5273922a49cc88e4d61a17e43727a1cf431ac23daa6d4c6af09821b2a670d0bd19c1434e3d585bd1e91375e6eb8fb89b8f15043c951f9953e41bc0eb8a6f1ae23e549378a3d1ce6408480d8fb9126247e43d18b0d1b8d338667090d31b5134f603c90349aff35fc69e922716094d563d18b0f26a9469e8d3878ea3cb479469688e308c22392948c9cb2295354e56d8d53201e4a4287ec45521f9446e34786951a593fae62b8e4a9d2f460c6a08e96a40b3a1433792049ff73fec7f583a50f5147e68fc81d320dd3fae7f5879722361cf49af84690ea93e26863930aa3af1e548378df1236e411462d4f5b8cce3d6a7f5cffb26be4c9c3ca8feb1dd6446c6be87a9073e0e9c2a086751f821d547f691d719ca1cec7ec8df10f1e3e240c5818f08661e643b18d9f0f460c6c783805701ca30fc247904a9b3f0e9c6cf862926493fae2a08792a2373fec3d5839f0f512ff63cc8a6d19da40945fe507f81d641ba93ec18b24f9375e810901aa6934d248124f15a68a40aa7fdc5490f35371e6b88f9524de28f47348e73202a407495f90db1b8e49fc4cd89b7139e401473c8a391cf640347fd8f1515b6403c4d889cb1bae318c51a902b204a354c83f8ad7200e2bc46a8900b21c23e6c86e901f1b8a40c447188e508ba117c88d532fa0624cba9aecc2726b94d7e9af87a8a21343e46984c938cde1d729afd35f192603ac1cf83a722121e547f584a1093a45ec3d093670f2e1cf47c68cd91d0a40e43c78549239e10dc775922120de1c8c8bad1b71c394d9e3ca80eb26ce35f40f7931f031645d41bd833106e24c8c78b81ed01ba059c9b14feb992644243ca83a501d64d7c9b38d7d1fd6467c3cb873d1f1a1d6474290bd016237c42a4904503263bac83791b703a64a7415b9194a33f4d9c64980eb1afa44243ca83a5263e42f4198919ea213324c1d383a501d64d7c9b38d7d22121e5c39e8f8d0eb23364742866f217a1e8471184a1093a111c21c878f21d2488401587a301660ae4027913b044e037499c8e4a9c474d7c64983a522121e5c39e87591f1a15dc742903d01d635f42a087931e0e1e8c3148d7d1bea3adc290931b0a16382487a9222a213324c075936703de1524775906ea69f4b846954c938a921e6a8cfcfeb206a3b5a66fcfa726b141a67cd902521c2354c80590689eab1e5408c832f1ccd412e3d482b900ae3d948258e3717fe31bc622cc451ea93cd63ca8d4d06f63cd2797cce71a594d9e9b3879926be1ea42a4879b01d60e7c1d38f2f19be128424e917b0f42467c3ca8fe1192618a43d19165269e33348e74c938d921b349268cd91926383a9a7cd7d25c245949a78449086e346c8e89108a33f35f4223919f0f1e3a1401580aa99bf4d7c9b387a90a921e6c79780eb1afa3c1c3d186291dd6150466f8e230f2a4c0483791d70e4e1e3c93a83a70f4618a41d287991d8a1d649a0876f1925388e66f87a90a921e6c1d38d7d01d64d9c78387a30c524d7c3cc83a51e5e388c79d87530eb21e8466c8e850e7243a421d9201252a43d47ee8fa30e4d388e6be8f070f464d7c67290e919a2388c1ba837d055a3b3c99b8dfe99bf1ea42a4879b26be4d9c79785411dd635f40758f070f4618a466f8795260241bc911872723ae39ac3c751d78f2a475c1bc8d4c9cd70e943cc8d7d24ea3b143a987591f4e37d4735876f1d5e3f4465985209d8b1e541cf8d7d217a33946f8904503761e5c62d873d1f1a32446758d1a99bf1ea42a4879b1afa03ac9b38f070f4618a49af83a51e5e337c2be857926023cec3a9875924461c9c3d08e851bea39ac3b790390a421e3c70c8fd099bf1ea42a4879b26be4d9c1cf83a5074e1e64797854113b63bac6be80eb1e0e1e8c3148b0d126241345e68bd7177237946db8b7f153e29b447e8a2b1cd2337c6f5837d24461c9c75e8e23009a05ac3c789c1089e38646b88eaf1b123e547f991ff257e49bc9148d65147a3b1483792751b8a3e6493f81c31b9a4ad480e8a47136e27444e58e73200a375c8108e7918c6406c51c8a351f7239ec815900d204a3fec6a98f1520fe2b6c807900721f64a7c99f4cdf9dd635f478387a30f323f9c66f92e51e764a543ac87a10e7243d465152e58c5233949728c932372383c3a586d09e5f1e6c07591b71dd641ba998cdc51aa6407c83f90dd15ae4cc26ffcd7d1bfd328e3d18ca30ea61d6474286c70e7202ac015878f1e5e17f49278d3099bf394466f86c31c46367c39d8757194e46e26ffce850cde4a7c05987a1087600ac3c74ca38ea63f7494f52e59dba12746be92e51c724cdc8bb8ca30f421d543b88dfea6cf15043c95365a5c21e829b1c5410f254d866b88f9524de4afc86d8dc724fe266c4db89cf200a39e451f88fd1e86371480f89b31396375c6318a3b202e408480d8fb921ba3e6c51b9019201a3fec78a900720fe354c812902b1c6648a4522535187860f042904c3b961a30ec9a84cc1805633029afc7ab0f520e7c2a4879aa6bb))) (q (q (ReplayFast.packedGroup 6 0x31167288edd1c75329665287989e6f1e6479b8fb518894ce636586a70f323ab472a93389fd310e47f4844d01ea4882622cfa918894c069628c12a6733cdc7da847b188944ee014810d02854cc63cc923b25324cc2962c40908064b143c94d5b857e356a874c79b030a41b2711c7911a5a1a449165195a08a3c7a975d0db26ae407c4e79005133626c44e5914b147639ec80c8a45146e3e6c91492eaa66329b486d9357203e37744e79005147e266c4d889cb229628ec80b902120363e447cc901d146a4064806912b15b6403c9238797148e48a489490312661325e64b8ca121152fde3cc8a6f22a62fda7dbd00b20463eda9a6c7a9269a390294ecd491b114cbe3d4831b055e38da7f8cff10f21492e92587989dff36fc9ab901f139e401451c8e7b201a44ac4cd89b11396452c51a902b204a389456b8f95147a39cc810901b1cd23e6480e8adb201e491c6bf8dcb1aa23bfc9974ff19f523fc294dd29b1ccd47368e68914a33f30846cc5363a04a3a1c5378c59217d3c5e6fb8f56a073020c81a4cd999d6432a9b3ce2526a93d5e7ab8792a49349244ec53258e861d72923cadb248d3f261788fc8a09745943d04f89a03a3e22631d31f1b42318a61fc5e5206531162ad908297ff0ed483b4d3d815634f40564c3998723aea65fcef503c63f2a8fdcf850f3149d6396875ca6431eac2a985551d5e4c828fcc1511e713ebe7d785511813382c2c54da1a17a4c1c82b4f35a60e4232975d2eb21b936c64e590bf136532ee7078ec30d95437e89f810b20ad40de14c9036a2f34c7c6be807722f13dde98f804d1eee437a6c0c6210d99358681590e3148e3e6c7a98d60a28b15648a253238c521b32740c79300ae498c7a78e809b3f042408e8d2e9f0b1eac2ac855b1f093a063c9805720e63a048384c63a63e415c2c58077021641140db50918056361a93fc50907be14827b8cf710f3139e694f8752a4df15448464fb98a2e384a6f2ca6f20493e2680d8f88a1cb43946f24d9d9b3a37926dbcdb71bc93db67b68de49fab1c3c3898fd49d473a8c8a04ddd939e4cb2800c99b1ac53f261458fc89f173e2c3ca52ad91c6239495691bea38b01dc8e29176a63f4c7c07585490f354c7e98f85491dd641aa919cae315b62bbc6bf8ad724664002887c029221d40066e59000a6974d2c3d14ddf9352272c8668f07224a42fa634c7a318d20c4c7e550e58f5639f46ce522f95c248ba905c7a30c52482a8d0d1a10d9d30ce05d8c32a05b40b48728dde98a3468469f8e2aa00334ac9199354998333043c7531f8a924c7a6decdbd2001377e6ef8c509ae335c46ee532da65a37727cacd711f294cae9968f949ac7358c4db52bfa57e26da80fcd631369373695f89b49b8b37146e64ffd9ffa407a6f0cde12655355e6ab8fb89bbb37749374f959f2a49ba6edcddb1cf140168028e789b93372493f51d7a3ae1e6a844d0890f453ae675c8798a4fb07bc93e50b3a1661eaa8e8c67523a1397e33a8e5ea40b19d49024eab9d561e526c7c39f1b1d48f691e879a9d1744fc7454e859bd61c2a670cd1319c141fe83f879a9f073e0c3d44cb9a17a32e28efd1df0f2944e622791389f0f39447c34daba17a36aa783c9c302b6270266ec7a9065e0c5c71b4dcb8f422b8c9038dcaa52328d44d89290a3b70ed4889531f8f361ea41d2879b263e0e7c3d591db0f363374783820d0a9a0e7c3d583a71d0a03ac3ca807721224c7c6e38ffb03ea318c6cf87a122ee06ec9918d8122e244fc1bc833106f61e3c65d86291f4e1c9c9128eaf0e2e1c647fa91131c3636c265dc7a300ae32ea6cfc39f0f560e9c337862b1b3e1b42631c79b19ba3c1c0fa820d073e1eac1d38e8501d61e5403b9091263e371c7288699093e1e8c02b831b18c61e849708f3498c719bc6314cbb8f463cd669b913c9e0f1e6c0758eeb20dd33763cd80eb0f2a150491b4e858f363a141d287a89d0b4c7c7e050918f3642443d5839f0f514246775879b21220e943d45091a1221e6c075879500ee4c7c3a987591d0a1cf405587971c361e543cd80eb1b8e41bc66e909100ee4c7c7fd87a91e0e3cd43d1878f1dae3e9c31481bb24464c8c884913f19764ada66ec0eb19b942463cd9091074a1ea2848d31f1f81491e577924715c5367e6cf875a98c718ac39386cb0ef21d6a6eccdd918c5495e68a92569f0b383c7c24fc79c2233f47e39090982b3fd483b4fb39c1e389e3d5873d1c4e34ca98fc549263d35367288e36a56f44fc0858520a63f1e6c98f839f0f514c7e3d5931f0f2e1cf47a98a451b8e1e543cd92b7217a01dc90689a91be24114733913f1a9a03ac47e8a2d1bca3fec3d48bd7074a0e9c5e68b7f1b3a41346c68e8519ae19bc3308fb301621e8470d8c0d1e62148483f91d70a0a15042a691b7182a116c4ed8da1253e346c4e08f651a8e3c2c3cc87a3181247e494682b70456414298fd2b7217a1e5498f8dc700ee37c46a6878f23be01dc3cd80eb1b8e3bac83f81f7037649d43d1854123f54ade3cd92b70f520e941cf8da98f5619d46c64e4d8e721d5295bc79b256e0e7c3d452b78f56371c85e87950f361e5c6a6878f07c63fec3d483a5074e3d6c33a875501d64c7c03b91df256e1e647269271241a44fc79885210a82153483f923703ee47ec3d1862922261c9c6d48c7b0e2e1dbc65f51fb8f52) (ReplayFast.packedGroup 6 0x1e3c5168795209a2dfc49787911ae6100c1fe83f720e21e8c587810b1e86486c6ac8db31c1e44c41d686d1097e188c29f87ae9b2f276c3c9878f0f2248ec9148a2d0f2a1eac82688fd125e19843a591911a36422c90d8d73080641c43d18b0f02163d0a868cdf121a206ec33b80b0a37b1e443c784010f5635f48de908b25bb41dc7a684c5097e32047d48c730d4e4b72868cdf103764342780c795240a01f46f881bb21a143663cb81ef0f321e543d48db70fe21eac106820f236e1e446d5873721b23c0476e87610ec638dc6cb91bb081210043d18d8b0f1e0aac159920500fa40d486851bb8f561e448dd87390e26428477886a70d7e39928ddc3a70f5646ec353873b0cc247226cbc213153e1e5c0f78a6d148e28b447e92291b7e1e646cb892f0f2248ec8188dc51ac61fc43d591b7041a1ea41d283a70f2a3c043b08d89217e26cc4e8932d147a39cc810901b1b6e3b7471b87631cd2430c80e8bcd17ae36748268b7f0f26276c8859005147239ec806912b15b6403c78a922b19da272c8a58a35205640945fe8e25135230ec90c8f3d021648343c78f071a8a3f32915c7ab0e721c4c85086a71cca1af46fc4f15945a39a453690c3203a40348958adb201e276c3c98795125e1e446b9904120e21e3c0858119080626a43d18b0f1e2a4c2c6a5922a9e031e643c8919d1cae42a48d292710a6214a46be8fcb1ae6422a783d07520e207446b992430f3136de1a790bd1b6e1fc43d5873d0eb14a5e94b8f070f2536de85e87a9074a36dc780854113b53f3e3638fce99bf491c6bf8ae30f421e5458787a316fe2b5c9aa8e7d1b963f348864f6b8f462c3c7b54db78cea1d4a780cf0104261e5c0f787a9256a1fc45eb83a5179a2ee46db83a716fe0dc41bc81f503ee083c8db8cdf186a0e9485e87529e2b1e6491c8ced1e2930d654f8a6d148e24bc3c887992476436c9ab88fd0f2e48a48188dc51ac64cac51e8e732042406c73490c3203a1eac82690bd0cc2464433b866f0cd64a7c68d87a115c6383c6a387630e72431c78e90871e4e1e3c387871b186a26a493689b1132626446c489d1038238d409e8d491f4e40140568d2f0f462c3c51c803123d6096c73d8541219242e4806879302ae44ac7838f39248e461a936ca9f14da291c49787910f3248ec86d935711fa1e5c91490311b8a358c9958a3d1ce6408480d8e69218640743378ae3218e1e8433b90bd217e26cc4e89005147239ec806912b15b64cc48668793229628d48158bfd1f4e1e8c587926d25b130d66fa8e5f186a40d2936caf724da095412e808922ce02b266fc213153e1e5c0f78a6d148e1e443d492b5125e1e6491d90db26ae23f491490311b8a358c9958a3d1ce6408480d8e69218640743f88bd7074a2f345dc8db7074e2dfc1bc87ab209a07d40fb820f1a7e337c85f89b313a2401451c8e7b201a44ac56d900f25ca19dc33787a115c63f743d18b0f24da401c71291290f264d9c4d48f889fbb4ad482690bd1fba43e49574fdd9f4e1e3c902879509de3f72957ca6d125e1e443cc923b21b64d5c8188dc51ac64cac51e8e732042406c73490c3203a42fc4d989d1200a28e473d900d22562b6c807924719da272c8a58a35205640945fe8e2513522b5c6a88df5201635f48708f9b1cee486c90292650f294b961d290bd0ea5337e91492b5209a07d40fb81ef217a264c4c89127027607044d485110ea629b486d935711fa40c46e28d63265628f47399021203639a4861901d136227448028a391cf640348958adb201e19dc3378ed5015a1e843c7921b0062373c866914b146a40ac8128bfd1c4a337a780c213153e1e5c0f78a6d148e1e4485e87a9256a39a4861901d0fe22f5c1d28bcd177236dc1d38b7f06f21eac826892f0f3248ec86d935703ea07dc10786970d221a643d18b0f1e0234b42a08d3f0f26276c97286770cde19d43d08ae311fa48a48188dc51ac64cac51e8e732042406c8639367135226c44e89005147239ec936930b217e373c4c8921b03823b52936caf915ee46d412a825d24da459c61a92aea6cf19bc5718e69218640744ed90db26ae19d447e9229206237146b1932b147a39cc810901b218e1e8469f87a3224e37d46aa8033217e30d490d92af136627446af9005229628e451a8e7b20564034812912b26cd4b9685e87a9074a1d4a834c8fd245239c27a1d0db26ae3d0c6e28d63265628f47399021203639a4861901d1b9e26cc4e89005147239ec806912b15b6403c92389a91bbe4c2c8a591eb146a44948158e7120d13c5685f8f149e031eac3308f00a67f156c6bb52b5945a4c1c5154cb3922e45a448a51c18cda470262ccdbf26ae266c4d889cb219a454c85f8c590f314d1e806901314da40ac8a993469bc72b645688aef1bc5385e3c884791c2d4b666e68dbf26ae266c4d889d1265a28f47398ddb147239ec808901b229628d4815901326c64b627e8c07f20a139ae5768aeb25e22b426ffcdd31e2141668769058a66f1e4484f86971c454a5653789db0f261e648a9892f1b7e4d5c80f89cf200a28e473d900d2256266c4d889cb229628d481590251c4a2b5c8268f95147a39cc810901b1f22430c80e8adb201e491c5bf87911dfe354492e8f2517ee1a8476190bf2436359261dc2ab18754806155838aa6834b843d14ec59ae63f2a7aec06f1eb9)) (q (ReplayFast.packedGroup 6 0x39967a990009d47056c7514ebd9d9e3af2780d31f0f224864906878f1afa43648315243874a0e7c6b087aaa34b3ea48d24f979dd641ba65ad057196a4232785cf0b19661e426e4cdbf26ae37247cb8930a64f10fc993879098070d5433b87529b6339ec80c8a47146a3d4c6d8914aa6b33e547c88dc51ac6273c8028a3f1f3240744d889cb229628ec80b90212036431c9488a35204a4064712900d22562b5c9ac8e6b18063ce46f151c9a60e42626a9c66f1e492fde537879922a63e5451e90db26ae407c4e790051472405c810901b11fa3e447cc901d0f2e291c91491251cf640c48069291217e44ac8128bf71aa54bce6bf8e6b0f321e845718dcb1bc63f3488c92f29b031aac6c05271814e02948514d0f8f3641ac6db906e9ac31cf43ac5309a6121e6a948cdc5252235827cbccb320613c6e3118f1aa1cb1e8457190e4a2c34584910502d8f460c6c7644de18f3607e483650e7a1ce37848168f969d47053c7514d679cd635446f1900b21c23e6c86e89c3138205640a58f389a4f349c72b4f938f2e291c91490e11b9e3e4a774c795031645c28bfce031ca936e68058db9247629ba8dfc7910d32496a606cc0d237d432e6968f4399fa340471451cda39a245a7bec72d0cd63df286ccf0923ad4cc61078213153e1fc43d58db711fa1ea41d283a716fe2f345eb8d9d26621e3c10691b70f22436434888171e86432c3cc917f199e1a9c39d86611d5a1c8c85050cb8f5623f45bf93310f1e46dc0f787970f22363433091ad2196334c62d53318f2a481499881ef1b1a1e5a7a1c7910d322c3c3d186911ca21e543d591b709363d0c0f787971dd2359c3c74ee99ae63c242008ee89e87245c51687950f56413449787910f3229b4998878f1e12100471b91d70f26276c76e810b0232395c8d1921b0ac23ed43cb8a4711ca3d0a8d1d1a30f554cc65168795209a24bc3c89205243201f44d48e671be2045c6c6879313b21e5c99881b91321436651687950f520e945e687f117ae36743d583a7209a2dfc47e8db704262a7c10791b7125e1e4486c8d0f0f2e07bc9388f090f1e486403e89a91cce37c408b81b90f2627644c89330a4e31e643ca87ab0f2249c48e48fa92486422c3c78d7d1cce045c2a08792a3931eac353873b0cc24722938c7990f221d8c2418e57211635f49384d0f8f2a1eac3c88d0f0cc248143c78f091e021a8435e8e649e031e4478486610f561cf48db8d331c521c6438b8f01098a1b1c64b908b1afa4a148d68df5227e33fc7769088992f46dc3c891911a021e6494f81ef192e424c8a84f019cca34047604d0f9b1a1eaa92cc6a70d7e4962784c4011e1143663ca87a9074a1fc43d5820f21b2343c6b3d2051b19343e10987f1041e08346db87a9074a0e9c5e68bd71b3a43646878dab0e6a359c3d591b70f221e3c7808e27219e4d447c6873d0f2237d472f8d7d0386117c845909319c646446508da4a6a31eac28483df1faa3e349a88d330d7a418a713c40319c219bc6c650cf9b561cd486787ab0e7a46dc3c88e271afa10dc1e183c11c1e34cc757931b1bea4722713c7ab236e1e448459063098a389c3538e0f1c223ea464b879903de316a780c78f04261fc4107820d1b6e1ea41d283a7179a2f5c6ce90d91a1e36ac39a90cf0f561cf43ca91b70f223c0489f8f1f250a475c82281bd2116418c2628c771c4e384462d4e278f561cf47138d331c521c6438b8edd1a023a9c6d64c7798ee425c63c8c751c0931de63b8c7b1c09424e8498c7d18b53c063c782130fe2083c1068db70f520e941d38bcd17ae367486c8d0f0f2a46dc3c88f01191610048eb8793021649fa645cc8b1912321c642878f0f561cf43ca8c731afa10dc6f88e0f208a06f46998eaf1fea144c8e5905c9e031e3c10987f1041e08346db87a9074a0e9c5e68bd71b3a436468787ab0e7a1e5454f91b70f223c044d48f8d0cc219dc3378cb30f422b8c90b8c81235a3adc7ea8e1ca42f28b44978791242e4d5c80f8f53133626c44e8932d147a39a43ca88fd1ae6100420191d70f26276c7e587a3161e04640839235200a4b8497589cb14723dcc8a59017206228d480a90111ac2407480d9013218e44ac73e8e25204a29bc0ee8a6c9e031e3c3c88f01080238348eb4f018f1e1eac39e8791190235f421b8df51c1e4722640c7ab0f22422c8318c8120ed343e3d58b7f236e343c68a8d131e02365c6c64c819902327c70791c71a65475e6b9840120e131ce7a68c7320ed365e3d5873d0f2a2a7c33b866f240a1e843c78d971be237d405891d7208a303493f8e07012e1174849854d253e14146a3934f2415365e3c7866f148a1e543d5904d0f2235f40418f731b2e35cc200879321a21e6453791532379365e3d587912116418c83b8f4d1902131425f86bd18e63efc69951bd93b61e4c516879511fa24bc3c8907102163bfe7a989a91dfd434633087ab0e7a1e448c88d1b245a422c64e84c5097e1af41fb8d330e2e3d42780cd131a2a1eac39e8795236e1e440de81ef1e0243443cc878f1afa46f43c98f3d0a9a363493f8661232248b484584bf07ee14fc96f50d98f2a1ea41d28bcd0fe22f5c6ce83a716fe23f46db87ab04262a7c106820f236e1e443cb8a4703de48a43cc8a6d247643646a48d151a263c048688d7d237a365c8dd908b25ba418a8ddc9db0f26) (ReplayFast.packedGroup 6 0x198433b931f01d6472c3d491b703de1e642ac91451c8a162c8e292051f6245dc3a5878f1c36025468d83b51b86417a867c9a924ee433c6e68d411a1a342c68388fd1eee2b8c3d0931f0f523b2c1d28ffb1b423ebc91491cb0f560e9c8268bd7179a36745bf8dc701d63e343aa8753148e1cec3968dc9133626c44e8932d1f223bac2a0854913b62a7c8379005236e07bc51f879914da39cc7cc8559228a49cc6769021203a39148e289cb203645dc8a590c7037628ec0db8e7b022e40348ff912b1ffa491c86e8f9b146e40ac8128e251cd62b5c6a88de3201644648138f5f126238dc76e91a4a4ef3ddc3d087a91d960e947fd8faf1b8e447e98f80eb23961eac3d48eeb0a82152483791b703de1e6488f86610cd649dc8bc910921821d2c76e8d1b1d9a156c9a89102a2f34c7c3d4872b263a45e42c592050ab61e3c8e88e19268149de33591cb0f564c7c682870f0ec23cfc7c29276a23f1e6498f91cb0f561ea488f8e4d0ea63abc698872d0ec23e147938e451a4e3024707847b09163b3c82a4f779d961ea41d28faf263e3fec07591cb0f5618ac3378f3b223e393439685411eee440c6988deb246e347c775854923f53dde7658dc71ff63ddc3d483a70cde3ebc98f80eb23961eac775854920de07bc3cc85591c8a30246d28ebca42f1de43aa51cb8f52472c1cf8ecaa0bb1ea4087831720e1472e2a4879a9f13407c9958f91147a3e6480e8dc5136227446d68a39202e408480d90c71cf640347c4912b217e401c83e8e2519da4a448124c05805602ba7d9cfb30f5536ee7ca8f9121b64d5c80f89cf200a28fc7cc901d206237144d889cb229628ec80b90212036431c7db92911b6236ec812900d180a38948958f39244d4c76277931c9feb07bc6994c1583c24bea765d2e701d615243cd4c7398e61d547658779182a4452765cc730ea642f47268ecf0c523b2a60ac3a701e24b9a765c5410f26153429f8eeb0e4e37ac87a8fe31d96390483891150d923fec6b9804d0d561abc3068c150f1d349670786b70bca34926c1c793009a360a639c3a501d64b9a642c793263e01347d18dfa990f054c7914c898d321e5c6c086cd244a3d4470785551b454c363cb84ff26193bb63148fa30e4e3bac6f58eeca43b401490e8ddaa3f71e6c98f8eed20de3dbc8db81ef23f54d769ae91e91a5619dc71382971a7e383c3684c8b8e763cca702cf43234531d63cd81f1073e41b284bc3a71c6136b68028ddb13b64a644e552f395ae4bca8d2d1a50f3145568aa878ea4cb1e6493287949db73b6c9534c779b9634aa6d4c3a5073e36a28b6d16d0f2145863c78699080618a48b04c17982e3aa28b6c69922d947de7e691f6a6373da40b48e369b4b18ac3d48799074a1b2c756847b0eaa1dc43bd8e5699c726cc7a990be9a4b1cc48194c97a5261e8a83fc7ab07423e7a679c6751cb13ede7ca90db26ae40c46e28d63139e401451f8dcf1366272c8a58a3b202e408480d8f911f32407486e8f9b146e4064806912b15b6403c92392911f6e373c86e8f9b21c233cc7a98a469b73359485f90dd1f3643846dc4d75830607f48364c1d8c521a647f490629d073a0c60e8ed29a673bac1104fad9c96412461b8fac98871e6c0c2906ca5974b2c3a94cb1a0c6334c7c3908c9e6b42f479a510f9812427a928d0bd24a13dc62ae8f709fc31dec3d54e999d321ea2713c2991c4d494633b9250a07b1cac3ac4d4f9f5e15243cd50af8f4618a492190af253e353a921ccd1199a42ba7d7c7a90f2e0e941cf87ab1f5e03ac9218f8d263e1e5c7be8e0f0aaa1cf481e86bb0d6a3f84393870f221d490e98f8797073e1eac1d28f7d1c1e15546e38ffb24861cf47b78cb11b1a13b435d878f009a37ea658c7ab0e261c3c3ba877f1962310a7d7cfaf1a66343498f8797074a0e7c3d5873d207a443e3cb873d221e35d497e85b91dd641fa699d31f0f2e0e7c1d287ab0e7a40f48878eaf1a664bf42dc80eb1dd641ba7d7d31f0f2e0e7c1d287ab0e7a40f488785531d5e34cc97e85b901d63bac8374ecda63e18a476687a3063638e295ec6bb1e55472685e91c8a15f1e8c88d8d2d215e1b32887d10f25ae1e5c3cc80eb257939166be80771edd443e8878eeb0a9241aa604cc091edd443e88787990f2e3fec722931f1f5e4af2722cffb1b8e1ea4887931f0f2e1e642a883a5073e1eac7228f7d0e7a40f464b8d250a664d4691b8d76992f1e5c1cf8f8d0f321e5c3d585bd18b61cf43308d1b193242b43b08d749a4b4c7c1d2839f0f561cf481e8d25192e1c9a71ac9911c6a264a867cd071a1a362283ecd031a123622735cad71cd5346670d802b1a313fde7fb907ca3cf0614758510fa21e03ac98f87a90a923bac3cc91e70f560e7c8354dfb89da1e3c3938eeb1bd637ea8f3c7970aa214548f34fe38f2644fc6f58fe320e1443e2a4879a99d300cc674910e9d9b0ae47664e278c561e8279bc4391e6d3c2e6648f0a9b4f1e8c3c782351b4d4b6662c92d8a673380c99c4fcf8d823f3a79bcccb1e6d496635b92589e2f3c5c3c9534ba6961e4a634cc690f254d7e9af8792a2931df48a44d5b9ab61eaa8a2d1450f293f8e7f1931ea12742f4940535d98564d726c7cd8f0f513f9e7f3931e9ddb3f9c98f4f0b999a3c2a64bc3a5073e1eac2de8d8d0d7634ca722c797263e15448f38e450f51))))) (q (q (q (ReplayFast.packedGroup 6 0x15248f392d7074a06143cc9063213e168c6e0932921264162994d2770a92479c96b87991bfe48b4667831b0f4615248f392d7074a061471886292651370693b8ecb0f3215248f392d7213e168c6ff922d20c60e9462191b7030a042c86c878f1b821e8c9808409062e0c44907807d036d483e0859073183e483c67887971e2600a40a14cf1983e483c0de8cf10a1a44ea6e0cedd1d313116765854923ce4b5c1d281850f2a0ca40858c452542436490c878ea54349dc8314dff874a3b746ff92a10cd615248f392d7030a3a643d186291fc537fe7658cc7199639446628dfea54342f49508dc11d261e3a6e0d2a106521e546e085371b41370693b854923ce4b5c84f810d254235cc85e866b20660c941948ccb030a44dc3d18dc10c1234743d082fd005e42340a185a31d7e31843cc8e3f1fc20a548ed52a1a4ee15248f392d720c544de18d8d549d273b2c7848ecb030a3a4c8eb4ceb9d9632641d2873d0a92479c96b87ed1c2238a46808d2d19d638c489b90931d2544de18d91370f453ec631486c899eb152483651db9d5a3b2a7d7d0451f5d3f8e2a48e310d913dde8a58dd913b64a6486e52379d960fdc1fc91650f25334e93b908d20ae43b466950fd87ba43f42375301a6023b2a66cd27719b1318e6508c9918b546fe93b91be990b111c9064f018f2a042c7804e19a4ee418c87690569d071e5c81a8e829a9f0e9c07a8d32a63f3b2c93b86990c523f127f0c7ab03e241fa9a6cf3b0c5619bc85e86cb0eaa4d347f051bf8c5246fa8e5c0f51a654c5e93b8ecb1afa3f3498b908a9f5f15446f851e7a3ce1e6a7fdd277125d3b2e3c89277a4ee15243cd5277a4ee3b2c7fd85410f263ebc8e587ab0f524c7c3148d4f0e5638643c78c8518c5353e98f8d4f246e15647bb8faf01d615043c981851fc641bc8db91db24ee18a48e587ab1d5e33d291bd23723961eac93b931f1eee3ec43c78e191d5e3ebc07585410f2606147f1906f236e476c3148cf59dda1ce467a8754a46f48dc7d8d1db1d9649dc2a086291ff6472c3d5931f190a302291bcd4f24ee3ebc3148ecb19d203ac7fd931f0f1e139491b86770cea3ec495052379d961ea48e587ab24ee3ebc31492370e4e4c7c3c784e5074e3ddc7fd87550e761de4368911b076a147c8895237a63e1e3c2728d4f01d63b2c2a08ffb246e4a827f1c5cf23b5353e2a087930f323ebc7658d4f23b603ac0c281ef0b9e41ba8edcecb1eee15047d791db0f26353c0c28ffb1fc61e847f3911f263e3b2c6a78faf24ee1ea42a087930c5233a40c291db1fce03ac90b92371b061e3c89c83a71ff6472c3d58bff0cee19d469e8d47232e157c6bb4bffa3b63ebc2a08793030a3b2c93b87a90c523f9c90b931f1b061e3c89c83a71ff6472c5ff87aa9fc7485c93b931f1d961ea47bb85411f5e476c6c1878f1c3244e43c98629074e06147fd91cb0f5619bc8cd8755226e184439c8eed1fc6469a5ffc6c9226e18343088bfea42f49dc98f8ecb0f5215047d791db1b061e3c70c91390c5233a40758d4f23960e9c3d58ffb0e4e440c90b84e50cee37d433a8d3d00ee351c8cb855f1aed476e93b87a90a821e4c7d786291d9633a40758d4f074e06148e587ab263e37ac18b83111e261c9c90b8df50cde1e848ed807502861e3c6da8e191a82440a8edcecb0f520e9c6a78faf0a821e4c93b86291bd61c9c90b867501d633a433b8d3d1a8e3fec8e587ab263e44fc086878f2272386488191970a3e476a90bd2771eee472c3d5921722293fbe8428eaea4ef15043d487a324ee3bac7f7913f0f260c6c15c8ecb1ff64c7c740905d1b4238da82ec5411dd61ea476e8fef20ba3b2c7fd85410f26437c7d7505d9f5e15043c980571dd641743d48f650f324c7c3958df30e5a0ae48e590ff2152468c8ce848f1de93a067658d4f1f5e15043d487a324ee3bac7b2879300ae0c6c15c8e81025a3a2c65f836303c607840ed903f01d6037403c8ebb206a404a745c7a90f460ae498f85410f260c6c71b8eeb1fde3b2c7fd8e8aa4ef3bac8e587ab24ee16d43cc8ecb1a9e3ebc2dc8f0d0a821e8c3d48f651d0204b48778c3303c2364c88b8c5518ba027c9a99282986749dc3d190ef01d215043d48fef227e472c3d585b50f321e4c7b281471f5e3a047658d4f0b723c3498f805706360ae47fd8e3723923dc47688c33222d43be76585410f523fbc98f879306360ae47fd90ef1d1638da877cecb1a9e3ebc8e587ab0b6a1e642a08e81025a1ea47b285b91e1a1e4c02b82b921de078c0f08c3901b949de2a087931f5e1e6c0c291b701d641ba7bbcecb0f520e942a4879aa0270d0c0e74c2b95c639a44d490db26ae407c6ee8a3d1f3240744e790051472405c810901b218e309c6159207255a2b648188aef1b8a4a446d88d7f202640948958e2515aa372a7d7cfaf0a921e6a6e3c79703de062c97d4eeda1ea440a7d7cfaf23961eac98f913f09da3bb47d1878f0f4601d40278cc11bf618ac3d04faf8f523b2c1d28faf263e3fec6e391cb0f563ddc3d092770cea3f047ad872d223e03ac9458d771f4215247cb4fa1a63e30248e587ab236e07bc3cc8fa10a4211bc65b904321621d8c6bc4fa1a3961eac3d483e31f421e3c3d1811718e54a2e98f85591dd6152494552779eee1e847658faf1ff603ac93b90cf228a15247cb51458cd6) (q (ReplayFast.packedGroup 6 0x39fe34c8eca9e43100c7654fc5901e3b2a794c4011d95494e2268eca9f7312fc7654d75902e3b2a5fac4c31d95472621c8eca99ab1124765503b886e3b2a60ec43d1d953fa62238eca990b11dc765527988fa3b2a673c4851d954ce62398ecaa2ab11e47654f2f89023b2a77bc49b1d95479e2418eca989711ec7654ee3a4ee3b8a832d27720c93e0e93b9062a0c349dc830519988e23b2a873cdd521cd354e62f87a8a32b46543ca4c5f9d96317c19487951aa646643c7844709da36826a9cecb1aa639442a483a5030a38c434c87a306363e0c76e86910d2e317c1948795064a42f46258c43236e479c96b8ef71e5e1eac63a81f906b21e643cb8d2f22aa15440a7909a9e5f3b2c93b81851896317c19283290f2a15241d28e311aa61a643d1831b23ce4b5c62191b7217a1a5c3488e511f063bdc76e83931e5e014c89b817b1bee1e6499c852b19ce49e49818e229e5f317c19487950f1e13b476587950f1e111c7554ef79d963b7489f810d1e9e1e3c1ac83610f561e6477b8f2f1d59354e765927718be0ca43ca8325217a15241d281851c62479c62592d71aa604346428c751bee1eac8cc86c90cee3fa40bd91551ae630743d14fe9a4ee3b2c2a491e725ae06146428c750f560e947188d5323321b2433b8c4b18be0c946fb810d06521e546f5831b0f463fa48399061207633549108ca10a3a4722642cd53005232145fa8c60990b3b2c62f83290f2a1e646a9810d217a15241d281851c62310c8db91e725ae321421c844d24421eac0fc87970aa235d418d913722aa14ac84d90b11a023ee26bacecb24ee1e6462f83290f2a3214193844d0a920e9462191e725ae0614718843924421eac6ba8d7d1aa60434929802901e6312c60887a31e524c047e24fb99d960ca43ca844d1f723c82794d2771d961e8c6f5837f06ee3d7c8cf90651fe23ca481d84851a8a347473f904717f2004c0068d2b0f5a097c85d4c85a4ee317c19487951aa604349298029217a15240c28c4b23ce4b5c8318d73190a1e8c9808de720e63d7c9af92c31842423489d8d990aa20d1c04c8ea8990b49dc2a491e725ae418c6a98535226d354e7658c5f06521e543c7844724a644fc6d052539d9649dc2a491e725ae317c1948795088e061486c906298bf3b2c93b8549074a06148f392d7192e317c3ca920d2432042c6be878f21b2418a62fcecb18be0c6c1d28549030a38c464b8c4b188646dc8f392d71d324a04929878f021a014c89b817b03b61e6429590a923324644364519980522fd463052539d9649dc74c92930636111c92991991e9e436483151999d9631bc97b8fca98bf0e942a48c9723ce4b5c3d18c5f24ee3b2c90692191afa46643c74c5f9d96317c6a98549074a061471887a30c52325c62591e725ae32143d082fd006619ac33086cd18ba1eac7078dff258a4c04839814318363d7a6ffcecb087237fa642c66f18bd317676592770a92310c8db818518ea07e41c687990f2e419c2a88fa906223d7c85890651e9e053c8394c5f8a920e940c28e310f4618a464b91e725ae1b226a9c549074a061471887a30c52325c8f392d71aa60bf43d0866f0d91467e6b9919f20e5325e64b8eca98973b2c1d28c4b192e3b2c2a483a5030a38c462582f323ce4b5c6a98c5f18ba44ec6be8c850f1d354e1ab8d5323e931762a483a5030a38c41798c43236e479c96b8e01066a0cec62f8c5d0f563d0c6228e270cd645848a34e278d923c943178e2721461e828b0d2771d9644ec33b866f0f4200cc0a19215227e1e8c28d9160988b1b3c92e86cd0cee1e8431790a38066428a7a1d277066a1eac2a483a51c02312c62191b723ce4b5c3508f431c5241846b98c44992f394434c8c96a4a749dc9294c4b98961e3c7658329217a3a42625c3290f2a0bcc6258c47030a37043cc92f91e6a1e5c789913a9e6b154479a52f99d960ca43ca8dc10f3204341798c4b188e352c2a483a5188646dc0c2844d25f2050c7b08f130f2e15447098f211d721d9c8f84dc19d960ca43ca82f30a92479c96b83a5030a31d46e087ab1c32113421c92f91c624884630ce271b0d38662a483a5188607bc3cb818518ea1eac6e08329217a479c96b8e190e7a318270cc18506363862630c7a306521e542a483a5188607bc0c2810d18ea1eac6e090bd23ce4b5c70c90bd1bd615241d28c43236e0bcc0c283530052050c6f6851d18c21d743378e3f1e8a34743179079220541ce7658d73081241ca6e0c549074a310c7288dc10f460c6c66087950652042c93d8f1e99833b2c1d28dc10f46152462181ef236e061463a87ab23ce330465d869724d532ee3488ecaa4d71e5c621831b1f0e394463a926b1e223b740ed9155227e32ec2aa909899771eac6968e0f0e8e38a28aacecb02f641d4029915499833b2c96b81851afa111c226843926061e3c666810d00a638c466087a10c5632ea6e0c6991d9537fe93b9062988b3b2c93b8c451bfe3b742a491e725ae0e940c28dc118ea1eac675909d06360c5c18887a31c763ec497a8c7120e54bd693b8ecb25ae05b46fb92f506ae317c62e8143006a00a474e851d251a1e3c8b085e3059a37a27d8d2d70cee0b2c7d8509d874a4a02675c3a51bfe4a0493b8ecb021a1e3c2a483a5188607bc3cb818518ea1eac8db91e725ae3c24830873d19d6146484e4dc1a4ee) (ReplayFast.packedGroup 6 0x1e546168c2f1eb9393e3a186610ea93b8604990351dc20a4c1598e4e9c3f0acc70f4c0585323012705cfe90f1d34ee9518d3a9ef3367c7af90709dbb3b743d452c98a824b226b7cef71add4b263d492c91ef21e8c705854922024b1c775909723354b1e2ba857b1c163de43d19101258e1e3c74f8793022e15f47c18ea91b3235cc96485491d6642f43d0802b1c5a34747759097208237ac314907b0d923bf43668cf919ae384475287991c5e31d464487aaa2033de473f87a29ef34b247bc87931c161ea48808d4f263e39fc790919b209533ce73f8cf29ef31ea42a4879b22023de4775906c9ef31e6c88087930636382c2be85750af642f41cf83a70f561cac3968f79231e45a484f8ee3208e35cc8c5874b0cde1ad494f87a11e6648dc8b28eaf18ba0ed48418cad1f7e461463e8feea3171e4c18d909f1ca238dc7718d73074e0e7c3d583a5231e37e47c68797231642ac1b1836125f604640838d2f222e4d349b29034a15737e43c9831b0f3242ac8a08eeb1f95462e0d0818b231642948a08798a2d344048b483a50e5a3e343cb839f0f560e9c7058e030eaa4a0c39d877b1f5245ac365879906c618ac9b28dc6a2d342f42bd85750afa382c88083a7073e1eac396918f0e561e4c18d874b0cde19848c887a10f324b848b48e5119ee1ad49438e37253e3ccc1b18c9f1d5e4c343cc818b194a40d40aa90850b22140c72951698f264594970879922d232a41cf87ab074e0c6c7c18fd31e3631fc62e8ecb24963b4485b8363029a055463c9035229a445c69781191e6241c28a6c7930b8e16443d783df1fdf3cc495b907098f332a43d587970b8e3d443d78da31f8e31e47f78f329d9706847759070a31f1e4c18d8edd0eee1dcc71b8e51221e3e0c78d86cf0d9a34046548c7f0cc24a7c316916b193234443cb4f798f361cb41d3839f0f5644043c9831b1c1615f42ba857b217a3de476e8e371ca2443c680918f199e32648b58c5a9ef31e6c1d2872b073e1eac88087930636382c2be85750af642f47bc909f1dc6395c72890471ae638dc7658363229a4bec0858117034204643c78d8d0eaa4a0c3cb8ed3012a49f484183bd0a414bee85281e1036e4a0c6c6808325f545363a5914c9ef33bac3c9879b22020e7c1d383a50e5a46747bc87990316492c3d5831b1c1615ec92a906f0f1e4bdc08581a90232041c69780f31de635cc77b8c5d1f963c6c8bd9173028e1e848b492e11da20dd48d591171e921cf493f871922a23812779ce0b0f1e0e7c396919d0f321eac2be857b217a3e0c7288cf71c6e3b2c1b19199193e455482f8ef3230a1e847a38f4923664a9a97bc793063649543c7839f0e5a46743cc8f792202382c2be857b217a38bc83890d925ee3f4c71b8cf706c63b2c8cc8c9f22aa417c3d5918501063d1c7a492a6a2031e4c18d8e0b0afa42f48db910123da0e7c10690711eae1cb46b992f71dc638dc76e81db233a1e628f6d1010f260c6c705857d1f0e3f4c7759070a20346dc3c9831b1c1615f42ba857b0216045c3c7910103e207bc3cb927f23da3e1c849910f1ef315d43968f78a3db1e5c3d581a9236e0e941078da91efa47b46c68c5b0e7a1e8429f8cd922ee48dc62e845d25bd44063c9831b1c1615f42ba857b217a1e648808edd25024cbc71b839f1ca21eac887872d1896464489851018f3246dc2ba8e5723ce312c7658eeb22013b2e1cf872d234544063c981190636382c2be85751f0e3f4c7e5872b22013c5e3c98d2f020e3c5a83fc7990f5607c483f4c2ba3221d5282dc7a117ae1ea43d18b0f20b643927fdcffb18553e267fd8f889b773fec6dd4db99ff636e47654fb79ff63eda93bd2771961443e93b910e9dff3b2c7fd8efe99c73fec6714c8999123b2a8b6d27722d940fe81f8ecaa5233fec94850d9a1b23b2a784cf091d95475e8eb8ecaa39b4734765517fa2fe3b2a998d277266136de93b8db69a1f49dc6875259a4ee49626d8cffb1b614d667fd935897ef3fec5fb4f939ff63e4a834cffb20d13f3e93b8fcea2d345a47654e17a4ee385a94ad27725294cde93b93369e6f3cdc7654ff1a4ee3fc296ccecb1ff64b629b1cecb1ff64d8a62ccecb1ff63162711d2771c4532966528eca996732cc7654ddf9ff6377a85fcffb217d37167fd8dc4a6af3fec9ab533b9ff64cea9b0cffb26c14c3e9878eca9bcf49dc6f35303a6063b2a97bd2f71d954b0693b92c0a30f3fec8c352c7a4ee4b1a92dd27724b544d693b9134980349dc6004c1398263b2a69acd351d954a169428ecaa45b49dc9165063a4ee418a723ce471d95473e8e78ecaa44b4894765523ba4763b2a737ce6f1d95455e8ab8ecaa2bb49dc8ae516ba2d63b2a897d277225d46768ce8ecaa35b46b47655163a4ee458a8a8d1511d9546468c88ecaa2df49dc8b74e719ff639c26e7cffb1b9d357e7fd8d5e9c673fec7194e779ff639da813cffb204d400e7fd90029d233a447654fd99fb23b2a7d4cfa91d953f4e7e98ecaa58b34d47654ec1a4ee3b02756cead1d953a267448eca9d433a847654eb3a4ee3aca752d2771d493a9e7538eca9ceb49dc73a4e559caa3b2a6ffc3f71d9531761fe8eca9d530ffc7654d9987f63b2a84fd277213d308623a8eca998b3314765508ba4ee422a961c4c51d9542ee2048eca9c07380c7654bf98d2e3b2a823c6911d95))) (q (q (ReplayFast.packedGroup 6 0x1e6c68d87a9074e411c6648cd1073e1eac7078e6d0f4232f46168d4721f61e8c3ca92e11a56481c5718a9f145a3c2c86d9357245223f48188dc51ac6311c4e8932d147a39a41d28d61148e39cc80a901d218a2f345eb8d9d16fe2c3c73191e71b5a1d8c8438a391cf6404480d8ad915de35fc9a3912b15aa2bac5838dd51b7a2e0c6ae902f1b962c047128af723d642a4302929d1c694d1e5168f0b21b64d5c91488fd206237146238d6313a236b451c8e7b0f2a43ec3d192fd0a921e6c1d39047199233441cf87ab1c1e39b43d09165201a4d1c98b8a6ca15315243cd92fd1a361ea41d2839f0f56358452389a90f2a43ec3d183a7208e33246688e0f1cda1e848b28f0b21b64d5c91488fd206237146238a2d217e3ddc51a902b21524d8c98bd30903164c5c4ed4d1b8f5232f485e8f0f1cce1e648f38d7d208e3bac3ca90bd24821e3c86c908aa5db061401990d9015a4b5c9504cbd8a924bf43ca81170f1e3bac65e87ab153e1e6c78590db26ae042c4d4901f023228b47348cc9199a33442a089db265628f497692d717ea41bc98488fd236e1ea43cc8a6d245240c468d8f991b8a311c6ef873d203a27446ed914b148e28e451a8e731cf64d1c6f290211aae44ac712900f21754bb63ca8cc919a24bb497e81170f1e32f43d58e0f0f36411c910925d0e461e847608ff1a1f61e8c6a391e71a021e643d48f331e5607bc9708e01254d32f63cd839f0f5137968238a2d1e16436c9ab90a922a638bc94891e71bc942a63d58cc9199a33443cc8a6d204a40ac523873d0b7a346a717d30925ae3b0285dc79b25da411c3ca8119020e4bf487d8b0f0f46332466883a5073e2f343d58e0f1cda2f5c8724e6d8cde18ac36852eda5fa15243cd83a70f51480e3ca85490f361e64787818b02c6480a644d0d91afa4a8297ed2fd0f2a15243cd904721f61e8c7758d351e1a45ec3cc87a123ce3b048b252fd8a923bac71853178f2a351c6648f2902de4c5c6cd523f8f2a15243cd923f25ae48c43d080f522f543ee3d490fb25fa322483d91430f5607e47758cf4998b1e547aa8d7d00fa45b43c74c89a1f61ea42a48c8925ae48f466283a5179a2f5c6ce4cc5a5fa18a46668cd1198a332487d87a90a924b5c91e87ab1c1e1b447fa92ed0f32346c3a78e6ca1f715243cd4f0d8a9207bc836503f874a0e7c5e68bd71b394bf697e85490f354bf677587a90a92425a736cc89179a2f5c6ce4c878f260c446434c89991239b40f792fd207d39b66448e6d0f363c3481f4e6d8f3232240fc87ab0ec6479c7368ccd19a2331487d908b0c0e1a8484350fb8f3232248f381f90f561d8c7368ccd19a2331487d86070d42421a87dd0fb0f52152454f8a6d191246dc6668cc90f3207e43d5876321764c3c5238f0b21b64d5c99388fd245240c46e28d63188e27449968dad147e39cc810901b23ce395c2b98a2b147239ec806912b248e2c1473490c3203a403c6bf856f0ae235f4717878f215232f47368cd1198a351c7f892a91dae1e4c4ec8e8d0a46149c8948c8f1c4a2b5c77091070f423c0e0158f031e39441e3ac91071e093b866688cc91cc6351c770903716fe3ee47c04ed7a64e35f4717878f191207e43d587a91cda33346688cc51a8e332418d8ed725aa387c9ae4ed79afa3b5c81a8753056608cc33b8fd11b6e4b9a85dcc8903f21eac3b191b70f5215248f38e6d199a33446628cc90f2a462485d8ff121164b5c6be8df11dd6343a85dc79521763c843c9878f1e623662644cc890a921e6a644cc89239632247508d4f199a3344662906519fa4c8a6a7d0bb0f263cc467a4c898f5232242a4907b25ae3bac8374c898a921e6a736c5491dd61ea473687ab0f360e7c0fc906c9cdb15243d48e6d1dd63e22736c7a90a921e6c96b8e6d074e4b9a736c5490f364b5c7368ccd19a233146648d471c1e2fd431486d10cee19bc3d08f1d0f1e38bc3cc81ef1dd641ba717cccd19a233148f390389f131e6c83d8e31228540e67908fe9211539b63d485490f3639b41d38eeb1c6138463c78f210bc213cc7a64e6d8a821e542a4879b153e1e4c5168e6d161a43ec6668cd1198a3c2c86d93571992398c6a38b7f0c5238443d591431c1e4b5c5fa86d111fa19dc9149031207219bc571920519d21e3c4d48eeb261241bc3cc8a6d236e346c3a5873d1f4e3e22708c7a90a921e6c1cf8eeb1bc141ee1d3839f0f56450e6668cd1198a33243149220a52326a49484c47936226cc4d49127217d39b62a089da9c2b1e6c0c28d0ea57343748028a391cf640449a3901b2256491c5828dd525223a1c7cd8e2521c22b5c95c51db8c56476a978c55125e24b4a74ad2531d2a38547368e54989331246238f4f2285347651692c91455309661287a89c5b26c44e84c258a923bac84b4cf799ee3b8a7c4ca471f114bc6964858a9dab35f499380aa9dc33b8414b80f51da9431e73d9019148a28d49148c592295403e80790c725e22b628f2d1e524521e5a952d2a51849366618d92549dcb1b3c3ca86a722fe415c7b7909f0e5a32848984fb3a36e07bc0f88fd70f2e32746f687ab1efa3ecc6985039815640e40564e359326264471a8ee4a4733d4c91c4ea996ea2dcc161904d0f553a7e7608d0123594b1e86c8ee2a20342f49648f3ca47348e43cb4f77a19a3dda7aec2ab1c6d30be2ad8e22985b) (ReplayFast.packedGroup 6 0x7e43cc8797232233ec7e0878f1e1245b492191ac99f71e649878cfb1d49384e3d485410f261eac1ce935f25ae384c3ca8329192e47f49508cab0f463c847e0878e995749449af92d70a821e4c3d487ab073a384c3ca8329192e15243cd8cab0f2e07e48bd87a11bc2480c19b91fd254235cc60f923f213e464436791df25c2464c6ad90b318d63a0a83fd1650f2532ae2a087930f5249442a4879b1aa6384c3ca832926be4b5c3d5839d192e47f495092410f1e427c655919120fd32ae62e8dff0d9e44cc6558cef9dd614fc876927f0f5d397696b917a983f1e543c981071e3e307c85251fd8a821e4c92887a90f560e7470987950652325c2a4879b1aa64d7c96b8d7d23fa37c47339045022e1e3c7e28cd52076496c31487a322f61e849708e5d19de1e5a72ec5410f261ea43d5839d0f2a0ca464b85490f364d7c96b8c2503f20cdc8ef929f1a5a356c72e4cefa5ae325c3ca81170f1e49fc797929f1a5a1b3c3a18cef1dd64772797cec124b63cbc61086230c5a14fc3d74e138a821e4c3d492510f560e749af92d71c2630346be93271fd21e3c609932522f61e8414c802b180a38ac3a8916f1a8e361c366862f0c5240b43d182b300a6089c7d64d87981a1ea43d5839d0a921e6c74a8f9e9c573fa43c7925126be4b5c8bd87a100560a6492991c91afa1ea42a4879b0f560e7472c86cf0d921e8c74a8e2b2122361c8a782f118d6367a992d1c9208e3e1c981929f2649304e60685410f261ea43d5839d0652325c7f4878f022e49449af92d722f61e8484a87a3237e3bac6094c0d9c2615043c987a90a921e6c3d5839d181a0ca464b907f26be4b5c7c192f11dd643b2606ce130f521eac1ce8c0d1ca23e1c788835d24de1e62606ce130f5249442a4879b0f564d7c96b8f83213e31fc606919124de4ce42a886cf0d921d346b792fd198632346884c0d8f5215243d587991dd631d2709c7a90a921e6c3d5839d0f2e07e4775906ca12b3fa48b24d6fa6be4b5c928872d1add361e1a5834d1b0d3f4e7e987a8a22b3ee43579114a6bf1ea42a48eeb1d6149463d483a30a921e6c07a92e6a627427c7598e510f460c6c7204fc18f2a0ca492051dd8f3641b46f091b71ef53986730879a9ee748a47b987969f0b34047954fd38a921e6c1d283291d3149be937879499b71e8c9528cdb1fa63b9a666c661199a331c66787ab23461cec8d0928099171eac6968e0f19154cf68e48e55253e4cf28cec72b0e5a424c8ce8f851cad425e2a490970f3546a68d48eae98bf13a4273878f24821e52621cf291801366e3ca8d7d241a0cc40858d9b0a92061463a839f188607e48db92c518be1e643cb8d7d23ba3f043a9931324a219ac8c887a1006645649af81430a1a42547098d4718194d7e3cb91c30f320bd49af8d73215e41d475190b0a15f1e5c6f5831b215e1464648909499e72fd46794def9cfe39628d0d0bd06521d6a6adc35b1ab646846f752fd8a9207e41cf8eeb20d93b6e3378754a3cf3e8c6fd4c25984a15243cd4c25984a3bac8f34d61a5924b846b08edaa3cf15048f3879903de29bc97e904716fe1ea42a490fb0f4633246688cf520de1eac96b9177197a383c70186cd0f4219dc9478f0b1ae64a82785c8fd1e1648a481887a90a821e4c0f7854920de03cc0738ae30f423c346648cd119ea1eac707903f22a6411c54f90fb0f460c6c4ed90db26ae398c7e5907124c630640a38feb0f1e3ad4019872313524d645158ff11c5d3ad62a0879321f61e8c3d4831b1f96051c83888fd1e1648a4818862f15c61e8490f915313b64bf486d935719a233247318d471d6a088c62990351bee02bc7b181a924e228ac17a89a926b13ad63c98fcb028e18bc3d08e4b1d6a3d8c6274feb9fd61e4a947c79306363fa43c78e0b251e321c7f5d091044e00ac7f58f78a3cf411c3d485410f2643ec3d1831b25fa332466891e71fd21e3c0298f2320e2306408e8cf50f56383c7818e6d0f4133d63d4839f03f233d2781cd4725fa4c9c7f4878f1e064b5c01590fb0f46089c2a0879300a6411c3d48cc9199a3344707917f22ee388c33b82b318cd479e97e91e7208e1ea42a087930a9243ec3d1831b1a8e33246668cd1245a46bc84592d717ea41c4876906b221e0e7c3d5906f1c1e1d8c8db8e6d1f0a1e84395931d180606a497091e8a35f479c8d74e0b9ae6014c7058cf6a66b33246689047266936be6d787aa99ef33dc7c14c6798ce18bc3664c679c92319c8f05177a5ae19bc7014c2d9ca20abc79252fda5fa15043c94cbd8cea2fd47014daf8e721c4c7995343a6861eaa711ccc919a2383c82391e71a8e33347018e231d82497433b86751afa1e3c3d0802b1b5d4d0e2de9342a5fb4bf42a4879b197a1ea41d3839f0f562fd433a8e02997b15243cd8cbd25fa1e5487d87a319a233246a387a9074e0e7c3d590471c1e39b43d0916525c240d46168d7d1f8a366c8bb818b25ae39d43cc4c2d9a8e43ec3d192fd0f521e542a4879b074e411c6648cd1073e1eac7078e6d0f424b8481a8cbd185a38f48b292ed1a364b5c10a9309a1b24a8268dccbd25fa1ea46168d4721f61e8c3ca85490f360e9c8238cc919a20e7c3d58e0f1cda1e849708d2b074a2f345eb8d9d16fe23f454f8a2d1cc63c2c68d879914de4c248a98f0f031607bc7fd837124923da268dd2fd0a92)) (q (ReplayFast.packedGroup 6 0x1e6435d8d8f0f2e07bc7cf4d8fa6be1cf43ac903d2592424c6c78fbd1e5549769af92d71afa494c8e48fe9267a383c3c78c2501ea497436786cd0f2e450c3d086770c5e1cf43ac87a3005642449888e0b044e453c8538e4918da315c6cf4f95a6be1ea41cf87ab209a34747ca4c479b8a311a7cad35f1dce083c07980e7042a19843968cb321b64d5c33a88fd0cee1ea41d38b7f1cd229bc4ed87990f26454c7ca8a3d1f32407457187a1184a48a494f90311b8a311c6b189d1243a272c51c914b202e36c451a9021201a406c895900f248e35fc6f68c872436384c7cd90e3204a38947358ad71b9635446f1900b2232438452391f920ea3d3c9258361037e38e485a8c3122b1321e3c98f23190e05346da913b1e2608b47774deda6be3b9c73489db0f26454c7ca8a3d1f324074807903101ce436c9ab8ae30f4226a49488fb7204a486c7128ded244d36469af8ee71cd2276c3c991531f2a28f47cc901d1ce6408480d900f21b64d5c73289cf200a28e473d900d2256491c6bf87a1005619d433b87a9074e2dfc3d5904d15ae372c76f4deda6be1e4c10a80f31e4647e60a391f89a6f4d7c079804b030e34da7a5d35f236e07bc7eb8f4b1bda40f47574ee78a922a7a9afc5490f35384e73b92451f6d3a464d492d8a4a31e6453791532691476e7d48eb2a4431eac61286a10ec64d0c3cb531fa60e4c7c64b87a320c645ec84a87a09e03061496290bd2592325c7804ead9d5a4a7c335904724413b0e76191daa5b735d43684f37999e3cda808d011203538b680f932b147a39cc80b8a4714723d4c802899b1c59424684892daa3ef0d8c8fb503397f240ca61fc66b17f21ca461f4d539aa615043c94d538f5215243cd83a51aa639fc64b87a3217a0ca492880531d221e3a928c7a924a2384c2a4879b074a354c64b83290f2a0c9c1a9935f25ae3b9c3178d91260647243308eac9b231ea49288e130a921e6c1d28d53192e0ca485e87951b224d7c1a88353064e3b9c3178e511cfe1e8c18d8f11064a411c96b8c070eba1b2c3bc8dfb0f520ca47554c078f460c6c337929f0f4234fc3f98c07188231b46958e910f1e00ac7d28f4124293b9e3ca8e511cfe1e8c18d8f11192e42f48238ee720a6310495287970e7a4b349928c93253e1e842aa8ec91fca4262952d035254a1e5418d92d71d221e3c11387a10cde18ac8ed8d19236247241f58d91015e005c7759070a4031e8c90082ab25c5396628785070f5d354e3d492511c2615243cd83a51aa639643d1935f23fa4b5c6558797184a473c3ca92a11e5235cc72e87a124624b84784832923be442c72082ab1a563f246978eeb1fa5354e6558797184a4944709935f25ae47f48e784ed1aa61d44921858a9aa71ea470985490f3647f46558797074a354c3cc8f311e19354e3d492510a921e6c9af92d70d9218a43d1831b0c5e1b3c3538d5309da1e5c61291cf20c648b47728ccb1a861cb48e092d11a4a391c3d083bf19b614847b89231055649d48ea9035220947f66558797184a1ea49288e1326be4b5c3c791fd1f8239548e49253231947f63c787a91f821e3c65587970f52494470985490f360e949af92d723fa42f43a8872d0d9e1b2489886b10c5e18a469f87a30636014c9498e991c3e30b415587a1206a34ac72d822705163f2419e90a706ae420463682471a5e15047d251fda3fa479c928935f25ae1e8c2a0908d22f641fc3d051fd8f1e479c3d187a924a2384c2a4879b19564d7c96b8f7124861b3c36486a723fa1e642a090630ab64cdc9168c8d18fe45ec9688c830f42103c83f90d5263a369a8fec6c900a60c6c3cb81ef22f61d743d08e011f563b4c15582b32069490e3cb8c2526be4b5c94f8ca1213d479e6558797184a4944709935f25ae18a4364929f23ce328484f51e79f0635cc8f34caba6be4b5c9288cab0cd6198492187a323fa384c31486cd0d42395470785550ea24b4c6b991e6a5a7494465591fd1c264d7c96b92430f4618a436686610d4239547c151e7a3ce162a921d251195619bc3d086750cd6198433b91fd0f52384c9af92d70636490c3c780530056089c9698d7d2392395460290492442351c6058fab1c960acc8f952d3a4a232ac33787a124861e3c113802b00a645943d48e13063619ac3a8867723fa4d7c96b8d911f4a4b4c910855523ce4262969c7a91cb615243cd83a50c5e18a484890a706a20bc46978c6d20cd490e9af92d724a2384c3d485490f360e94655866b0ea247f439e8fe909da490c96990990f321554910929f1dd63e7c3918c7522e9490e3d492511c2615243cd83a506361cf46a9935f25ae0ca467792430d9932ae8fe8e130e7a32ac964875c995732ac8fe8e1324a24d7c96b84ed1dc932ae3d492511c2615243cd935f25ae1b2431487a3063647f4317873d074a1e3c0298cab22f64b343d090bd2622396c113802b18c2429c1788c6d1a5e3e9462f8ee499574b243ae51fd8f52494470985490f363f043c78e590f460c6c3ca83290e7a354c1d2935f25ae33bc36692439f3e1c8c8db92810f193f4e7e58c6f1fa533be78d86af0d42473c9508dff18ba33ba72cc7a924a2384c9af92d70c521b343508fc10f1e473c79092a09c271ea49af92d724a21eac1ce85410f2615243cd8e131bd60c6c3d186291cfe396479886cd1dfa19ac8368c75236e) (ReplayFast.packedGroup 6 0x49743d592fd0f2e07e43d4839f20d94bf62a4935f25fa1ea492e87ab073e393c3d18e7f0c523bac83681f10f324bc47188e951a6a1b32727c54926be393c97e87a924ba1eac1cf831b1dd64c3c3a990bd0e5a424c74d8ff520d94c3e2a4935f0f520c6c1cf866b0cde1e8483691b703e21e64987855125e2424c84a908ea5fb1ea497e87a306363bac6bd52fda6be18a473f87a924ba1eac97e87971c9e0e7c8ad875324ce1cb48be8eeb25ae3f8a8add35f0c5239fc3d4925d0f564bf43cb8e4f09c20e7c335915b25ae03d43668d170e4e43d47cf4d178a924d7c8ad92d725fa1e5c1cf8d1723e2348c7988f9f18ea3fd268bc7970a16345c8e18fc7217a15dc989515b8a924d7c775915aa2fb15249af839f25fa1e5c8be91f11a463cc47ba8e611fe945f69af84e10e4e3dd487ac51521ea1d048be525d8a924d7c3d4925d074e0e7c6e4925309c213bc7d18e4d0cee19d433787a11f561e8c3148eed1bf63bac39c8d73237e1af485091b720dd3eae276878f00561ea418d8053044e37ec7d58e4b055602b461b8ede9c9b494c276878f09ce13bc270913f0f52393477687a30636014c77590709ddb18a47765253a4a63fcc3aa8d8d0ea61cec3cb872d25923094696933f0a924d7c7f98d8d0f2e37243cc81ef1dd641ba7f9d35f0a923fcc9298dc91cde1cf43a587970b16156c3cc81ef1dd641ba737d35f0a923fcc9298dc90eb24b247378d770ab61e640f78eeb20dd39be3308cd11cde1e5a7f9c66b24a6372492e929f1c1e30943cb873d0eb240f42a0935f1dce1ea41cf8ff3236e48845378c25148a347473490c3203a1e648a9866b0cc232cc86d93570f2e39946ee8a3d1ce6408480d900f259242f439e8f53208e19bc3d0867511fa0e9c5bf903f209a276c6a3878f1ad23ccc76e8d0119fe1d7c57c8fbb1a62352c7b792cf0b1a40e48458df711ca1e8c5878f0918923a427ddcfbb0f2d35a66b487969fe730943cb873d1fe64ba26a3c54926be30943cb8d470cde1e8433a86610cd619dc3d4839f005649440c28e5f1dbe41bc04b91b726423dea928d35f1dce1ea41cf922114de309452287990cd6198465990db26ae1e5c4ed8f531336351c337903f135226c49288e251b21494e9af8dc90f5249741d3925323923fa499e8e0f0f1e309482387971cda36343d0867700563b526e4d35f0f5249741cf83a725ae08546e487551db619dc3d08f9523924cf4756907b24421e8c3cc8541251d3e569af8ee71b921d5433a80f301ce23f433087590e5a32cc76d8ae30f42347481e925d041e085496b87a9074e2dfc81f904d1f2a37ac188831b062e0dcc2a687a3246a150429f8e7f20f618a46c0912f23b6276c3669225253e4794393910324461ebc8d4879914de1dfc7d1871b0e26157c6b583bb210a055485a8d3b24f245b4830878f1b7641cc08689a89f2b4d7c6e4875925921cb476d8755207a497410a92d70f520e7c1d3921f1aee3e5494f8e0f184a411c3cb909f1f7a3e127cad35f0cc24b5c3968c2f217a1ea481f85550a823e543cb521fa1da35ec8df87a29b934d7c92e82150e721cf43cb8c25267a372490f87271db24c642c592c91edd4c666f584e11af64c6276cd35f0e764b5c3d4925d074e487c7568ccb19661cf43cb8c251b923bc43938deb267a1ce4700820f042a40fc76c8d950abe156c65090f50f321e8c6bd8f711e761e8484f8e511b42415c71b83631ac13dc677387a91ee2492c3cc89db0e7a1e5c70092d716fe413485e8d1d0e961b247719121014202647288d731c7241c41b1813f206a26a4828823117ed487e9af873d0f2e309499e873b1c02497410792d70f5218bc31586290f421e8c18d921f1ca22fe43608ec90ea61e3c85e92c91c723a246178ed90f3202641b18bfaa43f4d7c10a87a30f520c6c6bd873d0f2e309499e92d7074e487c6b1875325923b9290fc58b25921d2c7724d7ba27e13b42738d7a9ac71e5c612929f25ae328484f4dc9a6be1cf43cb8c25267a497410782150f520e9c81f872326be3b9c3bc8fa30e7a1e5c612873b1c024b5c5bf904d0f523ab436586cd199619d4337874b1ca239fc65991e511fa1e84571858b0f462c3c8188dc901ce03cc7b8855f0ab63b646ca831b1b8a311c9258eaf0a821e64537808f1ac6274490e8d4913b6454c90f932b147e44949518f131e723dfc7c88f99242226a4137901d1d92431490d9360a4bb4d7c3d4925d1bd60c6c3d18eeb1cfe18a43938fdf25ae3df43cb8c25267a3acc78687989d6718a473f8eb3232230ac3bc86d29efb15249af92d70e4e1c4c911873d1c9e3df481e8e0901ea41b47d992611feb46dc9874fdf8a923bac835525da4ba3f7c7fa87970e7a393c3ac8f7d212648f47a58f74a47b1e642de930e9feb15249af87a9184a3fd491e87991a664a048db8f37233a39e27efd35f0f5242f498387531fbe1e5c6128ff5267a499494f525d8f524b5c92e90bd260e1d4c9658fdf0f2e309499e931d24ee32d48b78da11ae63abc3608dfaa4bb4d7c64b92d70f5249747c18d8f0eaa36343a98e010e761cb496493111c8648b461e82cf0f3237bc7728fd70f4643c41598c149b1f4d7c96b8c9724ba3e0c6b9909f23221e6407a8d8f1d5a1b34650914321223f5c7cf50918eb24b246fd8d76a2871de47d1875925923dba6c7d35f2322)))) (q (q (q (ReplayFast.packedGroup 6 0x37fc35783e308de4adc77591d69def4c5462191dca0ef345468990769887406c6798e511c6e3b745fc878f1c2240a491087ab0cea2fd460e8c4318ba37fc77b83e31f1a11bc87e928322ba44743cb87e31a5a114496091891f6a4b1c76952c18b821dec3d786230d95310e70887ab17ea1e3c600873b22b944d69108bf5183a406c67987931e5244d462192c117f2333c71b8edd1e5d47765fa93150f1e307480d8cf323ba1e4c6f38dfd2269477633a8bf5262a1e3c80d8541192e0f8c8ee8f9d0f4638c47ec500d99ae1e5298ad3150a821e4a98accd7203649026fecdfd0f454a6e08b929a9a73402c77cce251df132be33a9088a57339a47168ff9203e27448028a391cf64044807930b2571477660e91dca6934d2471252b9a57240249559182a03742f47ce52c19ca24b028eecf2120c540864d4930aa23b199c39d925c99e715043c9831b0f4633cc775909698f74b2433a90889f3b19d48445209946a40ac710505ba1c2402a803d0231c4a401a9afc67524b9384e7c78f6c9dcf3b9c7094f898a923e22717c5491c5d38562a48e149b0b36149af52b99dce4ae26cdcd9b26bd3f5e7eb935e9c9f393c82d506d8a9241b289bd13726bd36e67738db89b5336a49af4fb79dce3eda77fcee71dfd4cc6998935e9b6f36dc9af4d679dce359a9accee726b1439672790e49bc315246f04f9f9f3e4d7a94acee7252943a62a490e8a5b33b9c96c4e259dce38925fecee717f936767278d9ca6173b9c98552bb8a924aea8c3cee7230d4ac62a492b09a6b34d49af4d559aaa4d7a6fccdf926bd46de8db935e9f1f393c7c7500b9dce402a7e1c5491f8532e67cf935ea6af07f49af501d83e24d7a865c18726bd46660c0935e99c303cc9af4da381ce4d7a67bc21526bd46fe07a935e99b307d49af52c783de4d7a669c20d26bd3c36107935e9df707fc9af4c7583f24d7a837c54920dd38461cf935ea0d7152483550e7830a4d7a814c3a726bd378e79c8ee715aa2bac5688ae7160639a486190c5135238b47cd8dd721c2491c6f1900b160e40a48734d4b8e8649727afcf5f0636352c28f87a31c223bb2690cd210a821e4a631cc630f5534869af8d21030a425a690c54926be15043c98d21030a31d43d58efb0f2a42f48ec87971e1a0de46128e1525ae42243308e5519a53bee2a4935f1a4215043c98e1525ae061463a87ab217a422433586611df647643cb4efba6be042c983818503de3c3477d8ee906e235f43c7916b258d34869af85490a821e4c6908cd7030a31d43d58f01a6be15243cb873d0f2a042c8ca920d1afa06148ec925d22ba19ac33792411e021e3c99890d920de4b5c66c91bf19ee368c670929f0a2e146c64a4d218a821e4c66b8d209f1b3e349af4fb99f7246647714c6398c6432a8aec67524b9484e6638ccf0c56484a6a9cd530eb149766a987549877354c3ad50899aa61d4a7e2cfc521113aa67548c3aa33f3c848cf50fd983a43f28b5cc2522d549069208794a07b354c81e4ce98c5233a2758ceb124b9470666a91c0987f335461f4e17a076385a8aad15522b94056773901520393e667738f9920393fe67738ff92039430e77390c3203936fe6df9356a1b7436c9ab50119dce40426ebcee71bad37467738dd0a2bf3b9c8af4ec3a17a335c7334eb18a923ac299ad3351d85335e2a08d5324ba1e4a710cee71c413cbe3d58ead0e46322a9add2410f2947666a991d8a58b4d7c77592c4a2e7264c72c89909c63152489f8f311c62354c85e8c9702164b24920878f0a4245cc9ad92a1235a30943cb85091e5d4d6e9af8549259242f4920878f1e421e8c6ff8fc51ae6042c4d48d53227e3cc47188c9722e64d6c66b8cb321b64d5c80f867511fa1d2c29f85410a9a45ec57187a10a4241b48db8d1d0f522f5c65c8e9919c248249708f9d0f3229b47b98c7b232240c488e8dc5136227446d68a3920421ebc96f86231bc21b343cb869f1a5a158464d91dca0434d7c2a48e4f1dce042c4d48d1d227e15044ed8cb321b64d5c7168e69203e4cac51e9015203a408480d900f0a4241b48db8e3116fe04640838caf1c5234e46f08393262a1e5c7b68bb91cf63d4c7c7900d18b244ac8a591d3189932be2a486af195e1a8c3d590eb23b94d6e2a4935f021644fc2a08f311c6242f464b917b0f42354c8b9852120da41ac08c92c924821e3c3aa86cf22661b246f78e011fae4d6c31787230f4635cc7e2923717722ecc3d48e9918220c6c822858f1f9637c43cb8c6f0132305a608d35f0a92393c7738a6d021626a468e913f0a82276c3cc923b21b64d5c7169021203639a480f932b147a405480e900f161e1e8c29f854d0f421484798906b01e641b460891b71c622dfc08c8107259242f492087a917ae32e474c8ce125de0c6c97092011f3a23f47e592ad18f6308c63787af1d4e447469786af0d661a8c85687ab1eda37cc0ac8de11f1e1ca47b18797148a40246968f5325b234fc9088d2b1c7a0244840535b8f3230043c74fd98f2645946a98753217a4a1464b92a10f523bac86c52ef8f26354c92e8795063642f497792410f1e325c5fa86751fb20f8c9ad86cf0d9244cc950846f0f4218b491b8caf256e44b497352b7a56e14fc7ac4e4f9aa62f329aacea926a947de3ca837123ed4bf62a48e152419482618d92091d314976775854926be) (ReplayFast.packedGroup 6 0x408e9238d21135241345bf900321c2408c7128ad71aa236e42a089daa247062c8a987ab237e40a447e92291b7e3094836904d0f5234844d4901f1bba273c7789123023248e462c8ddb147e4b6c94f8d2d191639648388f8d0e763abc51c8a47234247fc80b92991cf63e2c6b29011010642fc80791cd1d1e400c51a90e321c237448118e251c2e2f5c6ce4e1795ae491c69089a916fe35442a089db1b714b6e8918119020e44fc3d591bf20524b6c3d4854d11fa41345bf8ccf19662f5c6ce8e170e4e4af477585410a7e38ca70bd02911fa34840c58ef10f1e40ec2a6904d16fe1c5c38c8eaf076a3bac2a0906f25ae385c7198fd50aca49fc8c2915108b2420a719c18b1de21e3c6128ccf20de4b5c83587a306362c3c8a992291b7e34844d4901f139e48e462c8ddb2436373c7478a3b200628dc80c89db1c66374470b8ce11bba28fc7c89017202a4044807903b204e4c147dc81471d89448e3d5818b0f523bc461292592436448c5eb8d9ca4b34a7c69690710e76468478f51238f564b6c3d4818b256635f4778878f199e448c31487a306361c8c92c51238f1e3cc4393910320de436489183b525ae3ee482f8e1723094b6e0c587a925b63bc603e811725654b6e8df8c2525b6333c65987a917ae36746f5878f2076486c39092590a9a3bc292cd1530f5646fc81488fd245236fc69089a9203e37744e78d65188e487451f8f911966373c8668e8f1476405c80a904d16fe18ac31487a10f462c3c97092bd148e39ec92c8f331c023f5c953916b055646d47e78e59202248b6807930b0a82276a92cccb3209a1adc35d86bf24b248b472c89db26114af683692bd1f1931de69f902b1ba24d5471290251d0e29bc5168d1d25fd4d569238d7f15ae4d5463b4ef1a2a61eac8df902911fa48a46df8d211352407c6ee89cf1aca311c90e8a3f1f22373c8668e8f1476405c80a90dd199e062c612904d16fe3bc4775853f13b641bc7cd92d7146e41ac80c87a3161e4044807925f24d2487c8768a2d18024c22934d1bf184a333c3d5902920de4b5c8358e17207634840c5915311fa41345bf9269204e0cbc08c90d91e3e3b8c9648ca10b15409e9148dbf1a4226a480f8ddd139e3594623921d147e3e446e790cd1d1e28ec80b901521ba276c7cd8a37203240448078a47205637449238d7f0f46062c91c9027204638947358ad726aa3dac5838f811e2e4b848f152698f5649fc9348f2aa60b291c9829027200d497e3d591bf20de338481d904d16fe3ee43578d7321b23cac793925f1f96046452385c3028e4c148158a6f1c414b6e3d5929f1c1e322c38f92db1d5941b63d487ab237e40a4836831b1dd632e43d18d351cfe466c6f78f890f4219dc3308c890f1e01f408b802b25663b0c05791d91fb541b6775906c9813156c6045071a592422272ccd1d211132166df89b1188e266c81889931322245c48a8c851cb13f5e7008fd706c64a9a7e1d04d201e337a94cce6921863fe494c8a6ea0db46fc69a906d0f2e3f0c19781190a82325c94290710f1e35cc98f935aa0db1eac8df906d236e34d439e91d9217a4b247c39093248248647148cef0f1d3f0e8df902920da46dc69a8c251f861e6466692f11e4a1e8c73f8def20d619dc335878f1d4a45c2792d2f120da46dc6668c251a6a45948358b0f17ae46fc69a8c250f5640a483691b71f861e6466692f122ca15046cc8f2514da276c47e92291b7e48ec8188dc5248a4cac7c88c4713a236b451f8f9919b2325c94092850216041c4d48ddf229628ec80b8dd7201e4d6439c873d148e39ec8af8e411a5a30fc6769239217e43747cd8a372056409471290e49c8334d4612916520d63f0c7208798a6b31eac8df91651a6a30948358fc30f3241b48db8e291e7e33bc9ac8e4199963a945168e40a6b31c8c7564cd99a6a30943d5906d236e3334978916520d615046cc8f25217a4c1c95a91d91c82336494f8c3aa0d739fc6444cd98f561ce485e91d9256a4c1c61291bf205241b48db8fc30f3233349789165235a15046cc8f2515c6276c47e9229247640c45368dbf19b241ac6708da31a6a41345bf8e411a5a2fe461f92a119da35cc6c289a926b23672720cfc314da1e642a089db0f5646fc81488fd245236fc91d90311b8a49149958f91188e27446d68a3f1f3228e480b8dd7201e291c73d915f209a486c6e78d9d19be39047124f93948e23f47c94f25a37e34d43378f251fda325a7c9d0e11f263e6c94b8e3520d14bc68df8d350f4219bc7928f8725e13906812902b146a3ddc8a589a9224e357a8b8c07d22e14bc63d0866f211145c68b8802b037602ba814d00d0f5146fe8df87a920524b9a7f4c4ed1fd24bc261ed067187a390294cd23b21b6405c7168a3d13b64a646b85063a5ae418a644cf21235a4a82984ca6f1f6d416e7cd905aa50b4a149845219821648647338c890f1d416e82d8d50a48b407c92292bea01b19d48068caf0f3249747eb8f9ea01b403465787991b524d7c33a92831fda31ec3cb8fd71f16062c04e8ed2a01b335c3ca4caf995e335c3ca4caf8a8232bc66b900d0f4219e480d879326b61e3c88887a325de1e4c80687a10cf22fd480d8cd726b640a43158c430d91384e5dc8d9d20120e4c709500da01a19d45fa93150f1e307467991dd1c2240a43d591351dee4a8489986cf18ba)) (q (ReplayFast.packedGroup 6 0x4044807917318b24b6494a914b236a48ec51a9031205642fc6e88e87248e38946bf8ad71b96337c7e68f54a4734b5c775906ea3431e3c663906b25ae3bac83752419cb239a4838902911fa48a46df904d16fe01f477492411eaa1e6453691a1247248d491d854121861ce48008ddd2062276c4e78a3d188e42fc8028e73139628e46eb914b1cf6403c51a915f20562b6c5fe89a9257644dc96b8def0f45340e891866b0e524222891c7ab237e41b4891879914da340c85e8d1d25924a146a487a91a2a344c5eb8d9d1c1e483496b8f3120dd35364d48f76a41b4d6c90d8ccf0f1e1504612906b0f460c6c7bb89a921ce48346a692189eef40a491488fd2476373c2a089db1b7e40c46e2924526563e4462389d11b5a28fc7cc8a39202e375c807904d16fe3edc7bb9297146a38d480c906922be3e6c92390e3204a389456b8cdf1aa219bc8058f8d1f2548363c7910b21ce042c95d920d21b231940528c951e260f9c8f781429c1f309494f8d2d0e764972942d12314da1e642a089db0f5646fc81488fd245236fc91d90311b8a49149958f91188e27446d68a3f1f32340c68e8a39202e375c80792c9217a4d6c612904d16fe4a146968e0f191643dc6d78eaf148e33b48ff8e7b22be491c69c8bd71b394a163d487ab237e40a468192c9217a4d6c3c7903b2436448c3cc8c4b14da15044ed88fd245236fc91d90311b8a49149958f91188e27446d68a3f1f32347451c90171bae403c885906d209a2dfc94292ff17ae36ac6ce873721ae466c74289cb1b623edc773914b22be26a47cd8a35248e438c69c9025148e38947c6866f1c9d3a162a087ab138627046768f2d0a5e36bc74286b72205466e6258ec0a5ff4b5c775906ea50b45b496b8eeb20dd340e8918799184a1eac8c08ccf1a064a1472a90710ab6354c97f866f0b161ce43d084e122ca3bb43d152858f321eac8ec87a917ae36746258ccf145a4814775906f25ae1ea418d8a6d0f3215044ed87ab237e40a447e92291b7e48ec8188dc5248a4cac62389d11b5a28fc8ec8a471ce6375c51c8e7b22be491c7c88f99201e2f5c6ce904d16fe49543c7921b1a7248d419792849a7336fc8188c4713963b9c8a58f9b146a438c87090251a714a163d487ab246a33b408c87391b5e4a1435a8c3aa40b41b461287a3240a4b5c835919b0f1e0de492052059dd641ba8cdd1bf0f4639fc5868a6d0f3215044ed87ab205223f49148dbf247640c46e2924526563e4462389d11b5a28fc7cc8a471ce6375c8078a2d147239ec8af92471afe30948268b7f20d637bc8cd8cc50f1e3bac90287a115c648d48208f231b4633848c38043223243cc79c4d03a2461e643d591bf184a46046818ef10f4639fc31487030e4e3bac83792d70d9a1de46a94ef1945a1ea42a0831b1de234fa681cd031a0a333c72a91f1181230bc2c54ef19f4e3bac92a878e9a7f29b43d591d9148e1e648df902911fa48a46df923b206237149228c4713a236b451c8e7b22be1ea418d8d490a82276c9958f91147e3e647398dd7201e41b45eb8d9d1a7e41345bf8b0f1de206346f8921b00fa35546cc80532482377c8cc90cb19ee0dec8a58a35205640947128331227a48ba6f8ca6d0f3215044ed87ab237e40a447e92291b7e48ec8188dc5248a4cac62389d11b5a28fc8ec8a471ce6375c51c8e7b22be491c6a48f911f32403c5eb8d9d209a2dfc6e78df113523edc7c98f77252e402c51a8e3520564d8c77c4df18f321ea418d8541199e4aec89b8d8525ae1e3c6b98c009de3291c3cc92291b7e48ec8188dc5248a311c4e88dad147239ec536854113b64cac7c88a3f1f3239cc6eb900f1de2486c6e78df120424c2c4d4810b1c2a449c9598da319c202646af8e5322963d9c904530ba452373c5238dbf2062311c7db930b255647aa810ca4722163cf48f590209be30cc40418df0a2471eac8df818b22461ea4778878f17ae367478f91d91f4e1e8c18d903d145a3e2a81ed30720e240f433793651fad3e2e8a9902911fa48a46df8d211352407c6ee8a3d1f2247645238e73202a062c7788c252302486c3c78fa7161e1e8c4e78d49209a2dfc7c58331239a40c4623921d147239ec8089259221a47ac6e7922ca3034a7c696873b187547ae8da91eb230149668a9902911fa48a46df8d211352407c6ee8a3d1f2239cc80a89cf066247348188c47243a28e473d9011201e272c0c58ef1184a41345bf81a724b2486c6e78e8f146a40ac6e8922d204647ac71a4f8ba3b2291c0c58ef10f1e3e9c3d1831b1a9230947c58083239a3f5c61d929f2436492a7ebce011fae3d749534f1fa0da1eac8df91230f522f5c6ce9153205223f49148dbf1a4226a480f8ddd1f22273c0c58ef10f1e3524612904d16fe42f468e92c91f1628f42a68083239a40c4623921d139628e480b90151e3e373c9258e8f148e28d47a98f8d2032400c337901121c6403c6e892f3268646447dfc6bd0d6a3b02979d24714de409471292f29e3f1eac8df80831e3e3bc43c7906d1b66356490d83ad07664a7c6968c8b23463efc6a291150b863f348fb87a305564c6a925d153205223f49148dbf1a4226a480f8ddd147a3e444e79031188e487451c9017202a39ec808900f1396062c778878f1b9e3a3c51a902b1ba2408c71a831106c2054c9258e3703da39446738eeb1c5d) (ReplayFast.packedGroup 6 0x1e5c8ec90bd25924d6c3c7873d24ba198491085bd253e46b464e85610a12141462d8c9b08b235ac9a18f3f0d561af435a925722aa46148b14d6b8f2e1eac2de8c9d0a0a1424285878f0ec235ac83b854d1bfe4b7a612d06d0f5646fc81488fd209a2dfc61292291b7e332c6db92c70f3229b491d85412062276c6e28c47248a27449958dad1f2228fc7cc8eb11a3a4b243d48a3926b62f5c80b878f1b3a375c807903b1dba1d846e991df1352334c6d88fb72522457c90d9025248e4a7c7128f8d15ae291c6a8900b21c23e6c86e90bf20fa36246988d490d4e484c7e186290da1334e3d492c919a6270c2d2933119ca1ca48459235023243628efcdb71dba374c96387990ec229b42a089db245236fc91d90311b8a49149958f91188e27446d68a3f1f32347451c90171bae403c964935b0f1e477c8858cd31e1a042c6b692fd2202436404181bb037a397c5238e7b22be34e44e185a5211534e6923878f1b7e40c46238c25209a272c69c914b23fe28d47af902b1c6e40947128ea91a5635146fc8d30a077332c9638a6d0f3215044ed87ab237e40a447e92291b7e48ec8188dc5248a4cac7c88c4713a236b451f8f991d62347451c90171bae403c83687a917ae36746db92c926b61e3c8ef91b7184a41345bf903b253e468c7c68d430e52291c73d915f248e3cb44e58d39229647fc6d98d59146a3abc86083b31e4e342435586af1dda2c3c5fe902b1c42042c57c91951a52426a5feca6d188e1e646e2924513a236b49958a3f1472405c6eb8e7b22be2b6c7c88f99201e41345bf89a9252240947128bfd26aa42fc99a92c322e53cb64e189c10a5e3cb4860503b8f5640a48368ccb1b6e3ac4964935b0f1e1ea496387991e1a40ec7c681bd03864d0c86986771e7a1aac35786bd0d6a1c6492b904f24fe458a81dc7ab237e40a48368ccb1b6e3ac4964935b0f1e40ec90d92c714da1e642a089db11fa48a46df923b20623714922932b1f22311c4e88dad147e3e6468e8a39202e375c80787a917ae367466991b7209a2dfc5238e7b22be491c69c89c313824a5c29785312182352468a8d131c6a357c8a58a35205640947128ad71aa2402c7c989a90216436428f8f4c9d63332c9638a6d0f3215044ed87ab237e40a447e92291b7e48ec8188dc5248a4cac7c88c4713a236b451f8f9920da334c6db8f0d236e30948268b7f0f5247647588a4717ae28b49ad91df1ce6367451c878f1bae39ec807915f248e3c8461d8c4b243634e44e189c10a5e14c48608d491f4e3ddc4d491891e7930ee3d5904d253e468c61d8d4317f2335461f91c120661ce42ef8ced26924d52790d02911fa48a46df923b2062311c6e2924513a236b42a089db265628fc7398dd7145a28e473d915f248e3e447cc900f26b61e3c612904d16fe3b743b08dd31e424a7c8c08c3b198e30fc39c8d3119da34e2790c541145a1e3c625921b2076422c6b990d91e423c246c281191a99332e66592071aea1b048444d75a37e481c6ba8ccb1a061eac66790cd0d95333e3d591bf205223f49148dbf240e2fe46128ccb2302333c65990311b8a491462389d11a063b743d4906d1ba64ad4734837906624c1c73f87a31ca233748ec8a4717ae36748268b7f0cde3bac2a089db24aa4cac802921b147a28e473990151cf640448078dcf135234845368ef122be48d49238d38a40f340c76e8c25240e41c4330866b1caa45ac84f92d71dd641ba903c7ab1996476483691bf1a063b743d48bd71b3a309451692071a5a45ec78d87a1239e18a46f7924d1dfa19ac381906b22d61e3c8b28ee92409473e197837b06f20cc47348a47205223f49148dbf184a41345bf87a3161e45948e792a11ae63ca46ff8c5d13b636144d4901f190a38b44e88ff9200a28e473d9011201e466486c8c69020e067c71a91eb25b146663d18d37233233dc8d5913d0346069c88b8e5326963b1c8524d2da5ae3bac8374d31a3fe486c6988c3f1a59481e516935b23be481c96b8eeb20dd481e3c78e6923b2291c8148edd0f5223f49148dbf184a2dfc8bd8f1b239e1e8457192a11ae63c247948dff18ba3c8471b89db1b0a1e8c4d482b3055632147168d2b1ff2351490390c51b9e19ac36790cd8ee230ea6e7cdbf1c5a407c4e89005147239ec808878f209a4604659921b1b9e43349a28c76999741b43d591bf1a063b743d48bd71b3a309485e92c926b6477c3c78ccb2342374c8e792a11e123c8471b87a305660aac6958d4522d63b026e9ce511cfe374c71b51a1a5ae3bac8374ccba59242f48ef935b1dba1ea46128ccb1a862fe43358ce523423e343d18a47063638dc1558d2b20024b5c775906ea00340a43d487a306364b2485e935b0f1e347473491df11fa48a46df904d16fe3ab499a8f1b0d9e4a8431687a115c61abc6b98f291bfe481c4ed8d8522e626a4800929526763214716923b229627447fc9031146a401486290bf205628e47438e7b1c4a40446e893549a07340c5eb8d9c9a07340c3d591bf22461ea4836866b1f1a291c5fc92410f1e335491c90e702164aec86c9062a4731eac8df8c25224641b43d4866b1f1a291c681924123422c3c3d1878f19aa3964734907117f2350c665902911fa48a46df904d16fe26a480f92391d5a4cd478d86cf254218b43578f291bfe276c6428e2d13a23fe48028a391cf6))) (q (q (ReplayFast.packedGroup 5 0x33846b38eeb1eaa4d5c5dc900917662ec48c18e970642041c9558ec325664a2486e8fa70f1e45940218b0d1bc5325e91087a91c22325a970d2210f5238449708c97a5ae4b9a970d0970f523fb433787a125c21e8c31492211c2215043c98331192e020c6148c27197240743cc91910cd6198463a8797236e1b3467d929b1cce1e3c89f906b22da33e47e24feda44232e463a8797203a1e6484b87a91c223fb4844925d0e8641c46a180831f523ebc84987a31bde4b5c9735093a44240748db85410f261ea4708831b2126395a838d0970a821e4c83887a9201a488465c8c750f2e3fb49ad878f24ba1d047088c971cb2291480e8a6d0f32276c5bf88fd22a61e8c863831b187e4b146768c3d20ce45ec956839116e63bfc61250c7a44232e480e8a6d0a821e4c3d4900d13b623f463a87971ea626a46e687992476436c4cd89b113a2401484b8e591472431c8af8a451ee631648a58a35205640947128ad726664cac51f8e731bae491c8388fed26b63e44861900f16fe38443d1923306363c646078db320ce39c482d8c24a2a7425c91087a91c224b146f75233a44232e43d48fed1c221e8c9198e99184b48841c78bb117ae384a919d221197240745368c75148a425c72c854113b61e5c7a9879313521ea480688fd1ee631648a58a352056409471287992476373499590db133626c44e89005147e39cc6eb8a39218e457c7f68e11192e3e44861900f16fe48cc8bd92d725cd32e63d492211c2232e26a5c6611a95425e3d48eeb212d488691085410f2548869108799184a454c7df4c258f5630943cb91d925921cf492e866b20da40a4998906f237e1eac76e87a9184a1e5c8ec90bd1ba64b249ad878f0e7a497433586611e363b0474f8d0118c64a7c2e491549f7f1eac612879723b24b248df873d24ba19ac8369029266242f49ad878f1f7e171c68e86a11e661c5c92b90471e021ea2823d04719a249fc8378ead1d8218b48ab506fa5ae3bac8374d1d984a29143d5879723b2347473491bf0e7a497433586611966436c7328ddd147a39cc7fc922114de375c80789cf0f323d4c4cd866f0f4240a485e92c926b641b447e904d16fe479494f90312436338c6af8e77243a376451c8a351cf640ac8af9025248e38946bf8ad7235a39fc3d48bd70f46374c6ce92e11b9647da8d6d1bf184a1e5c3d5873d24ba198481491d9217a4b249ad878f235a4a7c7df85c90cd641b4998925b1e661c5c8aa92d71dd641ba8aac79722aa3b049508c9919423174688525b8cd619843cb873d0d561aec35e925b22aa3b0462e8f511f8d3efe33586610f561e5c39e8c631f7e38a2910c7ab184a) (ReplayFast.packedGroup 4 0x2ee484b8b7f0f52403447e92211c2226a465c8efb203a31d49ab879914da1e5c522923b1ea6436c6e6899b265626c47c889d12186401451f8e731bae403c7f6866f0cd61e8457192e11ee64ccc8188c59217e452c51d8e7b22be325c3d18b0f22ca34dc7f48a2d146a40ac8128e2517ae491c5d88fff071e3db474c8f8f065e313495c92ab15f22bdc86e825d1bc5491e9108cb9203a1e647f690970cde1e843d4900d0a821e4c64b87a322ca2f5c5718c750f2e3fa45168a6d148a276c7a989a911fa19ac9708f7318b2452c51a902b204a38945bf923b206242fc77d93331b9a4cac86d899b136227448028a3f1ce6375c51d8e7b22be491c69b8f912186403c56b8d67177238448048e131f1e3a647b690bd23b1325e9108cb9203a1e647f691910f52384464b8d7d00fa1e3c8b692d725cd325e84b86291cfe3fb43358661244232e463a8797236e325c366854d19c22f5c7c78f6d0e7a1a8478d92252292451c8978f5099c3425c7f6866f15c6198465c91b7244240743358c9718ea1e5c73f86290d9a33ec51687a114da29142a089db1ea61e4c4d487a9201a23f49708f7318b2452c51a902b204a38945bf8799247640c485f8efb2666373499590db133626c44e89005147e39cc6eb8a3b1cf6457c9238ad71f22430c8078e1125ce)) (q (ReplayFast.packedGroup 2 0x1ea4708900d21ce37843cb8d4b1a421e6487491b72562042c84b8e7f1bde18a4674866b23221b3467d8cc5243242f41988d531b363144700916d20c21e3c980807d1bd60ddc8cf8ff70e4d44de2a0879324421ea4708900d21ce37843cb8d4b1a421e64958831b226e36143c78d73180140362a089db0f26) (ReplayFast.packedGroup 1 0x66b879524421ea470890970a821e4c80690e7256243a46f091b70f2e44dc3d18e7f1bde18a46a5866b0d9a1cf43508519228d352e2a087932442))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x11202010200000000110202000000000000010000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11202010200000000110202000000000000010000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x11202010200000000110202000000000000010000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 169, 177, 184, 188, 225, 232, 241, 249, 252, 256] 0x11202010200000000110202000000000000010000000000001100000002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ false
    have hv : Q7.OrbitH7.ext p d 88 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 116 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)

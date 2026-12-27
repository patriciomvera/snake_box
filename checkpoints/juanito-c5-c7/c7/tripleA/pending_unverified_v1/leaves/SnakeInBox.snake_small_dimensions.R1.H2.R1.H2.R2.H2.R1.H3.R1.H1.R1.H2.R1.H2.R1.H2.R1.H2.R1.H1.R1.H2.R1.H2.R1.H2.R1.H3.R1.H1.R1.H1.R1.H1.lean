import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1b23244c859)) (.fork (leaf 0xfa1b43582d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1722dc4c897)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1181f5)) (.fork (leaf 0x113189) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12581a)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x13783e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xc357f2fc)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf3)) (.fork (leaf 0x13225c4a889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12b8a6)) (leaf 0x1d2324638c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1c236468861)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xb8569236)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x340580a012223044010) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe3dc024e)) (leaf 0x1822fc5c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1e23bc7586f)) (.fork (leaf 0x14a23444885) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1921a424809) (leaf 0xd159b244)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x14226410819)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x152874))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf85e93d0)) (leaf 0x1e234464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(inc h 9 4 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fe3846f89f)) (.fork (leaf 0xf21dc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb2d5e2ba)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x15a27446885) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdedb624c)) (leaf 0x1822fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021fc3c841) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xca58d240)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb21240c809)) (.fork (leaf 0x13e2744d893) (leaf 0x14d86a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x10117b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xbd5732e4)) (leaf 0x3a0580a914c29044028))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x13a25442815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe95cb252)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1e23bc768d1)) (.fork (leaf 0x15222443885) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xd5da4246)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfcdf225c)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1de1fc37867) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23b4688cd)) (leaf 0x1c629c528a3))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x19626c4788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc6d8630a)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1b22e44c895) (leaf 0x14b866))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231862088))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10f617268))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xbad6e238)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xe6dc6250)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23bc5786f)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12964b494))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x123896)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1021fc2083f)) (.fork (leaf 0x1422744a81d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xfadee25c)) (leaf 0x1b634c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 6 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 3 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x116a2b)) (.fork (leaf 0x10a177) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb55632c4)) (leaf 0x15a2a452825))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x12622c42883) (leaf 0x13a844))) (.fork (.fork (leaf 0xd212423845) (leaf 0xcdd94242)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x19e23c2780f)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc216428821) (leaf 0x12d82a)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d239c718a7)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xc057923a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x5d03a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xecdd2254)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x15222442809) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd85a9248)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13225444885)) (.fork (leaf 0x14227c4e899) (leaf 0x63e))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xffdf825e)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 1 4 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 8 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 4 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1be36c698cb)) (.fork (leaf 0xda1942682d) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1822fc5c8b7)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x19623c4688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdb5af35c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d2394648a9)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc4581300)) (leaf 0x10d1ab))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1422644a889) (leaf 0x14a864))) (.fork (.fork (leaf 0x10215d) (leaf 0xf0dda256)) (leaf 0x3a06c0d019231844048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x400708de1b834050060)) (.fork (leaf 0xfe1f43d83b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xb9d6c2d6)) (leaf 0x16e2a453827))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1a62cc4a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xc216424819) (leaf 0xe55c3250)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23bc7386f)) (.fork (leaf 0x3105209411822042804) (leaf 0x128649276))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xd259d338)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1c628c31823)) (.fork (leaf 0x1422744d81d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xf95eb3d4)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 12 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 2 6 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 15 2 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb3d60234)) (leaf 0x15229451885))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x110a1f)) (.fork (leaf 0x15a2344280d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdfdb824c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1021f430841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0x121812)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xda1341680d)) (.fork (leaf 0x13a26c4988b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xf55e3258)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea394718c5)) (.fork (leaf 0x1fa2043e87b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x18210418821) (leaf 0xbe57523a)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x4e01c)) (.fork (leaf 0x13e2644b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xeb5cf252)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x15224444885) (leaf 0x12d653278))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x124898)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ce38c33863)) (.fork (leaf 0x1be27c4d88f) (leaf 0x2b9))) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xfddf425e)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 1 1 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 4 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 22 2 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfe1e43b867) (leaf 0x107607262))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb0d5a2b2)) (leaf 0x1c62ac538a3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15a2744688b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xdd5b3364)) (leaf 0x1822fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021fc3e879) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x120810)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x5a09406805)) (.fork (leaf 0x1722844c819) (leaf 0x14c868))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x12c828)) (leaf 0x3943a86d0ce19832c6108a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d639c71863)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10613f) (leaf 0xbbd702de)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13a2644a885) (leaf 0x14585a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe7dc838e)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1131ef)) (.fork (leaf 0x14e23c43883) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd4da2246)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf21a42c849)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xfbdf025c)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c237c688a1)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11b806)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x12223c46889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xe1dbc24e)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14621441803) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd214424845) (leaf 0x122814)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x150870))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xf75e73cc)) (leaf 0x1e2384688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11e88c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x64048)) (.fork (leaf 0x16e25c49817) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xee5d5254)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x10e1f5)) (.fork (leaf 0x15226444809) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd95ab248)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x15a29446885)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x101dfc260)) (leaf 0x1b235464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 14 2 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1141d9)) (.fork (leaf 0xfa1b43284d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c236450899)) (leaf 0x1c23045089d))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623c4688b) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdadae24a)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1dc3783f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xc3d802fe)) (leaf 0x3543a85d0ae1582ac4502a))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7f07e)) (.fork (leaf 0x1b22644b889) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf05d9256)) (leaf 0x1a232462849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xfe1f43d86b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb8d6a2d2)) (leaf 0x16e2a453887))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1a626c4a893) (leaf 0x143856))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x128820)) (leaf 0x1822fc50841)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1e23bc738cf)) (.fork (leaf 0x18a29446885) (leaf 0x13b846))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xd1d9c336)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1422741081d)) (.fork (leaf 0x1422744d895) (leaf 0x153876))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf8dea3d2)) (leaf 0x1e238468851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 2 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 5 5 (by decide))⟩,(low h 85 [86, 87, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 2 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1c237c4f85f)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11a804)) (leaf 0x2c8550a614828c41022))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x10ea1b)) (.fork (leaf 0x13a2344280d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xdf5b724c)) (leaf 0x1fe3045f89f)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021f43c861) (leaf 0x139842))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xcb58f240)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x11e22c0780b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x104a07) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x11d80a)) (leaf 0x2e0580a914c29044028))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x115195) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xea5cd252)) (leaf 0x1ca35462885)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1e23b4748d1)) (.fork (leaf 0x19226444887) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xd65a5246)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1021e430859)) (.fork (leaf 0x17e2844f88f) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12f82e)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 10 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1c237c6d85f)) (.fork (leaf 0x10716f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x119882)) (leaf 0x1c62cc528a3))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x13a23445885) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xdcdb2362)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc7d8830e)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x9211404805)) (.fork (leaf 0x14226444819) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xf25dd256)) (leaf 0x19a32c4584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x110619268))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xbb56f2dc)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x13225449885) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe75c738c)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x12e23c44887) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xda19426845)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xfb5ef25c)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 3 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1021e43b859) (leaf 0x133836))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb65652c8)) (leaf 0x1ca2b452885))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3d47687d)) (.fork (leaf 0x11318d) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12781e)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14624c42883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd214424847) (leaf 0xced96242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x420740c815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1c220430859) (leaf 0xf6de625a)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de39c718a7)) (.fork (leaf 0x1021fc3785f) (leaf 0x13683c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc157b2f4)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x43)) (.fork (leaf 0x16e25c49887) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xed5d3254)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1922a448889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd8daa248)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x19231444885)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1308b0)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 1 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 52] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1be36c6989b)) (.fork (leaf 0x1da1f43682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c2364688c9)) (leaf 0x1c230450899))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x10d1f7)) (.fork (leaf 0x15623c45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23a464869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc5d84306)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xf15db256)) (leaf 0x3a0680c918c31044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x11c808)) (leaf 0x15229c43827))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1a626c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0xf216424819) (leaf 0xe5dc4386)) (leaf 0x400608be1782c050040)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3105209411021441004) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd2d9e33a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x15a2ac1682b)) (.fork (leaf 0x13a26c4681d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12e8ac)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 6 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 15 3 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x106a0b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb45612c0)) (leaf 0x15a2a452885))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1161fb)) (.fork (leaf 0x15a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe05b924c)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x12621c42883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x107147) (leaf 0xccd92242)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13e23c0f80f)) (.fork (leaf 0x13a26c4981b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xf5de4258)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18220420821) (leaf 0xbf57723a)) (leaf 0x15a2ac5182b))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x5a034)) (.fork (leaf 0x16e27c4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x12a8a4)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19226444885) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd7da8248)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1021fc3c877)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2bd))) (.fork (.fork (leaf 0x105169) (leaf 0xfedf625e)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 1 2 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 8 2 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfe1e43b837) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xb1d5c2b6)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x15a24446885) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12689c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1021fc3e841) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc958b240)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x6a0940a805)) (.fork (leaf 0x1b22e44c819) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x10415f) (leaf 0xf3de0258)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1d638c51863)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13583a))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xbc5712e0)) (leaf 0x3a05c0b015229044028))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1aa2644a885) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1298a2)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1161ef)) (.fork (leaf 0x18e25c47887) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd55a3246)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xc21742884d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xfc5f125c)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 7 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 76 [92, 108, 12] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 3 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 21 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1c237c50861)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10c611420))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb7567236)) (leaf 0x15229c51887))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1a22444788d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xe2dbe24e)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x12a22442883) (leaf 0x126645274))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd0599244)) (leaf 0x16e2cc49833))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x16e25c1b817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x151872))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf7de83ce)) (leaf 0x1e2384688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xc257d23c)) (leaf 0x1762ac5188b))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x78070)) (.fork (leaf 0x16e25c43817) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xeedd63aa)) (leaf 0x38c3986b0ce18e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1141f5)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd9dac248)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1722a44c889)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x102dfe260)) (leaf 0x1c236464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 2 1 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 2 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 5 2 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3b03e06c8d61a83204c058)) (.fork (leaf 0xda1ac2682d) (leaf 0x131832))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1822e450899)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12589a)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1d239c648a9)) (.fork (leaf 0xfe1dc3785f) (leaf 0x1378be))) (.fork (.fork (leaf 0xca12422805) (leaf 0xc3d8023c)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x7c078)) (.fork (leaf 0x1422644b819) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xefdd8256)) (leaf 0x1a232463849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c234450861)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xb85692d0)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1a625c4a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb215424819) (leaf 0xe45c124e)) (leaf 0x1822fc5c841)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x14a25446885) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xd1d9c244)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x11719b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd219431825) (leaf 0xf8dea25a)) (leaf 0x1e238468891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 5 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 2 (by decide))⟩,(up h 100 [99, 104, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 2 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fe3846f85f)) (.fork (leaf 0xf21dc33837) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb355f2bc)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x19a27446885) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xdedb636a)) (leaf 0x1fe3045f8af)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021fc30841) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x10c15f) (leaf 0xf45e13c0)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1d2394718a5)) (.fork (leaf 0x102a03) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbdd742e6)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe9dcc252)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1e23bc748d1)) (.fork (leaf 0x15226444887) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xd5da4346)) (leaf 0x3703e0600b916c2d04c038))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1b634c2d853)) (.fork (leaf 0x14227c4d88f) (leaf 0x2b3))) (.fork (.fork (leaf 0xd219424829) (leaf 0xfcdf23e2)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 3 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 10 6 (by decide))⟩,(low h 92 [91, 90, 96, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fe3846f8db)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x106605408))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x119802)) (leaf 0x1c62ac528a3))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1962ac4788b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x103145) (leaf 0xc758730c)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x10a20c02803)) (.fork (leaf 0x1722644a819) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xf1ddc3b6)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbb56f238)) (leaf 0x1d22a4538a5))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xe75c7250)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x11e22443883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xd3da0246)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xa213424845)) (.fork (leaf 0x1422744681d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xfadee3da)) (leaf 0x1ea3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 18 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 3 2 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 10 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 21 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x10c177) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb5d642c6)) (leaf 0x1ca2a452885))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x10f18d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xe0dba372)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1fa3c47686d)) (.fork (leaf 0x14622c42883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xce595242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a624c29813)) (.fork (leaf 0x13a26c4581b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x12d8aa)) (leaf 0x1e2384688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c718c7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xc0d7a2f2)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x60040)) (.fork (leaf 0x16e2644b817) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xecdd23a2)) (leaf 0x1ae32463887)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x15226448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd85a9350)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x15229444885)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1005f925e)) (leaf 0x1b235c64899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 1 5 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 17 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 11 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0x105603404))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc5f8b7)) (leaf 0x1c22844c891))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x13623c45883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa213424811) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca13422805) (leaf 0xc4d82302)) (leaf 0x1131ab))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1b22844c895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xf0dda3b2)) (leaf 0x3a06c0c918c31044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xba56d2d8)) (leaf 0x1ce2a453887))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1a626c4b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xe5dc4250)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x3105209411821441004) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xd2d9e244)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x15229c14827)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12e82c)) (leaf 0x1aa34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 18 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 2 7 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 9 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x105177) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb4561234)) (leaf 0x15a29451885))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1141fb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021e430841) (leaf 0x12263d272))) (.fork (.fork (leaf 0x101147) (leaf 0x121892)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x12223c0880f)) (.fork (leaf 0x1762744d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xf55e33c4)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ea394718a5)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x114621440))) (.fork (.fork (leaf 0x18220420831) (leaf 0xbed7623a)) (leaf 0x15a2ac5188b))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x5602c)) (.fork (leaf 0x16e2644b893) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12a824)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x15226444885) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd75a7248)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d638c35863)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2bb))) (.fork (.fork (leaf 0x102169) (leaf 0xfe5f525e)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 19 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 4 2 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 11 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1e43b857) (leaf 0x10760740c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb155b2b4)) (leaf 0x1c62cc538a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a24446885) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12681c)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021fc3e861) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xae12423807) (leaf 0x120890)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x9a11406805)) (.fork (leaf 0x1b226444819) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xf35df258)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ce38c51863)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbc571238)) (leaf 0x1d22a444829))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1aa2744c895) (leaf 0x1458da))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x129822)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x114a27)) (.fork (leaf 0x14e25c47887) (leaf 0x13c848))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd4da2342)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x19a32c2684b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xfbdf03de)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 19 2 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 3 4 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 10 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c237c68861)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11b886)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1422444788d) (leaf 0x142854))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe25bd24e)) (leaf 0x37c3f8600bf1742b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x11a22442883) (leaf 0x125e44486))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122894)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x13225c0c817)) (.fork (leaf 0x17626c4988b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xf7de825a)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc1d7c23c)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x6604c)) (.fork (leaf 0x16e27c4b817) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee5d53a8)) (leaf 0x1ae31c43847)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x10f1f5)) (.fork (leaf 0x1922a444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd95ab354)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x19a31446885)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1025fd260)) (leaf 0x1c236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 5 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 11 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1151d9)) (.fork (leaf 0xfa1b43282d) (leaf 0x104e02262))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1722dc548a7)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15623c4688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdb5af24a)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xc458123c)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x13225c44819) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xf05d93b0)) (leaf 0x3a06c0d019231044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x400708de1b034050060)) (.fork (leaf 0xfe1f43d85b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb956b2d4)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1a625449883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1288a0)) (leaf 0x1822e450841)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1e23bc738af)) (.fork (leaf 0x18a2944a885) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xd259d244)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x10218420821)) (.fork (leaf 0x1422744d88d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf95eb25a)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 5 6 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 18 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 2 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 9 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1ee1e43b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x11a884)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x10f1fb)) (.fork (leaf 0x19a2b446885) (leaf 0x140850))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xdf5b736c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021f43c841) (leaf 0x12163b272))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0xcbd90240)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xba1340e80d)) (.fork (leaf 0x13e2744d81b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xf4de23c2)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1da394718a5)) (.fork (leaf 0x10817b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x11d88a)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x42004)) (.fork (leaf 0x117195) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xeadce252)) (leaf 0x3883906a0cc19031461044)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1922a444887) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xba13425845) (leaf 0xd65a5348)) (leaf 0x1171b9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ca38c32863)) (.fork (leaf 0x17e27c4d88f) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d21e434849) (leaf 0x12f8ae)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(inc h 7 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(prev h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 1 (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 16 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x108a0f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xb0559232)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1fa3ec758db)) (.fork (leaf 0x15a23445885) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdd5b324a)) (leaf 0x1fe3045f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11e635468))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xc8589310)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x11221404805)) (.fork (leaf 0x1b22e450899) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xf25dd3b8)) (leaf 0x1b632c4584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca38c51863)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xbbd70238)) (leaf 0x1d22e4548a5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x13a25449885) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe7dc8250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1101ef)) (.fork (leaf 0x14e23c44887) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd45a1340)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x19231c24847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef3dc)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 0 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 76 [80, 92, 108] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 18 7 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 3 3 (by decide))⟩,(up h 84 [82, 92, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1c237c6c861)) (.fork (leaf 0xf21dc34859) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb6d662ca)) (leaf 0x15a29442825))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x11e22c4380f) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12789e)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1e23b45686d)) (.fork (leaf 0x12621441803) (leaf 0x125643274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcf597242)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1322540c815)) (.fork (leaf 0x1762744d81b) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xf75e725a)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x11e80c)) (leaf 0x1d62b45582b))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xc3)) (.fork (leaf 0x12e24c43817) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xeddd4254)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1922a44c889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd8daa352)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x13a25446885)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1015fb260)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 1 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 75 [73, 67, 11] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 11 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x1f636c6989b)) (.fork (leaf 0x1de1fc3786b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4688c9)) (leaf 0x1c230450891))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x15626c4788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdc5b124a)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1e23a454869)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x138840))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xc6585308)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x13225444819) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xf15db3b4)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x400708de1b836068060)) (.fork (leaf 0xfa1ec3583b) (leaf 0x134838))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x11c888)) (leaf 0x1ce2a453827))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1a62cc4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xe65c5250)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3105208c11021441004) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x123816)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1422744a88d) (leaf 0x15587a))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xfa5ed25c)) (leaf 0x1ae34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 6 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1101df)) (.fork (leaf 0x108177) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb4d622c2)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x3183305609c1202344500c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x14621c42883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb212423845) (leaf 0xcd593242)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x15e23c1780f)) (.fork (leaf 0x1762744d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xf5de43c6)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1fa2043e85d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xbfd7823a)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x5b036)) (.fork (leaf 0x16e2644b887) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xec5d1254)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1922a444885) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd7da834e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bf))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xff5f725e)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 1 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(low h 70 [69, 72, 78, 86, 102, 6] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 19 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 4 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 17 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 11 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x108609264))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb255d2b8)) (leaf 0x1c62cc558a3))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a2744888d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xba15429815) (leaf 0xde5b524c)) (leaf 0x1fe3045f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1021fc3c861) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xce12423807) (leaf 0xc9d8c240)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x11e21c07807)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x10815f) (leaf 0xf3de03be)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1da3a4728e3)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbcd722e2)) (leaf 0x3a05c0b015229844028))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1aa2744a885) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe8dca252)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e23bc768e9)) (.fork (leaf 0x3185309611021c41006) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xd55a3344)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1aa34c2a853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x158900))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfc5f13e0)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 19 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 10 5 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0x1c2364688a1)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb7d68236)) (leaf 0x15229c51827))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1a224447889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe35bf24e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x14a23442883) (leaf 0x126645488))) (.fork (.fork (leaf 0x1921a428849) (leaf 0xd0d9a244)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xc216410819)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xf85e925a)) (leaf 0x1e234464891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xc2d7e23c)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x73)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b826)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1161f5)) (.fork (leaf 0x110189) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xd9dac356)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d232454889)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1035ff260)) (leaf 0x1c23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 14 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(inc h 9 3 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 11 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e9e7d18fa715253eb67cf8fac9f473e7c7d18a809f3f3e7c7d08a6c9f3f3e7c7d48f9b14ae29645268a4f147e28ac5128997144d3eb67d68fa31f4e3eac7ce8dfd163237ec57c8b1716062c045408a9315462acc5648ae315862b1455c8abb15622a845488a7f14ee29e407885cb12d137ee7d58f9f1f423e8c7d38dfd1f3a3a746fd8fa5158e295c5708a6d15f62a0456e8a9315862a8c5594fab9f563e7455a4fab9f5637f45524fab9f4e3eac54a4fa79f463e9c5424fa39f463e845374fa39f3e3e8c52e4f9f9f523e7c5204fa994723dcc51d4fa59f4a2ba27d6cfad1f3a37f47d58fa71f423e8c57e8aff15d23a745708dfb158e2ad45528a95150a29bc52d8fa5949a268c5274dfb95d22ae44db8aba9d3b2ba456789bb15a13eb67d68fa71f563e746fe8fa11f3e2b945738acf15a23a745378a85152a2a9455a8ac715922ae45598aa315262a045368dfb1482295c0558a4c9bf728e46fd8a3a9d3b3e8c7cf8a5b14ba293c5208e9d14753eb67d68f9d1bfa3eac7d38fa11f463e7c7cd8acb159a2ae455a8aa5152a2a0c5428a7714de296c52e8a4d1486004c5128a2a9f4f3e847d38a709f4329947ba8a669f5b3e747d68ab69f3b2aa47bf8aaa9f5b37f47d68aa69bfb2a647bb8a9a9f5b3eac7d68a969f573eac7d38a87151229dc5388a651bfa299a7d6cfad1f562a2a7d6cfad1f3a29d27d6cfad1f42298a7d6cfad1f4a292a7d6cfad1f5228da7d6cdef1bda288a7d5cf9d1f4e29ca7cecfa11f3a29827d0cfa51f4229227d2cfa91f4a28d27d4cded1bd628827d3cf9d1f46297a7cecfa11f3a291a7d0cfa51f4228ca7d2cdeb1bd2287a7d1cf9d1f3e29127cecfa11f3a28c27d0cde91bce28727cfcf9d1f3628ba7cecde71bca286a7cdcde51bc628627cccdbf12fe36f27c7cf8f195d3e5e7c78cac9f2b3e3c6554f939f1e32a27c8cca71f1f25d46524f8d801227ac0054f8b801227a40054f898012279c0054f87800a278c0034f85800a27840034f83800a277c0034f81801227240054f7f800a26cc0034f7d800226c40014f7b800226bc0014f79800226b40014f77800226ac0014f75800226940014f738002267c0014f71930225dc4c84f6f92fe25d44c74f6d92ee26044c64f6b92ea25fc4c54f69913a002a7b3c89b00153d9644c800a9ec7225c0054f61912a002a7afc89300153d76448800a9eb721ec0054f5990f2002a7abc87700153d5643a800a9ea721cc0054f5190e2002a7a7c86f00153d36436800a9e9721ac0054f4990d2002a7a3c86700153d16432800a9e87218c0054f4190c2002a79fc85f00153cf6005885d00113cee005885b00113ce6005885900113cde005885700113cd6005885500113cce005885300113cc640780069e5f20340034f2d9016001a795c809000d3ca63f680069e4f1fac0034f258fd2001a791c7e7000d3c863f280069e3f1f8c0034f1d8fc2001a78dc7df000d3c663ed80069e2f1f640034f158fae001a789c7d5000d3c463e980069e1f001c3e880049e1b001c3e780049e17001c3e680049e13001c3e580049e0f001c3e480049e0b001c3e380049e071ebc0014f018f5a000a77fc7ab00053bf63d480029df71abc0014ef98d5a000a77bc6ab00053bd635480029de71a9c0014ef18d4a000a777c62300153bb6310800a9dd7187c0054ee98c3a002a773c61b00153b9630c800a9dc7185c0054ee18c2a002a76fc61300153b76308800a9db717b40014ed98bd6000a76bc5e900053b562f380029da717940014ed18bc6000a767c54f000d3b362a680069d97152c0034ec98a92001a763c547000d3b162a280069d87150c0034ec18a7e000a75fc53d00053af629d80029d7714e40014eb9800614dc0004eb78a26000a75ac51100053ace28780029d6314340014eaf8a16000a756c50900053aae28380029d5314140014ea78a06000a752c4dd00053a8e26d80029d4313640014e9f89ae000a74ec4d500053a6e26980029d330fec0044e9787f2002274ac3f700113a4e1fa80089d230fcc0044e8f87e20022746c3ef00113a2e1ea80089d130f4c0044e8787a20022742c3cf00113a0e1e680089d030f2c0044e7f8792002273ec3c7001139ee1e180089cf30f040044e7780120efc0054e7580120ef40054e7380120eec0054e7186ce0012737c365000939b61b180049cd70d840024e6986be0012733c35d000939961ad80049cc70d640024e6186ae001272fc3550009397619780049cb70cb40024e598656001272bc3290009395619380049ca70c940024e5186460012727c31f0009393618e80049c97001418d80069c93001418c80069c8f001418b80069c8b001418a80069c87001418980069c83001418880069c7f0c0c0004e3d8602000271dc2ff000138e617e80009c6f0bec0004e35837e0002719c1bd000138c60dd80009c5f06e40004e2d82660022715c131001138a609780089c4f04b40044e2582560022711c1290011388609380089c3f04440004e1d821e000270dc10d0001386603880049c2f01bc0024e1580da0012709c06b0009384603480049c1f019c0024e0d80ca0012705c0630009382603080049c0f01740004e058002016c0014e03808e0002700c045000137fe02180009bfb01040004dfb804e00026fcc025000137de01180009beb00840004df3803e) (ReplayFast.packedGroup 6 0x398417a51559e623db28a9c7c1061a25e28a8ce4f1cca382c7b5514f8c0a25a28a6c88b12f20cdc4c1514b8f7625ea8a4c20d12dd451e44791458876260a8a1c23312e14506457897c9f9b25ac0a08fcca27f25ec14382eea27b0df41c2884522771ee44bd5139829205344b3913789d6197289ac97b061244ce13e82eea26325ec17889dd05e944be4c28249083a415a896c7f50fde3db2895c9690bb627dc2ec4e2792d606b40da8e271d1e3dba894c7bd1089449e07f8968a24b01f40398f6aa2473efc2c6908b01794486124823b049626144b8891312c1447e4c289130e2e258288ec8b112f9446e1a6835312f21ef43c45119861a23a288bc2c312f144562ed8968a227129c1375111848209da887c96b12d244044c485d71d661a6a886c8c3117e3dc2885c20b12dd44264b889690b5e17647558706a20f168c2d78988a20b090413950838c76420a881ced7102e2622880c5190a3e262287fc96b0a5643f645e8698a1f71d244b950f98c12181413850f7893a43d61208270a1e723244608f70a1e325ac45a8698a1df0d444bc50ed841225ba870d0e11a91437e86f8d94a1d743846a550e9a1c23532873d0df1b2d43964b490e38b6a1762870cd451f0a351a86fcd911f16364a86ec96f04920822847c671211d42968528d5ca1b742946af50d9a14a358286bcd6b072635b286ac7110e2e1c644b78985083a0822869c1e912d943464b485d50bb23c647628f6ca19f3e241e250cd8e2e1d3a865c97d0f6e22bc47350c98e1625c2863c21112dd43167c183209ec325ac34c86a11ec2423a861c1e912d943063e287bd217f0b2c4bc50bd885a077a85dc5b701ba25c285cc9730bfa1d2285bc2c912f142d63da8844a1670b1c4bc50b1867e0cd47b550af8e3e1d3a7fac97112de1adc7fa50ad8c92058c4b750ab8bfa1d22854c187080606ba853cf8908120f12852cd591f0e356a851c4eb214318a4332509f8c1a1b843a4505f8cfe417a84ec3df0789426e1248276a13325cc091826ea12f07340f9509592ce02040a48014a12720747b6509192be2612847c6691ee1423629187a0a11700bc2788966a11323a44be4f279e4e3b0c7b650879e4e3db2842c8131ed9420e3238f70a10301ec4b4507f8af21b5283ec66b0cea3dc283dc813109541e603d81e8a0ef25f444687bd11cd41d61be837912d214ac4bd5073805641c604080bca0df18bc3138f70a0db25ac0a881aca0d7112c4908984a0d325ac0d99067830241960c38f6ea0c7015c4bd5061892a261282fc683030641767b88f8b1edd416e19e83331ed541660f6896ca0af124c4c250558f7a1f144bc83370532412a829c40d116e25aa828c96f02ba083a827c973023a1d22826c74912e5412e1668978a09337846f84fc79f8e3492823cfc71a4541167e38d20a0873f1c68f4fc59f8a2fca820cfc517e140fe7e28beea07b3f145f6503b9f8a2faa81ccfc517d13eb67d68b7c9f673ecc5b350379f662d9281acfb316c540ce7d98b60a0633ecc5af4faf9f5e2d02817cfaf167d40b67d78b3ca0573ebc59d50299f5e2ce27d5cfab165d409e7d58b2c9f4f3e9c58850259f4e2c3a7d1cfa315b5408e7d18ad89f833f0455f50219f822af27cecf9d155d407e7ce8aac9bfb37f454f501d9bfa2a727cfcf9f151d3eee7dd8a7ca0373eec53d4fa19f4229aa80ccfa114d13ea67d48a3ea02f3ea451e4f9b9f3628b280acf9b1455404e6f18a16a0232604491500f9302242a806c98111ed402e4bb8798a01325dc3be500792ee1d9a802c9810d7d400e4bf845ea00325fc22e4fff92fe116a7fec97f08513fee4ba82a89ff325d41534ff792ea0a427fac97f03b93fce4ba800e9fe325d40064fef83e225b27f6c74f12e53fae00e89669fd3083c4b74ef99df225f447788a9113e3f927f3c23b041d3f9631c86431ee13f8e13889729fc3027403d833b01853f7e4b885b512361c1a7eec6611fb718fc3278f709fb325e413e830905853f5e4bc87b90f8a25ec13e82c29fab25f43dc88b511cd3f4e48989389fa322c4459896b1f9f04fc7e6c1c503593f2e04c8029018d3f264b6807b03d93f1e68d8f7d1a393f165f28f7b17cd37ee60181d918093eae7d38b151f5637ea7e1cacf15a23ef604f80a112de3dac2bf8f831ed93e9e7d18fa71f793eae7d38fab15c53e8e7e08fa315813e9e7d18fa715893f0655c8abb1f7f01fc4b485610106259a7decadf15ea2bdc74e8ad89f473e8c7ce8ab09f473e8c6fe8aa09f473e7c7d18a909f3f3eec7cf8a7e9f7729dc53c8fb59f6a25a4292852d12ce01544b54fb580a201644b3852912d53eb67d98fad16d13ece5ad8f8116b93eb67d68fab1f4e2d5c5a28fb91f662be45708ae3159e2b0c0548ab89f673ebc7d68f9f1f4637f47d38f9d16ae3ee45ac8b411f6e2cb45898fb314fe2a447da8aa115622b127dccb47168a27045744fb7968e2d1458d89c516393ed67cf8fa31bfa3e745a38b4516262c545808b0315ea2b7c7d98a7f15222a845588ac115722aec07485c512d13ece5818b01168e2d1453b8a7901d6171c4b44fad9f5e3eb45a14faf966a3de459b4fad9f5a3e9c7d58b3116662c6c58e8faf15862b8c6fd8b131f632c044e18b029bf737ec57c4faf963a2c6c55c89b915753eae7d38fab15913e9e7d38f9d15653e9e7d38dfd1545)) (q (ReplayFast.packedGroup 6 0x25ec02b9244a463260c1a78469087225f41ef83d9246225c4224844f130a3dbc7c0910d115225b40ea9059233a04dc09e896724a201ec4b452479d924322716c96f0d6a15ac36f86d4a463260c1a78469087225f41f383df07b210fc91192311c5a239c4199246a4a325ac31685211f554906920862d24a138b64be83e707be0f64235846d116222bc454889f12d625ec02b92451d2a3dbc7c0910d130a10744b7924112ce09f409c82ef035e0af4716524192d649049285245a48a25ea928c96d210644dc33084f1249f0464926c07b0179491e23489ef12da491c2228f6f00f6492e8618e2520b144de36f9136a4931ee44bd804f2475491e91f898522b6257c38b811904e1490e03b8f6aa463260c1a78469087e27bc4b49231106a43e491fc47d130a456c912895ea463260c234834f244610e41f39231246e25a44be83df07b210fc4f7923d247e3ed42ea8fbf1e2648d478d8f1f22f62384921896b12da430c82c813703423dbc222898512be46949128272a4873efc7da921f1f5606ac861523f869e0f9c91b923d12d225f41ef83d908d627bc236923f1282239c78887b90f8a45bc91d923512f60bcc13c89671f0a39b474a8f6b1ede490c31685211f563e6c4b6524392d625b47cdc0751f3548fe4b4846b08da22c445788a9113e23844bd917b109248d47818f130baa48fc28d92431ede3a54922c2f305720bc2921c96b1f023dc44638f55220e138433092418276467471581aea47f25ec4b58967005a09f41788e9524663dba91ec96912fa11ac23685db225617647df89671f6a00b40608e5d2476239c457897b04fa0bc4862801b1cda38447b5523b8f7245bc91cc27d12f548de4b48a050fe21fdc91a85db22563efc2c8858d12ce430c32e815512d948d62d585b51ed948ce09c81af1c5b38b400c523193060d3c234843912fa0f7c1ec843f13de11b491888af115225ec1848123077220dc23d898522b6258c4af910d244a3e041388f6f0e2e113c4b8523193060d3c234843907ce48c289ac97b00a644d2918c97d1082239a915c1d5245548be0a48966a45b05244b6522b826e4672914c4cd12cd489e7da85210a5644d44b3522584961cdc4b7522393060f9421c522192de3dc484186b90dad487e31890d2a43b0b3c16b89869c7338e44c3507d8a2e1a747d5863520f9409e4ec907712f13eae34c896aa02b25ac334869e9f3704dc0ed81f29f731814304826e9f5f156c8dd4fa18f7225f28c5c969231604147ddc0d51ed53c5e4b385bb1d523db42678f1709a13ede84186d69f4b3e945784fad9f5a3ece7d98fb71f463f047ce8dfd1f3e3eec7d08fa914a629347d78b53168a408c0578ace9f6f3edc7d38faf16a63ee45784fb79f5e2d548178b531f6e2ca27d2cfa51d3a408c5794fa59f4a3ea45298fa11f763e7c6fe8f9d1f823a7456a4fa99f523e6c8098a15142640545128993144d3ebe7d78fab204a2c0c58090271636270c58e521ba43625c490e89731906090c640521ba4362614641873119014876641918f1901486e641918d1901486669d8f831a79485e6c48f891b1548566cd897d111e3662909cda11f1a368a907cdcf1ba2483c908c91d12e1483e6e891651b9d47e66e28dc723f248368ad8984a3f347e44c1520b839a07b2904c5551ed93ac675892079d422622902c1371edd480e0b0815b130d48066588755196547fe6628cc70ef21dc44c451fd829206ba8fdc6d512dd47e66e2841f1b8d47de6ed8ddca3eb260c211843ca3e708d44b851f19c2e3daa8f7c973095609ba8f6c15902ae261a8f5c29f130d452e187914aa3d3101c7b751e79ee626228f2cacf0ae62b428f1cb6b029a2db28f0c4ab1305477e0da89a9036547760458320a3b72dfc3248b80a3b319144c451a792d6469c0d951d792fa223c8e351d5931219142718664a3a713244b351d1930a456c8e251cf868e260a8e6cfa11f75472e6968cb9208a333c6878ce519f547264c1834b087d471e477897ca38b25844c251c392da04fc8ce51c199621d8c65951b1998a331c14b82a3130d45b68b6897ca36f46dc8d851bf92e2075c0648236a37b25a489381030112465a8ddc56b0ae23db28dcc963130946de4bd89fb0f4946d64c2895d1416258a8d9c8eb12f946c63d1897aa35f25744c251ad810e259a8c5c96900ee032c082518fa31e462a8d5c7bd108946a64bd82f313360be28d3c96b133206c28d2c7170e3e25c40e6896ea347022c03c91a187160e3c7b5519f92de1b5c50086cea33b07bc4b6519b903e21228ccc96d00ea41628cbc0c901a23daa8cac8b50f7223aa8c9c9710462385c11a519192da07340f7518f84a61c644b8518d84a209544b9918b8e4225ba8c4c05701fd461e3b68773220d46163f987f91ed9460e400843aa30325cc08f826ea2ff22c449b517d81ae42ec7b5517b90923c6c422517985ee2754179517792d204044da8102a2eb259c26889f50995456e8ad890912dd45ce82988e6a2e3228c7b8516f8f721f14745c2ef12f538a64b38019216e38a47458f6ea2db23bc50788eaa2d70d2c4c1516982ce3dba8b3c5df12d144ee829840b2276239a8b2c91508ae26128b1c90f22c3227c49e50cb85060a2c4bc897b1116432a8afc2f112f545768328234a2b7109c4c15159821225a28abc97b22a61ef44bc827d05de) (q (ReplayFast.packedGroup 6 0x285480b51f9a3f23e6495252afa55e4aaa90bd21724254abe95792aca42f485c90a52afa55e439a90bd21721bd4abe6c392aea42f361490b52b5a56a4ac295bd2b72565486690c92cca56b4ad486c52b7a56e436a90cd21921494ad695a8d56a56f4adc6aa5219a432354a95ad2b521d14ade95b90eaa433486487052b59a724ad295bcd37256d486669a9218a57b4af495352bfa57e4ae2960d2c125754b4696892cea5a74b4c90d52d598724b527e2cfc52551410682092c8a07f40fc965503da07a4b6a81dd03b25b94b7e96f8bcf207140c65a49030a0532c7c8144f9f9f3e3f0280ed01d20413e7e7cf8f9ca03b407480f4f9f9f3e37f280ed01d151a406c5289018a02f405c8098a28a423459490853c18ffa25e29dfc34512de4bcc19d8f6b03a210dc8a453bd89ee13ec7df80bc9e2f3abc78b5297806e4a5a9ddc8e712f949de93b897ca197432c4be530fa61e25aa8eecf8323b94ee6905896ca52322c4948507da0fa25aa89cc13f227146568ca897ca227444c4b953b7a20a25ca84ecf892139427e84f8972a15342a44b553b59f6a14c29d9cfb50a5d3f5e3de8fd6a7633efc2b14eb1a4fa0fa2778cef11d614ebe21c8982a2b724548ad5179a2f225ea9d6c74f12e543de87b8972a7573e1c1b44f7d9efa0c129d4cf8d07f94e9e11b8970a74b08c44b853a3845a25c29d0c48f13094e7e38789709ef73dec358539d8d3e25aa9cdc69b12d54e6634e896aa72f23c44be53958e9a25ca9c9c74b12e54e467bc85eea71f1c1c4b8538d8e1225c29c5c2f512f54e260d7896aa70f0b144bc53858872260a9c1c95b13094e064ac8984a6ff176c4b4537d802e259a9bdc6d112dd4de63868970a6ef1b3c4b753758db225ba9b9c6d712dd4dc6369896ea6df175c4b44ffda5323ff29b6cf8710214dae7c08624a6d33dfc2a84fbd81263ef29b3cf8b10f94d963c58978a6c73dcc26f53619f0a0cc29afc49113094d761178970a6b712344c25359892e26129abc78f12f14d562658966a6a707ac4b64f779eee017a9a8c1b312d54d3e0da896aa69b06b44b5534b84ea25ca9a4c27312e54d1e21e8982a68b11044c1534384de25ca9a0c27112e54cfe350896aa67b17644b4533b8baa25a299cc5dd12d14cde2688966a66b133c4b35333820625a2998c10512d14cbe0838968a65b0bcc4bd532b9f060c82994c2f712f5403e94c900ea64f006c4b35325802a259a991c8ed12f94c867bb8540a63f1e244bc531d8f1a25e298dc78712f1496e7b3925aa63325a498bc6050bb5417e0c6905ea62b074c35b896ea62725c47728ee70e194c4633290a309e202f2987c14903594c364b59263035a061c0c0930b9cf63dba984c939128e213a983c969070a45da982c96d233246747b58137032a3dbc16a83fca607024c03a80c2a6033bd497fc8c513114bf63d0897aa5f7020497cc02d01794bde3de88f2a0d7459483589709d433a6c7508660a5eb22244418f70a5e7024404e8f6aa46f25f4473923711d54bc67c187dca5df08ec12492ed92e2244c4c252eb847609244b88fd313094ba646588cd13114b9e4be87bd1116239a972c9830942483620e9280a4b73d5492d5299a5324832971cf8b07ad3eb67d68b949f533ea452a52e19f52294a96fcbf517ed4b765fa8bf8a5b72fd45fd52d9989e314a96bcc4f18a94b566278c50a5a731d463b52d198ea31e290dd21b19094b3e90d8c86a433486469f52cd9ac6359290bd2171b19485690a8d9ca427484c6d252cb97ea2ff2964cbf517fd4b1e6278c56a58b313c62c52c3989e316a960cc7518f54afe63a8c7ca57b31d463f52bba436322295cd21b19154ade90c8d40a56b48646a152b39ac6359a958cd631ad14abe90b8d8ea55b48546cf52aba426369a954cbf518014a9e90d8c8ca41f483c6e94fb39f662de2952cdc11b8547e68fc8dc8a5473ecc5bd52a19f5a2e5a94fc6770cda3dc294ec135028a3dba94dce5d1ca2030a94cc41f13054a5e016803b2142259a94ac40f08223dba949cfb500ae01344bd89670ea61e82831c96b116622bc83181aea52325ac45988af20c606b2947c4b3095e2622946d19704654a2e4be88b111cd4a264be81c524ee25aa943c123024a283492a912ca50b25b40449058a507261478d8f1f12bd4a0621f8982a4ff25b47e4807b03ea030a93ec88f12f949ee32f8edd0cb949e621c8982a4ef22c4473527591ce25f2939c96b1f561a7476f923ca4e325b47df8559245e07a2935cfbf24d549be27984e3131149b67da80570ba949ae0aa81e8a4d33d547b852679eaa3ba47b85265810a3daa7f3cfe712dd498e0d8896aa4c31084221525f847609ca92ec8af1281496e7728f70a4b3420c33252578b6a432292ac813109148f67b38f70a46f221c8865249930a11244b8523193060d3c234843912fa0f9c1ef83d9087e488c4f7923123ae22a444f88b112d649244b4924121f223a4419915b130a111c2228449083a106c20f8f6f12e225bc7c0923721063dc491e887d0b5616d478e8f6d1f063dac7cd896ca2b7456c23f8962a48311f44c2922523a149264c1834f08d210e44be83e712d623a44c1834f08d210e41ec83df08da11ac4be89ef244610fc1f391d7115e494c74a8f6f12f6015c44f88a9106649244b39241130a456c8dc524188d61074920896ea4a7) (ReplayFast.packedGroup 6 0x25b2a39c2792655514632e927b28a151c64b485210ab24ceaa37c7b3108951b6842884aa8d726148c693a0a8d32ecc94f8bb0a8cf382472e8f6aa8cb09a48265463816a434aa2bccf319e2515c3c98988a8c336cc8798db0a8bf2e040af8b7ea3d70a548f551699a52452c693508590324212856d0ad22d1517631486332219516e99d926b1f5550f69ce90152879516658180d31601515e679879519e1515666382a11989514e8a48e89218d44ce899897a9dbf44348e84ee19dc23b7c9bc54519e964432a27c62b0c6a4432a1fd43f238d421e7659086a89b259c91489fb266d512e841865ea8934c549bc54299f6a50a2a23c97909da1d4c98d5445839e3fbaa21c1cf233948262ae9208a8670c244bc52b1a4fa4eba86dc423228950ee6b5943b1ad943f629390fca87720aca1d53c387c60f747b752ab9b66233c6d84fa9a42a3ea4815903516ea4aac8188ba1206640ec9e1903716ee2e345d38fb3205e2e4c5d493c517864b349e690db177e4acc60b8c13256230b46148c2524364b1496393dd25b64b3c95d92d327a64b2c96492a9197a32e465b8cd3199e332c6748ce519c240846808cfd2865510677484b31dda12bc94792e91ef550fe5089088a4071edc4bd51eda3da480c7b7543d8ce23dc2a1dc8271ed950e64b89437a0be4de2a1accd519a24f5c6748ce519fe33eca19cfc1286340e46978d2d27b2406c6be901ea4931c4438f9248a85f3ed434b9388a85b1114227898528571c5c4b854298d2e4d32a13d2992501416e01889669c933924723898320b650962129280a847260c94d942186764d1aa0fc34f1305507666f8cf89f3f337c67a52d7996a33227c9ccb51999407680e8f929f2340747c852b9a5723e42852d0a525ad4f7661092d6a5ab308496a52dfa5be3022958d2b1181d4ab65ce8bb6a0672e745de50e796e22e12818cb71171540a68149030a03b4074874d0e9214b429486dd0db25634ac486fd0df21ce485690a903325574aac9564f178b7a3c5a955cfa52555497e92f89729f533ea49ee52e1a5c23e7a9edd2e127b53e8e9708fa2a4274b84909541ba5c24f7280ed2e1203943a697090e8a14b4b8485250dba5c2436a958d2e12561437e97090dea1cf4b848735215a5c24852819d2e120654ab697092aca5574b8495551cda5c24732952d2e125493e969708fa4a7bf4b849ef5023a5c2408aa0cc73f1201505e4188806a82b20c43bf541390621daaa08c8310ac9503e46d88d8a81b236c345540b91b61402a04c8db0a69501e4948926a80b24a447d540392521e6aa00c9290a654ffe12d8432a7fb096c1d153fb8742029a9fcc41705594fde20b8192a7eb105c0b553f3882e00429f8c41708294fbe216842aa7db10b41f653eb885a02929f4c46501c14f9e2328292a7cb249448653e3924a1a229f0c46308c13e9e23182aa9f473e8c7d352139f46484a9eecfa316154f7e7d193dea047408c9ee53dba0464f6a8e6d1cd160d4a969528b069f3f3e7c58353dfa39a2c329eed2a516194f6e7cf8b0c9f4b3e7c7d2520fa41e375a8fccdb723f140666da91f8a55f4abc6d7501fa03e36ba95ad2b520313e767ce9018a7b34ad46ba4fc79a0a3f1a810cd0520414f5e6819020a7ab336467653d399ae33b29e8ccd919dd3e3e7c78cc2a57b3e3c66052dba5b63302961d2c325794a9e95392bca4374b0c90d53cfa54e486a9e6cc1b18614f2e60c8c30a793306c61953c7983230ca7e2cbc71f894f165e48fc4a1b32f2486c52a1a5422eba7d6cfad175940be9508bac9f4f3e9c8175025a04a40ba909cfa724254f0e8129212a39b47345764f9f9f3e2bb2952cf9f2549404e6ec8ddca02f289480b4f99944a3e626feca271f31485e90b8daca56f4adc6fe5019a56e35da80dd2b71ae1486690c8d6e9bfb48646b94f9f9f3e2b527d1cf9f1f4547367cf91cca41f373490751f99b7647e2957cd83255d407e6c092aea56b34cc95a4f9d9a624ad27e3cd191f8d408668b8fc6a08f34548234fc19a26411a822cd11208940e66879044a087343482152dd9a16410a7c7cca31f1d4b6e6508f8e9f2f327c7cb52cb993a3e5a7cacc9b1f294b2664c8f949f27325c7c952a9992a3e4a7c8cc931f214af663992bca43731c495e52bf98de4afa967cc6d257d4b0663592c0a57731a496052d198ce4b42969cc6525a1407680e92d2a5733184969501da03a318a961cc4d25854a9e62592c2a58b312496250e1988e4b12963cc45258d43ae62192c6a5af310496b52d9987e4b5a874d0e925b14b5661d92d8a03b407496a50e9987a407680e8c1ea14b308c80ed01d180d436e80e8c0a9f8b2f847e250d997c63f12820cbdf20814b365ee9040a07f2f6c81f52b397b240fa81ecbd7207940ee5ea903ca5634ac481d52df97a240ea80ed01d25bd4ac65e9901da03a2ed286fcbb9203b40745cd50e7973e407680e8b82a42b2e1c80ed01d16dd40ce80e8b72a06f2d4481b5035969e40d2956d2ad206540c65a59032a03b407481852ada03a2d32817cb2b205d484e594902ea05b2c9c816502b964a40b2955d2ab205540a6590902aa03b407481452ab9646407680e8b049f4b40745844fa39f463e92811d0231f49407680e8aeaa54b2bbc80ed01d15a5473680e8ad69f533ea48e652e1a5c24732824cddf2091405e50990169f33)))) (q (q (ReplayFast.packedGroup 6 0x567ca9792e712f20d34a5f92fb24fe02f484589392b4b25bc4b392252aee2444489959512e2281c0ec82150cc249f49a3929926ee15fc2bc8f6d1e323c548e98fb50a424562acfc973023201ec8699059289238949a184a1130a48944be84ab12d6052cacf92ef2aee2444489896f12e2076410a821303ae5694ad18f411116420c4bc91b32b4252faad1c96f12224e5c984894306a63c4406195a3140e41fca9a91faab4b25ac3de87b912f6015c08592632af2100ca118f6f07b225e2ad1c96f12224e5cad0d309128654de7889536ab3f25cc08c807b21a64164a248938ab3b47449a3544992e64d0c2508985244a25f44979571223a22a4459897b12d6015c0a59263042625c482f9448ab375654accc6290c66565e7b8910d1102471aacac6650cba221c841559192fa56444588936ab2733c4a40559192e6260c08c934312fa12844c2807b12d624ec49b89132ae222cc4b8897b00ae498c1099058ab1f33c4a1a558da21a471aac5cf6b03ae4162ac4c8210af64e42ac3ccb7286956164109390ab070d344bc55818f7a4222abfd2e712f155f6277908b12f255ee1a680bcaaf30dc41c08f6aaaef246448791ecaaeb4bbc12594d4aae74c4c9345571915e25f2ab7c30b1eed52ce01a94b2aadb3ed499d556b9e5620546798d6b286955a667982dd19e1559e31e936aaacb4bcc06155638c5253ec9bc936b1df64a3aa83cee51dd2541aab0c64b1ee1440e7918f2512d216bc2d193671ee218a4a7d866109c2440c7bd86e926d612ec25e933a9fbb422c7ee90ecaabf2b3c2bc8ad0aa1f4b4c81592d9206a30945ba8c0d1712543aaa0cc252a81557682f8bb3177640ec6068c2525b24b4c9549481203236c4a308f812529556e0a58f6eaa7b16e4a9e55599fb63fa29cdc1470286259c290939b2255555e7328f6aaaab07144b588b112f9554e1b58f6aaaa325ac0e2813f233a084c9a888b312f952e695d94b8aa9f406c6728d2d19f640e2aa6d2a9196d53964bd87b529c9552e0e89198a0ff41fc4b7554992d6013498755479fb63e348565545984a550e65b9541a5b24b4c95454e1a9c22932a18cf9319ce34047e092d719c633f4a18553f9cde4ca2a9ed17d0b5a3e147b6553b9f164a72a8fc1470286547c7d555398ba2155ca36539b8e024e6aa9bd3770af254d62bf8f6caa67244c49e55319ad6208c6b655018d725402a97c62d290a487a899d13304fa54b67469328aa573ed40d38faaaa53198c92d939caa4f14843515525a0de198aa91c0a11ed55476a8e933caa4325a47df80812676547e2908966aa3b1a4c9c7551ba11e54663599378aa2f42148485515a2fa450aa89c8a711763dc2a88d2251309539ea0d902b206a2dd4a73550f97422eec81d51cba9222f344b58049032e46c45d88cd3177e33a49598cff18223f046148d2f27b243ac80f92bb1afa4b248e5901aaa1b33cc16c8cf0aa170d0ca3955098eba4c6aa83d38f26d618f4883550591c220e48dc550399e60b4c6785501896a4daaa7fcfb500ae4dbaa7ec5570abe3db2a7dc6291dca19f433c94930cc14bfe25a84b1095a4bfc7b854f992f64874a6f94f793a6457aa7ac96d017a3fbc845814d0cc153ce25a9174a0e352c432f8967211641c2a65d4cb1ee153c688693131dc225c4a698661271a16bca6354ef92da1724a6a8fc8a9db45f49b754eb99a233946808fc11a5e4f6480f8d7d203634b481c8cfb19fa33cc6788ce105b2332c7b58cc7054a3312843cf2f210d53a66b58d6d071a0e447b554e7971240c45c090290d8e2b4497054e58ea64bf285ece351c56095c7fa90bd04b1538e5748d4f017a3ea4a70d08b149d537e4bd932d1d1609e490e54dba9b6033c97954dd9ed64bcc0e89148a9b725ec04c8095243a261c183932ca9b3244c49d545392da25bc4b881cd292e514c82c54d783a607349c754d3a21a18a4a6954d583a6073486454d3a4b619f4a6454d18a364c82a67c63d0cc15336974872f2389487604c8095243a4bcaa65d38d1dd64322a64c661298f13a427092e8a98b4064a61cdb3252a36c2a50c4031edd514e0549452a0ff1af483f5069a5de24ea8f6c985048225c29e1c96b027e25c4a56897912d6530402489a926a2061c0bf93c302fa51e48f69069060e5282a60c96b269a4d3c8548409030a05fc7b78979278647ac9c382eb216552fe06189a1018952664b881cd29324642a5ed17d2671528e4b48f6d296e528aa5dc08102923fbaa5cd2c9197152de91a89711eda07342d69142a96b16e42d68f6ca96700a44c354b18cc627cc32f54af92ce00b413e8053212952b64b881d5030247caa55c97d0f6621247819396a953227c4549082a94f09fc914548d8b425232a52d03b1819528e2ab9338a94347ac9c3549fa69627449a1549da032483aa4dd19d293306548f9549792e225b48ce91f3026e052c832548192f63424a489480a92b16942d88988a92713844c45491996209fc659548f976606245d8548d8b522622a45c97d0f8649d2a44c27d00a64c92a43c973231a128c9a04ec3a46a25c40ec8ecf228616e47b64ec99d923b0aa42c08112cd476632091d89d873b0c8fd54838c8219148835481996e3f046688d2f19ca51fe9ec8cfb203e51f681c8d7d1a5a406aa3dc717234a25c41298fe8a8f309ec86754778d0619fc7b85475829a) (q (ReplayFast.packedGroup 6 0x57868d788e1109d3fce4c289711226317470e8979292233746d48bcd2092404c9099037254640bc6ea896d183a434c82c91e3026e384c98a81f5217a2ddc7fa8c05219225bc61a8bb124c62e4c0f085b723b63f140248ba927e62c045c693cb17863fcca0d8ba5279e4b3480b902b177e4b6c60a91cd206a4acc616902916ea3044870903121ce30a49678ba1255a40cc87592cb25be40ec95d8cbd25aa303496493d52572309465c92d919aa4b4c67492a9204232dc6688f9319ca33846808cfd1f8240e46978d2d27b2406c6be92af2032372c907559193065644af095e900f625b2af6c6710cd257b2af7cfd3130957b643f88851ee157ae7cc84b7202d57a64b981192af625e44b5911d25cd579e2ab8f192bad57964b6814321a5578e4bd852729c95786ac895d100f625b2aefc8bf23a15776658875d19655766a8095d70eb25762aedd38713a642caaecd12d25e2575e842912d109d57566798cf105be0b4c4c355d387b63dbaae8c96d027e434aabdc0372af5573e69487c51a4d5646ac8896cab9b243c8da512581aa4492ae5c4252291572644088871ee1571e5c08fdb16fd3f767ee896eab8b080c8e880bf2ae6422c33055c3998e0a746624fdd884a02747ee80bea9bf1f143de94df12f156fe8cb89709ec327fc33255b7ab82536ea6d810aab7325c4ad6896f039a47cc0ca9096aa0752a432f559180f625cc08c89832b224d2c86990592236540c4b5911d25ce25e41a694bf25f602f47098967211656e492891272b82259c4b590fd12f556e6a95896aaa0701ec4b989832a06434c88d9059023256449a084a1130a12ac4be814912ce55f4adc834d06a625e444587bd25ce56b43309089109e24bc7a2896f24b6254c0e695b6ab73260c4b9811900f6540c869814912ce55f4ac8934b034a2f340d18da9032a06849a084ab0386071c88d8b6d20b212844c28d79183a2e6464880c31c2656e497389791ec2570408594731fa625c4a4c95bf232d57061c083712af24bccadfd5b1284556f693e95ac9ec34b9c66e89790186353c7d9902f17623f144b38dcb1baa4124809920f1b7225f44c292ab203254c4a708b4515d225ec68387b9238234a493a923724fa56cc9a393df03fa3e8c4b78c35206e476c35d8b77172230145c68ba927962e945e18bbf259a4acc60a8c11185a30a487090eb25864afc96d92cb197a4f547b0897118be4e94a2c80cd2576386c8e691b1259240b46698cb9206a33a46678b75204233945c48d0117423f045dd8d2f20764f64606901f184a35f496c901b2a6b4b4c69692a9207232dc67e8ccb19c13d867e98984ab6b15e47de55b992e601ec82c81190186384c869814912ce55f49a58195034606840e181c722364d044be84a1125e55c47a2897b2b7225c4a4c93a512de56b493e888b284625e48cb957928e556e64bd807b0186384c4be93152b3a25bc7f081fd2af24d1c08595a124fa536c33089790f7a42240e6925b271d56764c295ad0e5649f446f959ca9b725ec03d8fe12af251cca6d5503aa0625ac88e8936aa07260c4b981192b224d042508985095625f4a81834d06a625e444587bd2112213c4a3893aaa07540c03d947521a5540e4b98119130601ec06180bd1be6422c6a78b9923c63ecc8179591268212ac9a581c3038e372c6ea90490942404c9078db912fa261495590192a6235e460e94e1168a324449b893b2ae24474459891312f634245e68da912e2317ca4c8dfb28b2523c4b78c3528363f148ed95ad1f464f2c5c8888b206e4f3c5d4897919ba2ddc5e19491171a4b3496d8ba5182a2efc61692b321c230449678c29259643ac65e92bb27aa4b2465c8cd519d24084a8193a5032a434aa81ce1b019a261c8d88307199e349c6728d011f8234bc9ec901f1afa406c69690392a0633eaad9cf990972405aad4c09f26d156464b989832b2256a408c807b21a6416412f95b306960d344bc95b9068a0d4c19d95b51ec24b9aa9cd19726613d864b5807b21a6446c82c8119125e3d144538f6112e208ec120919703ae25bc4c293312af2042c7da804f267e259cabe95ad25ea3bb499a91751e2a54e27b0c07b21a6446c82c811904324c547b095bb12de1cb484190c92a6a56ac84595791c260312addc07b20b20464aa595752b4f55e4ad54f6182323ed40278f61267e259c441957d2b5a569c33055b9a23605244be92e712ce22a444587bd125e55f484495ad0cc225bc92d823b049656de0e99378ab6b25ec8a092e6ab67434c88d8119017a49e493f908b2b6349f4ad7d5ad12dd446ea3a863112d556a6ad48936ab5b1984503865cab5325ccac889832ae225ec4be88b112d6015c454825f00f6046449d92ef12de52a4ad4834b06760d341a9897911161ef48949089109e251c4c2918d048225c4ad68661223651d47a98fef20c651dc98a939f2b42172499855ad92e222c44b58057115201ec84584ef018a259c84a814929760a2c8318e13262a417cabc95ab273d56a64b794a9116225ac03d80bd211656a4330947521a556ae89389c3021556a693e9384a28f237c8e89146ab4f496c7ac912112dd56864e195a0aa6b25c44b5866125ea220c3348f61273e3ed42e6907fa2b256868938e172af15126abc810aa66345644d39330ab2301ec4b9811913064d0c250898512fa564486990592892) (ReplayFast.packedGroup 6 0x34b480d8d7d255e40646e5920ea61320842fa8848abf70f7c7b755a59dde12d48428f6d109e3c7c7909376aa6f25cc4c1934b1fe656449a184ab19222c6c5a284a1130a48949758fd312e208f411f80c3017a422c6f98979005a00d4a9b89392aee24dc4b791db18be30d46d58d4f12fa4aaca9895cf2092404c6bc8db929c22e644b690d320b2568c88d87b912f65754ad28979292225b48f18cdd291e2f34afd9205a8aa46c40c295f3269e100c2049204aa6f25e44b980bd006a030c6f98cdd26964d0c250898509563f4c4b8823f047a4bac4b791db18be30d46d58d4f12fa4aaca9892252b9e41248098d791b722d14a708b99192224e4abb95370f7225eca4895d5009246c4a47896d21a6478c0d58bcd2bf554de7e989712b4724e44888937018625bc4be896d20b20764ad1927d110e4d1c8d99083253254dc98455fb983a484c81b92a317222ea45e192cd12da37ec60a8c2d21c24b3c9658b77171a2e945df92b3182230a487592bb259232fc65c8cd519d233fc6678ce519f6411c81790d927964f3c7c793d51f8e34bc9ec8dd520b20854580941b205640d45ba8b8917422eec81d8c0d184a4b6496992a9196e332c6708cf7208a34b480d8d7d255e40646e5920eaa03259c99b8eed2a013dce4be910d2b924e5aa80c96f2a023bbc8428f6d109e3c7c2bf93769efb3cf491b55e7a10a21227f9c97313064d2c9a184a1130a4894ac88969095625f4ab888b1116625ec7f995e72bb208ec4b78ed1269a3ddc4b3808112d93dde88d888b09de56b2768cfbf113e22cc45488b1130a014c4b384ef1da2244ca7f896d010a3ddc9a8821323393dde4b384ef1f6a3efc88d819d03ce474c9ae87592a7957667df897d111625ec45988a9116225a44c289712bee5364489947f24c64d34aec95f509de259c040896cabb3261433f905f221a39ec8e89346abeb25c43de9379271a3b3c2da95f52be151fe3de888b00a653fc4b385ab0b6a57c427795f5a25a3c5498d55e792e625f49a58969268612ac2508ff3018602f4af3823b12de52a461a88b1116655c44bd95f3047a523c6f98e1d0f7a36a45e68d09113e22a46a789852556573c82490131b722d146488dd512da30748f18dfb1b96483c80c95f5125e244c4888c5f28fe498c9a6930f030206240c3911b0296259c7b795f91f1657647b8547f97322c6ca709213206e4a8c8ed8b9117522f0c9668c15185a43845bb8b8d174a2efc9598c11185243ac95f92cb25764b2465f902f1f8a4f349618f8f2a6235e44b4804b00a657544b395dd197233549e893d72bf253fc749902b206a2dd45c48ba1177640ec6068c2525b24b4c9548cb719a250d46758cdb19fe46c47e08ccb1a5e339ca3f4e9395d24f6ca0d8ad1160242ecada55f98aae157caeb55f5847625bc05e908b111626149128ed124c6084ca7a4ed19f52222c02989670c5256b27d4c9851ee244347d455e7a11625f445988b1130a48944b894d9122625c470e87bd130a25b4869905922360524709931503ea259c85e90c924c616d4af88fb52bce388a7f9c9732ae24d2c9a184a1130a48942558b1b12d225e47f98fbf1da257da7d4c90523893b464b9897d11622f34a478b9929c2484c5a2903725464d2c11d896f23b62e445d48bc3259a30d48178fc51fe63efcab8897b12f2524466e88b31b52342444f88a91a9e4d0c2508985255612aca9895cf2092404c6bc8db919222ba46ea896d183a478c6fd92fb295e021403a93cd16ee30545c68c2d174a43845df92c325664b6c6088c2921d64afc9658cbd27aa372c90790191da2498c9a68181030e086c10f814b1602317c7b78f8b07b251547b893472b663a1c7d48acf0156576a768c97d130a4aac6dc9049202637544b98dcb241e406445888b32be608fc11e8979292233746d495312b9e35e46488fb5009653fc93691b11da2334c62f8ce9257640849648cb91c693b46768897d116622c44c29225043e536448985af26a257c4afa911b1c473c548e94e3599ba25e46a7804b2362333c6728d011f8234bc9ec901f1afa406c696903919f633c4a8695d505c60ba47b5829b005242faafbc98512e253644c28971122625a44bd897d113e22cc45488b112da4beca5795f724c64d3471a8e232236052c82f938d0b5e168caf88f111e2a57e428d85c7108a212ca3788e1061a208c8e8934707b23dbc749818b1d324e2c15d82b1017e3ddc7be8e1d130e3dcc4c48fe51ef557e699d95f523a557de4b6898512e2244c4be88b3115222c47da94ff24da16bc2d195f11e2a57d48e994750c524d448ce910d262a47449bc934707be417aafac98512fa531c8d791d110724d1c93e90889fe725ccab8897b12f2524466e897d116636a44588bcd1a12353c9a184a1130a4aac255953126964894ae78d791b7253849098b45206e2e646488ae9018602f470e8df3005a00d47f9823d047657544b78c352be646c4a478b992546476c5c88ba917864b348178fc52092404c6ea896d183a478c6fd93cd16ee30545c68c2d174a43845df92c325664b6c6088c2921d64afc9658cbd27aa4f5c6e5920f2032334c6748cff1f8234bc9ec901f1afa406c696903919f633946678cb925924aec62f821920b157ce0c2804924c53fce45988b1130a4aaca9895cf1af23fcaaf8c9850b5648d484295e9a506))) (q (ReplayFast.packedGroup 6 0xf7c0a59478aa9f35e4ae79205aa6250d28dbccdd192225e462f8c1d12e225b46fd94e1179a523c82495f5186a25bc6e594af12e60d3497d8db912fa2ba405e957d228e4d04a5684ab094235e44c290132b9e54c4955920f203246dc98895b928ea434a71ad3a50092386c71a5311a9222e649098b45206e4a8c8178fc52796478c5bb8b9317522f0c9668c15185a486c96d90e1259e4b2c65e93d523b62e345d28bbf2566304461490eb25764b2465c8cd519d240846a795c92b6618a498893df0d8640ac56890351f4a2dd48148b8921ce2e84956903325be40f496a8c0d2572309496c92d3255232dc6689435286233cc6788cc528aa0b741598f6f24fa052c85351b79f5218a4adc927d11be47449a34ed185ba3dba8a3c25f048609047d48629228e56b2afac97112da25cc11d94989c472b3c04f8ad09fe7260c7f9834d12f24b9c4c18973268612844c284ab2b2225a47f9835312fa0d344bc87bd108a4d2c912957112f6388c4b795f51da2259c040896c9da325e43de884f11162614277931b0eb242147688971122657c435a90c89da322cc4588ed11eee4d32afac9790f7a2114711896f12f2222c4b690d3223605244b3957d2b59388e45988a9116225e44458985244a4bbc11d906912e225b47118fbf010251fc4b39263269a13bc0a5905f2be9388e11d897125de2614912896d21a6416488d81492aea259caf885c50b8e55f47114ff39fe64b9c8db55378aea4dda8dbc9832b223fcc8db9536ab2f4c342018f6f030204e49a7539787b24d1a8dbc96912e64d0c25589371f7e33744bc8b99163653849098b45206e4a8c9a592eb12de476c5c88ba9205e12844c28fd312e2523c5e190d9047e08f462f8c351b56353c4be92ab2a62573c82490131af236e46488dd512da30748f18dfb010a01d404093cb16ee259c9e78b8d174a2efc8208c15185a438496792cb1f1e46dc4bd8d09292232f49ea93972ade58049eb9597110e3d2c6e5920f2032481429095210d46471cad6936f0bea3acca63559799ba25cc9a184a1130a25a42558fd318be4d2c9758c3512e237eca478b99163653849098b45206e4a8c4b791db17222ea45e191e316ee2e345d28bbf2082305461690e1259e40bc86c93cb279e32449658f8f12f2524465e93d527ae55bc4b38939122255dc11f823d1b5625f495595312b9e41248098d791b722ba46ea8dcb241e4064902852126de3a4c815903516ea2e245d08bbb207e304461490eb25764b2465c8cd5286a33a465b8cff25523f049698d2f25b24f64612901f181a35f481e901b255a34b48739039205233ec6728ccf2b8645f458091cd2b66565a749cae927b63a4c567520592f252446fd8cdd179a48149598cd3182233a46148cff21d63f0495d8d2f25924f6465c901f199e553c6be539799ba26147e98c5f183a25c44b68dfb291e2e64a709213168a40dc95191db17222ea45e191e316ee2e345d28bbf2082305461690e1259e40bc86c93cb279e4b2c7c78979292232f49ea8dab12fa4aaca9895cf2092404c6bc8db91baa012402591b12c02334c9eb8ce9272e304461490eb25764b2465c8e352032372c9075397a91e484c81b896d23c62ddc5c68ba5177e4acc81f8bcd177606ac5d0919d171208545ba8b01206a506c81551b792e64d0c250898512d212ac7e98c5f26964bac61a8c1d12e225b46fd948f17322c6ca709213168a40dc951896f23b62e445d48bc323c62ddc5c68ba5177e410460a8c2d21c24b3c81790d927964f3c64892cb1f1e259c49c89112aee24dc66e8979047e08f46d58d4f12fa4aaca9892252b9e41248098d791b722ba46ea87b92382148c65e933b26de4f542fa91b72bfe4e5c7b986292b664f7c815903516ea2e245d08bbb207e304461490eb25764b2465c8cd519d233fc7e395fd2ade372c9079019232a25b46fd8c1d19ba25e45e692052076333c6068ce5184a33ec96c904725a634bc95493d9196e407c6658d7d19c2406c67b90451a5957f6aff89790092012c8d895fca72f259c4be88871e963d249cb87a723a63ad4a6355fd92ce47044be897309561ee425089852a62573c82490131af22d146488f732bfa18a45e691958d464654776866b2c0946de4be87b912ce25bc64891b725fa580c75a87610ebe2f348418f730c5a56948ca9605a98e4cdab01cc35173253849098b45206e4a8c4b791db17222ea45e192cd182a30b487092cf25962ddc5c68ba5177e4acc6088c2921d64aec9648cbf12ce470465c8cd519d225f43dc902f21b24f2c9e78f8f27aa36ac6a792ab2a62573c6bc8db915d2341c97e90210ec23dccad993df205640d45ba8b891b962e849078bbb203240ec6068c2525b24b4c9548cb719a250d46728cf11a023f0469793d9203e35f480d8d2d207233f46708ccb1f26570c95c8f6b25aa39bc96f8b01255a473481490e6ac035434aea8f6b0052026c05f556f806a55baaffccf313b633c2a87d50f255157f66a78cdd1732538490990372546476c5c88ba917864b3460a8c2d21c24b3c9658b77171a2e945df92b3182230a487592bb259232fc65c8cd519d2333c6728d0119f6411c81790d927964f3c7c793d51f8e34bc9ec89671b5625f49558db915d23dccad993df205640d45ba8b8917422eec81d8c0d184a4b6496992a9196e332c6708cf7208a) (q (ReplayFast.packedGroup 6 0x2dfaab1c97b292230744be88b1179a2e6458d94e124262d1481b92a323c62ddc5c98ba9115222cc7b98e0117864b344b791cb182a30b481793c5279a30dc87092c325b6317496792cb197a4f544b4898512263f2c03a8085295e41248098d79069a36a4684889f1b722ba46ea95632642422404a87c30f662b3c05f93db211640ac81a8b75171e2e945df92b3182230a487592bb259232e4ab08c1d23964aac6a78b99170219845c494751742372c8ce8bbb241e073c81d9019181a551476851cb9806074c602532198ba25a44c2891312fa25bc7e58085116625ec7b994af255654c4ae790492026227c45488b11b722c6c6ea956321121f0c3d993212ac3551c7f2956103a6472c7b886292a0d472e3d987c312d23d643259505220e44aaab0cfe50f661f0c4b4919d1fd2446c94c91d12a0a44ac37491072a0e5582990c34d010a01d44bd9601292230745e68b9929c2484c5a29037254640bc8f18b7717262ea49e28f731c022f0c96693cd186e4f3c96d896f1a9e36a46848b81171a2e946e58bbf241e4acc80c8c17185a438496792cb197a4f549eb932103ce074c6028c11239630a49c490eb20be4aeca6b92c90b6e32e458094352836543c65b53219a120d344bd960127ae2e64a709213168a40dc5bb8b81171a2e9460e8c3712de353ca488da9179a2ba4601919d1822472c88d8c291fba19848758f6b21164aec05f92c9013e53e465c8ad11cca50d49ed8b01196e40ac97092a9206a40a49698b752062439c96c8ba120665296a528c24aac7244c4b788b31ee652bc4b4834d113e22a447088cd1196233c88686291fba42f40e995632a0e180c28d84e92641558e0e9862912d2198427084e9220e558c8958ed329a942f64b7834d260a108c1ec93469f9722cc1a680c3012a3f2c05e897b1ee6434c82c8137034207f49a383d9057a0aec7b7938b05b60b444c35147930625e466e89732ae23fcc0e181c72b22324412f9147217a0904124824f12da25f44588bcd173225bc8ed8b1b29c2484c5a2903723c62ddc5c68ba5115225c4459897b1ee638045df92b325462e445d48bc5259a52bc6e5808500ea58141a6960125f640bc9e28c3518ba353ca488d09113e36e48248ae91baa30749e693cf25b6581c9409385083612242458419090a49f47b591f71b624c14907901903ce4c546028c15185a438496792cb197a4f549eb8c11185243ac95d92c919725574844830d1a4e539c6bc836b077138065d9905f1761539e684897b29222f345df92b3182230a487592bb259232e466a8ce919fe3f0469793d91b52472ca40901f27124aa46be92d320364b646968c252072303467d903b19ca2eec6678ba12362539c7008b009c0b3efc4b484e109d21ecc883936f225614542fa8988aabb34244bd9491179a484c5a2903725462e445d48b77171a2e945e292cd182a30b487092cf259632f466a8ce919fe3f0481793c5279a4f3c96d93d527ae58146a78da911c234a4aae8d2f1ee2518487993d91ea640646638ccf19ca33ec81c8d2d20364abc7028d7caabb34244bd9491179a484c5a2903725462e445d48b77171a2e945e292cd205e4f149e693cf25b6305461690e1259e4b2c65e93d527ae58146a78f812b664a549ef8db12056406481a8b7517122e84aae8e059af20c248d083b926b20dac20d8f6aaabb25eca488bcd17824acc6088c2921d64aec9648cb919aa33a467f8da91a12472caae9388a17b42f44b653f1a4fa49e2b03d4a9296249f49c250bd930625cc4be95911fe625e41a6825f2b4a451c4b9897d116225bcab8897b295e01d404288b31ee60d34a548985244a25a412f8fbf113e22a40e190bd125e244c4b8823f25024e1494c927d07b2581c330908b017e39747b58ffd085e10c49f893fb1c0a4c140ea82131ede0b549d44e05930a25f4467841321124e0c7028e3f107220cc05190c12256421c13f92f0ac0f26144be94750c525714886926d211220e49c155c5a71242a40c08f6ea17b3dcca57896f130a0d347d48f810c524a049c291d124fa0f6446795ad1ede422c05f8e1d1cba3dac98282d52752084c85e55a584764bbc4c29225113e22a4ad288df221a3b84ae29280ab4b4bbc4c2922523a24a02958d2b10cc1451e4c1897312f20d3405e8ff3228e09244b7908b04be56f2b01c4c525e158166b58d6d232b0e5c1ca8f6aab7b434c9c2911b2b79451e8a3896ca62755cc98991211eb23dc28a3c98312f20d347f9897304be451c4c29225017a00b44b380c312fa227c45495fd12de52a405e908b232a49f493c5195930a25f433086291ee24434482908910764e0a8a3d59112d2260c4b9897d11622f345cc8b1b29c2484c5a29037254640bc8f18b7717262ea49e28985255641248098979069a02f47f981c3038e030c70e957112f637ccaea8d4f292233744598da91a12227c4548db91922375460e95fd12de30d48ed94a9171a372c5d2920f178a406496693cd228e244c488897118be523c6fd93cf177e305496d92b3185a30448708c29259e43ac96592bb197a4b249ea8cb92a9e32dc95492d325b23094606903b17762e845c48b75206a40aca0d8e931605451e4b98985244a25e41a680bd005a259c845897d1f52451c8db8ee12b3957f60fa90589da354c4ae78d7919aa33a4810954f29d633cc7688cf09ee7) (ReplayFast.packedGroup 6 0x42f666389d71989534630194d09c6b32c41478cb2a28f1ef4844556780ea3fbc70980c2a9eb260c4b9897d29ea52a4ab39147111622a444f95910f7a422471a898509424d041208971217a1984a3a94a512ce020486954a592d218a47b88f53263e4c743f787f5098e131488cd23526dd42f62778967010205248694e3592fa222c3de9089221a5216a4295ad09de259c8dbc0812b4b05248695485a8ea18a4a4290d2a9eb260c4b9897d12de53c44c294f509560d2cad293409f97422c2779485017953c64b984a126b309249a054f592e63fcc4c1897d228e222c3de90892b2225a44b788a9221a53d41a9884f108a254c4a388210c064d644b8823b29314d664b7910d26b2232c466888b29e202044b384ef251e3f2c93d54f1a1a641640a481cd29e2259aa7ac97312de4d648a3897d115253d48db89712b7308ec9a05359a8ea18a44b3808121a546de7f9897304be25bc4be914711525264a7ac97d111653d4040896709de46daa7ac0bd21a6422c0a491b7a4f619847748fcaaacf260c4b9897d11622f345cc9591163653849098b45206e4a8c454889f2b8e2e445d491e316ee2e345d28bc5259a40bc9e28c1d279a451c445957112f63fcc0e181c712d20d34a5784ef2ace52a474995ad205651d431490351ee22dd45c48ba117824acc60b8c2d236e12ac18494f5130a434c042807523420ee43de836b21123dac879841b26b153d64be910d120a42243c19366a36f25cc4be88a92ae225eca5784ef111656b43149461113e3dc4a3a8dcb069a353c4598f73292230746d488b1179a34246dc9049192237546bc95cf0f7a42244618f53130a47dc66384a1241e4d048db90190482093c61a897118ba438470093cf259e2eec96d92cb207632f46098cd318524f4487592bb259232e46678ceb2042434c04280752c0a580467f8fc11a5e4f6480f8d7d203634b481c8cfb19ce332c65b92a925a64b646128c0d2a9b300c98a8c04aacf25cc4c1897d12de46dc2509567130946de1a6897326820924ad2556792de451c4c189732ae225eca5784ef12fa0d3497d888b11523fcc3de9089221a18a493d86611dd23f2c4b8823b29313f2ea6c86e30dca50148068f191e2a48a28a3d14712d951f666593d919c2407c67e947caac7331ca2a8f6f1f0257247b88f5b0cc1451e4c189732ae225ec4bc9491192256444b48b1b12fa342466e834d228e4d0425584a125f652bc4598f732ac626149558db92092404c6ea8dcb241e40647e58c352ace317c4b88dfb11622f345cc94e124262d1481b91e316ee476c5c68ba5291e2efc9598c111d2640ac81a8b7517122e845dd903b181a30ac87592bb259232e49518b9317522f14966902f278a30549e493cf25b630bc87092cf259632f49ea94ad1a9e36a460e91b7184a021403a92d91da24b4caa64e93a8362c0c58085b91d2546de648898312e656444b48b1b12fa3fccab8897b1a1233744bc834d2922451c9a084ab09424beca5788b31ee6558c4c292ab1b7241248098dd51b96483c80c8fcb186a559c4b881c7038622c4454889f23b652a4a4d81d9183a37eca4794ad18be54c4ae78d791b522f34a708ae9018602f4abe91b721a653d4488911b1c8656e4ada927d26224ddc94c9346a9eb33744bc949118be2f345cc94e124262d1481b92a323c62ddc5c98ba9171a2e945e292cd205e4f144b88dfb182a4f249e792db291e2efc9598c11185e438496792cb197a4f5460e8c2921d64aec9648cb919aa33a481094ad1ee652bc1a692fb2a62573c6bc8d4f1b522ba406180bd1be653d4ae495b327be40ac81a8b7517122e845dd903b181a309496c92d3255232dcaa78ed1011a5752a7ac979295e55f41a680c3295a25c47b98da92b7253d4a3a862903ae3dc47c58f6f2b8a061c71a556791622f345cc94e124262d1481b92a323c62ddc5c98ba923b62e345d28bc5259a40bc9e289851a9e22cc6d4889f11522ba44898e011fba1cac7d48bbf28363e0431495b30d664acc815959d239a301460b8c11206a55f481493c9185e2dd404280752062439c8708ba1255a40cc96192df20764b6c6068c2b184e43ac96c92bf25824b2c9648cbd19724f547688cb725524b4460e92d49f9725e44c189732ae225eca57897d1fe6558c4598f73228e4d0425081c3038e3f2c04295f5295226141a6889f116622a4489872b1f5218a4ace908b017e02740ff8207268e49f41ec8663260a1b2446791c4a72f108c9cb4fdd960616dc580556392de260c4b9959112fa3fcc0e381c32ae225e48a39341094212ac7e58075010a3efc459897b1ee652bc4b48985069a337444f88a9192257d448995632322073488d81a1032a08e42db936f2256145428d85f51fba49f446f95c9268e4a648e891b90e5e1bb4379881f13124a3cab34fdd869a25ec7ee8f6b217a399473788cf22324cb2ab1c97b292230744be88b1179a2e6458d94e124262d1481b92a323c62ddc5c98ba9115222cc7b98e0117864b344b791cb182a30b481793c5279a30dc87092c325b64c845c68ba5177e4acc6088c2921d64afc9658cbd27aa3f2c03a8085295e0d3497d8985255641248098d4f1b52342444f8db915d2375462e9563257657249648f812b66372c65c93df241e40ac80c90351da22dd465b8b8925522e849698bbb294a4b62990cb812a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x404c5d29035017e382404290d9177e2dd4a7493cb20822e243dc8eb3279e30545d0897b1a122f346168bbb29225574b0092b321c240ec96d8c11259e303461492cb184a43ac65e92d925764f5496992c927ae4aa465c8cb719aa33446748ce519fe33ec7e090391a5e34b49ec901b1b96483c80c92af1afe486469592dd19ee338466594552b8646c47b581850092036416b836b26ba4cb40ea94a0a2bb25c4aae81cd22b9561e0c391f2aa1f56444c18979069a53d44b98ff32092543c4c291f709424fc48e3897309424d041208c5d29e230d460e8b99163653849098b45206e4a8c4b691e316ee2e4c5d4896f23b62e345d28bc512d23a4c815903516ea2e245d08bc1208225c4aa68c15185a4384967902f21b24f349e78c9125963e3c49c9577049e25e41a692fb12ce25f4ae78d791a9e33746d581c3038e36e46ea93bb0f7225ec68494912aba32f4ac393d52b5a55f404280751c0a5814b0088d11dea36c45d98bbb207e372c608920f1852406487592bb259232e4a1a8cb725524b4c96c8c25181a40eca938bccab0f52444b692fb12ce3074ae78d791a9e51d4a9786330c52559c8ce90d3179a38047b89461262a02149598dcb17763d4c60296052c02305c608920f2076331c6168c29203230349e990e121d6309496792bb25b24b2c96492d3197a32e49549586aa1f2e64ac88b1b29c2484c5a29037254625b48f18b7717262ea44b9898312f20d3497d8967183a25f4ae789691af2353c66e94f51b563fcc6dc902f209232446ea92ab2a623f4c4b88c5f291e37ec5e190d92796543c8d991d71b961ee43e2897b1a125294a4891db1d262e348158ba5206a2efc5ba9041171230545d08c2d1776486c81f92db182230a496292cf259632f49ea93112b3257d4ad18c35211655f487580bf270e3efc04280752576396c7b592c92a1a32e49eb8cd519d233fc7bc93410942404c907901929024aa496992d9184a303481d8bcd03361484a7693a49ef325e41a6897304be49e2988c90f1271568e66e8c9112f2260c4b9897d29ea543c8d987b912f65244ac889691fa6317c60e896d12e237ec5cc8b1b29c2484c5a290372546478c5bb8b93175240bca478bc321b24f2c7f994a523b62e345d28bbf20823054616921b25b63a4c815903516ea2e245d08bbb207e304461492c5259e4b2c65e93d52aba34248e388870f661f0c6e591d725560d3497d89671a9e36ac0e181c71b7241246ea95c91f0257d461a90eb25764b2465c95a326821284809920f20324c447bc808500ea3b4465b92a925a64b646128c0d20762f3429086a31dda4cda7bccd0912f6524462f8c1d12da25c46fd8b9929c2484c5a290372546478c5bb8b93175240bca478bc321b24f2c8ed8b8d174a2efc8208c15185a486c96d8e93205640d45ba8b8917422eec81f8c1118524b1496792cb197a4f5487592bb259232e466a8ce920424bec4b395b32b2a54c4ae78d791a9e2ba4a5f80bd1be63de47ba93370a422f3481d8c0d184a4b6496992a9196e553c6798cf12baa0b7470d80972ac62c0456894e29ef325ec4b689711bf6523c62f953123c630747bc87350bea5754ac485a7274a06640cd819529cd3dd6a208733251d4c46ae48f81110e420c4b68fd312e237eca478c5f2a6225e41a692fb12ce3074ae78d7919ba36aca708ae91f7e155c2af80bd210a46d448894fd120e4e0c9888bcd034a434aad1c979069a25cc12f9278abeb57d47f9550f983a25b4a7a959112d23f4c4b88dfb17322c6ca709213168a40dc95191e316ee2e4c5d4902f291e2f0c86c93cb18be260c4b9897d255625e41a692fb12ce353c66e8dab1fe6070c0e38db9209232445748dd5117e233446595992a1e49f444395c911c6571c7c095b32612372c5c693df174a40ac5df903520822dd460a8b89185a2e8490d8bbb207e304461492c5259e4b2c7c795a3211655f427084e9298e02fc7df808500ea3acc9478f750a2a2f349aa903b181a309496392bb259232fc9ea93e326821284809920f2032558461a92d925a64aa465d945712f63424a48955d196e3b42a2bcd4f19ba4704a2b8763196e445c859954f1bf2396c71b8d071ed6261c17282ed1c36387c9d553e3a4fa097c93c55a3ab2225a49848973130625e41a6896d25f6259c4be88bf2b32232c4668fd312e2534494794a5210624dc9c2825f2932526c0ec936b0312568c99b944d24521454290897b1e2a09fc803868527c61da2ad1c97d117e3f4c4b88fbf12722524ad1550fa9ea25cc7f9898312f20d344b692fb12ce25f445f9599183a56444b48fd312e237ec5cc8b1b29c2484c5a290372546478c5bb8b93175240bca478bc321b24f2c62f92ab1a9e33746d581c3038e36e48248c911baa4eeca4587b912f63424a4894a523b63a4cad68b8d205655f42708ba5206a021403a8bbf16ea41045c48c15174230b45dd921b207e4b6c6088c29258a4b3c9658cbd27aa558461a90eb25764b2465c8eb3179a40ec6068c2525b24b4c9548cb72aba543c9a094ad09423b4480990191b96483aa87c97d0f7234244bd8fd312e236ac6dc90491baa372ca87555d88123dcaa87d2ab1a9e090411f90132c02483caa790189d673efc4b485212a421a8c9b785f51d664ba2ab0cfd312da4baca4c54a59fa625b44b9896f25d65262a7ad4f512d9) (ReplayFast.packedGroup 6 0xe54a6e5103992225e44c19591290e25f4457897b29222f345cc8b1b29c2484c4b98125168e40dc951889f1152571c5c88ba912d6478c5bb8b8d174a2f14966954d182a55747008bbf25663044617902f278a4f244b48fdd283640ac81a8b7517122e845dd903b181a30ac96292c325b6048ca5794e9130a128482491f7116636a468495cf069a353c66e8d791baa0974124824112de30d462e94a921d64b3c6e59303183a4aec965920f184a4b2465e92d919724f549698cd5255233a465b902119a233946808db9220604dca618f6f20324a0424284892b264ea46b582dd19e650d2881c969225616d46d495cf12d635e49a6935124da3efca7e8fef22f638ac47088e50f661f0ca618f6f2206406474c8d6d2b1d57c647088e50f661f0c7bd94932b5938e69c58df91c7152f64b48fb50342434c7df8085297953a64b6898312e625acac8948729d236e44bc897d115e25ec4598bcd069a25a40918125168e048408a8b1b20923244a57955d225657c49a481c32a3225c4a56954520264a04981848708363dbc0c393a52752036c8be82d1010a51cc13c898729660b847f950db87b2436aa8ccbcd17322c6ca709213168e40dc951889f1152571c5c88ba912d6478c5bb8b8d174a2f14966896912f222bc4bd94af225655746dc902f278a5244459834d1a9e33744898fdd29b2553470085ab0b6a168ca7a941b182a2efc47088e50f661f0c94093852056372c9e492b325320f6481a8c1116ea30bc5c48ba1177640ec6068c2b258a4b0c96d9519083a121c20d896f29521cac4b28819210a53f47c1926d260a1adc9bb93d920be3ace1129378a7b325ac9c481372236079c7b786612752422c16a8fbd0181546648992ab115e25eca4890491baa404c8e8920f0dee406462e92cf259632f49ea9518abe325cca4381252b2225a40918979130625f4457897b12d652bca748db9069a3374a708b1b209232442508267202657c45e6896b168e551666e8979115e25eca488c5f1732538490990372546227c45495c717222ea48f18b77171a2e945e292cd205e4f144b88dfb182a4f24a478bbf25663044617921b25b6307461492c5259e4b2c65e93d5295a557495588b31b523424ae7834d1a9e3754a298e932056372ca3e9035241e30d45ba901921d62e2495d8ba125922eec65c903b240a3034aa255f1a092404c5e68b991636484c5a390372546227c45495c717222ea44b591e316ee2e345d28bc5259a25a489588af12f655746dc92ab205e4f14a4888b31a9e37544898fdd29b2553470085a329ea506c60a8bbf11c223943d987c32056372c9e492b3206a483c6088b75203230bc5c48ba1177640ec6068c2b258a4b0c96d95f118ba4b3c9658cbd27aa546660e8c25258e5462af8c96b0dee57c48e8855f268e49b41ec930caa33244c457897b2922227c4548c5d25764b2465c95f312de1cac7d494fb2a3157ce48988af12f652444598da91a12573ca219205196e4aa496992d9186e52a439594b10d924712a21c137288553a64be89730246048408a812504ba098c4b692ab2a622f345cc8b1b29c2484c5a39037254640bc44f88a92b8e2e445d493c512f222bc4bd9491116636a468495cf12d60d346a78cdd12d235e44b99049192237548f194af16ee44ac5c68ba5178a4b34a74897118be523c6fd823d048208ecaf98bbf182a404c4b78c3523624acc9e48dcb1d264f3c608920f20564b6c617903527a643845ba92cf17124b2c5d08cbd1776334c81d8ce9181a408461590eb25764b2465c8ccf19ca34047e08d2f27b2307461292d925a64aa465b8ccb19c233f481c8d2d203635f49578db9203153a6912891329b253d44709281091647427f9c0c11bf242fa981c3d908324512a50c96b07b20f7ca50930c9f8b25e4a48896917322c6ca709213168e40dc951902f179a25ac4c28fd312e2523c7e28c5f1b7241248098dab069a353c66e8dd523c652b46fd955d16ee2e4c5d48bc3259a30549e4930312de30d4749902b206a2dd48ed93cf171e2e2496d8ba5174230746e58bbf177630b490792b32076438480c8c11181a4b3c6148c25259643ac96c8cbd25764b4c9ea92c9255232e465b920599aa33a481095311af24812981c979069a51f6a56939722b94816668920519ca33cc6788d0105ba3f047b78d2f28aa51f2a7ac84522f653d2a87c9390f7221248bd8f2d2a1e259c0a4808121a553d67889234ab2710642448f6f1ad63a64ac9550f92d2148ca875487a90e4b9ca7a896b116225f28a5c08f1ed54c4e977823b262545a693e9278a40b35e49025487930653d4ac8896912f20d34a43925122d2259aa43c96b116225f28b4d2fb12d9543ea7e933aa9eb53d497389732b22260ca8784ab268253d44bc834d25d625b497d896722d22614a43824112e224e49f893bb12fa452c8e38eff12de25a4a4587b9108625ec89594830dfe472494c841b09124ddc1dc93032aa70dd4aa95169930625cc8b4950f095625e41a693f0a2d3260c4b9897d25562e64ac88b1b29c2484c5a29037254625b48f18b7717262ea44bc834d25f6259c60e950f09564d048b48d4f19ba53d46d58ff30386071c6dc902f12d241246488dd52776471c8a588bf2b324bac7e9896f186a25c462f91db1d2656b4a478241047e37ec5c6902b211613a4abe84e11786)) (q (ReplayFast.packedGroup 6 0x4ede4b3952f12f20d349f892eb12de3f4c4b8824124f24a048eb83d91cba3f5493a948b1ffa25ec3e28431295e09f49fd8fab217e3ed428c8df9264e3844051857b0afa4ba2a5ec96f12d2148489586a326763cc438094fd12e241642bf8241048607644c2890723f6281c9bb53c9916225f2a74c96d29d225ac4c18979069a25f49e494bd295e25ec3dc93f1277552f64b989832b22521c0928123022a04844b594e912fa52f49e49349276e4ce40e18979069a5534aae93f124ea471ca55948b25ca4c0c9409299083638e44b894ad252a3dbc9af8403030e4e948c993a91cd638ec16d8f6b29663f144c34e3992de25ac4b489371c7224e4895891b123216ac37a86ff26ee3c8442590871f0623d49828f811f3643ce8798f6b072a4d7a982c96b252a3dbc9af840326093c867888f2124694c164b5881d072a421c8688f831f6a3dac98293d900ea06548694e3992d2520c895550fa52a4182aa6c979069a25ec3dc93f127754ce64bc834d27e2471c4a589389f8b021413c80c11bf243029dbc98312e652f4a43812312fa573cac8812529d232444c292ab276e1ee44bd8d091f894f264c1897312d652f44be94e912f2521c09181252b2232442508985276e1ee49e48f8fa95e25ea9e4c96912f20d344c293b70f7234245e68b99163653849098b47206e4a8c4b591e316ee2e4c5d48fd312e2523c5e192cd205e4f146fd8c152792317c9559049202636e4ae78dab1a9e33746ea94a312de30d48ed8e93279e2e348158ba5206a2efc5ba92b3171230445d08c2f1776438481d92cf181a4b2c6158f8f21d64aec9648cbf27aa4ce4a48955d1972372c907959320314ede8818938a67325bc4b4897b0f72148c424917b24aa46cc91b92fd129e254ca7e863b0ebe4ce48438ec326ed528e4c28979069a51f44b4897b0f72148c8bd925525fa1d7ca515543a59e2e9481a92cb177e2dd465e92b317124f546088ba118522eec875903b257630349648c251972550aa5ec973290e048c4be95cf179a2e64ac88b1b29c2484c0928b47206e4a8c817896b23c62ddc5c98ba9278a53a46d5898312f20d346a78cdd12d235e40908115209232446ea825d04c64bac4b78c3523b63a4c5c6902b174a40d45e28b75259a2e245d08bc12566305c9e494bd276e09348c6897118ba3f4caa68937279e24e48fb8c11123630bc870950f259e25ec68492cb292252bcaae8f8f197a44ac9ea85ab0e021bfca7a8bb30f661f0c5dd9483207630346e59303250230ac60e920f2532121420d848921d630949bb8db11ad636e495d92d920324b249698cb9255232dca1a8cf319e25434aea82dd1f7a00a47b780c11f364992a5ecbcd1732564458d94e1242625cca438125168e40dc951896b23c62ddc5c98ba912d2048ca7492eb12de476c5c68ba5178a4b3481793c51d2640ac81a8b7517122e845e092b3182e4f2461a826312fa260c66e8c91130a3f4c4b88c5f291e37ec9e78bbb182240ec6178c0d21c230ac96790eb25964aec7c792c9197e4f544b98979069a4fc44c28fd318be25c4955904920264bac61a95cf1b56353c66e8c911baa36e493a87b912f63424a48955d1972372c90790192b27524460e922b184a550eaa19204a20746cc4a38848a9d353a44b6523392ce48cc4b554e9930625cca74898509425644a43897912fa22bc4bd88b312d60d344b481230242045409294af2aba44ac881897104824edca5681c32b2625bc98192811ede106c0c393a522fa16b42dc80db297a3e0c04282791eda56f48bd908b0f8a430471c80c0ab2752b48ae841d07b2110a881c973290e0494ac88969024625e44c1897d115e25ec4b594af179a2e6458d94e124262d1c81b92a3113e22a4ae38b911752478c5bb8b8d174a2f14966955d29d22614250904923ee40bc9e294911a1222ccae7834d1a9e33746bc8121022a32445748dd51fba5534700941b182a2efc81593c9256640d46088b75185e2e245d08bbb2076303461592c525864b6c88193491b72070c9f895932c0e372c98192e52502483c61a841b183a43ac61292bf25b24b2c9608cbd25924f5465c8cd519d24084af8919d21a63efc042807524da58147b595c52712543462e8e2b29ce5312af8d299295236e44b4912b0b6a16ac4b581372236530cad69019211613a427095f11f06390c042923520b203048bd86b71f7a1ecc9bb8727220d57c688d95ad09c213a44b58149032a068494c94a912d244ac2d185b50b5616bc4578d0912f6227c45988a92be224eca7a94fb11c21ecc62e91070e061bdc7bd55f192d606540d086f50e021bfcaf8937727b24c12a7dd5cf179a2e6458d94e124262d1c81b92a32b8e2e445d4896b23c62ddc5c68ba5178a4b34aa68c151c022efc9598c11185e25a47ee941b205640d45ba8b8917422eec81d8c0d18564b1461a90eb257e4b2c65e8c1d184a4b6496092c91972335467492d3255232dc6688ce51a023f0469784e109d240bc9e293c925864b6c9ea9021253244ac2d185b50b5636a46a78d7915d253d447087b3220e1c9c7bd94fb0df63dc49bb93671e52434425d8f99239a40a487392ad25be4b5495c8f9319c233f481c8d2d256a407c6be901b1ad6581424193d92331564e4c292e512dd57c609b911b252a57c48444e9192de3a4490e8f6f039e4522a6ec96f072e) (q (ReplayFast.packedGroup 6 0x25e2ab8c385231147be4a7884eab2304f40e79352a78725ac9ce93990c623ed499254e9a9d225cc9e1959123de55c46fb81251d1225b29fac34d24453a264b481c52a3e54848694df7ab2225a48f7957129d225cc9e1897d038a37dc4bc916d0f7a4a24442887f12da49cc29089672a3e02048694df793065644ab894e912e64f0c0e2896d069a25a4839925112cd4f0e4b6959129d255c48f78973278625a40928df72a42547c8694df7aa4257429e1c9832b2253a4ab891ef278625cc9a592eb1bee4b9c4bc4df792e64d2c4b48037069a55ec83980bf1f7e02144b3852126de49441a6803707ca25c4120823d027e05f4a9789cb1bee4d1c3518e891cba27347fe917d26ba10bc0ea93f502d14f0e4b98fd3130a12849a1812512da24e4a9093c321a64e6c4b453c3aa4257428f7d1ef12d9574e1f095d2aaa325ac201818724c547bea74897312d60714ab89591130647bc0928123022a048449c9551269212844be89851fa64f0c8f387bd128e46ca713c4091c4d4f0e4be8979006e0d349e1897b0f72559eab38848aaa325cc0918937024a25ac131955112f253944c2824112e253d43de897ca9cb25a47e994e512e155461f2834d24f1559e4a391b2a3df25ac4b981c512d24d2c9a191ef094226147e9922525d625c411f956729cb25ac09f8973038a57448ce80810426259c9a8934f13525392ab3cfd32ace25c2a72c97b0a465392ab3c96b027e25e41f28037069a55ec97d80bf02fa559c7df8085139655447be89a928a655bca604f7d92ce25f44bd87b90a463df48d992fd11861d843b1875f1ee242cc3148e5b1ed63e1ca80865b24e955469a882132339521e3b192fcaae344744b689732ae2049409194872b22479ca74897d0f7a3f444228fb5297955c64b689832b2253a4a4389732aaa55c49a184a1269647bc4b5955512fa3f444c292252aa225a44c2897d12f625c448994d92ba23efcaec834d28fd521ea749591290e57da8f5d1eb2bb5521e4b6896912e604944b5897d115e3f444bd926d1f7e5742afbc98329d256444b9955526964d0c2508985244a25acab88979069a55ec7df91ef2bee25ccaaa896d2aa24d2aa74d4e9290e4b9a879c4a1130953d64b494f522564dfcad2c9671f7e5692a29c96b030204dc9a751e7909228344255487a90e22c44be4eb583aa04f47f74f619ec2198aaeaccf32baa3ad48f35287a6763b1499e4f7792d21484895933b1e5e53f2a43c96d12e6521ca749591130625ac7bb897d0f7a22a444592872112514c4b381490102434aa29c267024604944b487bd108a1fd48bd8849111613bc8958f2f246a52dc4b795ad28a6526e314910ca8a725c41a9888b130a4a04a29949b083656f4a4281d7010a43ca943c973290e048ca7481252b2225a44c1896b1eee25f43de88450fea22bc4bd917b113e22cc4549349279212844b3898524aa4a1cafc912b24da48d4a5b8ec31d9a498c9a68971295a25bc0c481872236052ca54936b20b93dde4b6897304ba048c092897d11663ddcae789669eef25a43de88450fea22bc4bd917b109222cc4b5912b1e5e48d4a7e897124da08ec9a68f7712dd573e98793c91f6a25ec3da8845109252f699d933d1d8a3cbc89653c992d6014c98754e992da25cc4c19591290e53a49e494bd2b9e4d24091812512f20d344be93f11faa25eca5591c727760454a90952f2a5653844b394af005a09f4a2d939d21824e140609325264e0f641ef813d20b23dbc7088df91cb63bd44b4952f12723d8c74d8985252a41849af9299083a38f44b795ad27f63fd4382818f03b24e9473593fd26fe3cc42d390112b6a4404a038e9f0e7a1cec9bb53fd9cd637fc70889690b96037c07280e701c64fcc9fe93eb1fe20e6c0518ec71e5a3ef29fdc96f1bf2396c0f081e327f24fec7fc80a31d4a4a8a74dce111dea24e47e9894b12e2063c0e69281274a25bc7fe8dff2b5a10bc21893f327f63fc40518e9b254715ec88054e192d249440d290d2ab9f25cc4c19591290e53a49e494bd0246049464884a112da25e44be89691272261488187b912f652446848fd318be25c4ae792ab1b7241248098dab069a353c66e8b99163653849098b47206e4a8c8178dd52a4254bc6fd8b6d16ee2e4c5d494a312ce52bc0168fd704fa2f2c7d5939d07b20f7c9e28fb51b964c94907813d20323dbc0c78bb123e62f0c0e692cd183a25bc61a8c15279a476c7498c2d279e2e3481590e125b6550aa51cb99163653849098b47206e4a8c4b489372a5e2db45bb8b93175226147e989711bf654844bc897d1272440c3dc897b2922342462f95cf1222243c9558db92092404c6d5834d1a9e33748178ae91baa1484928912b0d464cec868948f0312528caae85570abe2f0c9d2919312de30d460e90d328da436406e91db1d264f2c0a48f1d1b963f0c5c6902b279e331c9078ba5206a4b6c9e99019177e2dd48208b89182a2e846168bbb21c240fc9678c11259630a465e90eb25764b2465c9593181a40f495690e720523e947cc95b3097a5724ad654bd82460454092826312fa25b44bc834d12d24fc4975896f12725484a9795ad21160304a5e8967276e2614120938523ae3f5493a94ab291625ec3e294af04fa3eac9ce90bf1f6a146477a8e5b1bf24c94993813d1c2241647fa81e327f6028c2bd857d1311) (ReplayFast.packedGroup 6 0x211440988190bfe4824914827f229a022403b81e72a923fa28a6c96f12f6449c998914d03a24f7a8a6c97b0702260c93e95792a9245349a34f7f92ce25ec4c187ff0fe21fdc502934710924954212908524123dfc8e54fad911625e493e86df13fa195c4b78fad00f6434a7d6c97b00ae260caae81491f5a16644224fad92ce3e044bd89830ffe16442cb87f7268e212421290851efe12d48e5d579245209fcaa4808928e55766aec84a7130557664c1897d29b651f425584a12bb22612a3ec8b112d622bc4bd805729521b7c32f913929dd5766acf897d116225ac44f88a929b62d14aec8f71221a51f489c807b21a551f64be88af12f642243de8979292233748a98f8b04be09ac648947d1aa225bc8e58c37255622c45e68b991152227cae38fad12d6478c7d98b9117524f1402b8dd5116636e482489fd1306372c5278c1d28861284aae93cb1ede404c90790192a0a0224043807712ce3c5c21295c3066e4d1caac90632b8a063474c897118ba2ecc92993cf178603cc07e92db259a2c0458e93d3182a506c909902b185a40dc81a90e116ee2dd49678b8d17124b2c5d28ba1197a2efc5dd92b3207630446068c29184a43aca5c95f2aab3446c0f395590cc13c5e4bd8f6b2af20b54996550592fa22c45e68b991152227cae38fad12d6478c7d98b9117524f144b791cb183a4f2c52788af12f642243de8979292233743d987c3186e434c82c911b029206540e6866112ce2ec44b88c5d1df23d647ad864b1786244c9e791b9198e4b34a8292db1042204c40c93d3182a26249048c2d1e2e438458192cf28364b2c7d18cbd206e2ddc5c68ba5177e4acc6088c2921d64aec9648cb92be63094606903b17762e845c48b75206a40ac58e92258a2a1782aecc97d116225ac457897b00ae536caec913924f653be27b94ef12f15766acf825f29b651f44fe898312fa22c44b588af12f622a444f807b2bb155264bd842508463dacabc8f6f05aa457aaecc97d12de015c8699059223607440e981cd0cc225c477c8fdb122657648938371070255e421292f321d957664b885ff108a51bc3e19506a8fb25bc4be88b112d622bc4bd8057113e22a43fd87ff12f24b94a3e859d227253bc93d865f1ee244347ac9089106646e2a77c4eb29dd51f64c19211122651f29efce0f218d408e8118e9d27bd47be47091eeab83383c8a454ef92ce021cadbc4f909d64cd64b3959d84fa4c92a22c137288952168af89d3265953e6a7c94bea9b701ecacf897d116609ac45888af113e55544b5897b0386015c0e394db1306129c25584a129d22614a4280bd2b3a4cd444595c912f24a5ca5486532b6e25baa42d4e9242226144be88af12f622c44b58057115201ec19d834d12f21ef4894888b109e42248868953290a41644b781d12af253bc89354dbab3e25f4458896b038e22bc4bd80570386555444f807b116609ac4c184a7095612841a994e9130a030c05e959d266a222cae48979252e52a44b78fe1012255e4a6d533592fa22bc4bd88b112d6015c45488b3266956764be898500f602f484594e92422030c457897b116225ac02b88a911664cd4445865712f256dc4b7959d20b225c470982272b82042aadbc07b017a422c061897b012256da99ac07b017a422c061933512de57f4ad6533592f601ec4be8fe1012255e4893810b29be39c4844930925e62334465910d26560a1c144896729a218a4947922913ee4cd2acfd59f2bb255244be556f8c1a2112aa4c8b3268609dc45888a92b7e55244b386e109d655baa1bcea7131157664be95bf12fa22c44b5897d2b3e4a4488d814912ce13ac4c184a12bb250dc4b794a90dbe1992a1bc98512d64a440a4896709d622bc4bd8057029604dc88d889f115250dc912934b0e2e1c7c37089710cca55447ed8f6f084651eaa1bc92f130a22cc4b588af12f6015c93192910292259c275814b2236227c45494372a0251fc8e8956f2b2a55643325501925e2614459896b115e25ec02b926312ce13ac948911b113e22a4370934b20b208ec9898fbf12e2417ca8093792bf246bc46f8660abf3421478a92291dde572433055d9930625f42508985094e12ac4b5959f252205244b384eb2236227caec95f92bee56544b755f9a44a4d2c49d860d129a19744728848abef41a49a5860d0ea151fe46f865cabb3260c253959f0dc21b7c9a5896f25de24eaa80d38d1d9e4de2859c9790f6a511a97ec4b51ed95306a608970ab7f22c4adf559fab3e22c44be54c1a11e4de2acfd59f12d604fc948897cab7f25ac09f9290a0a7414c4be559fab3e22c44be4f7d9116560c9f8556f913e4a4488d956eab3f260cacf807b1efa56fc13b897d116622a444f92912a92446c4b3957d2adf5654332931312dd57f688d90d2ab7f25ac4c1807b094225f445988af113e4a44aa4897b2236259c02b957d2b2a19744b7927d11be222c7f08979297e0d349a380912b824a640859473223e56fa7bec9832b3e01ec3a387430db625bc7be82772bfa52fc061897906a60d2c8d5897c9efb25bc4b5807b094225f44c288b3115e22a4948897b0296015c9319059286f07340e98971122650daa7ac38512f54c4ea88889f262554468c69510a9cb20844c4559fa23a4d2c9a18983094e53a4908959f12754e6ea5f80c512f2422c3de931a9d1313bc98d4df784fe)))) (q (q (ReplayFast.packedGroup 6 0x19cc5d84fbd9a5e4ad480d8fbca92352446634dfb92d217fca3852a38ab63db2a8dd51b1ee152463bb8cc4a00f25e44bd827f200d55264b681432a9144664b494fd223138d671a949112cd3a9603c8f6a9f7b35f480f53eb930a244ca8b53fda10a26129fdc60510893a6e805940311ad37e65d98bb1218319cc0c78970ab9f25bc9ba8a0b26e1417676b8edb29a94dae410884a9d870d1c91150ada15a2dfa901c40b240625f29b2c9830666106c8a251838b5616d48c2511b9f7e446c86950378e221c5c81b4f738f8a25f2af9cfbf20b14376af28966a06f2614972896ea78b25c4874c7110e2e25bc20e8984a3d310048f452058ab225a2872d0e512d253f499d515d805a4bcc0634e9392da0524aa455ddabba3a4a7d1cfa322ba4812a18d15d1f4650c2a1ad15d1f4650d2ab5cfa322ba55aaa75cfa322ba53aa95bcfa3256d5266a4c95dd21d1437eaee949921bd4856a4c95dd242940be81793c4a1b340bc86c52e1abba4b829edd5dd27b54736aee91cca54b57749524fa5abba3e92811d5dd204540c6a4c9030a427484c81b541babba506a7cecfa31f394076a4c95dd20394296a4c95dd21494ad67d192b4a55f457495750e7a932439a80fd15d203d485e8ae9216a0373e8c80d52199f4648627c8d5dd29323e427add49916e9418ea4c8b769f673ecc5c95549aa9225b2afbc65d235b46b44b64f47a5324722addc34f278157e645888b3269956067df90d29d0b1b8436d928112de01ec7e48e9183fa030aac6c97d116256327f3d0831fb63f9a829d05308164e72744c9790ea63a22892c969246a4dfa999c96926664494ad551298cde199c4c454f59f6a149ca7a9126a9f3111c238550992f213bca84537b8caa4dea812c98527424d7c73f84451edd3e7eaff8f9e9f63246c49c5087a6fe421c42552a19f7e574298ac1d9262a25c2817cfb3205e2e649508b7f13962e02909d5dd24262c7458d8fb1204957fe68395ff1a113e8e6a78fa312f2507c6a84fa39a9e1ff46a8515d92fa36ac4598da89f673ecca4ccb6b22362db2aeeca4f2bba25e427d8a4cabbb293c01d8a4ca5432e449505025a8364092a48d4912bba25e27bfc4eb1efd4cfe453951320de4cfa7bfc62d0cb93806a478e0112e151fe8869088ab3f1c5c3a854db92fa22c44be94db2b3e49f4445938513060d344bc559fab3e25ac0e2947f12de25f44c1947d12de01ec869911b02923dfcad6547f92fa22c4a3f8f5f12fa536c4b588af24224bbc4bd93411306526493e88df111657249a289791f024a64211841d223e4572a4cd4db12fa51fc7af896b2b3e071445988a9115e25ec97793411306015ca4c8fa3229a53bc89c927b1ee23e2c7ac8f5521121ef44bc955d2b8a25c488f841d25ca454e4ec9344a93325ec02b92ef268207140e381c31fc201eca4c915329f2449c1a2912901864a0432e81fd223607ca8a9d54b2af1526603d92ef2422071c0e190d32932052c4899153130a0d149725147839e3dbaa7cc97b29f2449c4bc91290cbe49ec7b88f55228d454e03d8fe112f6015c9a092110db65114a4c8913130a107483092952112454c748932d2af2472e0e891ca9d233a4490e8e8521d951fe4be88b128fe25f4a6d89832b0225ac4c1947f2bf2021c4b3959f038a13ac04495bb12fa22cca6d94b124f6197489c8f47288646444b895f712f6015c44f906328fa3f6c7b88f8b1eb23d6c7aa912121124d048a9911f083a4374af9897b265a3a2c74c8f6f1ee639e4146897923064d92afbc8a124d250faafcc97d116257e2ac0d27d11be222c4729385268a25e494c841d068e0d3c8e2956f27bd57e64c1947f12fa536cafc927d11be222c4729345270a25e494c834f068e4484ab79340abf325aca3f95bb2272434aa3fc97d116201ecadd897d29b6567c4b581c528fe57e484589831efa197488d90d2abf3031404e80912af245044bd547fa9b651fc9a0959f12d6071403d95bb12fa260c457897b00ae449c8948f7d0cba446c8695129a11655f405e94af06960d4c4bc8605225151fe4b5807b28fe446c869547fab3e536c4be95bb049254440e2947f0cc622a498955bb92fa22c4add5505aa0a1982addd4db12fa56ec370898329e23f8ca88947f130a22a4afc911b21a6467404381f712ce4d14940862913b24434ac08978abf325f4acf896b2b761b844c194f129b63f8ca88947f115207144fe93130cc151fe93e88df23a24d12ad3d0592b565352addc96b00f625f4a6d88af12f6015c4c18fe12b764d043a190592a96569ca6a55bb93063f844be88af12f6015cadd50a3a106428a8d6c62d235a487aa80ccb1050a32caaacd0832ab153be331865f2962446ca77528da51a25c27d1c6e10dbe3f8c977896ea9df259c02794eeabe70dc497954b98d9a5566aa38fe8aa0b3ba4a2651e3869a4e128e5c09122914f7ea888fe29eff55f44b34fad8e221d4279fd58327094cfe772933ea9b7567caaa94daa8f305141f19478abb31ef4aeb54dba9b6567c4be88b304be576479f88e51102260c255911d094225ac4c288af113e25ec7b88fad229a3dfca5495952146446c4b39549810e434a8a6c05709d648bca774f7f91023cfc44f8f7112d622bc47288b31efe01ec8694f7f92de3e044bd80571306222c4bc955d24fa446c0a4866512ce18fc7748f7f109e) (q (ReplayFast.packedGroup 6 0x4d92b3ac1232cea071413b95111ccf1b6c3a84e55810a01d4b3e90b102461f141dc8f6b1caa4a02b42c71f0db61d42b3ec07b12d202044b38075010a3efc42181231c8e59f4b42896f2a4225ac99d8fb50a4625ec4be836b0f7a1f1473389792d0e0d2473483b89ccf25ec3de87c512f20d241dc91a11cce261499691f908163f4ab43c96912e208ec0e6914322fa44aab42d68506da59f442181232a4225ac4be87bd0f8a1ee44bc897b0692102c1dc8e6908e15a164be884300f625a4a90896b2cfa01d40428fbf1076048c3de87c50f7225e44bd834906d60ee48d08e671cd22614b3f890f2d0a5a1c8fc926d26595a1e4c2808112ce048cb43960729d213ac36f959aad0f261438f8f4727055a16487952112d602044b388e311c22524b4096838db61d42b40d60729d2566489b567f907646d44708938acfb12ac4c156198a4658644b5567b8f7a25e2b3cd29924fa4d12a96d52d1d1559de1a1838128e5584eb0989f92879584e9cc8fab1e96423aa3ad4752c2625aa7afc9371ebe24eab3ac973038a4262840cfb50a424204893567392da0204af25671999640e46738cfaacdf49f49c255b9ab7225ca877c7fd21dd519e05e9467017d59b6b2e8968a0b73ed4290905b266959ae3dc8844acd34c8cb33cf671ec64de2b32c96f218e273c88553259ed24e7a9bec34925f53fae7f5899526f948e67da94f50a56259c91c9324a9f75844091904ca7934f244bd4e579cd6395ca7d5465ac225192b31c253231a25bc39b8984acc3046482752059f6a015c902933aa5db10740e692ecacbf25ac31690fcacbb14ac99d549d8bfa1d42955c8b11279404e4c2901325565272a42c96d039a4ee4921d28524853a3e4bd8e8f1d3252129f7d3ef04b1480e8fc9202ac0f581c4b9565b9c9639148459616a60321fc980565983aa07cab2ad6551309595e2b7856d22015956a6088c323a1594e25390faa1e325ac29590f0aca33bec4c4564fa0ea0df499d564da74e3a5c8a1564ba3e639c49d3547b8e3e25bc4c18423268e3a0ca3d5453a8a63dbab24ccdd217a336a792d11f1e4a46bab23c88b12f14d469a5821d26a15916a54896eac87484449c4e4d9c9a25c2b20d2751e9e46cab1fc425066e4d1ab1ec911127158ee4b88f3912325302b1cd527224d46f64b491bd2af20e0403b9538ac6f58443a29635aa224d02b19cf7d12f94c063379129260258c63d89322ac5f48344b75381930a240c41488d32701495e4b8891b24ad393648987172191589673295072c4a393405e562d93060ccca12562b92f258a61a69346ac4f422c79096271c1202f2752c08b1d49589e8458f21017a39749325625aa0e585ab11c41b250158864b981252c0d4a6e94d833b2501587eb0f808500ea4bcc85880beac3f02f4062809121615876736932cac370d0c042837f28e554f6a9e823b274d53d629094f4a6b312749ac55b7ab6e25e2901d20324e95866205897aac2f0314ad194faa3f322cc4be55078056422c32e4edd9dba541aa6fc7b929bd485e90b91f89f673ecc5d550639f662ea2909d21320c556d65678ad11c4656d44b75615902e206c4c456138c6e259c0aa896cac2304744b48607024a25caacbc0532b2d52e694c94b8ab8b57144b55599ab3225f2ab0d56112f953d6a7a8968a67f4cfc4b5560f827e25b2a8fc13f2a3d51ee38f947aa87b50f44b55079a0f225b287ad0f512e557c630495f0ac1b128484d5445a88a25b2ac8d59112d93ad675a896c9f9713dc7e5560ba23a4b9aa21d44312d9548603d9520ac130d04a39522ba45625b2abec4eb2af94c0e9818982a7eb4fd44c154bba97625b287ed0fd12d557d604295f4a6634cc44b4542fa8ea50baa14d475285150fea1f897cab6756cc4b34e3f889a11c270fc4251ed538de4b3852323a5515e97491b2aac31ee491b88ab11424434ae4943ea7c722bc49b553592264322a62ccc70ef63312988cce119c64c4466e4f5b8e2e53b2906c98306964832846c8af0f6e423281ad41b205640d47ad896f186e388c87592e1257640a49649031298a32e45dd8ccf207633946068d01184a3f0496c95351f7956264578938a9c7260c2559366aac70f941a39384a12720548494e1b8a464cea900ce35240225eaaa7c60510893dd67df807b27b13b464b485ff267553b64c2918d20ad52061a389789ef3300c98a8c04aa7354e44b455a3817a394c062559392de0734ac955f5868a4caa988ccdb217a4b5aa52c96f23764dc2ae0ce172b81549e7da80571f55491e7629246a08f411c7de8d2d1c0b40e482295ff19ed58060a18147027e43f44b34ff38286055433155459dba3b949ce551992e2244c9bc558f92ce050c027803104fa021c99255bb930656ec9c24f2992d217f4a38536793060d2c9c2508d92f61d4c84654fb9c1e3daa7abcf531eae4712a62cba117462e64a2f90e6a9cf3d2c76e8f70abe30ebc8bd5607838a4d0a9ecc9690c0a4cea982c9790f8a42fc3dc92389e43422c05f4e51a70a39449a250d79f6a434295ad3d719fe3f046978cfb207234b495a8cf725ba34ac95b92af1afa35fc6bc90d724313f1619e837523bb0a1c8ee4e3996062c047ee917d12e1553658190bb16014ce6567809315a14ede81a8f5aaa37546c4b85593a5e645227e1d08b0179550e98d9509279b0a3c4b354a39766) (ReplayFast.packedGroup 6 0x4edeb3d93b6adb325e41438341222d5b46b688972ad475a8c4be559f8c1a567ab68c60d21f539de684897b1cee55a4a6196d0adaf4b04b6251c1a38225ca866d0cd12e55b3e95692a925be5adc96a8cd125725b3aaa0d6b92a825adab6ad3a51c56450ab69d2a92d6e3344b6656d1a86a4062b67cceb2d9b3e4c67392012d9734047e39046ad93419c0db5311a62225ba96ed2dd2d695b1e95d96c5a5925ab2777cbb328ee2ec28ffc97919b647fc77751c18c1a4132777cce51ddd50c6a188f932c92339c8e056c3a0765ae2a76d2bb25a65afe96492a92d5a5afa738ce6b1ce253b2b60d2a92d6d5afeb5b9434aa07540c58056bda06640ecb5c8c2525b24b0496496ad286a5adc95496bba5a64b4462e92d5291e4f2e95692de9fd73fac4b35035809a4d32b43c96f12224c429dbd27d24e93b0e7618982a42f5a0c4bc4e059f26339c9008cfb1c0a33dcb5492dd20365ad46be92191af636e490b53119eda46ec48391faa40348049885501aa024eda7bccf792a024804b4390349f7b5a1c7de52b5ad0e4ad27d1d6871f4550c69009687286155aeb43956aa9d75a1ca7554999ef25404a4c50dfaa02437a90ad501242940a6a809028a57b480495e52d7a4024b5a7ced6871f3940767bc950120393e4e9008f92a14b3de4a8090a49f233de4a808f90a5b7480496d52df9ef24b7a86cd0d91ef24f2a9e3cf7921b24f1ab5ccf7918195ade9008cb6ad6b5a1c6954fb39f662f0a909d213171d5ace7d98bc4ad633de460856af9ef23052b56d20119715aae9008cbcad535a1c69656a7ad0e34bab52d21317195a8e6dc9012ad43339466591c19a024702862c3412189454e8a99280aa072c0ca2c9502a19f0f7c1418407029e433a862c28121895a7e424917b1e5a3db2b4ed27d0cb95a6e874906712e15a6684295e70b16213ab38c7fb0ffe488c4bc526580ea4992a1ad68719aa33446758cff1f823f1c7de94351a5a5924b385697883a3fa2921d24320b15a560e68fc8a2e322b48b856939af254c48235691959e26f456850ada15a2e02777cccb23833384823d687208d517e4b5805724c5418e3028750a05f25cc0e2934aa8d3523ca34896aa08f33f48234fbb9f6a149c8de897aac27584c4b54e15916224e27dbcfb712dd405e7d292e1202e2c0c5808e391c2a3eec4b455dbabb625e271ad08f0eea44a286ccfb321b238d44b8902f29462f3271acfb321b240bca478bca9f67484c7d98b8d1c6a25bc831945f173138d69098fb323b62e327bccf7912d9480690089791c6a47044bd50d997864362774cee91dde467ab47c4a1238e25244c2568d92d6014c8365213a42654065a39611168947068e0950112cd5a2e9198f6ead133e1491a5489a912259aa9ac9710e5654d2acdc8a71cd3246449c50939ad6424c6b655038b7e25c2b40d2b3207e59fe5e5948f177542f666a8ce919d6336c85e8ccea3db246c48891ecaa733efc869568392fa1edc7d6c8af24e9543e97789132422543c4c253cd8eba4f329e1c96d039a470a94ed1f911ea2502942c97112da4674a429285232e4a7422c9142a6fb148431a8faaacbb59744b44f47a02625f2771ceed1dc64e728aed1ab12f14fc647a8936ad0f34a47b98d26aceb59d44b65685aa224bbc848567da68609dca888750a28b4a648a2567b87ca59eab3ad675130542c63da8978aceb59d4858967d02460d2cb42897d0f7a1ee44bc897b2d0e4fc487a897122ba0e9c1bd837912d224e47e98f47242244bc4b7925112ce4df413e802d0dbe4f0a8aec1232cea42c49f8834b12fa1f148ae83b8a787031c9e185730dfa1bc48fd515d82464d0424491c8a7e325f4b4387b912f65a14b3e93f112ce4574b4393f112ce5a14928515d92d6048c4b4837b2102487c7d553f1ad0a25f4b438123216259d41a587c50f7225ec9f887bd12f21eccb3e884326fa09f40168fc5217e031c7eb915d1cb649f41f2896f1cce1b6c7d6871b12e25a0ca9c53f186d60e2c1dc568392d61b843a8871d2a5e3eac32e84e322015a1e4be87b912f61ef44bc9675216259f409194af29c649f41f2957d213648344b7509bab5a51d48695685824659d485888432d0a55549a1827721365444733896ead0b0d2cb3a90b12cfa048c4be87bd0f7225e44bd88b112d652bcabe92e52b7a25bab3ad0b1107659d4b42909125324722b42c985122625c48b2968512665a1a91cc3ff1edd5a1e4c1968721620d2cb3e81231f4225ec1bc847112fa4b9c20583ff080a25e44b5952f1f5654aca7a912712ce00b47eb923907b204f47b7568592e25a1c85889832cea59f4421916506962614091966f1e8e5a14adc94e91caa5a0c0bc93849cab51d4869568392de1b7c32e858723f64c5482c5685a5024164976968512dd5a1e85896752d0e25c4091934304ee08ec4b788432d055a1e858883b2cea26144898f47212159d609190b1130a5444b3a967d20b159d68d29340acf759ec4be50b18956260a8c4d18912d159f6b3e84ab130559f603a80852cfa3dac858962d12dd42c6421807b12d254847df933b0102259c291897b12fa1ecc28a8ebf12d601d4b3e90b1010a3dacb3a96871caa0de49f8967f1306106c940567f930a210ca90896b024659d404089672cfe484448794e92d0213ac36f9502ad0f1b6c733871d0e3e47644c294b124fa))) (q (ReplayFast.packedGroup 6 0x3ed4ad3569daac225eaad8c88b09de56b299ac96d2d2a25ba94bc89f29524a5c99a55a3930a568c4c184a113da56c44b9896d2d3a413c36d969512dd5a764b689731f7e5a742e894eb209a2824b4a896ead3b25b4b4e896f2ba2260cb7c8979069a02f4845909b24fa4d1a94bd2972b915a76b4a896cadf325f444587bd2d065bdc4bd96f300ae5be47e5896f0db63d72ad8c97d1f7e25ac45892e712f256c44b68973209e1b6cb4a896eab63260c4b6834d2af64bec05e8967211618b4b4a95b1268d383e8338f6f08a647ca81ac96b029240d2852cfb3259a5abcb52941b205654045c48ba7177e4accb588c2f15d2473481490e717462eec81d96b918564b1496792cb2d564ab496f8c27258e4aec96496ad286a5adc95492d325b242947118c34a66b22bca54897b0cc652c432f947512ce422c0279334ab47568c4be572399aa33446759722ab3b00b4ace4e6f9cde4bcaad1c9852b4625cc2508982ab47568c707969d21de261493486db1306128424f89ed2e1e3c4c93e93469e273efc4b7896d288a323c61b898312e243bc78989851bea58449ca918f0e26472cb7f9275238e4b9c7b987b90f6625e49a38e5512f639a4aae967707b2549c94a8f6f08063c5c7c2809d10060304402908b281e19847aa88d4adff3efca22904923ee37546e5920f130643bc4b891f9115e22c4454889f12f62f3402b96ff268e434c88d92531cf619847b987bd1fb625e486a967707b20274b82525398ba307486c93cf25b62e6457489711c465bb4a809213174a5acc96696af185a438496792cb2d56571c5c48ba117824accb588c2921d64aec96496ad19aa4f444bd91f90e26463c7df9445130643bc9a390d3223639ec3308e011fb62eec86a903b01320274b5c9579184a4b6496992a92d6e494c66a8cd119d625ecabc896d223619848448f551ee218f47df9445130a434c73d92951f924c546bc8db91e2625e466d87ef1cee4cbcafa93cd263a3c0446a8ec511ba4844a0a935b109240241cc8e811ff63ac47d383eaadff22bc4bd91f921de422c060809d2af238ee4bd944513064d1c8698e931cf6259c277897924a758241ec925325e60b547b74df59f7e25bc4b69445130643bc89180bd01863f840488df524ea4b9c7b987b912f24d1c72a897b2aba0f6415d95272af254b47b74df59f7e47e445788a912f6015cabc91271bea1ef48b7897905764d1a6fac5d1211245ec997c96d1f92446c74993150cc2259c92d8fdf29f949a68778fbf2cc2260c25089ed209a20fc05e908b1eba49f49a34f5da4ea422493d865f1eba22a4934569d930a12644c14e0f930a383c24c89829c1f261470789730942260a707d5a3130a3efc4c189ed1c1e25ac45892e712f20d34b879661017a422c01689670c5a5a749a3570f92e225ac45892e712f20d3425089ed1f7e1b6c4b7896d268e49f47ea928b12f63dccb3b953f2c224e5449c8fbf2e1e1bc44b3939d005a013ca3a9334aa7f25ec1a6896b25f602f4ab2896705760dc431692512a4e54fc9974e0fab46260c4c289ed1c1e59847df911b1d26259cabe865d2c5749f4445962a9c1f260c4c289ed1c1e49f44458979069a4d1a707d5a31306261424f84a113da383cb08811702264e54b35896d1f7e434c0a5911b0db6463c8e5897112de51144bd8057108a3dcc3de8979069a59dc9a383d91ede100c78b809d21aa030484582bb056e37d4330938b26c2059471d96fe9d8b3d5492d88d5271e237476294112761472e8e5896e9c1f25b436d896f1f7e3f8488d954b1d26259cabe86611c1e5cac7b987b90f7a25ec4bc80572af20d34a39810b268e02f4ab282bb2a7d5cae93a9089108a22a444f892f0e8255ca707cfbf2e1624dc4bd91f900ae55e4893810b0ba246ac9fd89791ee60d34a39932d1cde5592ad1c9711f7e568cb08811912e64e544c190e9130657444b588b125ce4edcb1555a39f7e568c87789832af625e405e92e702ee05d494855a3930a3efc4c184a12af6127c4b9897911165a0c97387bd12f64fecad1896cab8325bc99891272b8255e41c0837106765592ad1c8b112d6015cadf81772662449cad18e0f01895ca695492c92d6e5ab47d1572792262502904c5550aba4824b92c7f128d95c8e4bd96771ced5c867f68a03272955be3dc956eae3f1fec8d5571d90fe422273bcd092042530c80c897b2c0a39dab8dd02b2a015c669ab89f5263d5c5ea869434ae1f1bc4b8757159ad635b4849847708e63e0ca6e56eda7b65bb2a9dc18f2a755c4e98a91a52a315c4674c8f6eae1f4e64261939cae1b09b4a6d8936ae1722bc49b55e392f622f4af15709a832159aa75c5d1272939de73b94eb1edd5c1e72d95daa9ef0b54a7b57059e2e3dbab81d2d917765c06b618c24ab0f113cac356ff85b6261ab7ed02916064b82b7dcf690de23bcc76d894d280d383e7079578adf3449c1c0837122b25bccab254078e724044a03873cadef1ef4998915912f622bc9495421884a5082b7ad08523cd58e61c29638ade70cec1a29196ade340a4b7853cba7964ae2b78d2b921ce4f2e9e592d4addf5404b76d02b205a2c74b75cfdd25c15ba681c96a8adcf40a487356e580623f5ab71d6110c1a4d0a9fec4a127f9458648c9160adc3244449f56df8b1a1624a3656dd9cb23daab6dc911127539ae73595c11ed5) (q (ReplayFast.packedGroup 6 0x3eac4bd908126620dc41c08e172c2e3dac0b99422abff57fc857811912d625b403d94db2a5e4e7449c92111ed253a482c89830942582c4c2897d12f23f4c1a68971249e5bfc8459246a82b243c49c55ffa15e129c4c15413a82623fa7e3cecd2b0940868108fc72bfe33fab8bc97b1a125c5a983cfb50a4e4c1c4bd54f3a9e6259aaafd55f1eda2b3c2bf8ad0a15f42bc4b986e12da242ba945d29f23e542be857898312da4a2ca0a896b12fa18bc313862d221a49cc4b391c712f2195c1a6904f25f558e64be87bd110a49d2857c96d282a25cc8579611272a1c7c38b896f2d2a25c2857d28b1f564e744be896d00f650544b9896b215e25bcb4a89710e2e405433893952b92174c7e996392a673f544bd50afa15e25ca92dcbbb2d8554fe3dc9102a4e725f4886916c9e9f254c42454f5a8ea53d47d54e5392de4a1421291491ca64d1a945c96b116225f2857c6db215d5b862109346ae3b25f43de971ca82b26144c1849912d625f4458893712da26144c1849912e6127c4f690cd282a1b84b70565f92d64e644fc939cadc325ac4be88b112e65b84b2f93b7268e43bc1a6833b12f245b43de928b27f63d047a7961324e625c47dd9611266a44ce5049394acbf01ec4b5897d116225cc316965f25ce1b6c899939d1f5625ec4bc896f0a3a59dc1a69695268e25c493e91d725163dcc3d9953f2c224e5438a912909c23a8433092291e92496ab70c07b12d625cc4b3913392fa22c497386db12f225bc1a6802d2b2203049a3809d012249f41ec83df25163f547b78f7312f655e40279132a82b25ac4be88b112e65b44826904f0c0a01eca0a897121a64cd4a3a939d1f563ed449c91591ed25bcc05e908b2b2a4edc9a3541592d625f4b6888b1282a259cb70957b12f245b43de928b1e823d3cb0956e19d8a25ac316957d273a197433895c8a82b4cbc9738978a65f0d3497d5709a9863e04a304ec592d618ac80a50cda19a164c762896f2e12260c4be84a709424cbc86694152dc254cc4f892692e1d54cea0a8e9312cd5b8678c92a122363a4c4b389f10aaa5654842890f117e46d2a0acec512de5c244c1897d0956129c250932f219a3efc4b5960b223a5054b7092692dbe54cc4f885550aba56544b690d320b205c498a95cd2622544473b5533a65e5c244c184a712d612842558ec5223a4334b05941524d2259ca9987f728b224eab6fc97d0c5e41bc31388812b1951664b7897d12da3efc88d90592a92565498a85810b12573c4258655128e471aa99d70913064334997896b094e12ac2508ec52c164474a0a953312e2317c66e8979179637544be8db92092372ca2c9012a4d349a44be545992da3efc82c94592b9a3242a0accdd12f22f2c4b78dd512fa36e48248dcb202625b47df8f192236434c82c941503ae3f4c62f95cd192251642aa855912f23efcb6f969907ca05d40b88f730f7225ec8f2961128da48243ff8f87222e4d1c9c382792db94796998821526955166a2c896d1f7e416498a90d31c4a446c4b7897d183a259caa4815317325b7c4b791db2d4a2e94b5992cd2d5e30b486c8c3521c24b0c96792bd25965aac9ea941b23ca154c2b58ec7163a573c6fe902b0c764a94a80956120522e244bd8d0921ce2e848198bc12d0240ecb5896b91852309487592d925764b4cb9455cd8c1a46943a856dfadbe4214b4c95ad2b2a238cae654159fa625c2762d0cd2e124cbc4c184ab0942129c4be8ec5282a220444393e512da402449b53e592da3efc78c900d20b249c474988f9039a07444b393e512e215544898119210a3efcb4c87b911c625ec8da91b92312403c7c29578a0130464a6d54159d8a43344b68fbf2272434aa99c4a7223a54ca762d7091306129c997896b223a25b47df9059039a3f4c4b8531da7aa5af2997d709130a12844c156cf92e2317477792d32d9d39de08c934aa9730734a5c5705a59e4b2a929d4750cb95c0eb8192d2ae035c0496c5709a19a25cc370860d2099568ea3a8664a76304fc83c50cda19a260c9d88119094e568cb7f94e9242224e4a6d896cadff1b6cb7f896e9e2753a482c90d3044e085c8ac81a12695568e4c193b1094e0464ad194e9242224e4a6d896cab47568c8668f1320c61c7c4b796ffad2a25b2789d3b12b464334789896f2dfe25ac7df8119130625f4b7b80bd211625b4a6d897d1f7e5c24b8756f7869a5bccb7b8978adff3c4c4b78983276225f425381192b463efcb05911d12f255ec1a680bd211600b44b3862d2b2a37d648789389e274334b4a896cade34b84b78570f9f7e446cae89594a4d3243c44f893eae1322fcb8453b19f7e25b4ad190cd12e641648d2969512de1b6c7f6533f8cba19947a8933ea90f49f40bd865cae134b9c8d991d712f21ee4a11897b266259dc8cb54ebad2a25b2923c65d2b2a49f4445896f12f20d34a5f918b83fa4d1a866c9712b46244c4c190cd0232129c49c94db12d9433686689712b46244c4c189730e2e462c923893b12723d14a7550b1a1de0d34858884ea9d753acb84518b92e63efc237897d29d63fb49ca86db2c2225bc4b690591d26449cab88fe129aa259c7da897b23161ee445794872be95c2678c900d2e124ec2866c96b12fa25c4ad18913116224e44be896b1162568c4898fbf130611bc2538973219a1c5c36d9395243e25bc4b696111f56) (ReplayFast.packedGroup 6 0x26148288e93219a01ecae8936b2b094dc675388449d8b260c828896d12e6129c762937100f6046478953719d8a41444b6898312e63a4c4b384a1130a25f49b8961129b65b84a3a8629293656648c89237121e4a944b756e192e6260c4b693712c22536c30585f720a23a4c4b384eb094226144be90cd2dc255843dc944d095e12cca2b56e192e6260c4b693712c22536c2fb904b12f24144762922b1d2612844c290cd12f6401c02b955d237a0cdcac2813f038a40bcb70919d04263dbc20181b6ab0b260c19b896709d625f4ac2927d268e58fc210896f1ede1b7c7c69594a6e325b49b8947500f6434a9b8d051130625cc749896709d612ac250898512fa43349b888af0f7251347538844a6e325b44c18973209625e48288e9312ce13ac762922b094e12ac2508985219a25ec803922926e21ffc3fb87f127663ba4753883325fa576c49c89111eda15a47e34ea78fee48dc25a95e69dd3260c828955d00ae25f48fc911d1e8a536c44f826728be528483393471f164a642118ee91ee14ece4c1897309561fc43fb87ff12da412c80390511d26259c27584a7094226149d98ea710664bf44a48938a5fb26144be91c723ae4d1c94c91b9121e244497e95c8abb7259c275897d20a2433447193b12b093a9e8d9895310914ece4b693b329b54dc64c18973095612844c293711d4e20844254ea792da260c25084ab20a23a4c82590071d4e25f44c28967219a13ac91488450f861ecc4bc94412bb6471c8eb95c9121e47441a69346abb7260c255897d2bb62112753c11929b54dc64c18973095625f442287c3219a260c4b984a1130a3b14828896d1d26259c2759371095625f442287b32096401c91491d31d4e4ec4b4a896f0dbe1ccc8ea55db91c6576a9b8c96d0e6a5a544b755dba0a2260c749896709d612844c290cd27625612a4dcf4b2935420641091ae9d8b25cc4b881191306129c4b694db09423f4c4c2558592ce25f48e3948b117e566491491d31d423a9c9745437a452474c7509436a767099cb08905113063a4c4b384ab094226144be90cd223a3d1444f9291201a51d447e922923a6502475393b30f862124af38953096a5724844504b895625f497387bd0ff6536cb088844a727584408c9392ab1b25b48d28fc8a7634ec44b6572392f23374b9150fd92da052404390d2a15f4c540fc8fb6ad4f3f04b53507da5965aaab70c98307b65b82702d2bb25925ab4819903b2d72309496c92d325525adc66890d9279e4b6c66a93d12d7a381480c92b91b6636c496a88c925be3bbc95655ff99a2332c6698ceb19ca5b2e67096caabd757ac4b3505192d646b482895ff20fa1b7c857896d12d6260c4be84a1130a129c88e90fd12e25a5403d9059262a24e448795950b0e12844c295cf0caa471cb47894323f543f64b590af130644742508985094e3f4a803cf49200d41f64b790af12da25ac4c184a1130a447425396951fa625c2a09ce95248950d6ab49434a00f3c548039413201958e63fd85ff235553964a38a05109d41468578983094e25ac88e8937215e260c253896b223a12844c2963d20a24edc4be95ff219a25b4aa4896729ca3ccc7a58f412c7223d483e8fab21fa471c93a85210a3a25ec7b9958d12e2412c7dd8119215d412e8dd89671f0a412c7b684ad1d9a4ba42fb87352b0956367e98984a9cb25ac8d690af130612844c2896b12fa539479d8f392b925632a72d0af130625b4aa4896712d644747d5852121fa25ec7da90cd2bfe12ac250898520a253944bc897d1d8a25c49db908104c646f419b93471cb200dcaed54158c1a54ee36e953aa10342bc4c1896b223a12844c284a7210250547b85081a15e25ac4c1911d09564edc828896d2a9242049b88f73094225f44b38ec52cbe4a7c8df90fd12f64334aff898529ca25e44b88ee3232e412e4bc8983066e4d1c72c95db209600e4a535371a15e260c250896b223a25f44b38ec512da597c94f91bf12e23eac87e897b0a3a4334aff84ab130a53944bc91b3221a4dc48cbd5792c12465c8b293a4a6e3260c19b934725321b7c9b8516592e242bc4c184a712d644748b28938a9cb259c4be896b0ff61ef4939916d24ea3cec31594e50ade5512762d65f130a25ac489872b1d8a19c47d45081a15e260c4b6896b223a4edc4be84a1130a129c8408971047646449dc81cd28ea580403b80891f5625ec7da928b1e8258e48e3927512f2233c7b9963f290a4a1494695791cda108c8fa815d25c60abc994528ba15e260c25384a112d644744b6908112e24644a3a928b22ca24e2aa2c96712fa1fec3de927322da13b493a8f3b2a8a3b8ca7292290f024d8a840cfd313095b3eb1c9272ac130224b04505192de4144857898309422614253896b223a08ec7e98970a0a342bc4c1896b223a4edc2508985094e3f4c729c96d12de260c4b881cd1ca6108c828570792f20ce4b8380c6ae032eecb8096cea6e355144b7965f20fa3bac9b8856d0ade4ba2952c839236954ee38f8750a5174e744b881cd04764a2ca9d91f29d3b5b9c95651cda39a3a74952528ba87a25c411d81cd251553964b5944f1f56147483e88cd119653942fb8988a51725ac9ce943d2515539647188cb119a41f4a728846ae0b5c14b5555cb813a572aaffd0af023225acaff896d00f6536c86990592a9251d4a8f960112ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54045c48ba72d664b34b578c2d21b2181482686db186e438496192db12764e54828896d130626144f693350df2317496792cb2d561bc45d98bbf25665ac461490eb25764b24b568cd527a2433437a85e10e2a1bac389891b231e472c24f8d791b72372c6ea904923ee483cb85807b288a2e645d08bbb20765ae461292d925a64aa4b5b90fd21a658ac4b394750296145428d972309de46ac3de91e7225a19848448f0325fe551c4c493690aee435299ad33512e15a56ad0897d12da01ecb869051219a260cb4a84992186261487e958d276251d44b393952c22183c2fc94c32afa5582b4ad69512e2260c4be970d2b4250dcb85897b29865844ae087172729530e828805712da550403d8fe1224e552cabc55c1ab4241444b6970d2a8201ec4be969512e2260ca1b970b12f6015c4c289ed2b821b6c61b904923ee37546e5920f1b72317458e9445219a58449ca918f239643f486993b112ce51d40a594c3203258ac815897909de1ef49738661211247e4454889f2a8e499c86a9229013a4f34abc95f522ee39bc8af502baa822ba471193db20565404909905127622e645d296b312da01ec869814b2e1a323c60e90d9279e4b6c24f8d7913da25ec02b8d09288a25f4a1b834d2cee4d1cb0283d91ede100cb149569177e4104b578c2d21c24b3c96596ab237a334c95593d12d624f5c61490eb25764b24b568ccf19d633fc7e08fbd2d5240e467d8ce519ba0b0415f80c1013a3c5a955d3db205654049098ba5177e4acc81f8bcd17764aac5d086f52dfa40c28deccc52b860ad478b55c19fda5984903918f2b815a56b4a896cac532ecc0c68bb0a7075a544b652078e223fb2b50c97919ba570cb50522592da04fc04490d2aa835c3484f525b984a2e8492d56938fe21fdc7b65003a422400aa2ac4591ed539d686c8fb3259a5abc616921b25b6484c5d28bbf25665ac461492c5259e4b2cb5590eb25764b24b568cd527a233a48108e7528aa42b46678b8919ca2e8468096931776338481d9541199538ee44386330cb9412e4be888b2d055c36ad0943712da5c342538982ab4325cc08c896d1306129ca6d9437126d49feacc8966a17b33a485e8cdca07b40f4b5c5437930650dc93f95a12096261425095058c0a4132825d5a1286e49fcac69062ab4350dc93f95a1130641444b690cd0db61b84749896f12ce5a547e4807b12e24c54825959f130a127c4be8605272a1c5438995050cb2422c27484e109de25e41a680c11c7624e4a5586f5244a2622a82d27f0dc225b436d896f2d2a25c44c1807b209650dcad090511f924c54acf8985093e18149ca87130e2a25f44f68e2315d25bb4a808c8f21a651d49d88e9312ce30dc866950525ce24e44bc86f5069a17849a385230a2a146c93e90070cc252ac9039228ab3f563472685c92729568693f94371306126425389850c0a56349ca527fa0a225b44c189731d26259c93f84eb00f6434ca3a93b112fa5684a1b84ab094e58e4acf896f0232536c25089852b2a243c49c527f92da260c4b984a729d2046490894db12715686828896d130625cc7498967286e129c25584a1130a25f4b1c84eb0dbe25bcacf80f701ea536c7e992eb12e24d2c0e691911d8b06549d3559fa86e260c253905112da3a4c250898512fa433482c90d3039a51d40a5897112263f4c70a91f91e8a536c457826701f2401c93191d320be1734a6b543792fa50dc4b6905100f6260c74989672b3e5984abe559fa86e25b4acf807b20a2260c869947520b24ec4762865d24fa222c4bc834d268e27b44c2958d2726491c48795dea86f25f4acf905112da3b1436d896f2a9601ec4c190d302963a4c4b390591c4a50dc32c908b09de25e41a680c1013a07f49a383d91ede38ec93a8f730f7225ec02b967708063c5a71dc98312da01ec82c81fd013a3a4c4b384ef12f20d34aa591f9115e25ecabc8e3aa86f567c4b68ec50db625bc4c1905100f64164a1b96110e823f84ad0927ea8833f4c4c2527f92de260c4b6959f20a201ec82c92e712f20d34a5f927f03fa4d1c93e92750f7225ec02b95c0ab4322bc497897b29aa015cad09330a86f3b1436d896f12da567c03d89832d2a25c48258c8f15d2388cb769501186e414486994751d2641649d890cd272a469438a871321d254149738979069a4d1c93e948b24ea1ee43d99007286d54166e5904923ee260c4c284991baa483c24f8d791b72307486c896d2d2a31749e792db20a24ec45cc9213174a5accaa5807b21a6052ca3a90591c4a3d1445888af113e38049908bcd177e2e2496692b317425abcb588bbb185a30a481d90e121d65ae496792bb184a4b2c96492d92d565ab49698cd525524f44b5b972311161ef48d591e70cc242247888f031eaa4a5480688d5281e23f2ab0c97b2ac2513425784b32a0a5104974927d1116207c9c18979253258a2825c26d0942129c4c2891329b624e2acfd59f213d3a9e93e93b70cb9567e4b6959f28ea01ec869559fa0a225b47628e9312ce13ac136898329b612ac306897d09422614866959f0f7255bc753944cab3f4144762896d0dc2260c2508985095625f4acf89712456412c4bc8e9312ce13ac13694db0c1a0994866897b200e015c8de955d24523e1419b937126d61fdc41992fd11c651441f294151ca54dae4b68983209625e4a6d84ab0942) (ReplayFast.packedGroup 6 0x4e128c0d02712fa25b48c095bf2381460681393b1130625f48c090272dc65aa49db9415130a5b444b689712a92259cad093852ade25ec03d907926ce410aab7c7b92ade0d1ca235181a04e25f4b5496e3230225ec4b9896d12e255244b3807b02323a9a8c0c9732b421ee4b35928923015b8eb54902712fa25b44b895a12c221834b03897312d656fcb7190f5251226148e38fd50f7a260c4bd8979276e563ca27896b1ca23eec7d55043a8ea3eac4b5896d2cc2410c7dd816f2e3e5c1ab7bc3472add4f064b6807b28f94e4e94a935ead5325f44c1888b12f256841a6966eab7f5554adf4ea7ab424d0cb038fe302e249447f782152661409e4c1896d12e2409c4b781cd1f91409e8138ea7211625c44b6807b28fa1b6c4be96a92b424e4ca3293c12dee4132b3ed27d27094f06b3080bd27824132b7bd6110c0a5bdc05e5393a11625c44b6807b28fa56848c793932afa02f44b38fed2cfa3a4c9e04ea792e2409c4b6807b28fa1b6c4be96a92b423a9c94894a92b453a9e86994750cba3a9c4458f3ea04f25b403d897112da409c4b781cd20b1409e36f96a92b42409c8e09465823209da813d0272d525684b71918f1ccd512eae4944aa04f5aa4ad0897302324d0ab54c96d00f65aa2927c3df27095aa64b8896d2d5225bc0e69058ad5325b403d898312fa25b44b896a928fa1b6c92788af295222c444f897b12d6015c8139465211655f405e94af283e0d2c4bc92932355409eaca865f28ea222cae489790c525672927c9712d5251f436d946512e2434ca3a924f2d5225f4ad090271d26259cabe95b12b0656f2813c96d21a651d4a3e86db2b4225ac826952b0c0a4f048ac92812b7a0344b13524f92e25aa4a3e86db12fa25b4ad0826921a63df4a3a865d2afa422c4b3924f0292507c9e0834b069a46ac4bc547dab4225cca7481191fc6085c82c56a98dbe4704b54860d0dbe25f44b6826929b651f4279902724fa4eec3dc87b312f653bc8a686511cce3eac9ce871d1d564762813d47d09d6259c4b696a904d2536c306897d2b42434c74994751cce3eac9ce871b0e3a3aac9c2926f283e0d2ca37547da1a61b7c4be95a128ea3df432e56a9a1a61b7c4be896d12e25684a3a96a924fa39eca3e865d226e4b9c9dd902712ce25e47b987b91d6a00cc1ec897b1ede013c13e952d217e5aac7f180ed2c9a075cabc8e5922a55aae4be896d2d5249f4a3e94750dbe4b9c89c8971226e259c4bc897327761ee44bd804f04fa3dcc32e8033204e42fcad0825d2d5639648a955df8482598cabb95df13095aa6a3a89730dbe25f44b689712b420464a6d95b921ea3f8cb3196a909d6422c27b858712ce25e41a68fd7228a4dec93a56a9acc65aa2b55c96d2d56456408590ff12f641640eb9578ad57034410a9242ad532614aca865d117e55dc8e89694a087568408c96b4a26725ccb0891332cc1549684195249f3f1cd4399926ea08b411480f8d7d256e4b747cf9042a59b46549af50b5a16a25e29e0c96b2c221814b79933122b225ec7da88bd243e3eaa850cf7307662112949c6052c221b6c1a696f312f24cc48ac897b009a1ed44b392931d1255f445288b925ea420c850541fa83e4f02820c96d0296434ab5ac24104ed4abe7348f70a0a359d442853ad9ed65814b8b570d868a4a02aced59d12cd42c687790b110723a22b4ad27d268955060b38fe8ab435684aa0969512de5c3436d93ad0e3e261424c8982aa8355049d890509f3b3e74957501f9f3a407a821d0432d695aceb5990409f673ecc96656b7ad664b32909d213174d40c69098ba4ad4b5a945d25029a05240c280ed01d2d6d411682296a89f2f3e5cb554f959f2a5ab2820d0412d5d4b3696696aea07f40fcb5852b3a5665ac2773cee71db952e611d94b89ebb3d744be4e0f9c1e25c2acbd59712d5490e921896ca62722a49895207a40e25cab7dcf2d2df542c61a590b0a60f1484983563fac7e260a997d611265d3eee2908fbaad0b0924b425359a6b225cab1dcf352c7552f641a94bcac130e04b045721ae4225ca8a9d1531305382e705965aaa97552c4b65571aae225a2aa0d5a12e1a5a544b786db240e25c44b6954100f641444c19335286e5414b7c5437ad2a56844be896f0db650dc4b6954100f64cd44c18979069a02f494b8936a66b5684b4a896f0db65982b4ad70d2b425a5499a898309322614302958d27294cd6b4a95a12e1a18149ca9335270650aa99ad05127625c3464795a112fa5a54302904d0db630dc60e90d9286e24ec9ca905112da55044c1898513da4cd437c8c5d279e4b6c8bf8bcd0de22ecc7d992cd2d5e30b487092cf25965aac49b88a91ebe571cb528e2315d25bb4a808b89174e2efc95996b1185243ac95d92c92d5a33549e8970b231e472c81690cd0dea178438a86eb0e26246c24f8d791b72372c6ea904923ee483c03d944517322e845dd903b2d72309496c92d325525adc87e90d32c56259ca3a814b2afa146cb91866123561ef4896954721124bfcad490d4a05b41444b689832b425c344be96950c0a413436d8985266a127ca1b893b242224dc8fc970b12f6015c9ca811701f603bc81692252b7e05b40e090d5243a537c97993ab072a2122816d70d191e3074ad0943712fa5a548bf8bcd126e22a47af95c72d4a55045748e2327b603bc58092e1205a)) (q (ReplayFast.packedGroup 6 0x53d4a0f834d068a25e4ad887bd111625bc74481d1084625ec9d88f6aaa930edcb3553b19ede41e61ff8e3ea9eb53d408c897d12e63aac4c1907928ea4ec44b5954912ce56acad088b1276e4d149c28fab260e5bcc4b890e9272953d64be896d00f63aacaa48967276225ac45894f4ab575684b0895ab29b61834a9189732bee3f8a893c9831ca2109493e913712dd5c9e47a9726abef56844b6963700f616642c190d320b205c498a95f724fa59e49a281f723f5536ea6d897b224e25cc4b6961113065684b1954dbac2256844b68983224e3f8c755934312e656ac03d924b2a5e0e14a6d91f907fe10147b792e7231a25e473f91e2a24f25b4755807b21a656acb0895a125364164302912703563ed4a97906b12f622f47d5506b92da01ecb089059224e54bc4be88b12a4d56ae4be95a112da260c4b595ab2a4641ac4bd807b21a658449a18e9312ce55f4a3a90b1270a3a14a43924ca1630d34b2390b0ab5725acb08896d13065684ad5897b22b218344b992011efa25f28acd61112da3aac4c195a100f6434c82c81a12536449c30289732c6758cc9005127a24e45641b9838323e14a6e94d8982ab5741ac4b55571907249d2835ceab081656844b6838508e241ac02b961100f64164ab895ab02164c54302822721924f7c4b95523ac2218349a15261866e4982905d20b12d957de2ca95f6a6ab3ed49aa559dab3a25ea99ccacf15a24ce4a9154db92da416498a95112b4211c4835821729b64324a9595aa9cd351dc0c8520192fa1ee4a6d9274a9eb53d486953ad99ba3354674902119a258149d64f439e8625aa7c9cf9324013d0e7d593991e86423a71ace350ede423a755ceab1cd24ec44b54e699cd222c44be4e69ab423aac4c18e6927824edc9a290e927ea3fb4af18985083a1b6c4b755e39fa64f029faceab27ea25ac4b6807b2ba14fd64b68eab13065684aa4896700f64fd408c907912f2578c9db896d28ea4164ad08e512a4e547c83f53adad424eb2734c973023225b4ad0934300f63aac0b890d29d57260c755896f1cd225f4735896d278201ecaf79441116247e4457897b28be4104454905f1fc256849238eab12de39a44be8e6b12da4f04a32909f00f657bca2088b123f222bc4bd945f208222a482f8fe1206a259c02b929128ea227cad0933129d53f864b69041083a108c4c290672e264162a20d3c11d5625bca2095a11fc1510620e94409fc3454c9738978abdf3aac4b78e6928ca25ac4be88b1278257bc4b6909f00f6568472a89392a964e747d586f11f6a4e54a3e96112e1a45647f09557224d57be20e95eea8cb39ac4b68eab12de568408c946525de536c49c4e6b92da4f04755896f1cd225f47359243213e3f24aa5807b21a6068499788af12f64ccc44f94751d26259cad0944929d6491eb08811b22a64a04abcc979283e46aaa75c96d12de3f2498a954b29d601ecad08fe12afa55e492391270216569c74293452b3e39c48c793bea89325b49e08eab12de39a44be8e6b24863f24aa5807b21a6068499788af12f64cccad0891324222614a24961102364e547ad970d25024654a0f884aa89325b49e08eab12de39a44be8e6b24863f24aa5807b21a6068499788af12f64ccc454889f2b424cc6b869330a66743a421292ed272a51f4a6a95792c224cca997cfc912da568449c92ed2319490e4b693c12b42490c99789389cd73aac4be93c112d622c44b795a11fa6261420e918da2a64d1483b8978a6633aac4b793c11226261420e921112da39a44be909f00f656847f0933128fa46347ad91cb1cd65122998c96f12da3f8403d9331224e3994abc956525e6434c70581d1069a51d4b3289791fb6222c330524384d2536a734c96d12e639a408c94daac1325b44bd9609084a108c7b792432af23c5ca7b8f6aa48725b472581d1248539a64b98eab12de4f0408c94f11fa62612856cb99177640ccb1490ad2dcd4cbe4898985083a4b9c8a989789d1f25ec747840324c53aae9e0896d1d561b6c3888fed0ea25844a6d807b265e24dc7348e931caa49644b3532f8db61c443a8860d00f63fb4b0894db0c0a25ac8d68fab202a4e747da867122b2449c49b925912ce4cbcb1292f512f1496636d957d24b2426a755d5a112e63aac08c93429d5725b44b98eab0232536a755ceab12da01ec8694eab9d5653a490889389d5725b4ad086df1d5644e47be897c9d571b7ca3a896d12e64f04ad0896b1f6254ac7d59015273a3aac3338671204e259c043813d02a625f497395c92b2a25e49dd8fd5238e522c01987b312f64754b04827d0bee15b4394932720b23864857825d12723f4c9088701130a4e4494a92cca15f25b482c93150dbe56847f190af03f22764a1391faa15f25b44b99059262a1b7cad08fe32a2207e449b9345253242bc8fd88f52375409e4b586df09d63dfc33290831e8224da92ccf4124b14f069e0897129d625ba9e0d3c10db6409aa3ec60527294ee64c28fa32d454f064b693c100f64ee29e0c971204e1b7c9e05181a21a243c8e25027a04e25bca758970a77325bc9dc8970a04f409c4be918111624ec44b55181930625c44b69027230201eca3e96a912fa5684adf904d0ea25984b31957b04ee25e43de9288ab7f409c4b6918100f65aa44be96112af625e43de9274a303409cad09181283e1fec4c1897907ca) (q (ReplayFast.packedGroup 6 0x4ed43dc966b22f63c444015401915e25eca57896c9e5b392c75d8e9312d25414a7d86db27621814831871b0e3a4e4cb7b920512f2422c79688af295225ec33194b128ea13f4a4484ff1f7e5004a2d93b49e5b392c75d89851d2653ec9c989692a0a1b6c9d8860520c61c6c38e871112e248144bc834d21663cb442588490f721ecc981938512f626241ef851528b6259c89182692b2d3cb649c8ebb21163cb4808892b125a502ca0b84fd2962145484191d92c2a4fc4401946ea40b25a436d90630e3a1c6c3028e4b111613bc8f391ab0ffa13d42738967297a3ed49028f611e062624a2d93bd04d24b9c8fc94a920d93d863de888b211141b68368f60a40b22c49029100adef25ac7be922d2ded481678192f6a45b54bc4b656f792d622c43318ff51d3e52ac880539392d21b6c831871d0e36181472584eb09ee13cc271896712f200cc9c987ff2dee51bc4bd898928b63efc916896b220239547fa545ba7b23aa498c522d92ce3efc9169488a727392c27b897909d6259c27184f312d21b6c831871112e21c7438d8605276259bc9c283d907be4e4c33194a9295626244b6945b1d521464728814912d5516e2c78ed0a72725a43029475234652ac4c4939312d64404a2d896ca72725a49388e511d524f628d1d1f9116222bc4b5897b20ce014c9c454fba7620d2cb3794faa60f49c4a2d53c9a3f222c445793c8a9f71b6c749896929f652749d8871112e2392c1a5896d09ee25e4275896700661c7438d93072346198c9c991f9116222bc4b5897b240a3f64854827d2aba0f64b4553938db63a4c4b4949d0e3a1c6c88d8e511da23aa493787b32775468e36d8e9312d252743888971231e13ac4b3834b130a52a484190b31f124674869938503aa468c9c991d6a60f13ac4b384e328ea05247f9896b1fea52a488087b324e953ee74989692a0a4ec436d8f7d12da0d2ca7d9071295259d493a55058db6181482653b18db64ec49ff8985094254129ffc6db0e3e418a9d8ce9312d142ae2fe90ab2a7643ca930c3d924c1392e36d8e4b2762259c4b6808127fd4ec671d862928954ffe725947521a5413e313862f2895392e36d9594a40b014c4b385fd240939164b985f30e4a4e528f1c98307ca478a728c5fd2a724dfa7fac8b11f55550e7998f391e763ea2b04c9790f7a5c6298ed2db26394ade845859501795426275803312cd5a76205969ca36306148d8501f99f64ab4b7492df203e4b546be92b92a124ada7ecc4eb09ee259c4bc80331fb14cae5dd96e717455a6e211969aa407222c9015509a5ba3e4c67b52f9869a4be27f1d211249224ea85ad41f069a42d2859d211249224e2b2cc13d2cb1418687490609d3b4b649ee8c3725be476c74e571d91865c72820d1b3129224e2853c27b214d5526b08941f2a914a6ea0f83b52cd55bdea0f96f6aa7f22bca9f89389f4304fc4b6568dad1a259aa93d27d1ee649d28d6d08b2c3d590e2349642ab97572c4b7523d9dd648f2ad5c02d1fad3d4e7a99088ae335c644bc55338f7a4fea851c6df2146512aad0c88b0cb93a6e9c28e7f25014cfe99f8faaa40f1b6c9035563aac6260aa40c88b290259f290bd27d07ca485a7b2d4752b594126ad88966a63b41f498e53b9a7724122b51d6a320913d1e7a39048a027404c82451f7a3ee4122823c9130e2e4242734ce6912e14ad66848d0120424ad48238cf31ada3cac7b28ead1d362352755cbbf2d654bd65c49212ac470cecb115045869a4bea7f5ce191fd55076a0e9044a27b13dc36f913d0c5e189c84192f50cbd44f6ad6901525e94286a0f90a09d2725b403d8e93227a3aac4c190d3249639ecad0927d23f254cc1ec957eaa6754cc7b755a19d265684ad59153226625e2ad5ce932b5656847558471227a434c73d924b235a39fc7b78e9524fa25f47ea9133116225ec4bc9527248944ce4be88b125cd54ce1ff9532ab573aac749913d24fa0e147ea897a9d2725b403d8e92a27744ec4be54f58802113c2384e1f83a2387a749c96d1306434ca3a896b20b23a4c4b3913d24fa53d4ad581cd12de56b4abe8119226556ae4b68eab1306434ca3a896b1d26259c89e927d29ea56ac7d0929b227244dc370896f2082507c4ec89792166480c4bd80571fc654243de897c9fc7507c8508e8aa08325b4755898320b207444b98e9312ce13ac820924b21a644f4ad09281084a39fc0fb8f6f1fc64d242008e3f12fa047c0d084711ed64cacb0487fb246225e2b04d13d1cfe3dbcad08eab130611c474a927d2b5659ac4bd9609265a3dccaa1529b9f423aac869947520b23a4c4b3913d24fa53d4ad595a125363fd47288e451c96413a7fac983227a56aca0f89d9069625e48d5897c9ca325c44c1904124964164ad092811cfe3dbc2008471088a39447fa8ffd27fe0792728c1fd018604644b990e927293e864b68eab21a651d482c8e9312ce44f493e94f52b5656841c2837306fa0e0c4bd904f226e25bc0e88fa11ed62114893941f2501413e4c195a112da4a6c7b581d11c2625bcad684ef211625e41a680c0a537260c19d929b250204642128973209e1b6c4b7513d92fa568489e8e5127093a2627b888b2b5939464c188b1069a4b9c4bc513d92da25ac03d913c9c7f100471f513d92da3aac4c190d328ea410492590591d26259cad595a1270a507c89e8e51268a) (ReplayFast.packedGroup 6 0x25f4b4f899d12ce01ec7df8e99240a3fa425587471c3625ec1b58e4524c9481674c84a506da4994722c6db2c5a25ba7f4d69f133a259c03d896928ea3fa409f86db1c8a25ba7f4cfe912d5391603d89691c8a5a7c4ce8e9928ea4814b0f927d0cb2508471b52058db601ecb4f899d12ce079c7df8e99272a386c8c7897b2b964812b0fc6e100f625a4b4f899d12ce079c1a58e9928ea5844b0f84ef235a3c844bc836b1cca398c4bd958921e2244c0a5897122864d74101906707b23ae2b0fc07b12d21804b0886db0dc25a7c4ce896703ce3efc1a58e9928ea198471b8e472c5a1094a10809d2c3e0e9473d910b26c2551c32682b7115225e48b6875b25d214548e94e3780f625a44b38fbf24ca45447c3836b12f64f8cac48523289a38dc489936f1d9a3abc3b0875f0b824034a0c85c29d335a7c74c813702963a4c1a589692c5e261484b84ab1c7e3dbca3d947c9c7f5a7c74c813f212e12ac74989692c5e26142528e4512fa1b841a586db12de05244b394751f1a38fc82c9367262a46940e697132c563934941939512e21c042e396110c024adc2e2958923a64cdc33090071e921d647768ef1246a4e047b84e3fad3e3a6484b84ab1d2625a4b1784a50db605240f38e3f2b96463ca3e4e3f810a3efc4b4897d130a259c9328e3f030e11649cf91a112f538fe4c289710e2e51f29cfd26505aa100c0428fbf12fa061c22c91a12752233cb23932d1f6a3dd28d0c9692b12148c489936f22fa4d7284bd09712f94d9e82c91a503fa030cb0881232729425eb4f8e990292259c09f8137212e4d9c93e91c925321b6c4b7962d2c5e26148d091f911524e7c71f94f508e224cc9328971285a424482c911f20ba534cb89539fad3e51d474c814912ce04fc09b90971d2625a48d088af12f61b6c4b791f926ce49f48e492992c5a58bc4c2939f20b2499416a92b1030e11649d488cf2c8e4eaa958c8af12f622a48fc8f8d130a0d2c4b389710e2e244c88f9573256213bca1993aaa73f261498a91a5039a4bb4b8990c912e247442d1939ea75725ec93282d5265a3ed47ba51a1ad3e3a649b3927d24ea475c8e492991d2625a409b90972c5e26148d08605127259d44a49394a3432614a7a89711076411ab17c49f2c5d3a6674c849f2c5d3a664b58e9912f225f445892e69d33261474989690c0a3a627f4c5211fd13a66749896912d65a7ca3a8e99095625f49ca8fe9234a14844b395d3933a416274cc97d2d3e51d44b58e9312d243fc4bd83091fd23ed42908967027a09f4a969096ac5f1b6cb17568d9162547a84bd69f212e3dbcb4686db12dd425e73d9366a6fb4df44b5569fa1a625f4b4f896b11625a7c03d8969010249444b34fe992d622c47d55283930a53644b84fc5a5a65aec62f96eb2dcd5c867498969130a244cac4897b234a49941a59721272a584430080c31fa6384c7b58f831f8a0dd491a89672a163c9494188cd11be23847f450d5a0ce477a70dce1b12d15a7eb4f849f0956261436d896f232225c438b95049d233a449a95563810a4bcab4fd69f1d2625a48e49367253249f4ab186db12de434c8ce920d232207f40fd8081262a4bb44c2897121aa259ca6a9379223e168c4be939fa9a622a47e95563a6ce558c4be8979273e425c74c95d311624eda74cce9312d24234b398966aba73a4c4b491df038a51f2846d08d12f5425e8e4918f141243a44b789712c5a425c0e6964b24c94e7e9b3939f2ba63a6404290d2a73f38ac8ce4e99a3924d9c1f08e7f20ce558c4bc897d1d2e3a640c690d300ea25c48748e9312d2434c8ce9673262a5c4c4b3939f130a16dc8d0841b24ca4eac1b5908d12f55a7eb4f86db12dd5a7e2528e9321864674a21919112d2021404089672d3e4d9c25295d32daa392493256d586da38fab4fc971262a1294b4691c926ce483494c8e1f24fa26141b68e3f1ede25f47c497131c9a447c2d194d2ad1b108c8e44eb9a68a27949a3522da3f224e2859c9690ab64cea871d0e312d15456a8a8970a72712ac09182769e5b547c4b5520586d649928efd1df12d5591e4be8f730612591c84451fd92d6014c8fe56f789ee49ea733c9691e123c342a991249fd325e48c39718a40f484474989690c0a26149ca9207231e1bd49ad912b29ba52bc7f45061a31e41829c6c971246a3db448d938c9fd3479c4bc4e839ede3a0c7f4871f1ccd53eeb4892e0aa0b3a4ca3e89689c974e54504904ca17b335485e5697ad2e25ba9d8c9852762392c36d8e9312d25414a7d860520c6463c38d87110e3a25c4b7b920512f20d347969393116242cc91686631d3e420c7c4930320ce522ca5593a5131244042d9933c9e5b0d34b3e53939d2653ec9c989692a0a1b6c7258605240a25e41a6908b1e5a4cec7df80bd04d23ae48fc88af295225ec33194b12d193ae67258e9312d253ec9c9908b0db64ec4a82860520c61c6c38e871112e25bdc90289791e5a4cec75c834d1f7e02f41349287267a463c49b893921663c64b4f87b90f661f0c4bd89890b665b549d29581033a528493c4eb99f7e1b6c322866328ea434a796ce9312d25414a7d86db1c964ec430290630e361c7438893932dee48144bc908b1d763cb475c84e10c8a198ca3a9401126e24e4859940920223c3c7838f312d3e4dfc3dc8fbf291225eaa04c979069a24ac4969409282e)))) (q (q (ReplayFast.packedGroup 6 0x5414abd95bb13063a6474989690c0a4e5438b91f71b96261424c8dd5241e25f438a90e9231e392c4b78fdd179a25ac64793ad029655e45cc86e1183a46445748c5d1c4658ac970960512f20d341ef9346ac0b30dc58d89691fba506cb8d90312d6e30b487092cf20fa40a45d08bc1256630a487592bb2d8a42f44c291cb2c0a3e246dc897d1af2479c8d587bd0fde4b9cb4194dd297a422444f897b1a123c0cae3955d2dce336c81996c3184a4b6496996c119a2339468096a71c0b38146798ead1e56402c4169403105d55e64be898325360f844bd9347081251e4abc529b92fa260c94d9217268d4eb64c195052b763a4c4b48605272a25f4874962b275a25ec7d6c7b91f594eb64c18e991d2625a4a82957b2b7618149ca8717130a12646478bcd1c9625bc61b897d1b7247dc6e58dd5241e3074874918f0dc2472c5748fdd1c464b849d693191f7e25ac895896702924d4c98a91912b2258ac38994af12f2479c3de92e71cf6422444f88a9252a3c0c903893b22124e3c806905f11fa503ca0688d51e761a1a9d6cb1b12d23f74a0d971b2052484cb5b8c2d21b2438496192db1af216ac2da86f50dde1bdc49d8939176631747a288af177e4b3cb849321256641f480c96e718522e8c8758bbb25765b0cb628c2519aa4b649e892d32d824eb489691aaaa0b25ac4c18e9312d21814add89710db625bc8c881cd0296052482c89671f7e0214a8293d92632386c8c78fb52b964994a8a964b1cc61154736819f20ce261499690a128f53cb662f8bcd12d625c4a478b1b27b65c6c8188bbf256630a487592bb2d8a2e245d08bbb2d86309496c92d32d823344a988fb3185a4384967907d278e4f3c96d8cd527a242f46bc89692de25b348f391ab2796204c89696e72bd63e9273dc7f5235543beae895e512d63ca44b3557b8db625bcabd8983284a3a4c4b486052b7643bc4bc834d22a64e1473d9394a1df260ca128e9312d21814add90ef270a4a049ca8e7ba31e1c5c8d2919d20b239eca90926512d65a6cb2550ef93063a64749896921de54cc4be518b86de11c2abdc96f13063a644c2841d250243bc8a9897912fa1ef49fdce9327f625a2addc7430e8e25b4add86e10db6260c74c957aa84b260c19d9424aaf725bcabd947517323a4c58d8ae91c464f6cb8d90311af225b44c18c371b9625a460e90d912fa36e48c58f2d094e09b413284a11baa261480995312a7e5c4c82c95cb1f7e26740428f752a42499498c90171c7225ac5e690bb205204dc0a596b7174242b46168bc1207e5b0c8708c29184a4b0c87592d9257e4b0495e8f9722924a6421193eb1ede59347e988df223d45265e6896b1f6a259c4bd896f1c4630dc4c18b992c56452405693471d063e34b1495512c9a31747e992d311523e54ae3955919aa19849e884bb2e2e3e6480e5713930a25a498a81cd2e2652fc92b8e4d12e21c04b1585a31fa6536470a91f911524f244b589670296534ca1c8f2521ae498a796c97d2af625b44c18e9312d23df47969299084610744c293eb241641644b893151c4a4bb4b89911f208e3934461905d103248d487288b12e4e423a872c96b0292052c4b38f6f29a643940c6929d1f6a498a9f5c98528ea25a47df899d1eea548498c945b12ce3ed4291851b12d625ec09b814b1ede3e34aa88971223e244c82385a30b56531c97490850cc23a84ab987652451462e4be957b28ea25b44c18e9312d209ac13082691efa3cb494c8423084a10744c294bf20b23efc4ce8f752a42499498c945b12ce148c4b5897b026e068c0a581951ede592c7c682d5223e244c2d188cf298e4ea4330844d08b255cc4548938a97f079c0fe94bf0186462c4bc557b92da260c74989692322434c8ce89711f7e02047ba9521262a4c644b38fb50a46168c2d5897b12fa55ec1358f7d1e5a4a6420e92ed23a226149f58eb326f2250447a94d29d6747e4454938929a63aca796c9832502454c7808978aaf725f44b58983269a57e4205893925ce3f4c9768979130a12848a955bbab76260aa9ed53d12e156ee4b695bb2aaa55ec09f896b116225f2addc96d1d2625a49db95bb027e3cb2addce930e8e434c7df957b038a56ec7a6896aaaf71d1c4b68e9321a63efc99d8fb52af654849a655bb8e8e25b474c8e9321a63efc99d8fb5233a3834abd896904d60714add896b12fa4c8c9fd85212cda25e47b989672dca00c419b96d922ae3daaabdd1f92af655fa9b3ce9312d225b4a90951f21a548e620292389e0325f41a590ef2355462e8779532aaf755ec36d896eaaf70d341f280370e8e25b49c2826d0dc255ec05f952112d6462c8e153239d2625a4a99897c9e9b59b44bd4f4386fe3daa894d31523394f2e4b88c5f291e4f2ab69d2b925a25b4aaa7c7b92a9d4a8e2a992a2ab6f13dcadb5587ab0e25c2b78d3db2e3640c45df92b3185243ac95d96c517122e845dd96c3184a4b6496996c119a23ecc61690e1259e41f486c921b25b633549e890bd20425a84b668e392de14c064bc897d0d224c0434691291e86423c3d88f4d26463c049ab57119d4a434a919d2332e2244c2b17d27d23ae3bfc93a4eb9883a3ae2b4fc4ab27093a661a58e992d3e1b8436d962f12de41644c29315039a25c49b39281095612941d6897d1fa6030c4578e4d013a25ec1b59720ad3f5a7cb178984ad3f) (q (ReplayFast.packedGroup 6 0x3fd44b5507986de41e2a4ed57b29395116a0f8802a56f584495b5421a842260ab14d57b0dc5516e749945aa7b33a4c9ec55039e16540aaeac983069a49e29abd02f24f5407e6fc9569203d428e4b694b10cc6259ca3a90a2a30318ec8c09082a46348c42385503aa064eb44b45479913e51e298ed2bf263951e648b8938a3bf014c9f1897aaacf0f641ef9066a8a7227c4548f70aaa35574aa89452a65743ac9638c37184a476c99596c29eaf3d5c42254e5a3665394ab355499306102caa44f578fee579aaa4d1e912f60f64aa49384ae03454c94089790ffa46aa8f5c979024202e48f5539b8dbe13ac332525ba052496c74e519b8f66466ab5ec97919ba4ee2851c08121a5401e71d8966a89b513480392289c7713ac36f8e3b21455a86ad896a0a3873c84ad65691986e30d4b488fa4abc3462c4bd55fb93064e1491595faa6a347f44bd53558cc227f433150dba1b6260a776c96d02964642aa0c96f08465502a3bc9730476497c4e3934a9e2b25cc1249348adef222cb7b5325a64a43229bec8bb26f937d6a898df51ee13e4695c8f911fba317a797cf2f1e624242b0cd61929fd51a640c88391eed58662909618a9ff3ed4290934cabd3232c8ec55ddadde129c4c156efadde12ac4c156ef84ca53a4908896912fa2c6cb7795dd2e3624e46bc951124222744aa189691c2a097c8fc88a9113e57a4ae38fa925ea2e24a7f946912e23b84359923512da4de478c8f15279251dc776935524c551a69088e15179a5adc9e3951113a222a444f8fa92b8e47e44b5954304ca324412f82631636088c11d821d044251a49a88c5f186a469c5808bbf279e56cc95992db239a30bcb7390e117464b3c5dd907d2d8630ac87592bb2d8a335485e93d1186a317c4e889852a6237541328c9112da307409f8c2517324b649e592d32d823344b668dcb2d4553fe457897b115247e44b594cb042e087493194ff1f7e4162b77c26529d248446ea897d15d227444c28c9104be098ca888b1b12d225bc61b823b1c4625c462e93db1fba5bbc9709589205225ec6849213130612ac6bc95311c2a24e44b58bcd1152227ca2196b72b8e25b460e93c7185a5b9c9e790e117464b6c9678bc120fa4acc61490eb25765b1466a93d11b965a8caf09575299646748e18f8b02962e647b795692d795786a88921112d257a411d8c5d183a2ba471193db12e25bbc58d8fdd25c240a49098bcd2d6e30b487092cf20fa4f1c9e792db1152227cae396e717462f049598c2921d64aecb628cd527a225b49e4896712d62614a988d79246a3e0c78c8f111e2a57849cd919d2386052c5cc8e012e025bc47ab88810f7a13bc3c8539b930a207c45491f912d654c411d8971048a091c9089511262a07dc0fa9379273604fc7e891df24da51dca1c88391eae2204a3c9356a737168c5e6896b173258ac9cd96bd03ce57e48ef926d009619ec30195d4abd3261440c95e89bf337e4b14896a9f4742f48108cdd12f225b4684897b1af23344b8b8fa32d424994a22543592f63424a1a570192e24c8477796e72e014eb658194b51601532e497889f29954d764b881cd26b953ce4b3862b29e555eeabd896cadd74f6cb8d8b8917422eec819948f2dce5bac4b856cb99a6332c67496caad7f5a949ed971b17122e845e096b3185a438481f8c2921d64afc83e96c3184a4b649608fc52d7d45fe4bd8375061209e474550e999ce3394b248cca9c9745ec8925505923e4322abdd57b13063a6474989690c0a56eca82952112fa392c9ca896f231e43a44c28499083a38548bf88b124224eb44bc834d268e49f4a9391d707b20f7c7d68f631df6434ca3a94070dc244ac8e554079daa3cc437a9406a39725ec4bc9211239626144b78967295e564413e802d273a3eac94a8f6f217e030437896fb1f6a4d6c8608e5b1c7a026404a8971109654b499381cd1e22397c9d1839b1bfe0e7c1ce93f327f24fa47f88ff901be3b3478e9154a75b25f48d59077283e4d1a874c9692b7618149ca91a52a424162a82d57b13063a6474989690c0a56ec4b59505272a43a49d690ad253625ec7c189690c0a260c1a2934707ca59ec4bc93fb22f62124a5e91251f6a27dc4b3802b050e4252856d3ad1f065414abd95bb13063a6474989690c0a4e5438b91f71b96261424c8dd5241e36e44be87150e2643a47258c3712de2c6c7ee941b2e362f344b58d79191e2e643709031183a2ba4b5b8c2d1c4658ac1a290e125c24d1c8148ba117824acc61490eb257e41f47d6897b1a1242b48f391ab0f7a1fbc97394bd2112449444f88a91e0627dcae38967295e5b9c0a48cdb20664644b618c5d184a4aec96c96c52d7642f4b608cd119ca3404b53956b203236c423a8d6b1c0955ae684941b2e3640c4b5b8c2d21c24b848148ba117824acc61490eb257e41f495d96c5217a33446728d012d4e436496192db27aa408478189852ad63db47638dfd21be4b7c96a92b92d9a3e4c6b58cfd283a11d496b9491256942b661b8b1b12d23f74a0d971b173240c4b5b8c2d21c225bc71192e120522e845e092b3185243ac95f907d21b24b0c96d8db912fa12646bc897919ba0f7c9ea90ad2d86309496c92c12d8a42f481094af225616ac2d786f50dde48d4b8a893b12722ecc8bd8f450f661f0cb8489890dee4064a628c5d1ef13eb67d6897ca75b) (ReplayFast.packedGroup 6 0x39fcabd955b0bfa25ac9e294632ada58348fc93eca19f39fcabd90cea03f260c80f93fb2cf639fcabd85fd209a39fcabd85fd0ea225f47498e7f12da260cabd85fd213a4e1481b90ab12e243bc4b79521278625aa80fce7f130655ec2fe904d0ea2463c9c95435a34634244bd9569217a33fcb5393d71bf2506cb8d8b8917422eecb618c2525b24b4cb6090e9286a407ca1d92152dcd49267498fb5267554fe25584a12a7e2612a94d27d2a52475aaadce7f2c8242e2ab6ce9321a64d347df956c9e03507c94c9280a78b39fc9e295bb0c0a1d429e2d3c513054c5e254812326b54f164b69511094e4f1498b927d1e023a6c94090372ab625c44b792490e3e525c4c281d708363d0c7d6897a9e8711c48c58f429e031d1498b89d91e0225e2aadc96d094e544474d903712e20734ac3955aa78b4c5c93e913aa62f260c253931727094986091935aa62f4c5c4be89832b761d44a88941f24c14c5e3028e7ead133a4c73f8fbf24ca5a249b7555ba456556c8ce5113a22625ca8d1ce93163539fe74989689ce72e644b78c371ce53e3e018817c9ca3239c4be569d84764d6aaa4d5492d395b2613e9326aa933e048f450cf8e22418a9f6cfd31309393eabd8e4e9d633ac40e493ed0395545ea8b8984acff4accb3f903ea22348442248938a72f4e5c4c1553b91c246e2843c96d232226749054f1589463c52793c84b1e4e421a9cad3952b761d42a56c97302464264aee934a9fc725cc120849d26914a86b3992a11c36259ab46d2b3207e2f34a518bbaa55f514c95755a19d2625a4a3a95a1027e5a344b54e279c4e4d32a4ec96d0bfa3a4ca4e8fb524e24ceaa4ec9832af642e4a4e8711231e3f8ca5690ab247a55f4a9d523daaf644e491e967caa7758e44bc85fd1d2655ec85c949d0e2225c4938933b2a762614b2090ab222257e449b961912ce433c8a9954908325b227c8c4a7130552ce16d82d129655b4e4c183d92ba94dce8c8919d262a4dcaac5d2652b154856af591cca1bb3a4c4b48fbf0ab2437280ac96b0c4e4052909cfb328365c6c970902924262efc9598c2f242a2e8c5dd96c318564b14967907d278e486c96d92ad25be309c96392bb2d8a33549e890bd24b65b4c90a92ad25be4b54a4c91db186d3e967d296e7255a4b7c96a8f90a5df4bbc9add35b04ed4bbe9778940a60f25a4983933aa90352044c15261aafa472c422557d89564e4c091935ba68259064be826b2c82260c84e967cac833a4c4b4964112d625f40e2935b04d256ecabe926112f23944a0f83492a9e3e3c4b64e51930655f44b382692b7609ac9ad964112d60714930897912da4bec0a4865d1c9e1d1474989690cc63be49388e5126763b54754926f270a4a0481b8e7f2c5e468c4b8526192fa4984ad0896ca4c3507c9308982aafb55f44c152f992fa1ecc97c9088aafb59044b581c512fa56ec9ad865d09d2198c74f8ef91d2625a4134957d213a3efc831945b262e3b544c487b327764224a5488cb12de4b944c2523d9306507c9305641ac8225f2a99d26f13121994751859eabeb0a1c1bf95f4a29f01ec8a79520aca31ecc47992f99e062122b20c26b1162590497c967527754be6a408982ac8325b4add826926b659044c18e9312d2418c30288b104d64be499d931728b6148428f8ed512ce5944a37953312f248f49e2926f1efa19729e2c71b1dee1c8c4b79355278a2612b28d35b04d656eca0f966f270a197433191d71d3e59449dd52f99d2625a483188b11f7e5384869905912ce06948d28ff5273a261428c851f1de64be4a0f8fc32cde197297cce9312d21814425946f2a663b6c4bc898925f2138c8ea865d12de4f1620e9694ab433f2cad054ab9d2625a430295bb1efa1974a55858f24de3b5498b523da13a4beab20d35b038a3a4caaa89691f561484b398966a3674e748d996412479472e1a691caa8d726149af946b08924f129add35b219625aa84ed41f24c1594677f9650a19754bc4b6535ba6b6260c4be90cb283e4982865c9712b7640dc727ce9320c625a29adc1c528ea09acadd935b1306393c8c8896ea34725f48fc91a321964272727c97d1c9e59bca0f92609c9f3a4c4b4897d1cb64ec438f90629cb725f444f91c71ec624e2930ce9312d20d341a5953312f14d6e4c181c512fa09ac9ad898524c23df488d897d1cb625e4749896924ea4f6489d87b90d2e393c4bd4e5b92fa222c3de9274a4c34d6c4c2897d2b76498472d897911163d7432890a29cb722bc4bd88b123f23a4c7278968a4c322bc4bd88b123f23a4c4b487bd12f2393e224947512da4674861911b2aba075c238918b1c9e18147b5926d24c257129adce9312d251d4add896d233a46948314feb9c1a3faab7dc72b130956464999378aafb55f432e4f339e663ce4ae350e999a243a2b1ac7112c69444e0e29112a3971ef44bc53018d1e4c028f5c11523d544f689e896a9dcf3b9c4b850b5869642d29bed37d12d55c76b8e897cae1b5c344c155039e0e540aa03d21112753f0e2c6941f1f7e3f0a98bce93262e25a277dc98512de25c439582569ceb422c01e500592da4c548025001a42240027fbc96712f21d747fb56bfadd65afa739ce731ce947ae05d91ea9dcf18e477354cb9e8a532a86ad0d512d53a3e747896aa45b10049164eb99d72260ab4fd69f1305418638b90609feb))) (q (ReplayFast.packedGroup 6 0x4c54ae955bbab763d1c3a851039162260c2508e15130a25bcb1e921129d252748dd919b220657443e18ed126fe54cc36f896f2d0e4dd483191d89f4b260c2538936a347468c7d28e7e9d273a4c9834ed19d263b42909d1a324253c9e7498f26a4b7468c92d5619ac3239fa87fd0ff1cfd5bbe74996eea8d33a4ca34537da6fa39fa995d1a32655577674995dca96b52d473f508da11a39fa951d2a31cfd3ebe7d78e7e9ccf3a4c73350b39d2642ca796ce931e59386e7498e1aa1c73a4c87156bf9cfe468cb5f4e4b9d26392aa8ad5151cfd3f1673f91a31f895bae73f91a32dd54e369c68e7eade339fc8d196f0aa7b54f473f53ada75a39fa74ed1a31d395b9e8d196e6a053468c814571ba3465c6ab1cd6391cfd42968d190a4acbb3a4cb2e505ba0b639fa9e1ce931da1595eb2b8e7ea24b3a4c8925257a4ae39faaa6d54d1cfd57c6af88e7e9bf73a4c6fd51199d2644627dccfb91cfd43be7499124a6773a4c99d5309a61239faa68d4d11cfd3f767ee8e7eaa3f547c73f551d9d2654727bbce931eed4a1e74992869dcf3b9c73f54e19d265382a4ad4951cfd52dea5b8e7ea9fb53f473f54719d2651c2a41d4831cfd5236a468e7ea933468ca4c50dfa346437a928d2511cfd489e9138e7ea4e349c473f5235a46a39fa936d26d1cfd59ee7dc8e7ea30f461c73f517da2fa39fa895ce93225543e687c8e7ea22b3a4c88a5107a20e39fa887ce93221d44068808e7ea7db43fc73f50bba17639fa868ce9321a1583628a8e7e9de7147c73f53fd8a3639faa99c5191cfd4dfe749937e9fbf3f7c73f536f9d264dbaa2dc6031cfd3b6e2958e7eaa9f148c73f53fb8a4239fa80fc5fb1cfd56862f88e7ea9ff156c73f50738bea39faa4ec5ff1cfd3d1e3028e7ea1e7173c73f502f8bfa39fa713c5571cfd59c62ac8e7e9f433a4c1c34e298b5a39fa7c7c5af1cfd5ad62d18e7eabf3171c73f54ad8b9639fa867c5b31cfd4ffe2da8e7ea22716ac73f51679d26459a99ece9326794d9e749933aa0c7168473f531192de1b7c98855d19cfe156c2a9972525454e4e9c98fbf2ba14e4e9c9897120c64d9c8c8896ea6cf39fc9b381c522264d2c9ad84a127fe2612889ce7f2a22444cadd86050ea1444e7498e7f272625c4120898520c64d9c4be9113219e07149a192a12c7217fc7688fb5295a57e449c96b504264672b5ace7f12f20f947da934f2d6a14844bd89672206429c7c7803104fa3dcc71452a19d2653a4b779406a0c704fc4b65367a6ce04fc4b65367a6ce44a6894896ca6cf3a4c0e29113219e4e4c4b8961126764d9c9bf8ea91f6a25f483192a104c6090411d898512de466c7d095f912724844a7496711096211441089451d7e47648cf54ad830e52b409f896ca95b3ed40db96b529594a868318e93038a4d24889961126763ed44be8fa12bf2590ca3194e8a0c739fc9b395bb20c54d9e74991132c224cec7da897d12da04fc7e8893924224d9ca3194e8a6cf3a4c4be896d2c224cec7da8fd12ba204fc8ce81c504da46949db8985016602c49b392a1088605f44bd84191c4d4e4e749897d222625b49c9902f2c224cec9bf8fb50dea3f4449c502fa72654444be9113205e4d6c38b90f2a05f3a4c73f896d027e0714a4f9343205e261448994d91fa63854b7791f90bfe55b29c9ce7f1d2625b409f897d222607149c9898509423ee499d8fb51fa224e49088f47293a518ca74549d9cfe56ec8314f479cfe07149c9898509424d0cadd9062a72739fc749896d027e25f488981c5122653647e98e1523f255b4b0885ff1f721814aee902eac1f1304262931aa19f433c88981c52c1e25bc8349392a5eb39fc8d18c5d12e23f74a0d971b25ea2e245d08bc12d1a30a487592bb2d8a5adc61690e1259e41f44c294351e8d583e4b68e7f219e444cb07834b024625f40e29253293a41cc49b896723f253fc9ec54ad880625ea867c4ab038a433cadd9098a19f39fc25581c51f7207149c990cf1d2654440e287512959433e25581c5247a42627c7c3e51f1d444e73f8e93278a0714889961112da5744b39813f1f7e259cb0c933aa307460c73f56b59cfe3ed4295934eaaa33a4c99d4f299cfe25ac45a852b1f5551ee827865ca9474c5482c559d9cfe3ed4295959ca07b5b0c81e8bcd29464ab2929c973213242ae2558982aab734243cf8d06a17339fcabd90b9247b39fc91e941f2af6556c2fe8751231e42ac3fd8979244659f49ad957b0b36494ca31503783a24162855ce7f1d2625f44b6941f2af617f43fd898312f2129c250953f215640dc4c2897b12de25c48d2947b210e57cc4b393d91e523ed4aa8896aa47b39fcabd85fd209a39fc4c1957b2ab617f43a8918f272639fc4b6957b2ab6260c91e85fd12fa1d44b5a90cf213a56844bc9475203e212c9fd954f28de3b6c4bd945b2a6649bc472865ca8b739fca2d93fd0ab252bc7fa56b58e261c8c4b8898509425ad29fece7f0a2a1464a55d4af12d554ce73f897d27f61f0c76d957b0bfa54cca55855b0aa64ff291ece7f1306433ca3a896d2af6556c80f85fd04da25f491e875112d63fd44588519273a3bcc4be826d024652aa867c9832a72433a828d0511095433e73f896d2af6556c2fe93d91f6a433c4b890d32322518c8ce952112de4d3c10990ab26b5433e4b690cf12de58348a790d2ac1b) (q (ReplayFast.packedGroup 6 0x4b3c95d907d2d8a4f5485e9021207a4b4cb608cd121d23404b6591ff29221a047b8503d9fba506cb8d902917424b64612903d2dce3ccc777908f179a496a990d32112dd55eeaa7897aa07b40cc81e53c592da547c4c1509da6865864b089366aa3f3d1ca8f896b213a4f14abd904ca13b55eca8f896b1e8e41349c9897d213a54fcb3e8e99208249d44c2889f27624b944b74e999d32547c4b58f47209a4e4c4be909d2a7e59f47d6897b25f246349ca87bd0f8625e4a57955d225652c477c91a5130a3b547738971039a25bc9d894a912723d8c8e34ee78dee1bd488389391dce192ca294ed59daa463caa08711220e1934b4b554192e255048ec94a9219e44448a1554192e225acaa0969721aa388470751a59daa463c4b587170e3e46944b8954121aa419ca3a93a70cba433ca49553f92fa547c4b58e991e8e41349c99395231e1284a9f898512f61c5c38f91a52b9641043de8979295e44ac4be8f47272a463c82c919d010a3dd4a3a95151d762394b2150419d323d1c9ca871f12de1c5c4b8897d2a3e25ac8c6884922f6410492a894d12a647e449d908921a258ac7768fb52d36498aa8fc97d2a3e3a647a396532af643ec1368e7eaca73d1cabd9652aa3f547c4c28f47272a4694a909058aa3f547c4be909d2709547e4be927d1faa25eca8f8f47272a463c85c88b1213a41dca9091d712f22554b0d83d907be55ec87d93c524a2492ca978967252a3dbc9ce950728d650b486080c11cae41849d2551f9e8e25f49ca8e1511624274a90966f238e25247b19281130a22c420e896f2762547c869557d92d622c49284e999d3255f48c78f4727293a6674c8f4720994636b20904cad232e6496c96911d39416e9fd89670102050c82d550592e24ffca82565792de595c8fd5659889e59647b752ef894e260a74fcea52b6d3aee75492f90cba198c75d8e9f1def3b5477b89889f4b52d49d355bb930639fc253935b2a2256ec9a18fa512624bbc458918d2532550c47a8f4121ee5954120898523a24244a8b88cb119a20848809571250d44064b78ef32a6644048ec9536a08b25b48ce9059034a26749288966acab22c47d28e7f094e4d6ca8895bb268624c48c690f72a8623d494c89712192444ca8b8e7f1f4a24c4253935b2a2222c4add93432caa4bbc8c690f7219225c4aa18f4b1e8223d44b6896f08fa106c8228fab034a06a48618fd5233a25ec7068f42a08b3bcca5695f91c965944a419044a1ef25b49ba912912ce06949285543a5de3e9473f8931094e4d6ca8895bb268622c4b2a896d2a8643dc4b8951b1e7258ec9ba912912ce0694b09551b9cfe129c9ad95112b764bbc7d289312caa4d0c458918d2a8643dc23e896d12de546c841888126e64eec822c7b90f7a25ec8228978a6e754bc4b65045ab5a4d5482291cb12ce589c92881a92315550e4b6935b2a2256ec9a188b1231a4a644b7898523a2550c84888bf230241bca8d93730dbe3df4ad6908b24ea472c41c952101794dce837896d12de4dcca928fb7034a238c8d95655916239fc25396549f4b25b44c188b11f4a4d6ca8895bb26864bbc4b7918d25324d64a3a951f034a3eac9ce8ef32a664fec4b3899d2bba41147be897925ee56b43de8fcb1dea139ca0f8845109e41cc8798f03221d577645889412aee54444b786df2b2a577498a9058abbb25bc36f91fb0b0a57729acd19d11623e949ad95112b7625049ac898521ea25c4983958112f222c49735581930641144b393fb2b0218b4b4786a2a60f22c47d2935b2a2256ec9ac898521ea25c44c1918d08364c544a0921125de39fcb1c949d28e254e476889792cba4dfc7da8feb260e25ec3808f430c5e414a9acd31511623e949ad95111306463494c89412aee4bbc4b78e7f122625c40ea9359283e4e1474d927d276e475cb1790771faa49d4466897912f620fcb6f83df2b5a3dbc7e1907926ce589cb2b9376a6b322c47d2935b2a2256ec9a18983231a4a644a0957724224bbc4b78e7f26b24b9cb0381a912f25b7c76c8f7d069a3f54ad695e12c4d3b664b7949d24e21b7c768919f109651bc8fd8ef32a663b629acd35912ce020486155dd92de527436f919f109651bc8fd8ed99db24762b2ad2e723c625e29acc8b124a148f69fd8966ad1f1c049b752efa5de5a3ca4e947112ce48f473f935912da421c9ba89711cce39fc4988983094e4d6cb8095112532595447a9516ad1f39fcb47914fa5de22c44b6914f2bba3ee48c681f720b2467404081a524a2259a8a7d35b094e260ab47ce7f25de25b4a9090592d1e4d6c2538982ad1f57740fb9700a5df22c47d292ee9cff22c470a92111cfe5a3ca7495bb1e8e25b48a790d3241639544b886f50de244ac917939cad1f22c473f92eb1c2a5274a388967210e25c49ad8913130a12844c15725a93a3c34b924e7f92de260c73f951126b6385490888b12d1e128493e89850e3e25344a4904129d245b4a4e947112f2212c4b3941f2b5539fe4c1896f1c2a484445889372b7653a4b1c949d28e225e44b38e7f27e23c444b6884b26ea4c1c2508985121e2514841919ea60f25bc8a9935b253255dc841919e9cff385490895bb29d258e44bc896f2206454c9ad929923da46eca4e947112ce25b49ba937792de4ddc50391faa207385490895bb29d25274a38896712da440c9bad1292d0f) (ReplayFast.packedGroup 6 0x25b47838f0b27fe52d44b8823b1d895866b0c8fbf2aa147f68fe898512da547c4b98f3b12f63c1c7858f0f297642149c6934921f2479c4bc966f12e2421c8c881cd12ce06547d2912aacdf4ffcb37538da3fa26147838f0f210a24444b6951f12e63c2c11d95112d0a25c492b938d235e1b2c9ff9129262a3bac77a8f67200a4db40a490590d823adc4b38fbf281a44ac81f967b0d2a065434354bb92da547c4b98f87297651dcb0896372b72495c98a90592c5a4992a3bc96d2a3e25cc7838f0b21de4dfc4b894b5047651dc762d191039a3b12a5dc96d2a3e25cc7df905924164c54930951124ad47f64b6951f12e625f4a789611083a4b944df9700acdf44aca5750b5a7fe4dbaabad671210e259a79dcf3b2aea08ec9e28972aaeb55d49e28972aaeb25c479d951127fe495c4b6957526ea41644b38fbf2a9e40fa79dcf3b216a4f144b950b5a1f2260c85a966f1f593cee79d91fd094e260a8fed3c512e53cee79d93c512e53cee4c184a1130a3cec4be4eefa6b625ca79dc9112b113dc6ae38f712d7e241461b4f379e1e3c1c84995031e6e3cecad98eef24254f8e9a096111bee4d9a92dcb9924b5458e2538982a1731ef4422502fac2240bc9a14e4fa25247ea8ffd1ff0cc9501e5d08bc0a30346044c25645a626591276bcf51130625cca8f896ca58f43ac9638c35184a388cb7596c29ea33d4476b940729d142ae31495ac9daf3b5c09190ab26b654447274f5192fa3d448fc89369ea33b5c6fa896b1ea225c485c8973215642640e281232b7225bc9a08241130a458c71d896727c625ec4b691fd042652eaa84c4eb09ee259c4bc81492a1252229e8d3d127aa59246694f519ea23b5c85c94d924a53d464b68f512a3e260aa6cced729b226147a3849f13053d1e7a38982ac8309249304f479e8e59047af91610dbe501ca7451619ebe25f449b94a923f237d44b58f47038a25b4b2094d9130a4f8c4bd91611dae501ca748e3b12ce477c8fe8fef00f24d9432f834b09ee3f644bc83df04fa0f64a849232a6cb25ec93e888b26ca25e4aa991349fdf38ec4b3814912f63fcc93e888b1fde4d944bc91351fd6554a7afcf472c8253644c28ed712de048ca784ed793063b5c4b9951f12d93b5e76b89832a3e25b276bc9831bea25ac76b940724e253a276bc96d1dae3d7c4c28df512d63b94a03893729d2527498186df109625bc834912f083a47cc40e90ef1f06537276bcf5f130a37d44b593931dca24dc8fc9407127625b4a7493d9293a3ed49bf8ea926062114425879d1d7e3b5c77e897b12fa22a4b1c88e111ca25e489c955d269a4e240e190f520be1bd47bd926f1312167c751865ea1eb25ac4bd89792aba26144b890f520ce559c0c291eaa60752749bf941f0fe21fec3fb90ef12f252d44b89303048244149d29141032a559c83390a712f53d7e6fa896b1dca24dc7af940712765b6c48994e923e625b49ec949d26fe3aa4489896b272649eca0f87fb2d2625e47678ecb21b6493c3f8949d26fe1fdca5a93d912e247e44b5859b20ce4d74a17896f2b2a25f286dc7fb12f2507c86d896f2b9e52a44be527b9f6a5274489897112d64e4c8fc884510961e744108947129a207c4bd897d2c7223944bc91392aba4e24ae281891f16514c93d926f1ef73be47bd51f392e21b7c4b7896d20d2073492f91f3032a4642772d407127637d44b5898309422614b6d891312e23b94a74949d2ba24dfc9e486df12de25b47769069039a450c8f98e292176419cb49946d08463e0cac953c9930625f46fa896b09422614a0389371ebe24ec4898ee529d258e44bc93e312f65b6cae8949d24da4d9c9bf8c911152571c6ea8dcb2d464e4c5cc8bcd12da55749e4896709d64aec422859f11ca3c9cb01865ca577337462f96a52d6e4f1c4b8948f177e4acc617921b25b654c46bc87f10fee5a4c9d695eb28364734b8d8c1d20525b9c92d8c2925a64b1499596c1259e4aec83e96c527aa42f46688fa32d9a30d49e553c992fa58e44bc896b12f65574a4e84a1130a244c4b888a923f24f240a491fd04be099cae295671f16514c91d917b109221147ab8945129a1fdca5b9220a47725ec13e814923f23dcc91d88e520aa4e2c9ab8e611d3d3b96a8f896caba35274ae853d9a7b23b44a744df5926e22c44be504fa09e56527a8d40729d1557eaaf8e2312dd37de7df921f24e23eaa9e6d3cd1bed524661b820118693d1e9e28972aac702f4ab180be9e8349f444189792d3f260c1a3969ea3ff260c8ff8f411e8e2614a48896f1ea2194c88e897d1fa6221c4b88df51dca1a8c9fd908712cd3d0693e9345130652444b7841d130a3d04458897c9e8347fc7a08ee5292225bc32986a31fa64fec4b8908712cd3d064c191ff292225bc7a89513126e3d04b4a841d1bea2612a48d49113063df44be54918c7647fc4c18f511e8e52444c24f47894225cc7a3904ca92325f44438df4a3ff260c9e28973094e3df44be531d921e3b7a990d1db264156de4b584eb27f64cfa7f9c65f1fe656da81fd3ff26dd44168828972a0674364819903f18524b1496196c3184a4b1c98e514b8136452ab65cd6d1ad60e54a988984a07b44ac79894fcaaf755ecaa856b3915e24e2b46cfdd28365c6c8188cdb12f243644b78c371c464f3c97092db20522e845e0968d2d6630bc61490e121d6))))) (q (q (q (ReplayFast.packedGroup 6 0x5c6c4bc87bd24ed3f8e7f1817922c649e27f1d3c512fa458c7f1937d275e26149a1961112da488cb39897912ce44b484e813f12d64feca799170a13b4f14b39896722c642729bed3c522c64ebc4c293432c22458c911967312f2259c713912c9d2352747ab51a9a35242e29d7d3c5213137d68d892809d6325b482c90d303b64c2aaebcf051e1a1ef4aeb4e338846260a83ec425130546c620d89829c9f0d044c1548d8676260a764c3331305545e85c84a1130547b620e89829d830f7c4c14eff87b2260a8f0d1e12171458e8b190b8a3df0d144c15345867a260a8ebc43513055c6e1a689829d7757e475d558bab1625b296dd58b12d93b7e76f8984a36f46dc4b651dd86fe4772aced3fb2b393ffe9088ffea5874fbc96192daa4374fbc90d92daa54f4fbc95392daa79f4fbc9e792daa7b74f6cb8d5023a0465c6aa0dd41b2e354afe9f792beae0b4fbcb8256d7a7de5b5ab63d3ef2d8d44b6b7a912c9c971ef473d8e4aacf35b3c4c251cb92fa260c94c92811e02472cb3c91d6a397253c1a591cb109d475e94c91d7268959e64c192992cf24a0478091ef23964222841d1131ed947be1a591eea303460494c9280a3034a0485c93c526863bbcadc896f048225f40e2967d2a22577c8c095ad24fe281c32086452952420c9dd91c711ea3bfc76091ed12624244a8b88391d9252349bf51eda1724f144b7896d2a2224e490891ed29d246ec89c8e4ea4ff42e49e29343038a25b4b3e95b912de56b47e5897926aa589c74d95fb20f21164a745181a1724f144b7824112da25f4a8894751e9644a48ce90d32302467c10b94e9010224d493f51a78dde47eaaffcc37040a30d2a76d3ef29d9496e0a990d2ae2f04f40e781f2ac47588c4c155af8162422c90595aea333586c83c8f6b24ca466470980c0a957198ca58952f2955429e0a590a6ad975b2cb8b4f1fa17212a4b3a837906120d24428882307715c969e297251e3e53a4908953b2c854b8685c93ef21b22f344b5948f1f6630b490d92db27a24b8408a941b2e3633744bc8b9924b6484c96995eb2d8257fc85c896b04ce04848d3817f23613bee85c8983094210748a953efa78a324285cd3c512e55c0e4b88c5f291e5c0a896d12d21713ff67fe93ef1df55c36b86896ea57f4afc83e5407a0625adc61690e1258a30dc61491db25662e24a034e7d9cfa38cc75850b5a0f23daab0ec97b23160dbcb0e4e2b92da25ac09b919d1c564e22b4ecdfb12cd416e4b5897d22663fd482d8978a3fb4c5437d91fca9933e3ca64570daa3e3db28d4d6752111549ea9391a8a99b5ad47c78985299a441aa78c8f50eae4bc288ec34b130553e624d836d29f14f66a74967127b15b3e4898e14a2e325f4b8e91712d9d5bd67838f0f2de93cee4588938aa3f547c4b593c512e6260c79d911d29e225c491ed087247a5c32a78c96d29e25a740e8951f12d64ffc8fe54f19e76547c4b594f112ce4fec9e2897313064474b868971216a37d2b86d5b9241658447df9366a16b547c4b594f112ce4fec4c193c512e63cec88e8f07216a438c7df96712c220d14b8680c3017a4adc9d78e91040e05cca3a937d267e4034b1494190dcd53c6a8f896b1e76421c4b8891b1c2a25f2b4ed51f12d64f144b989831e7644747c394251ed54476250911d2c7a261279dc98312da547c9e2897312d63cec4bd8f87094e5a744b893ff29e2247cafa931529ae535433495112c6e52eca8e8967218a07449ad8f6aa18b022cb67837f218a25e2afad1fd12d54d6e4c1896d2d3a25c49e28973094e4d6cb0894bb12ce02049e289731306129c21295f522a625e2afac96d2a3e25ac9e289731306129cb4e897129e2247c9ad961120b24c54a8e93ff29ae19a4b67551d92e24ffca8e54f1930a25b4b4e897113064f144b994f12c22129ca5d89671e7625ec7c3954b2bea50947b5569d9306547c9e28973094e25ac843969d2416259cb088fbf27f64d9a8fec96d20b246747df899d247a4dbaa5dd3ff2255547ea8f94bb1e0e3c2c8c8953912e25274877551faa3e32444b994bb23fa30744b68f0f1e0e424c7c38f0b15d2388c4c18dcb094e12ac25093931baa3b5cb77897d1af226145cc89112d4658f470a8f452322434c894919d236e2f34806897118ba54147df9265010a3f7c70f89671e6e501487796891da61cbc3959421013a58ac87686e51d7a58a4b4683df2a8e52c2a81c967293644347508f492451547e4b6951f130552ee4b694bb2a3e260aa5dd4bb12da04fc0a5947523fa3c1c7858f0f12e6540c4c184a709423b5c4be8985122258f48428f45201a23fca0b92a120f6579c8f395a511ca2384a228971237252e49aa52a192e65844a4e92a12695540e6488c1d2a06506cb8d896d027e2e64818819517623aac61690d9177e06945e692b318524b1496192db23fa52ec0a48967029604dc79d8d0912f63b144b88c5d27fe4b3c895907d293a4f445748e2325c240a492d932b25824b4cb6296c112fa32444b98d791306372c25384a11baa3b5c7d889852d465af47a28f372e3a4aba762c97323fa099c12f896d0292259c09f94751f0e07344c18ec5241644aca4e926528420274ae5833b24fa470aa67d10d298e533c97454bba3fa52ec4b984ab130552ee4b6951f130547f68fe8982ab4b25b47838f0b27fe43bc89595a49d8b) (ReplayFast.packedGroup 6 0x25bc4c292812c6a244c94c8e591c5a4744b8f8f57117e4c1480355b792da527473391632d0e25aca4e927126763ed4adb8f872d925a4cb35897cab6f5a1c4b5949d24e24cec84e971112ce56dc7b5897d2e32458cb43909d12d65c444b3960f2a9625bab07ce3b2baa4994b698f8d1d615c66275949d12f21fec3de888b109a5c6498d960f1e461d64744970cab6f5a1c4b5949d24e24cecaa795b712f258e44be55b7ac3625eab88c1492e215a1eb43897ca06f3a9481b8f6aad0f458cb438fb51db652744bd8e672d9242749fd8967261e19a4338868d2b9225b4adb96fb1ed63a9470c9058adf7427498791632d0e5274b7d937f0e021bbcb5a868d0cd219c4ae493551de654ccb809299236241f44c291c52bd225bab7dd09d261e19a433895c92d0e1a348b18fb51db652744bd8e672d924fec4b38fbf2be625b48fe95b71c323dac7c292a32a3e25bc74486df2b5a25e42c09153253246c4b7d91faad934bbca4e8f872d2637ea70cc96703a238644b78e892b5a25e484596c8ab6f4774727963912f15a1eaf2927122363fd44be55e5a93a4cea84ed09d12d937eeb0e8f731089427684e949d1bf65484af28966a13b5274977896b24e24cec7da8fcf12d94c3e987909d28ea06949ce88b112f942768b1909d28c64d0284ec96d261e458c84e96871fc6541410c896f20b2467436f899d28ea0694adb8966ad0f5274987909d2a22458c97796872a7244a49bc921108e2593cadd897cad0f25b49879475034a4e74499947126f25a1c4b3530fa2c64d248179511261e25b470694a312da086482c899d28e2259aa51d47528e2259c0a4899d273a528cac84e0da61e458c9a49511205e4bbca9c90d3233a44a410c8e0d26f25974a8c921112fa25ec4c284711e86593c8d89700a61f458c987896b24e240bc9a192ef12da49244b380bb12da458c9a493af12de25ac938902f25de4e1493e933b2ada50a409f9136a61f4bbc8b1902f12d649c44b6898512264d24a88934326763ed4931821f26f24c5405a9058a493492498752ef92da4bbc4b591f924be54bc9ce525fa5de497c4b58f2912de47e4a56916327323b6c4bd92512a224d044b38df71f7e5c5c91c80bb1d3537de92f94ad22c61bbcb1b937ea73325ac9cc8df722cd52b68b194ad27864bbc92f91f91e5225bc80a896b24a2259c79a8f39123250f4a3a9129210e530280ad2ef12d63b6c4bd840507fe25f492f91f9202a3ca44b795c91c6651d4837919d1f16451a719d1f925de25ac76d897b080a25f4a56925f24a2259c794896f273a421c8fe8e332bea57e48a989792392392aafad5f52192073ca874e33a5de47e492889671c66574c8ce4e33a5de25ac76d897b1e5225bc0e78e33247152b6977925f12d647e49288967202a3ca44b7951f1f7e446c6fb94ad2be6496cb8b939d1db653544be867112f6572491c937d1c66543a9bed37d2cf657444c2550faa1e471a8b3d6370dde459a794d2ef24be25ac8fc8f2912f649444b38f91010254bc9ce967321a619c489e813d12f25b4c91c4f2992fa4bbc4b5952f1e514bbe205897b25de25f4a4e8e872cd6507cb3e913a9d0f102c4bd92ef12fa52047d651e992fa520493a525f92e2458c92f840b12f648ac8f48e9b283e25f4a4e916b2cd5497e4b5896d2a5e497c4b786df12e225ac70f897b12fa25b48b18fe31d1247fc4bc84eb2116454c4b3827d217248e474d8eff1d0e507c8e790b71ee65274422525f92e225ac4b6916323f2497c0e69044ac5746440d1925e9da7309496c94ecad1349f444595d512f15966040925b22c61144b2c8e9b23de523496d4e1f9c3e25e44be88b50f6e222c93a4f379f9645a4ad64e1f917a458c7b8c97d0f7249d493e95d4a173075409e919ca7b3483c8fb53c5a78a4f62b3ad67521713f3e7e790b8ac83590485c4eefa78a3bba9f7d3ef1ee148f69e2923ca7c74f149f15645ac8a42e2977d2ef217156e69e295b89fbf4f14adc5505a78a56e27a8cf5121714a869e292a0a0674fbc8194f419e8242e2addd5bb21715a7eb4f90b8a207440c85c514fa29e42e2930d261217148c691890b8a86b4fbca1a52f59b964fbc97a4e73a7de39ca828d05121714c5e98b90b8a7274c5c85c51a3a7de468aa4fd0b9278a527a7c8cf912171484e9f792129e2b42e49e28f14addf5bbc85c56bd9b965af2b1ad63521713cb69f78f2cad7f4fbcb5f56f1a7de5bc2a9ed53d21714ee66e593b8abbf577c85c56c1a7de5b02852d3ef21495a8e6e596a2a12759d485c550faa1e42e2b42d6852171538ea7190b8ac434f14b105637ac6e42e284cd3c521313ee67dc90b8a6274c4c85c4fe79fce42e2a88d51121715556aaa90b8aaef55dc85c54e9a78a53a2972d2e52171483e6e5920ea5734fbc95c52eba5d642e292fd3c524bd490692090b8a47f48fc85c4fcd9f9a42e2890d121217143e687c90b8a6b7090485c50c5838e42e2a8ec1c3217152ee09090b8a9af045485c541984ce42e299fc123217145c611d90b8a9e708fc85c509d84ba42e29d7c24921714d2e9e2934aa6934f149a4537d893a42e29a1d3c5268549e60e290b8a6834f149a0567b895242e27e8cfd1217147fe8ff865ca4ef42e488e92e49fc742e47f1916b2e3625e4a0f916324ee25ac0e2967b235625f293bc97d1fc65c6c4bc888b1fc6)) (q (ReplayFast.packedGroup 6 0x510c9e789852d463dbc4898f8d1bf25acc7558bbf12f63424616956921c25c149e893d71e763f4c5e688a92566571c6148b8921d62e84b638bbb217a5b0c67f8c252d4e4b6496996c121d233ecb74953120363e746bf921925ba33dc7c992b925aa4b7c95696e7239a49848db95112b663b7aa71d59b2d3e49f436f94e32e364a04100931512e23e1c8cf933f2c69467e4b892ef0dbe25f4b8d92812532467c8fd863b0c8e52a48dd93f1255d3e1eacd969f24fa547c4b786df29c64c547c3897124ae58dcad24f87aa3e25bc9778f872b365a7c4be8ec12e363a6c76190672bf63e3471d89672e223b244c289111e7656249169350ab374bbca4e959b0fee1fc49118e6721de3db448d897d1c2a49c44b5522392fa25c4acd87f12e36488c977967d296a3efcb38858d2aea4a8c2c890d312da259c4b79479029251ec4b554b5ae364bbcacd87f10fee52749bf94b52c9a4d9c7548f012cfa25c44b6923d12de42a4a3888b11c2a3bcc4b396511e624dd4b4994a520c64762854c9712e365934b3e90a91f5a25ea91ec96d1c5a48f44b5564d92e21b7c4b6896f22e2073491e91912c9a25ac09b930aab375c6c91192ef293a3754acd86df25023a6c9c2896d12de30dc94c8ec12a3e3bec83e897d130a5a8c76b884b2cd6211440c95d112f634247b990d126fe3ed4b67897122e2073491e9191241625ac09b930b2c56525cb268e9522a24cb2b67c9852a623b5c60e90d9173235e47ee89132d9e3f4ca0d896b179a47e47a288e12062501c7158e01264247149538f6f177e2e2437b956925662e8462e8c2917765c1487596c327a23b4aacdc96d2b3625ac74989712e364bbca4e9281270a56dc938929924fa3b047da937f12fa3b5ca3788450f86487c8fc8f45125e538c89c9315271250e4a8894632681487e97789391fa61bfc37a898525ca25bca41919eab3725b4b8d92231d2625c4977949d25024a644be966b28de5b3c4bd898525ca4bbcacd896f209e3854a4e947112ce0204458921f2a12595a749d71b24464bbca4e896d1d364e1493e8ec112fa212cb35946f108a25ec7b987c3215251c491e88b11c2a259c4b791c724223a4c13e90b9128e3ed4a998f6f130a103ca96935b1bea4d7c72f88251d4a47647f950a9ae3625b49c2927d1d3652744b595fb24e249b489c90a8acaf25bc36f8ff5273a199c37886fd2cad4bbe4be916325de3a6caf289711fc65a24aef949d12da56e44b786df1d764d04a88971f12f2387c04089671efe38ec4b58f8d2bf5387eaf289711fc656e44b786df12da458c940929920b256f498a858723f53aeeaf289711fc656e44b786df12da458c977928125325a24aef949d016a518c82c95bd28ea4c542c3858f23f63b4475d937eab73458caf28971241602d4adc52efabbe5274a0f971b12f21ef442254e392da44e48ce55dfabbe538c4b555dfabca25c49c9897d1fc645c44b7916322d64a04aef8e3b236e259aa71d4e324fa57944b88fe3272645c44b786df22c64bbc70f896d1efe25ec4b383792cb211c2716d13923214f666dc96a3203212049ec562192d649e409f96212ad95796a4e95e4a9035204b229354abcb5794716916325de49dc4b59271222a4e1493e934d12da38ac0a4930b12ce13ac70d897b1cce56941bc84711d2a44c49969245279a3dcc8c28978a69b49dcaf292ef269a25f49c49163222a3a6c9c28fcf1c5a25b4715919d262e08944c28e2f228222a44bd837908e23a5c7b78e7922623a2c7368e032c8e3ffc461846727ee39a288ad16b1c594c2e9c28e9b26153f3e7e7898512da4c5e716916b25de458c93b896b1c5a49c4a7c8ec92e22259c70d897b06f211c4940847d262d3b267648df49f9f38b493b896b24e23f3c4bd8e1b12ce244caf291152d6a3e3c4b692ef12d63f348b18e2b12fa5204a1f925d20962334465897924de5a7c7608eff28a23dbc36f96d512de58b4b884fcf92da458c93b896b1c5a0de4977891324e257947e7955126fe2504b5a8f8f12fa520493a91c71ee61e7c75f88cd117e232c974961d24de514436f896f2c5a44fc4b395032b3218f49aa513f92da44fc81b527792da38b4a718e2d24ee2614987907523fa4bbca3889671cce49f4a7f933b244e1a4c4bc897d0f7a49d2a7fd2ef22c611c498786691c5a3efca7f92712a7257cc935925b027a08a47c591dd12de54d439593ff262147768b1962d23ba40da7c5c44d1cda3dbc7c5951321fe549a8eed34523ba4fb44bd5075a3fa51c44b38e6720ea0db41bb964f267a42cc87192a30dde3e1481b9310a4ef38b48b192ef24ee44744b792811d3637d494c896d261e53e4a3891fd12ce3a94869925b0dbe04f47b7844508e241d4b2790e3267a3ebc8d355e5a2c638b4af28ec321ba3ed498d896b261e3eacad0901f205e5554a95936f12f225f4af6866723064c04272931f1c6a461ca789234a63f25e48c1897d0f7a4c7a7d5d5e521ba3ed499d531ba2c6579486e8fb524f240bc99d55e59f6a57928c2d18526355796a4e933d2b6e25ac98787010dde57947df921f1c5a3eac84e8f591e824d527accf591eaa191c8e2927712dd42764b586692a2556dea4e9271267538b64be8e2d2b6e4274a4e916321a651d4b4391272e015a1eb43896b12ce05244b64e2dab6e458c84e949d284a588ca4680b7016a) (q (ReplayFast.packedGroup 6 0x30a496292c315d24b1c95f93d119ba46dc8529690ab6752748b18ed72a2e26144be94e924223cec4b591b712ce590c454889f23c249e4ae486292b6625e4a6895b11c4e3c644b7951f2bb156ce8b18ed7183a545c4c2897d293a53a49088f3b179a49e45cc9643113e22a4ae396a52d6e30b486c896b236e5bbc9a595c92b66408ca0392c315d22e245d08bc1256630a496392bf27a256244bd91f9214e3804b488e431cda42948628cdd1f7e5342b48d163183a545c4c2897d293a53a49088f3b179a49e45cc9643113e22a4ae396a52d6e30b486c896b236e56cc811940725862ba45c48ba117824acc61492c7257e4f44ac4897b214e38045dd96c3184a5a44b6b90bd2042259c3148f811a124784a988d791baa5a8ca858e412b864ce466792d12d825af4a1895b1186e468a968d2d325a2317c7ee9498ab9325f4ae4947ea14b5a94aa6941b17122e845e091632a2e26144be92112b1225eca868c1d2d6e30b468491e12a6235e46ea96a31f0256cc85291cd18ba5b9c22c90331ede4e5c61a54d1a3c2545c4c29309293a458c76b897d29d2484479d896b236e259cb2188a924f23f2c445971d29a24224a2988cb119a526ca67928f2c1a45d2862d0c5293a46dc4bd9279017a030c8698df302960684996915f13a63fdc73a93e7007d542ea4e91631dae25f4a7492111e7625ac8db89672b1225ecb2188a924f2499405e80c320b257f48458e131ed63e0ca85900d12f2501444595b10dca58a432e549da93a566cb1c8978a93b52744b58e8912de4bbc4be88b124a259e44b3908712e158e6a4e896b1d1225bc977927912fa58e4458925123c2259cacd90872c5a25c47e989851e2a4ebc8f692e51d724d049f1934507520eac1d88e071f6a3b6c81b93a120ae39b48bc8e7ca93b25f4a4e91e11d1225bc975920d13094bae97792eb1dae52748f0892f1d1225bc93c926111524784a889171239644848868ee129014baea4e91e11d1225bc97792eb24c15276744896f25de49e4a4e92712252556c9bf898512fa58e44bc959b1cce3b447e9964312e20734a4b91431dfe4e5c85d80d72c7e393c7b54ed1a5de25f4b1c89791d1225bc76b9129130a52748cd8dd52d4649c49bf8ed12886307486c955b1af230dc93c8b9911623d1449788af113e2f344bd95c7214e5a9470096b7177e30b495990e118524b0c87592bf27a23aa4748884522f63c24889941f275a25c462f9397210e5b1ca1a4ea9913e26147548ebf11ca23849aa8fe52d26262477b9080ad27192c31e94529ccf4bbca4e951f22e24bacb2289711cce5a4c42288e526a9556e9779129130a3b5ca3a8e8912de46444b88fd31e8a556a894d49d1d1225bca8b91ed2e0225f2aadd2ef24e23b44a4e8e8912de547ca3a919112e2399cb4988452ab6212c7ee941b18ba44a460e8697179a3ed49bf8c371baa49e44898fd323f21e74a17897b12fa58e44bc8cdd1df65a8c8538e01287239cc4a896ce9d134bbc93c86df293a3a244bc959b23c2545c4be898529ca3f4c73388af29523a444bd88e52955539662f897125de3a244bc959b183a43648f0951719ba527493c8b9923b65a946ea94e5291e49c491591b71d562efc7688967185a4fecaa7921b179a25ec68492b318524b14b8293d1273651d425f91911f3230d481190eb17125b1c5d097032d824ee4853cec1214d4e6e4bc959b23c24bbc768896727fa13ac9bf8ea912fa545c4c2919b1dae4e6ca2694a923b23b34b1e88212d26212aa72ce8912f25c6cacd91e125de52744be9517130a466c76b86df24f225ac45892512a5e56ec79d952129ca259c7fa80b923fe482c7eb95331f3e440c47a95289d1349e44be8e8912fa58e48f09577267e4d02abbd2ef12fa13dc36f92792aee5bdca258f4b1dad55de93c897d113e55dc44584f70dbe197c4a0897d113e3cd479e9273130a4d6ca8894751116539c89487bf2cd1539e323897d2c8a222ca3a94e71e9644a4939898526b625c499296672c62520ab3cd5172cf225f293cc97d24f2478c4b593c522c63ee409f967321a658644b353c592d604fc9e29211127247e4b1092a12ad94f16b39896712d604fc8ce94e9278a518c7da949f26963f449a7898504263f4c4b851e3a3c6385490894e92ce65a728f1d1e3226625e293cd27912d654bc87f905b12f5478e8b191e2a86b50d47b7553592e2444c35a9534ab3725b4acd90992b365a7c4be927d2e364a047618e9b12d655f44588967208a538ca3a813d133a4c2c91390ff2a563e34746897b1c320c2413e95532651489eacd8e9b12d63b0cb4f897d11624114abe896724fa5c6c9409475027a26749858ff521fe54ac7c6922712f638644ee827d2aa7554cb168e5912de1b7c8278e89211642faa71ce9b12fa55f44b3808121a53a6eacd969f12fa49f4b8d8e9b1d86538cafd8f8d20ce25bc36f8e3b2272434c0408966a0cf5c6c74d959b29c657ec7c6969f1d82419c938897d24fa3b0c977962d2c560734a8291911c5a482c843961128ea068436f89fd12ce3d449aa8e1b1df245fcaa39275238e58bc91492671d424fc47a491d327fa4dfc883953ca45351343c29228aa8f45c4454954726fe431c8be8e0928aa08e2a71d59b2d3e25f4760971b1d364a047618b99183a43649778dd512e231747ee941b2062538c4b78c371df6) (ReplayFast.packedGroup 6 0x5b4c8a995d5214e0804aff8f6f20b246749a48e9524ca06847319244a0935c044c28c35186e458ca12904912f25b4c8a98207040257fc9c993412c2252444b5954920b23efe8b18fbf01024994aa889671f6a553c6fd897b06de48c2a48d49d2e36458c4be968924f254bcad6908b2a420302824d049226625aa824c97d186a30dc8b19279209202044b395b128ea46740fc9491268202cc940504992fa49e48245701986a458cb2091ed275e43e4b80897ca09330dc86991b728ea4122a0dd41b23b62e245d08bbb2d86309496c8e9d29f630d28b1d163183a4364a4e9517130a47846bc8dd52d4636e44be8ae924f22e64a7492112c863cecac4889f115225ac5e6897b1a12571c8db96a52d6e30b4ad98e6328324574783933927b64eb4a038b891e1a3c2c7c2881925862e84aec9265178225e486995fd25665c6c853813718524adc96392bf27a2516c4b78c3724164e5c97a8f6ea8b7516c8da5339a2ba52748b194e92b66398ca8b898512fa4844b2192791c4656d499c896f102602148f791b52bfa4adca2dc8df2b594eb68b18ed7183a545c4c2897d293a53a49088f3b179a49e45cc9643113e22a4ae396a52d6e30b486c91e11baa5a8c4b5958912f63424ad994191e0e4eb4a0d940725862ba45c48ba117824acc61492c7257e4f448ae945b20e646dc4b395311af23db4a8f881312de30d48da96bf11be526c6798cf10f2e533a7b6d163183a545c4c2897d293a53a49088f3b179a25ac93c8b992c86227c45495c715d25bacb618c252d4a5adc61690d923c23754b51958912f63424ad994191e0e4eb4a0d940725862e245d08bc1256630a496392bf27a246dca988d791eda57ac86f92df27ba5b5c85e9021291e3174a9a92d3186e5b0496a8cd1257250c2a47d163183a545c4c2897d293a53a49088f3b179a49e45cc9643113e22a4ae396a52d6e30b486c91e11baa5a8c4b5958912f63424ad994191e0e4eb4a0d940725862ba45c48ba117824acc61492c7257e4f44b7596c3184a46dc7b695eb21be4b7c9ee96d7217a4084731896723f254c46bc948f24264b4462f96c1223208a41158cd1286250bc82c91a324ca5a8461b4f079cc62e64b5296b7185a43644c295311af22ba47838f832b6a3e849ed8389280e2e249f092c31742400c8008bc12cfe55a4ac58c29291a4b1c95f93d12d7e30dc61a92f328424644790927d1ec94576a4e91631dae5064a7495b31cc63074a8b898512fa484479d8bcd24f22e64b21889f1152571cb5296b7185a25ac8db89672b1234244bd91f921b24784a988d791baa5a8c574912b22ba5c948068f071f063c4473d95b521a23e84422897919ba4f6c1c488e5280e4f8496190032002061cab4958b285e570cb7793d32b5a5afc845956318694036a8b898523c254c48b18ed7183a35e46ea96a315d240349d6923511fe25c462f9417291e44b478795eb2abe484a896d517130a25f48f0912d288a51b2b92c9851e1a3c14b92917aa83356cc8b18ed7183a545c4c2897d293a53a49088f3b179a49e45cc9643113e22a4ae396a52d6e30b44b591b712ce56244bd91f923c23754b518ae92c225064895956d029638045df92b318524b1496392bf2dea57c478c96c71e1a5c9640c972528d93c66731896b1f063c647d0926d0712498c9f08e9720055b1eb089517130a4784a9891631dae30746bc8dd52d462ba480693ad246a23fc4b88c5f282e5b1ca22907b28da557c97055f1ac22259ca988c1d1af257c4422884924aa3c4484294fd2abe44949d695eb1e355bd6b0895311af21ef4b7a912d1cf657c48b755b3a2c65274a8b898512fa53a49088f3b12d646dc4b38bcd2c8622a48fc91e12a6230746bc8dd52d462ba493c8b992b665844a0c912b2ada052c09b8e0120a21ef4b7a912d1cf645ec8b7d55f2bd6444c9d68f1b98be484a828d1631dae545c4c2897d29d2484479d896b236e590c45491e115d225e48288f11201a23fca0b94451e365c948bd5051a2ba259c8b1897d2c86227c45495c72a2e2614908958912f63cec4b591f9183a47846ea96a320a2211483d88191ee62384a7e926d22de4cb474782791cda3dbc99c8eff272e4d1c4b78c3523a21cac796515d92fa4784a0f971b22b956ce8b1949d2a2e26144be94e924223cec4b591b712ce590c454889f23c249e4ad9941f2e36475c4bc87bd09de222cae4884f211218a44a995ad0cc255cc4b781cd1fcd56cea4e91632a2e26144be94e924223cec4b591b72c86227c45495c7183a47846ea96a315d249e45cc95b311ca1ef447090a52696542c72093392dde52a47d491b520e21cac41c86c5186a3cb2b77d49d1c824ce44be91632c8622a4a8b898524223cec4b58ed72b1225ec4bc90a71c02227cae38bcd23c254c4b778c1d1af23754b518ae924f22e644b78c3720fa5bc4ac98c5ca69742948b18ed7183a545c4c2897d293a53a49088f3b179a49e45cc9643113e22a4ae396a52d6e30b486c896b2b1225ec8f095b30f7a25e48538e01177e4acc61492c525862ba496392bf27a223847b996ef269634248fc95311af23754b518e432a1a39b4862932d1f7e49b441c91b5237225bc71193eea14b458c60e897d293a53a49088f3b179a49e45cc9643113e22a4ae396a52d6e30b486c896b2b1225ecad987bd12f2429c7008bbf2566)))) (q (q (ReplayFast.packedGroup 6 0x47dc8cc896b22c625e4aea927d227647dc8b189792baa49f48f6918b1f5a25ea8f6d1631ee22614b11926520b247dc8b189792baa49f48f6961b1f5a25ea8f6d27922c625e48a98f71130a47b44b7949d2baa588c93290d328ea49f4b8d8f6b1c26030484595aca3ef3dc48fb8dd5241e52748b1897924f22e648a9898523da25bc8ed96a523322f34b5b93c712d6588c6dc897d2baa3b04b8d970115d23074a748c2d242211e423e847b21c224e4b598db1268243e46b592c3115225ec6849019267e38046bc8bbf256630a487592bf27a2553493290d3026e4c2cab484532d7e25c4ad295b4aa9b553422a950d28363174a765199a93a25f48cc8e15242253a28ccd199116225f28ccc97922c625f4aea927d23325484b0895bb2cea4eea8ccd1632baa49f47d6897aaa4325e493c91632baa49f48a98f71130a47b44b7952f2b5a422ca9091989ee352748b189792baa49f48a98f7125323f548f6847f091625ec4b794e9268243e4a489521015e466294cd49d22c625e44be8f712a5e575493e91532e363f544bd929912ce52bc040802d04fa030472e8f3b242253a4b0d8ff51f6a5674993813d2616384485a4f3b92ce00b4040897d1e7646668b19153293a5c6c0608e5d21a641648cc8e2526154a668b189791ee225f48a992992afa3cec84895112c6e4d249c991b91eee5384a9d8848a373458c4be957d22a64a6440c917b2372238484954e1aa425382849d52129c155f69fd949d22c6575493e897d1faa25ec90894e92c3655f44899093081625c4add918b2c22554496d8f85207942467b8916312f2575493e9153253242444be88b128d239427b8c9791ee25274b8d92fb12ce54c44b591632da625f4aa491531dde122ca8895d51d8249f47d6897b1f1a3dbc7c09343288618cc98e9598a687458c9a18e3122a65274b69971b2c4e3c84723918b1c3a080c2288ffca887458caea927d24f256b4a21896e9f1b52748b195d524fa25f47d6897b2e364bec4b391531dde122ca889531253249e47c690792c4e519cacc86612b5a59144b793bb10725a12accc97d0c5218ccacc89331dbd519ea4e91632baa454cb8d953112d649f47d6897b2c3641e4a3382bb057a589c7c692fb12ce5b4caa493431dde38c4245951124f2444c4b88fdf29e625bca5995ad2716446c9365113a256458caea927d1f5a25ec4be9153253249e448991132d6a3e3c8e29091210a47e4a459599299e25027b8c9792a6225ac849949d22c65754760927d2da65c6c93c96111ee225ec205961b1e9e3c347828f8528da3efc91895fd06de3dac7cd8f6f2332552c84595ad12dd3d3e4bc896b1ee225eca5791632baa49f44be8f4f2916424cb08919b24f253f4a8f896f238e22fc46695992b5a1384a4a912aa9fb25e44b58f7112f652bca98840b22c6575493e897d1e9e522cb088ec12da649e4a7e95511f6a58348e393fd117e5714acc89711226250489590ef2d6a533a9fed16312f225f44b595d524fa3d3cb088f7112f652bca7e95511f6a471c46793fd1ee654c4205961d2c1a522ca5d94d72126454cb69971b24f251d409b930b261a54740ca93a91d2a11b492253a992f25274b0d840b2e36458c23893a905a20b6c17394b3130e42fc8a5829b1f7e0302986d27d25324d249869511091625c448990911282208487794cf91ea533a9fecf4f22c6575493e92749ee33d3c8b18f709e9f25f445791632a6224ccb08896b212625f48a9929912f63d3c8fc884911c225928fcd49d22c625f4454896b295e54c449991f92126575493e915325325b4cb8d92791026206441094fd2aa258349fe94c71f7e57f4a6791c523da11fc4b78f431d6256b48459198a98f25f445495d524fa454c94c9623284a471476f896f298e42aa7a7c97b12d6424c4be96111e9e37eca8895312c36458c49991f912d65754760915325325b4c8dc915b23da588c8c5896f1ed61cac7cd919320ca25c26fdd49d22c625f4a98893512d65444aea927d212658447a790890f8625ecb0d94af126647e48cd8ec122a64a64b69971b24f2204c4ab8819106653f4aa8926d1bf638ac7b794cd12e2561cae281e703ae51d47b595af1cba0302a66d12b21de533497884e12d261314330553192d6424c6bc949d22c625f4a988bcd2baa3b0493e915325325b4cb8d970115d249e45cc8dd51ea253a460e921108fe43648db958912725a8c4b3897b1a1247e444f88a92b8e3804b528fb3177e30b495990e118524b0c96392bf27a24604b08912b1e5e3d3c844915b102620648688fb52d9e38ac4b88f6f08b255a4ada96be9e9f23847a74f2f92ce584489588a923f211fc9089299238a424476f8f2f11c220647c090d12be23dbc7da9412a303484477791812a2248fc920964512e22084461949b2992532a849d16312fa575493e915325325c6c93c933f212646dc77791e92112259ca88848b1186232c78f8f5122825914497949b12f649fc33089712996138427494cc9e3f458c8a9933f1dde122ca8891b712ce424c8f49299126642444098819106e20f4a7e8f1f2af54126b228660ae035c0461a8c3722c6527493c897d20923d44a74968924223cec49c896b1e8a227ca5491b712ce429c4bc95b1296218a43628fa8a14f30d44be9049293a53a49088f3b12d6510cac4897b127247e48b19425186e) (q (ReplayFast.packedGroup 4 0x57548b19279267e45ac79b4ec19d82259c8db896b22665752760cec112d654bc9fd8ff512f93b06aea84ef22c649e4760896f1c464cfc8b591c92c824984a82916912fa07dc4c28971233a3f4ca3a90489c4725f460e9279173252745748ec112de388c9ed90312baa458c97388b1179a5adc61690d9280e4b0cb80889f1dae3d14ae38b8917422f049598c2921d64afc9e896eb2d86309496c96d71f8a5b0445787bd111635e4a8f84ef1baa53a4b65920b12e24c4c8958e7b22f6420a989d0f926261982b65d163284a4994b6596a3275e4b940599340a9d3307493c8b99293a2ba4760896f1c464f6c81895d522c64b9c4588bcd2d6e30b486c940725865c0444f8ed71e8a571c5c48ba117824acc61490eb257e4f44b7596c3184a4b64b6b8fc52d8222bca748d79284a3754a3a911b2bfa18a48c8926528c225c4b658e4b27b243e2760d5d522c65274760911b2bfa18a4a88897d0f7a53a490889391116396ca2991532502507c7a996089cb75754a298e5b2baa458cb11847d24ca43e422a8e4b12e1396eb8e8984aa233b04319862922c6527499f916b23924d048b4897d2a2253a472d921108fa3ea2760d5d524f256c44be55d5a2c625e48a995d51d823dc44c29623233225ac8fb927d08f211f423d8447204a499409b90d2a4fb) (ReplayFast.packedGroup 3 0x5754445917312de3b048b19279267e45ac8e493931f961ef40fb919d24ea51d4b228660a2e757548b1927922e64cfc8b58f3722d23f2cade808112ce25f4a97898528ba46a2a97d16322e63cdca97896b12fa45ac93c95d5267e3f2cade8ec12c46499490194f8a2e725f48b989852baa49e444587bd261256c44b38081236e434c4b594752b5a13d427395bb1fea22c49ce96112a6623cc77a919b131156c6aea87bd111656c4a2e9088ab63575493c95b0a2e745cc4b591b712ce25f4aea87bd1116458cb118ec124f242328b9d1332ba9423684691732b6257f403a9265088e3d0a895c7bd225639ec8bd92349e6f))) (q (ReplayFast.packedGroup 2 0x4224b2284ef28ba1982a8fd33f22e625bca8f95d52bae1ef4445954b22c65094940927524ca3dac82c920b1f0607dc4b8923521f2244c8f3908912a6535293ad163267e45cc4b795d51d824a043de888b24ea5c74899945312d646748c891b703ee25c44b390f92255514ea298fad1f0225ec83c930aa67f) (q (ReplayFast.packedGroup 1 0x458caea933f0f7a52744c293af25ca43e4a0f8844a93b4cfcaea87bd111652748b9896f22c63b0493c951f283e46acb0890f9229e25ac8db92e712ce) (ReplayFast.packedGroup 0 0x25b44be917312de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12100000210000000101102000000000000110000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12100000210000000101102000000000000110000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12100000210000000101102000000000000110000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 116, 169, 176, 180, 188, 220, 225, 248, 253, 256] 0x12100000210000000101102000000000000110000000000001100000002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)

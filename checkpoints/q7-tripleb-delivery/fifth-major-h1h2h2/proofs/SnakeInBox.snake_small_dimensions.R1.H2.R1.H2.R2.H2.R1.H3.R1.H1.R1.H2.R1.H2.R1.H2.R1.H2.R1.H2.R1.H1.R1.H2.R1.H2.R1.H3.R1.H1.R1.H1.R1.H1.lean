import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b7)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xe61ac31843) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea394718c5)) (.fork (leaf 0x16a2744a815) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635469853)) (.fork (leaf 0xf61cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x107169) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23a472869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2022043e841) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1ce1dc33847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c69897)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7)) (.fork (leaf 0x1da2c45682d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1942682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d439855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045f8b9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xced96242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f636c6589b)) (.fork (leaf 0x13623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b448831) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d21c434867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2c45788f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b232462889)) (.fork (leaf 0x1021c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718c3)) (.fork (leaf 0x16625449883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d22a453889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf61bc3584b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63746d85b)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e434839) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x6704e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1101b9)) (.fork (leaf 0xde1a433827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1de3a473867)) (.fork (leaf 0x1422644a889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1aa3144a855)) (.fork (leaf 0x108175) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc5582b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19631c61883)) (.fork (leaf 0x1da1b435865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422744681d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646b859)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1cc31833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x16a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0xe619431843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2e45b837) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bf)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca19431845) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3a472865)) (.fork (leaf 0x10e195) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda1ac3182b) (leaf 0x120810))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4d897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63746d8cb)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1762cc5583b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1762744d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e43b875) (leaf 0x12b826))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5a034)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x10f1c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844e899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf61cc2d853)) (.fork (leaf 0x10f1b3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c718c7)) (.fork (leaf 0x13225c4a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b23544a855)) (.fork (leaf 0xf21d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10ea1b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x202304588a1)) (.fork (leaf 0xe21b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15626c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11620c05803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xee1d439863) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x16626c49883) (leaf 0x134838))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1d432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x121892))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219c32829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x7506a)) (.fork (leaf 0x1622bc5382f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a232463889)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16629451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a22c448889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10915f) (leaf 0x2023e440879)) (.fork (leaf 0x17a2e45a895) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x1b22844c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e460881)) (.fork (leaf 0x1622b45282d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xba15426845)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f42e83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d2394718a5)) (.fork (leaf 0x16a2744c895) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1da394568a5)) (.fork (leaf 0x1722dc4b837) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bb)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1c61cc35863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca38c62865)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e635469893)) (.fork (leaf 0x1e61ec39833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3746d85b)) (.fork (leaf 0x20220430841) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a2540e815)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1dc33837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4e01c)) (.fork (leaf 0x1da2b44682d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21bc35867) (leaf 0x124818))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x11018f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10d197) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235462855)) (.fork (leaf 0x1ea1d439865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b435865) (leaf 0x122814))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0xf21a433829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2c45782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b234464889)) (.fork (leaf 0x1021c434831) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce39471863)) (.fork (leaf 0x13625c49883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1722a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf61ac2582b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622bc48831) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62744d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x72064)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12589a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846e8d9)) (.fork (leaf 0x16228448889) (leaf 0x133836))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf61cc35863)) (.fork (leaf 0x16a2cc52895) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ce1a433827) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2b45582d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c632c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0x123816))) (.fork (.fork (leaf 0x102145) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21e434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646a899)) (.fork (leaf 0x104a07) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239462865)) (.fork (leaf 0x13e2644b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622a453889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf61b43582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x14227c4b81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1762744d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e43a839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5d03a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744c821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xda1ac32863)) (.fork (leaf 0x1722d4598a5) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f22e45a839)) (.fork (leaf 0xd219c31827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba35462855)) (.fork (leaf 0x1ea1d432855) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762bc558a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762d4598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe21a432829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1e23a473869)) (.fork (leaf 0x1422744a88d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x14620c11803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xf61d439853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2e45b897) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc4c839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be2fc4f897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe21a433849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2fc588af) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d232463889)) (.fork (leaf 0x10a16f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c62cc51883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1ce19c31827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de39c718c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x5)) (.fork (leaf 0x1da2c45688d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b43282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4888f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xea1942a845)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xc658523e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da394718c5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b9)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac31823) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61bc3686b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3746d89b)) (.fork (leaf 0x2022043c841) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ce19c23827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4e89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ee1dc39837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429813) (leaf 0x87)) (.fork (leaf 0x1da2b45288d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca35462845)) (.fork (leaf 0xfa1b42682d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x101147) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45a839)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235462895)) (.fork (leaf 0xea1cc32855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f636c6585b)) (.fork (leaf 0x19623445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf21a433849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc3585b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc4782f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d232462889)) (.fork (leaf 0x1021c434851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea1b432845) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf61bc3582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e2844f81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c698cb)) (.fork (leaf 0x13224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c457891) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe21a433865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1762744d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12581a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227448821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2d459895) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x10c175) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762d459833) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a473869)) (.fork (leaf 0x13a2544681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0x102a03) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10d1e3)) (.fork (leaf 0x16a2744a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619431823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722dc53897) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x63e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xda1a432825) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3a472865)) (.fork (leaf 0x10f195) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61b43584b) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3945686d)) (.fork (leaf 0x17e2844f897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f62ec5989b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de39c63867)) (.fork (leaf 0x1b62744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c63897)) (.fork (leaf 0x1021e43a869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844e899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x20238440861)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(finish h)⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xee1a433863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422644b889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba35462895)) (.fork (leaf 0xfa1d432855) (leaf 0x129822))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b435865) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63dc798b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1962ac45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d459833) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744d895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439853) (leaf 0x12689c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639471863)) (.fork (leaf 0x1a62cc49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19226444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1d21a433865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x79072)) (.fork (leaf 0x17e2c45788f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b232463889)) (.fork (leaf 0x108a0f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16629c51883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x202384688a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xce18c23827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22e44c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023c460881)) (.fork (leaf 0x17a2c45682d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43284d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xda19426845)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1aa2744c895) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2dc59897) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bd)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd219431845) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5789f)) (.fork (leaf 0xf61b435863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c63897)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4f01e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x10e1c5)) (.fork (leaf 0xe21bc3584f) (leaf 0x124898))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844f821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12223c46889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10815d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3a4738e3)) (.fork (leaf 0x110197) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ea1d439855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f636c5d87b)) (.fork (leaf 0x15e2b45582b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023045c8a1)) (.fork (leaf 0xe21b43584d) (leaf 0x122894))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2d459893) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21e434867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x16625c49883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ca1b432825) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea39462865)) (.fork (leaf 0x16e27c4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x121812))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4778ed)) (.fork (leaf 0x17e27c4d897) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6589b)) (.fork (leaf 0x19224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4568a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xd219c32849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x73066)) (.fork (leaf 0x1622bc5388f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19231c62889)) (.fork (leaf 0xde19c2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023846c8d1)) (.fork (leaf 0x1a228448889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1722844c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f460881)) (.fork (leaf 0x1622b45288d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac2682d) (leaf 0x123896))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x20230440841)) (.fork (leaf 0x1e62d459893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2744681d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43a86d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae35469893)) (.fork (leaf 0xf61dc39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x10e1a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d2394718c5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea1a432845) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2644b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1ac3182b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x10e1ed)) (.fork (leaf 0x14227c4781f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63746d89b)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e434859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224446889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea1cc32863)) (.fork (leaf 0x1722d459895) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xee1bc34867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22644b889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3746a855)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc5588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3282d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14227c4e899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x13a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x1f61ec3585b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x10f1cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1d439865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e27c4b81f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f636c6985b)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe21a433829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2c45782f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a232462889)) (.fork (leaf 0x1021c437851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e639c728e3)) (.fork (leaf 0x13625449883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x85)) (.fork (leaf 0x1622b44682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1b43284d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15e27c4788b) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x104169) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec39863) (leaf 0x12781e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da39471865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115e1c38e4a88ab0e1c7244453870e391a17ec2fd1ac5114617e8d60888f0bf46af443d85fa357221dc2fd1ab50c7e18f8d5488730c7c6a94437863e354221ac31f1a9d10c618f8d4c86770cec69b442d867634d2215c33b1a65109619d8d3088470cec69744218016349a20ec35f199d106e1af8ccc882f0d7c665441186be3322205c32119590cfe19f8c9c88130cfc64d434f869e323a1b5c34f19190c7663f836b063a31c2203c36b18d90f7e59f88c487bb2d0c31143c7967e1812160cb4105810ace59e82b285630ac44618b54878b0b7425043c3968a010c07a43b58996134c5ab83b38dfa1dfa1cdc7830dd21d3a1ccc6bf0d822d9a1cbc2cd0bee23fc2f64391822e2d1a1c4ce6111aa398a1c3ce43000239121c0cd390de234ea1becb4b05021c1c40343798112020a1bbc751060216dc0218b44836f06dc3a8403b969e0c0c01d830a86cb1d3c5ef874c86a73294653833d8c022d2219dcd2b059e34b218fcd491a9605de384870b169605dc5ab430f9a722e7469d430d9aca1c9c6b342fd9aae0b4c6ac40d78ca6035c5a641099a2e34546748b9719d5040e67f81031a01002e0058d1119fe340417c800b06b20d7c6888109197e333c670800b06be0c8468881091a2633dc67c8ce919d63374666837719790be66698b9319a904266808cff196a2e2465b400b86f204241af8cd106b2330c1a98cb3067e328c18682fd061e0c7c19d82f9001640248038c328017002c62042f985f2313a19dc33b18b10c7e18f8c66861f0c3c63b42fd85fa321a186c33d192904261af835906420cfc1a78ce519ce334c66a8ccf197e330465a8cb7195e32746478109063a0c346378c7118d6317c0aa8c5c821331fc63c8c7b02120d921bcc35f06b20c8467d8cfd19d233ac1b98ce1199e33041bbccad194a2e14653437399d633a46698b8f19a90dae1b58c5b059631721b5c30d18bd0d9634a8b4686bf33141688cc686b30c841a98cb086430d641af8321063a0c346408c8318f631bc6388c6b18be054c62e435f869e32421acc33f193d0d4e1a9834f067a324a1a9c33f19410d3e644800319150cfe64b82cd19310cf617e832119090bf618782fd18e90c3e18f830f18c90c7e19d831f18ad0cee19d833d200e4014618433d801630fa19dc2f918990c8617e831d18e50bf618782fd18c50c3e18f830f18a90c7e18f8321200a400c6174321801630f218fc2f918950c7617e830d18c10bf618782fd18a50c3e187831d20064004616431d801630ea187c2f918910c3617e8c51061a0c3c7ff8ffd18510c3e0058c36861b0be462242fd85fa0c348008fff18550c360058c3885fb311c17ccb411885002e59e8c34801300245ee800a85db00245ed800a85cb00245ec800a85af00245eb800a85ab00245e5800a800f00245db800a800b00145bb800685a700145ba800685a300145b98006800700145b88006800300045b78002859f00045b68002859b00045b58002859700045b4800285932d0c59f8b62858f2d0459e8b60858b2cfc5a18b5e85572cf45a08b5c8537002c59b800885332cc40054297962e002a14acb1500150a4e54e800a85232a6c005428d952e002a145c9db001509d64ec800a84cf275c005425791d2001a125c8e7000d09264728006846b238c003423191c2001a110c8df000d083646e80068417236c003420791b2001a102c8d7000d080e45a800283fb22cc00141fb9162000a0f3c8af00050796456800283c722a400541e1914a002a0efc8a10015077638e800683b31c6c00341d58e32001a0e9c717000d074638a8006839b1c4c00341cb8e22001a0e1c70f000d07063868006837f1b7400141bd8c76001a0dcc639000d06d631b8006831b18d4003418b8c66001a0c4c631000d061e3178006830b18b400341838c56001a0c0c629000d05fe2f3800282fb178c001417b8bba000a0bcc5d9000d05c62eb800682db175400341698ba6001a0b2c5d1000d058e2e7800682c3172c003415f8b92001a0aec5c7000d056e2d5800282b3169c00141578b46000a0aac5a10005054e2cf800282a3001c2ce8004829f001c2cd8004829b001c2cc80048297001c2cb80048293001c2ca80048263001c2c98004825f000c2c780008217000c2c58000820f000c2c4800081e3000c2c3800081df00242c2800a81d700242c1800a81d300242c0800a81cf15f400440e58aee0022071c551001102ce2a680088163152c00440af8a920022056c4e1001102ae26f800881530f7c00440a785aa0012052c2d30009028e166800481430b14002409f8532000204ec2970001026e14a800081170a4c00040818516002203fc18d000901f60c3800480f70604002407982fe001203bc151000101d60a5800080e702cc0024071815e0012036c0ad000901ae055800480d30294002406781460012032c0810001018e03f800080c301f4000405f80f60002029c0790001013603b8000809701d4000404980e60002023c06b000900ee0348004805f019c002402d80ca0012015c063000900a60178000804f00b4000402580560002011c029000100860028025000d007e0028023000d00760028021000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2d3a335c88f10a5180e433885489a7134c5a845ad82ea1132243cb4f06162dec18343c3890e2d1406483c2893f133424bc49f1786125a279c95f12b62d9a224c4f316b510862ff860301fb2d1407e8b7b01f1106e5aa82ad0a46107a140c4d10322128a13ec893169a09f41408b4b113a2d1a205cb4d04be093a1b9c1f703ea0aaa1afc61d0d410d66383877686770e144b18b5286530ca45a8432196aa0fa4256841e863f11245ab430f859616b217ecb490fd22fec3f241038dce1f82080c8ff11f60b1206fc9ad183626a2005c30f0daa0bf418f833f1a8e0cec20d840b00160c841ac835f1a4e34546948cd306e6040466a8cd31a2e34546528ca701be19ac5a24101995a33040818cd519a6345c68a8cb5196e04043448b468207333c65e8ccd19c633dc0818d0c8817102c66e8421021233ca20dc4210212106c67b8d0f001634a236ac30d1ae10c3e6c18d810daa0c3c6b946d5867e350c21c8451085b0c346b7433f885a1b5420b8d0f067e106c67c46d59a4a105c6848cff1a02348c68b8b991a29105e19f8cf519e60dcc1a7c31d19b10cfe18e840b19bd0c7620b86d50db20cfc1a786d106391b661a98caa8dab1a0c65d46d18da22d1c63d85c118f11b4663c805d18f51b2e71a80071c6d1b0673780051ce11afe73e82f11cfd1aee79e89cd1e751ab63568b551f3e2a2c7d046ad9f3e12c47d0469596b63f2c2928fc88d1b3fac1768fec883b3fcc0048ff48837102c671841d0d060d6465f440b88361a341a9840a8d1b1a0c65e4353994a2d2465383530a0e2d121c4cb511cc639841c482bf16ad085610a8b4a8d0b1bbc3f04683996a026465b46819a2a345c36986cd059119e62d9867c8ceb0b4416346538b6a1d42320c6fd0ef918fe5aa820d040a286231dc7e7169118e637787e688df3e0c2378f848c6f19042d985ac8c6b05dc04c8803042911867c184611f0918ce5aa8a1f182a2882318cb47030e06e4351462f8fbe2d220e0c77703821dea316cde91bd620b45a4421f843e2d2a1e2cb5909960f12292c5250c4e2d52289c51316b518ae5a3865f0c53223c350452796a211c416380510a4d189e5758b488c472d1c35285e10c431ac4164461f969e0c2c01d8b55084e107c053807d058d181e25384b316c918165ac84b703261262300c683168905ce0b982148bd7030406282aa8bd3100c20082aa8bcf12a425a8b648bcb2d44194832d1702274c5a342f196b20bc45a845e396a624e460a893a8bc32d1c35281830d41177e23883048bbb24d45a945d98a460fa428c45d794362d5229cc9570a7225322eac8671691174e36786d116cd17465328a6114be298c16486c90b9f1b2c5b345cd9f06299c7c245cb93622fd44d941e383c609d45b344b189622d622e4cb59093e2f1424c43df969e2d4c242893505620f7a2e3cb4d04fe063c128405d80ba2d42117cde9045e37aa2e2c6d50dae2d9a2e1c5f50cf916be4b9896d059116ae5348a6f16cd00ce0198b4e864f0c9c5a845a99b3a36ca2d3c95717d6254208dc11b168d16965a6872310b9168e5ac83f5099616522d0c93d16a505f630c817d09f9167e5ac83f5099a16522cec95717da25522cdcb45036a062c33d424f849e2d322ccc6e50dbd165e5ac8497179a126a2b2cb59099615921dac4d10769165624b8b588b273ecc16b8fb48b232ebc127458f8dca0b1208ecb4704f2047229cc1870a7116365a682770aa5162e7c18f8514ea29dc1644589823a2d1a2c3c9cb09f9045e5a38b87022d026604c861f168d161676c8eee8b073d1c16a8f488aeb3f542ba458187ea14322becbc70a2915e64078b4a8aef0fa428745578aae3f7a2bac5571fb915c65308a5f16cd15be322867e8adb0f245b2456b94b22d5a2b3c5670d4d15a65a2886b0c8619fa2b3cbe10d5107e65a581f916922054407456587c6125a0e6c74b039a1d222b1cb5109960ca22b0c6eb0591157e5a884d1065115563d686de8a832c2c2aa418d831a15022aec7850f122d9a2adcf8308b63e122acc96f16cd155e7ec82e51fb5155638388048a9b15345a24553969a07b4126455190ea2d220e8c1b503a20b222a7c77718061de22a6c67d17de19ea160c2c10a9723545ab454983720b222a1c74918061d1a2a0c231059114e612b82c8844b37a41128dea8a5709445a644e589ca2d4a126c24d169914a644788568a4f2d441958bbf064d14465498b6686570cac5a84099813218845a5450b8a222d6a284c2df05b20aaa283c08f0c062d4a146c28d0f121d3a26fc2e709bd14164a6820b12a5140e0ba844482d72d2c0b5821e8a031e5c3ce84e289ff23444a644fd92aa305c4a944fb83e62d2a27ccb4d03ea069c12644f78d022d1227ac3f509e714fc28644ef938e27245b344ed8a862c3c5a544e392ba138a275c9bb136e2d9a273c34906960aaa272c4851272138e4b082c889c31a145a244df85c20aaa25ec097042912ee3c08bff0ef5124629f8541101510161fa8b5707d210145aa8ae9092112ae5a58b5b0a1a017c10a44958242048c163449395da1452248c8c114c62872246c8f311ee0b12245cb4b043e2e8410d4487875e2d12242cb53126a08c449c44838a4e1f8223fcb450776022407a447d868e0d141554473879e0f5447889ae88e30cc419b82c688db3fec8054387870e393a22cc3871c99)) (q (ReplayFast.packedGroup 6 0x1fe21b5c31d1a0a0dac3568d1c88470c74211868d1a0d164e2c986948fcb1f9434a47e98b261fa2437c7e50fd121867c08f9090bb3dfc7c8485b9f023e3a42ccf7f1f1d215e7ae8f6e90ab3d747b648539e561162426cf051e3520f67818f1a906f3c1478c48339e063c62416ced91de1207676d8eee901f3ac4763480d9d663b1a405ceb31d9120262238e9c870f38441c348079c260e1a402cde71bf5200e6f38dfc900336ec6e8400b801636aa3fec00b1b511fe66828422863b1fe418e8cda8ff3335c678441d9fc61072228cfe1083910e67f18fe6885b3f847f342f985f2364a203c2f91b21002e17c800b1b290cfe2038d7a85f31fe4216845108720be419f8d448ff3101c6bf47f5880e35f220ecfe50839155e7eb85568d2b3f1c34a47e99f8a1a5237acfc30de91f9e7e086f48b273e742c947e59f36164a341cf990d051aee7cb86828b6f3e542db44599e72116222bcf3708ad160e79a85830d763d022c1c5831e991b6675186c187123a3a223ce5f088d10f672e843c886f396c21b46bf9cae10d21c4c4530d7e1b0472a83891cc91b063608e728d7f1afc74043879c4a0e1a212ce210849104670f84108d97386c20444538fc6114c3658e190db238aa365c6cb1c711f8e70187df9bda1f666ec87d79b861f566d886d19b3610ee6c38431861a35d2211cd1b06d50c36356830d087610c469e8d1908450c361868d688d5b340c346ccd719d90d4e635835288db31a41a9441d88da10743468ff0883b10747fc446d88da1ab43468fee8d5b10747fb45938b263ec43568fa68b27164c7dd46838d063ebc3568fa48d07164c7dc45b78b6e3eb43568fa28b6f164c7db445988b21aec7a244598b063d4222bc4570d763d0a22bc5831e9d115622a86bb1e7d11562c18f4a888f111c22a83891cd911563608e7a888f1afc744443d887a111c1c48e6a888f1b0473c443d8d7e3a1a21bc437087a0e24734443d8d8239da21bc6bf1d0910d621a84370712399a21bc6c11ce910d635f8e82870f0e1c21a86d91c6510d63658e40884b116421286d91c6110963658e3e8823115c20886d91c5d10463658e3c8813115420486d91c5910263658e3a880f101c22382f91a8210da203c30d1ad90dae1b5843d086a109469f436b861a35aa1a9c4110d060d4c204836b080e1b421fdc5b700862d121f7c3fb16ae0fbc4f28b548fa73ea42698faa8fa33cc479787d11e5e0ef479847d1937e2d4a1eac9d3168e0f545a8440b969a065c20546418f061902329c7870ca518de16680b7012e020a2e9c0d503d209e40d382588ba30b2c31b4599859e16622e1ca5f14c2174c2e8450d968a19242e141f983da07e21bec27906f913ee5ad8b0d161613ec28644f589ea2d6a24bc49716b115fe33287af072d00262678009079a15fa33fcb450cfe2f94270451596921fa45f387e682372d6c28a4117822e046a05ac2d101691f3e28a8b5a8f9b14345ad45178a2e2d6a222c44516ad1f2e4068b4a8f9320245a547c78fca2d223e2c7e316911f0e4058b4a8f83201c5a5437586ea2d4a3dfc001116d0b5e16b8a9e8f7b28745aa47b794aa2d5a3daca5d16ad1ec652b8b5685cb0b9458c47a9800a23aa3d0ca5316ad15ee52d8b5685db0bb42bd40f981f22d1233ec67d168919ee33d8b448f3f19fc5a2479d90b22d323c9c855169918f6168863c8f0324ec5a9475b926e2d4a1eec09907b90a76000829c8ea724e45a945db8006176a16ac2d513b9107e20f8b5486f70dec5a943e185aa0f8238fc2d30e3d1cee166808281e703cc5a240f581ea2d1207bc0f7168903ee07d8b4486070c0c5a746df859600c2180c301169d109e2138b54889f113c5ab444d889a2d5a225c44b16ad01be001806e893312645ac449d893a2d6224dc49b16b10a3e16786de843308645a5421b84362d2a10bc2171695001e003828e843b08745a5430b86162d3a184c309169d0c161828b4e894312845ac4735943e2d52399ca2116a91c765118b548e370bb4597432d865a2d42192c32516a11c660048b328e2f216c5a647158fc22d22389ca1916a9045608a8b468227044c5a3450f8a1e2d6a129c2531699095612a8b4c84a309445a646a78d4e2d1a2f6c2cd0bd91aae3558b468d431a845a346a98d522d1a351c6a3168d1bce42e8b4c8d4b1a945a3446390ae2d3222ec853169910ae004857e869f11742318b648087010c5a742f988560be468f8d211a2e345408486f305f2347c0848d151a2e348435b8b471a023414677834f19a6035c66a46f3968a04a45a38cff1a0a33bc1a7841799a6198c66a42f98de6105c6808cff05f2105c67f87150de61c4c1a78cf119ae1044341835308120dac368840718d22df46354715882e33fc3798b4519d633bc389834e85f333a467782f9069d1c4e66980bf19a916be78385af1e111c465a68855180e2162387c2e905de0aaa067c0d3019e0aaa386cb4510d217fc27b470b9b2e1e2c6cc43ed87da0aaa384c0090afd046608c8b4687671e0c1d946f9897607043c382c88def25d44bc8b668da31b4463e4417882e342234ac6951f9d1bd634a8fcc8de7105c685435386a632a2341c68319711b9675a83391d6d1b866f4881b1bd51b7678389631e111b6e00282c68db338a413e8e268dab37dc6fc8de91bd6377c5da8dd68d1320145a54307860e) (ReplayFast.packedGroup 6 0x16cc43a874895372d3413c80bb04a52a661a9838108621c2c2d44a97937a193c4d54a95896e065c24c8bd109352a3e44d83af13612a36199833516c916e62dc85b1061d2a165ac84b70322127253fcea116a23b0c7628a798dca3aa47458e9494df3afc76086e51d161b6252dc46d1efa282443087e90d76155c3f3857514b529a63e08c090d111eae3d58b4894bb299c2358b5694b3219c5a447fd917a175a005c3810ffa29746c281cf14b2002a52ec4070015073e0e78d728fa72d647a983ef1ea90e061c08b4888db1f4c5ac435386a60fec23649a193422d3a3e8c7d1169d296e7f4841c94b30cfc17c46178cb2185c2f64a57817606545154a55832e294e26584a2888b132c2224a4b832a00d2522ca8515060b222e3cb4d0176171a51dcd170252345250eca1d0af528d61d583a08cbb196432e82c49457015c01a4a29846208144ab4035806a1b7a351c16102da1a8a513c6e30e912896353815f0d41288e5f1879e94431acc35a8b6685632d4c1588a1f8bfe17724e2cbe50b4124e612482210eb518465a386af0c221a9a258c4b116a90a9615283bc8ef32d2443a8938877b0aec14e417182e20ef45a74171938a2d4a0b4c17102d219ea0e1c1c30ef1287610687a08c63146c28c4189831218c250dcb4d04be065c29544af895e126250cc61d1021269e04989a6932f2d3413b8996942f1e0c1644a158f0a1dea506c61d1299282e7be886112f228267c58f8d0ab63dc47bb41898312060435147c59692205c2fe831c86d72d2443888130a290c765a487c517ee1f1a084c31d02120daa503c6ef1691280e75f89f99d2a3aa23cdcd970f3636624fbcf83150a3e120e7cd97039e36624f7c4e30b4e13f4467861305910c7e5ab831f177e11324f6c9610c26254a4f5cf651eed27a646782c893ab0d6438389d48f2b365c3ca8d9893cf37046e441bd82462d1a0c3c18703021d4a0c5c1bd03161d4a4f2c2bd129907a60f481eb055502d604a80b493bf280c38a47919b2e1e446cc49dd96ae3dcc2ad88591ef63e2c4bc49db92ae061c4a649d99bd2209c6f549d784c609745b249d582c21dfa4e9c81313a518c6318875291cf2d2c40a88e68c73099431c8b488287141c2ff80f4827b345c68a813d02860b1a0e9c1d30c75274e40c8b66939f3bac4e6ceff1e29269e042873a934b2d641758910934339441578e5293332d3413f8997834209324cac4cb09410af615e829c92ff058c0ae86a284a325fc1288b4c932709e42a949838e9205943a7497f97ee1d2a4becf6912f73dec7c5433b86760b1a4bcc86f0d76155c3f3842d0aea11422e3c5c7169925de37787468b8f097c2e34975902e0b224b9c279168d1c8639087250589258e6e48dde84a31d1c3a682650e4e09421f6c3ed16b1252e5ac84cd122524f65a3861d12a614142a486a6927717f449f49398dd21c5249bcb4d049a2e8c129493596961bec40a87ca926707740e587ca92531aac5f586a492432d640cb891f96b212bc2e44919968e1abc30986a6922324445ac49178c3217b248acb450bfe21d433e491396b206842ca49118342243e268859492132d3412e826f04a524165a587070c3a2c2c34449038592092c11087128a5b2bb42968b5291fb1c540c5863a91eb2d1435785f909ed23be5aa86ef15161cca45ac8b51695031e43385a48187030c06382aa855f0ac41578b5291db2d5439988b102c605b43a348eb969e12dc020830291d30b14470830e91cf1bfc3e548e589a6126a0a3c8c10e2505160a3814516c9238e5748b4891c31cbc39682c48e631cc424c48df83260aaa46ecb450b8622c42da867e91b72d545b38571150e1cd246cc72b0e520b1246bc30517760c2246aca8b00751666394859891a72d142fd86af09ed232632f8b45137a17ec357886b09ed231e37682c8878f1ccc11a85d6811f2d4c04783c6918b27844f182c491872d4c2fe87c7037a1d4a45fc1a110ce1c9c37948b7895a0fb245ac611102e22ce2bc8c010f8522c65318a650591023e047833d867a2d12457c2e3018e22721f6c499174e12821f5c3eb07d922b603482c6915709c41428b6491530a8414e48a783e622960f882aa91470a9414e48a187fe0ff41554627969e0ab426083028a5b189c2968b54913b00dc0d186de85eb195c2f642f385e60bd4155489b969e26fc1de8b52912707ec10187a085630ac45a7487f969a1c8c433871690f712b45ac83e3078920c619c8b4e8ff312b416e849c8fc73d8c7ba44559eae3ccc22a47df9e1a3c7a3eccee31df91f5e7718ef68fab3aec76846d99d223a92365ce911d551afe36586be8da337bc70246c19bde382a356cdc51bb51a566e28de0887710ec6d9430d861a363a229cd771b1d10d61868d88881335dc6c4438987121b6475e438987121b0475343898712102421a84531cb10e261c48e9288131a3420487e31c391a3630487df1c0d182630187d91be1180e2b987d71bb915ce2b987d51b8d15ce21d86d11b6910ee218843b1b3d10c618684311b150de6166801308fa0de2186c423061a35e22aac1a1169a06943014031801e003416580570a1200c2041c2cd018202240f5808287af0f541eb42cf8e5a278c16787030dce155226dcb2b10610f6e59488c685132ca4304426d851209b21ecc3db07b1120626d8480856b15cc15a431d863a))) (q (q (ReplayFast.packedGroup 6 0x215e56088568b072b047b544478b063c34792443d887a26842238e9e958710f474d4ab9887a3a622c1c5831585115e7948456952b03645b841b787f606da481c4d316b1191e05f8647168d151e58785471695198e05f8663168d21e643c8b488cc302fc3308b4682f32d245aa86ef151623f43a7863b02f2075448148cd82922db2450c01511411f7e46687de816b007c05a48c391862d224eec4b713b91fd65a6888f0fe928ae0a48ab8940f02e451543e7952a2d62132c25f04ca281c3a442a587ce0a9258dc64311061acc35248ef895a23ba45bc0c716990bd63d785f705e91fe63fc8b58913b0b9c44e465996b20b8c45b45ad96ae14fc2d64379801a0de2297c52d0a5d0ef617483bc87fb0ff458d45d18b7e1742233c90b0cb111867c18f8508c2119a22dc47908b52c5658a8b4c9497031452547298f5a1b8c394828e8c1b1ebc30685f105e9235e46b8b4e90f721ec5ac45258a4a144a5c4c1ef0e4e212412642b3855e0aca229c38108a52e1e4de8645135d04665a3809502312c7e3d38b1e970b09f413c8a6994d22d2a5c1ca17155d2df644488e110bd2dee5ad85e90a1d19563718714819726c42e5852b0caa032c5a243f7895a12621dec3f707792de6793845696db2db45aa4b7791ee186427e419f833e2dd602c86de96e72d1401b80fa914322841de4b7181b60aaa5b7c3fb06052db645886ed0f791b9e373828e96d72d5c53188cf0f610fce573871a87e30fc41f982aa965b2d245968714963f17dc58f4b69879e0e825b1c0d90e752d865a3827901aa0f3c08c40d7819a034415540bf817e035c5a246bf8d7e21525afc5cd16ad0e2e1c586dd16a52d765a38119170216225a1cf1116832b0c791858294f729ec7c24b3f85ba2d3a59ec12d0d6e2d1a59dcb4509ee2f7c3004a178f0e285a59cc1d905910e2e783838b1e112cde00f801d1a2e345409e812d168a04ec5a34b3595c61c6a599c55b0b162d5a3efc8c511761efa22ac7df08a92cc63e18bfd0f9114b62968b48936726cc32a8cd50212340467f813b017633a421149b3968a33ac05f8cd513652cbe32585f30f4e2c7a558cab116892cb6604862e814b02941634b2b969637543708ddf1be52ca65a28ceb136525f6560897c943f287c5a94b27845e08945b240b5892a02d2592c7830df61dfa2a0c54116952c8e483890b05892c7e485861b0bd92c6e1a28b1985420b641de4b1183520034173803716212c5e01b8302869f0494093834f09291b566fc86d51baa377a58ac255171a09322b3c567168d2c4e06886de96230aac2f586de8e4b16cc187446788ce2d922e8c7250ba114a62948b4c8a9737a44138dea857f0afc2a54b05969e0c1c5dc830496070f541934acf969e12b42ef40b7816e02e4155445b88b611dc5ab82c714ea2b3a580c3b716c92bfe78a8f8b1e4e3dec22b8afd95823da21f0c3cb07c12bee2fd82c888d311a45338b5695f3199c33282c495ef044c5c5811495af2d343338ad695e7219c38a4af1917a0b12577c2dd16a10abe1578b4e95af042c0788ad716992bb6445868895ab2b545aa4aeb96ae1ed45ff87b095b7014408b4ad988e20c1a283c8690bfe19f219ec50706792b5e43388d90f252b563de8bf90e392b4e01e85df969e0b742ef4acf80060b2230fcb4f16aa0ab430f466991a21efa0dec6510cd206f4567421d969608745c3821895a32d3c1dd88ea959f2d1401e83bb01f52b361dd8ac895971c9c24e49178e4614a23d5c7ab169921fe391874e837b194432f81bd16891eae444887e80cf0e440338112817f02fc3318b468cb3196448b41ef8f5607bc5a54a15910e2852310c6af0c412b265a782ad095a0c0a563cb470d4a2fa43544aa1969e0a9c1854a0b824a049c5b249dd895a2d543778a8b0e912716545849b05ba2d3a2bbcb5b0a4615da15fc2bf16a126ce0848423147633fa4bccb4f06022f0c184438d91360f541c689b28a53197c294485396a627143ad446d90a611b4505485396aa11b47be8861154225e23fac6430de51f9623689dc8fa711b44bc47d188da1f9235fc7d110a511563e987d108a916de23685b68b071f442c1438187021fd2304c9a10d7d10de4d0843686a70e041a986091c1510f64d0843c9013268440444078702101a19fc381067d0c361a9838106190be61c082f88c070e041a9860287130d4c1c089a107123b4221ac353070210d2346c38106a61a32562c35307021824702443b87020d4c21d443187020d4c218442387020d4c211410987020d4c084457387020d4c2b98de09003002c400486f88da21ba2c9c46d0b251fa623687e88d0711b434146bb88da1aea42bc7d310ad21563e9885488af1f4422b44598fa23cb422c4ac38fa63d62560c7d31eb51326324864d05890f462a284c907a20a1c215419b8336067c155466b8cd62d3255fc17504392af60d381a905552aee36a8dbf1b912ae65a3814b0b7a188a556c6530b6a1e1c55648279056209c1644ab796921e8c55ac81705f92ace54683e116c92ac607d8b7901f12abe3a88aad97f21d2a555cb5909a2068c2ca4a1f937a287a554cb4f006e235a553cb4f066e00f418445078a0e2d22552c61512a12a8e5a485fd105218ba09dcd170d6e345209cc13b0272181a13bcb4d034209dc12a4aa19f163e342e68f731eed2a7e46082c8953b) (ReplayFast.packedGroup 6 0x2fc2b9480198862002005cc43001636ec6e94557989a155a2bacc4d0ae9319e6258ed498cb310c6dc4c63988636da630cc4b1dad01165a780450615315e2ff88690e1a058c33e470d90d21c3462b867e8f8f0bf43e34c5f884e10bc28b404f809e1b7a5d8cb5b0a2e2ec4287482f8636045a0e8c48503a101160b8804489b7136c4174c5d96ae1bf40ee8c0498b72d5c37e8a65180931660f781ed0e2125d640a8974807300e40184115812a045262bc3fb10db05c418147c78f8e1454296886c98ab09cc095811898a72d3c1d788ea8713310c62580bf1d420e22628cbe305a22912627cc1b116d1b066fa8dc10d5915965ac870f0ac91306360841086032d3c2608300989b31345ab8fd1161a3f4a626cfd10a8e3f4a625cecb121a3b32624cde50da9311e470888f10bd074e0ee81d29037206c1168b4a83a31c540e887c6988b2d4c47889bd0ea5310e6d681ef1b5d31065ac84b707d92aee5a58dd71bc62aea61fcb5b0a460d042874bb587de2ed261ecb5b068215da187c6a50cde0c3a5e7cb5b179e1f324d0cf771e22268201fc03f066e2c1261dc03f0bbd30e657e8f7a9853053c0a588b114ea2d542568c28986f0fec1814b1787762c5a61acb5514c61c72190cb55055a0c8246fc19911bd30ce36886088b57082c5ab88cf15d6255c4e385aa959f2d3c163803d159d30c61ea89ae985b2d541568c2c985f1e245104c2d8a46109a022c0450cf90cb616e8a8d16ca131c1964c2b855a0c2a125cb5514c62b52103c20704962baa614c523055a0fa42134c279bd208a46f54c2584f2065c12f80bb04b1082e105825715d51b1e5ab88cf15d6095c2d346c59a2e345436386c516cd254605f8b471a0228ec218494f92a230744a74c158972126a32ccb5907d21962594c65118291efe1628b230f7d108e05f8b4719fe04ec2184417817e108c59440bf99a6335420b80bf168d2f766e58ddf17b92e76102823515d507be0f78b9d1699308655c8eac983f148c1f485771762145a312ce01109e37fa144c2890c492f3e5e7851298371eb43d782c498332d6460644238846042409d8d0092432d641f48920982b21ac2314c13969a07bc2874c1196b212b41f484a0981b065c604c4b70935301e50581450d49250e271894312922892602c56b182e15ea601c19d0346139a482c1990326139a1d6cb4b112e2412017c02f008e0c1a015c02d00560c1a1d1c3a307592ff65a688690e212e4e2088df31c1126865a08f64884b26f4212406d86ea01b41bd44258bfe24fa208c9a108210e1e4d088031bca0e1c6fb88091c1a203c2128585157220cc75686bf1d86216476b8b930fa518264d0860897ef268421248079342201a5f8c9a1070d0e264d0838897df2d5429183e5084d21867b88b570b063dec23688611eca1f4c7b085cd1f152fa629082ec92fb2d641fa849c80c30f1c0ee82c880a7014c03082148b2f13442cb481d9d2a3abc5f3880b1dae207477588331dfe1afc78a885916f225f43e94be79d5e29fa5f2c64310d2217a4f3cdf70daa1b844f34be388d2297416343ef87de2d62452c5170f9e01944524bdf89da14fc3db4bd9904e2d225c6c4b9095a18ca4cbcb59096e065c24c4277969a09dc5c689969247248c6118bd893b327645a44bdd9bea36fc3564bdb9ebe3d9259cc4b9095a1c4a493c98316721d3a491c92712461c4a5ecc9271246175a25cc4b9169d1eae5ab87a118461eda063c7a3169a22243d58bf5018d10ce7b884331ee52f5e44b87071021116e7c18f8514ee116a5eacb59132a2e942d1486d883e1bc63788b4890c7218c4368b6697a323f450b4bcb913623aa57dcafb16a52f260ab8aae97871e143c484ee977f2d5427182c9148a2ef6460863f0f5116c63c385b1155d01e65a58279043601e410a4bb989c62dc430a84fc976f2d5419084ad00fb01f42134bb58e4e172257dcafb09c92ece2df8b0e97172d4c4ae8b8a975f233c3da4bad96b212dc0cb85c8888b11145ab407180e2086a5d4cb5108e2157a5d3c09516b92e065a8832d17020ca25d1c6e9102a1e0c38f4b0187822c024b9c973126d135e5ab84d70a052b0658a8b448d9f2d145608bdf11a51b2636486cf0b15268670b88791c290be64d082f9172a363217cc2f91b492e566cb8d99175a361222dcf8308b63e12481c7130f67308c2eb46c39112225c5ca8b4c8d7b1af436182c88763240c2ca43a587420ec41d28b648b031e8c3d98b4b16b614fc1a085808a072d5c29f8502932b0fd44ca4a078332281a5cfc0b706f12e763d98b488caf195c32d82c497372d4402d83cf06492e662fa85ec972f253460c894e972b03545a34b939dd63e2c77f8f7b1e2a2de457e4b91969a032412f8591969a16442954b8f96a626fc3a9499393262d324b3c6dd1e2115664b385588b831e0c375874e80bb170402e8b46971723044294b7189c60b2446789568f631bfc3d84b6d837219ea1d6c3ad16c92b065608b44961f225c1ac4ac18bf61abc3004a7d969a093c5c88254900b2b7c1724803900a200c6f48deb1bc6375c5da8dd4944f17a43e6485795d22d2239bcb4719fe105c084414796aa1e243c287370f0613ac1648a7d028d00d601a82cb0dbe0b140218a2690ab2d542b88b6715be1ef222cc45910ad10de22c88548823104421b4407880e36924d0c2f91b4d)) (q (ReplayFast.packedGroup 6 0x12143bc432d865a2d42436c86d1689307e6918b5a944f289c5ad479d8f3a2d32606cca5168919ae3358b4c980b198c643403f807e2d3a58bcb17169d2c6e0f68c2493e3307c5ad4995981a2d62491c92316a923fe4ca8b58919b053446648a18022228205ac01d01691ee61f789f084d721e4135461791fe185a3d2c9e30f4902e605c8cba8e0b30145ab40c7818e2d320dbc6f1036d166658d8b46832b1ee44f187050b3100e60ca80388c13344c30447bb96961eec30d88890a8133766eb8abb17ba38347048bf719b92b6e5a3812315b533e62de86a4827b345c68a8cf9027931c66388f8487230144099839095db2d2c30e8aec856f0adc14e4b35812e044a4e1c9c3166933665ab8c050f6a2c3431a4ac5958a1822022c0451689330e6618f82967b3bcc66c46918d22225434584f309f904565a38b3d022931565a58b0b1112341a539c88910bf1e8c42f4719960e1c62022c045060d29b66f984c08d9331545a345cf9f063e145398f850b161b2453685ce805f34145ee402b805600bc08b4d279de63bea685c4e31162342c1644a2b968e052c515441191721e021a9c3530821141e2838b449a4b019c2384d238a4611f45d8439f91621ed21c9c39f072518465a3861d16ae2c2c30886a7144a22c460287b50dfe233c31049b589de26d25f5c0010c96193c162432b96a211c416382b7065518f6309863c8c472d1c3108beb0c4533167b88b5716aa3d7c2e68cc492f721644bd4d2192c21e0268fc5a90d29334e77d8f1519a534764df83bb0bc532b60a68cac9a372ba42124d19969a09e40f689369a2736fc5624d118b7e1dda687c4710611343667987d89a17233c46087a89a132d2c585861d112e341e3838a68939f31844e78b7898cf3b046334d0599f637ca681c51d0a25263e68b81331a2906260c4898f0bc100e6068803899fb09fc12c4cc79a2a04d466341d18a5a148c0e848e7916a239c1644cfb8dc2375a368c6d10c1119d67c18f850b1611e423b867499f3001435e4cf79bd237ac63ec22918f92dfe1898b7e918f231c319422d9bd237ac2a5822d04521b6a67acde91bd608b4114847094b72de457e8a5a913b160c7bd425b84b60962368c6f50da11e963d2889c99e73a345a78b511d421b943ea4c859ef6115c57e4873990a19f239bcb450bfe1acc439886c8b8f1cdc20b85c719d133c67548ce099df2ae440e41118e6e105c0848ce91a0204445254ced85a60b1a673ce0d17ed33967c18be31f091e763d188690f39338e6d08c6295430cc455046178bee185a670cebf18cd0e661cc88b099bf10242d44cdd9572104440e46178f4e185a1cbc7a7072d336e0dc893e99b33b7440e4cc399863e12669cb791e22334a66bc6ff14ca1bb440a871e95ff3b0c4198c610d7e3bac42c8eff15fd33562d48dca9423284c50885dc99a72d043f246f58b521ab22bac6f50ae9334674b8ea8999f1ab46194ccd9d7e319c7734a6f94de319a360cdcb0d812bfe57f87d28d8337545958ddf0d81332e7048410999316a46e58dde998f04dc5b24b7f96fe2d3a1c9c3930605280e5018c6696ff0c2c5bf83088d1b1a343044cc590b22bf44bdc97b0fa5330e23b8479058d33067c18c511f0932fe3c186eb0e99227638286e680ab015405c889c997b1ba428a4cbb806e00c265ccae715c22d9a65bc153058932d616282f58c320bd2335c88f0cd6302c2314cb393de27b40a58ca289bb1b9474543d987b213723eac6d90fa932c60ae877c846b08d4102856a995f1e943d382c4995b04c427186130b0d32ae5a783af06052bde57b8b46995309f43bb4ca196b60d0460f468596922ba434248c39bd2206c6f5489196ae233c650471991221c6233dc16d0cf51de65a488750ef2230c1644ca784f203541264ca58b6a1ac433f428f8e020a3a644c5851911328e1d982c90b7a1be2650ca750f6d327e46785a6993b2d3460d8bfc99371e0c37487509933188433f4aa592c22a925ccc7bb1731325e57a8b66992b2d5c37e8a771809324e5a48ae919231bbc5964c8f81aa264a3a5c7870b6a1d2a646c1ef03da1e4a645ca750f51322641986be990f19443228993168d31ee6c28c7a990b058c27b41038bfe2ba40814a039d422d445a78e8d0dca280a641c3730f9932064de867c9733186c5cc4c7b886a31ea63fc4e30bf6178a63ec81b058d31ee38585a894df3a845a88e971d5229ba4e8c9d10e3130d65aa88c1186931e65c58afa9457188451585bd17d72fac3554c778c4213da63ac8bd1835070e0ea81c290db19fc1fd886d09ed062e242818b059118c663a8b4c809f14dc31840338066013a63ac25b04de0952639c15f0cf531c65368a7316cd31be45e8a1e98db29d416447f793aa0b223f9c7f70fe61e82635c61d16162e5a3f3c7e70ae931a64de88f1170d31362678a8c98972d6c28d85370f9d310e28d851f16c92f6e2968ae9083d2e1e32289cb1361218647889cb170d20766258c4d10391f96626886088db31342c1846d0fca2f6a1c3cc4b189a0e1a54ccc4d08d9296e6268a5a817f310c05f8a988fa731343e947d598961f521a9c0bf18860d4a416cc4b105916166258584861b02fc1864603817e310c3014435817e10d2346c0bf18861a32562c0bf18862b1221dc0bf188610ea218c0bf0861042605f81088b53310c2d445739886) (ReplayFast.packedGroup 6 0xabc5748ad50dde175c5448b210732345c7df88b11e3a2d3c3728d731d1a3e4c36e8ef310ce33fc0848d8b1576339c55c880d1b3919a62318669135d10965a38d01146e07cc04b842516aa13445a486ef15d2175c4e287270342219c3d188dd0a2a2fd43f88d9a884b3efc3948b45084a19445194a3796aa2d243778ae9169e2d2c6a68b4519d63efc51d8db0946705b427147298212362c51d8b111dba287c66e8ceb017d19a6441889509d5028614b83e916aa2d2437783ef055e2ba42eb8b4f09a227145438a8915aa0fd45ab84030136300c05088f1065e0b3439381a114c22ba4433865f0b3a23246568b4b018622c40f98bbb0cbe23c43938b21134619a42dc82c518361ca445f8a371466220c58f4bbb88c6220c44a84f309d6161c5dd85a081432d1c02d80a0977702641bc4b1f89e6169a332c665163d05ae5a3809703e62d7424a822902d5291628a874f130634f214bc4d1052e2d3c5dd84a091bb2d243d187170fe214520ecc9830e9e2dc40ec81d50f3213cc1728b668b3b197c2ce46558f5a195201ac059006916763d1888b117d0fce2468cb4852f2d2443382af09a22d546c48ae90dde1c4c2eb8c230e462d3c1408d7f1306138c478820d03de1e8c6ca8b4b0eb616b42fe8a44841b23c43a7829313062d2457488fd0c76249c522829703c208342d68b4b0b3a272427784eb163a0fca33fc7a311161bca2afc1ef134a2fca1b1c9a50e2d0cbe0d18d7c8587361c161855e856b3e4c35d416d8b6a19fc0b68aae856723742e185fb167502861e78d5301420d8c17b82b3056a0cba6d8cea11e3a1b746ea8f5f02120e0417c800b1f2630246b98d8b017e373c6e586c11006378c36a8ccb19ce10f4561880f1d5a3b0c41688330d7e33145bc8f151dfe319450e8e8d1d2936be1d78d52981f1f043e48c0f169529ee53d8f829b5b14dc3034dab8a7614d43034da995d20ac26d3c1cd1b4b16cc46242c196aa1bac5328734856b0ad416042c385820acc15ac2b50585368e30e84e3119e2c2c4ac41cb83962d52571c97f0d461d320e5c6eb03961c4a0eecb5511b62a245aa88db15c6175a0e5c1cb03ba1f026d0c6191299367e27f82c49b3b3a846eb8d73067e0be47af81091b16373c55d8ce715723ab4761882d10661afc6628b791e2a3bfc6328a1d1d2a332c5ee80bf0ca633aa6cdcb5509a21e8c57486ef117e27142eb439994be29841cc4c09832230226cac36d06aa143a6c9cb4b0a7e05d410a4d9196aa247427186eb0e252afe5a5853f157d363e4338c1b0f250a0625b82809b17114c3858ce28147222c1af40a18142028c1974ba7968e04845d34d89951612826c3c0a101462e026c1c7270b2936062688aab1afa1652464cb450ca221ac4648c0d11612cd65a381a3033a0aac0678b349aff2d540a681510dd6249c3894d7d833a0aaa457c059115d35ee1f484a09a9736fc6e48d4b16912fce3c98bf30e2d35e64348d778ca21e4a6a6cd4d169130066f98bf68ad71ed4600856a826704cc1634d6f882e35ba459c8b3169533be5fb8cee89a7134c5ac4d759d8620b26b8cc330dc22d226b7c45319c535b61f4891e92672d2c5ab870713aa1a2449987ca943702ec50d4d6b969a07dc066893699e3102c0fa81f719e124ce0c289329ad32fd438b4d359a6a3c52678cb5909be265a595cdc9165510e621c8b5892a718744a94a1d96a23a843728cf0926715ec50e89330591333e6ea8ccf169510e61718996883b10e420e418f86e6063a6b3c09915ed35965a688690ca234e26b1c1ef0f9935862968bb099f72d2c44487a3126924fe49f88b0998f331c68b44c1898233ec1a94d5f91be1262515c149145535767888456831f02ec0c7458d969a2a542c64c4185c63102432c86509ed356e05e8b689a23223c6884b91969a065c5c84d5995863ab2697cf15157234bc77f463783e618da134c26917d124d65a586fb102a24d249dc9611275355e16685e89aab222439785bf06b1354e0678b689a4317ec69045c59a2e171468a493f8bf6258449f4d5186e6097c12c4d4f8f4625d428a4d4d8bfe21a45964d4b8d2a00ba6a4c1f109e9351e0f984f49a8b22f43344c53969e0b8c6294d438f4625d43f54d4193aa34fe46888e09a7b0754271445185c6036406d85e9132d10b621684509a771bf43db4d39969a1e8c44486f29a6f233c3d54d359a5a3bfa4e7cead0d7e3b0c4e78cc49a670ee45f44bed968e2d5c62d89cb0e0a28ac48c88b08c232d1c4e58610926b15e45f689348f1f33041c346bd9a2e1af468a478d8f1a1e3c5b34bd397a6143a67ec2db16d1040e5a487ad10d2040a3fac8690fe9063e12f818f19f934c608484089a5f3ab4696cec318c534ae77987d69a53139c2244d23812e1cea689c4e30b41341e68b81451a2934163d18be4999f2d246df86e1199d20be18b882e997700cc155406f80a201ba652cf011e292c2658489d0973305340988afa8c9319245cc4c878dda1c7a59ec47d167931862de877a973f035c2f58b4710c22d1239ecdbf0711051e39e8165028d2c460098015173d1f7e085812f0fbd201e008800f162110f6403843c97e32fc421e4809900e20222abcbf1101110e62ab8438885b155c216482d98c220b2632cc611dd9318e6308eea880f101c63242f985f231925fbce0f17ed30966d18c628ef3)))) (q (q (q (ReplayFast.packedGroup 6 0x27846a241138ad2044c680810907020be4005803109a216540c88d731b16373c40189131bfe327c6c18b5502da17345a38f5f0dba3bcc7c98fbf16b63c7404d8b491b7e1bbc57482971b92260c3a4874f11822d3c7468de50daa0fec6a7854b0aae339c5a58dd7157228dc5d88ddf1ee237cc665881d1dba0d9c1b88925126225e431b86850c5e0ce46c08d6303aa0af42768d0b030a253a2c7cd67129d15a64338b4882db021404d8b5716b613442ca8a3716962f542508c9f1b062d540b68b490dde2ba43d189830a1b29140bc8d4f041a2ef217fcd7311e2254467585c10e96078e4de8c78839b2d545a48c930dde2ba42fe8633078e249a0b6c8671691044e4788b5b09a2021464f8595022606445ab8cad05fe13b404d8b55139623c4042811316ae073465684d10b2a064464f8d8302da143441c856903c623122b4c4d10b2a06445aa856113061bbc5a4450d97ea134404289131b0614344338b488a1b223c37942ff9b062d543e68b4903de219c37782971776260c54f41e38b8216c442541cd95d22d220b6c2cd0c3227946c0411389a202142ca8b5b013628dc5a5859d1691021616e8b4e80b33a841c3403196b60bac2688b1d16422fd44d18991133e02141f783f507d2100c5ab8b550062300c1ce84e7138a0b2c02c86df1a8a0fec5a788af168a21ac159850d0b1e18ca018c08507d22d541fa8b57080610041f7899f1322266c4d18bf516422c7417584d1006202141f48b5507ea2d5c201840107de267c4cd89a317ea2c8458e82eb01361344061811309722fe44e28a8703221c9c1978b4f1956121c1618daf07f60c4419c8319168e32b46a281e3169607cc4d38ba905a6342c2dc86ab01321cec5a4833d10ce0762089c0850806100417581131b5e2d3a089c9a3133e02141f783f516ae0fa45aa8d45169e044c4578d5711b1044e04283e9169e13441758c0907de1962018cb4510d62d3c1598c09006212e44e28a870e4e2d145ab8b5510d60acc5a782eb013613446a2811300b60f3c6a98b9b074e05b45478b4882db07345ab864916161ec2089cb4510d62d540b68b5705662d1c3678569074e2a3c5a4403187d22d541f786330dd6134417583e916aa2d3c60483f516ae100c20083ef1a8a00c45a2886b181a1b3c4714031968e016c1e780cf1aa62e6c3248b4b05062cd4089849b012e0bfc0184a8f968a1cdc57485ff09e62e3a2b4cb4510d62dbc1858569155e0ce43598a211a1613cc56e8af503aa0b92018c0310bd119265a2886b0c922c2c55288d902da2dc2355cb47144a161c44184f283c72d1c445861d0d4e161c4af895b03c6218c3a84659968e2d545a488670dde1aaa042c2eb133626444cf84d1193e02146c18b450b2a06445a7865916aa2a3c6c082cd180606745788d53074e040a578c2cd09a2360c5fa8b4510d62d5464c85950322327c04d8b47196a1b3c51b8b5709f6238c6d389ee82072d2408186ef15d22a745788a1e951f13441758d830b2a06445a2886b169e19645aa8001169217fc3778a9d03b3306c342408585d62fd44d1899b133e13442ca80851806356c5478b4e839b2d2c1418b34810b02145aa8659169d02165a382eb09a21654601819d0322128464f8d83133e266c5908b1d013632d451b8bb116ae14b420a8cad010a030c15e81cd10ce2d220e6c1cd13061bbc5a441cd83b213b43e681ef02f22eec685408589a2268c4cf82eb1b06327c2ca81911806266c65a809b146e2d5c2508b47169e0ebc5fa83a1079a34f4042886716910216042829d06222d244ee83fb12f102166c082cd03e613ec46287cd0b7214dc4f782d3039a0fec2d9897908e204e404280fa9a7b0bac26885951806267c6c18c9f032232d45d8809b146e2d5c2508415168e32b429685611a7a219c5a44d3d93061bbc5a441d98b4e27bc4ad86eb0e9e1e5c0ec4cb5968e2d2c2ce8b48954b2c2c5524c9f897212825cdc2bf173532665a284d102da06442ca48e396aa238c2b0484b89c6327c16446ab8e922d245aa8ae90c66175c1e388bd124e184c47e85fd1082212c60d862f02a606d43554be385720b1a5ddcb490dd21d3c0ea8514963f260c6284a379142351c197403585d622846a48d4701860aac1978034946717fc342456196aa22c43998c350ac1232654e82c48fe32d144358c9882671a942f08398822b2d1c08a81328137026c5ad44bd850612f22a2c13902822f8a004c545050a002204dc09b05ba2d3a3d9c22315191ca65aa8ad514c2077224ecb55093a2d3c25c86698f662ce2212c1a11ad222fa161c0c3075e0e8214bcb551b122ba4050c6ef1205026e6df88011692219c15784d11de61b7414b83ef01360fd41f48b571ee22d547af85cd15d21bbc2eb88cd138a3e4c0d081910e4e0cbc5a78e8d1bfe35cc372833f05f23734401855701423c744788425014223c414b83e916aa13445a486ef07de0abc57485d7138a1c9c0d083f516ae2b545308a8710ce272c32f8669052e0fd45ab83e916aa0fbc1578b4915d22b5405088f10136134437785d7138a0cbc2ce8b4b03e6375c4648f1d1d1a06846ff8dbf100206446b9833f05f237344018557169e1c9c7c985cd1ebe3dc436e8ef31f7e1ca402d809716223b7450f8ceb082e362c6e48abb1bbe339c55c881d199637cc67a82c28e532d5c5aa88f1195a) (ReplayFast.packedGroup 6 0x18cc1e388bd169e02c408987ad18362be45428b490e921d3c493815705262a8c2fe80df135618bc4e489c71376040a089cb5516922ba43778b4f078e18cc43384d111fa2a14493410390422d9a058cb5516922ba437785d7169e22f41e3863300122d1c43384d10502249c47e8c1b153a2d1410c8594806b222c42f40099f7e2d6c5aa8b4915d21bbc6df80310136134477980091e3a218432f88f113962d1467582f5135e037c20b8bcb070235cc17c8d8b1b9a372401a83ef07ea2d5c7b88cad02262d2c75080b116aa173404d8bcb137626dc5a786e51d1a2d2432f86dd1b7e200457486ef10ce3d7c01884d11f260a1425c89c5090e068467a8dff08c60e1c44188951dba15c40b6403580620024430809b168a197c47889cb135e2f2c44d8aa7169e037c5a482f516b62d5457486ef09a200d40e681d70cbe00c44888102850b260c2b041d796aa1c9c14288d8839b2d2c5a488f105ea197c433803109a22d5c28185ad0572073410188d9191a2444231827d157e364c03f88ac839b2d2447882f516aa2ba437784d1039a2b2c46c84b90ff907362688b4b0b5a2d245aa86ef10ce073425c84a0839b2d5458f8632806b167424b400996b62d545a48ae90dde219c26880090bfe1a143d788f103ae0fbc1fa840516ae02c45a48b5510ce17fc342864300620dac04d84d1039a32b401a41cd839a12e454389c50e6e1c340d0869108c5075e5a4886716aa17fc34286ef09a2360c6c481d709a22d545ad8b4910ce17fc34281ef15d21bbc6a68b4b09ea300c2ca41d796ae0a5c5a788bd05022a7460d41cd8c862d5457486ef0bae076445e87f10b66306a004cb5516922ba437788670062026c2688b4511e20bd400481cd07de197c65680b1006907365ad8b4511e22d3c04d8c5316920bd40048b55115e0ebc57486ef10ce00c42688d831b120a5c3a489830e9e22f41fd8979067232b4685856111622eec3cc81d50f2e278c46280f30c5e195c0ab84e7124624ac6b1871b09da20144da40b18e4e23644e287fc806b314c5aa86ef09a200d44e281a10cd500d64c188e28013026c5a783af154e314c1388b5b16aa2d2457486ef10ce00c42688b5707ea1c8c6c4874913061d3c1fd8cab12f212cc19980091692219c0e64009969614fc0ba8503001216b418a8c510e2622f42af80350f9e300c0588a8d1156075c0e441cd839a0fbc44587a306c5092e5aa88c1049511ee3108b3a876f1614419436b9512270a17fc5f516750a1645e849c84e3129c19a848684db0f541e780de81e7004c00b80f284d70ebc2738d5a84330ebc6018d5a822726ec4e588f116aa222c0ca861d161631ac2c384ff1236247446c8ad514be28bc584811282db24bc4968ad4820719ac5a440f388063602026ca07055500c60428b5b009a0fa45aa83f516ae0fbc5fa8b21163a2d244338ae900622d144de85ff0a0e0acc34285b301c731d456a40658bee1a12018c0f31bae36fc268803116b601341fa8b5716920fa45aa8b4f181235cc19f82f91b9a378c40088030dca3a34377840516963d7c7b883ef1f263efc78e809b1de61b740718055147617a416681f3012e2c4476e80650972271424381a119ea37fc6fb855719ce2ae4406858510661afc6628b791e2a3bfc631816d1d85019676e88f10dba3bcc6eb8dbf1ae60cfc17c8dcd1bc620044018b4916aa2ba474686ef10ce17347af8f931f7e18cc2eb88bd11b2260c49381030a9632b447e8ceb1bee34044a880650c4a0c344048c2519b9038e01888f10dba3bcc6df880109a22d6c02683f516ae2d241f48b55169e30246b9833f05f237344018e8d0dde101443380f31bae2d2c2e68f5f1ee20fbc7c98fbf1e3a026c5a38cff195a0bd40848d8b157637244048ddf01c612e44e2848703421c9c67a8dff1be6339c6658ab9103a3b741dd830307f6285c55740e396aa2d2457486ef0bae038c32c41dd90ce1bbc3a741d996aa1bac532863283232d540ee8add0e5103ce04288f116b601341f48b5507ea2d5c5908b1d09a203cc54389c517f21c9c5a488670f4610941b5851509e620643f684ef09f9044e27e84ff12be256c27982c510c614045e440f396b601341f48b5507de13445a78c091692219c3778ae90cca07342eb80e3917a2362056c5fd1a850136042804d09a212842568b4e809b013416e8b4e809b01340898f5f16aa00c447886dd1de63e4c7df8b5b1e3a13446c18c9f12262aac2ca8dff032206746b9847d067e3b7417c800b169236fc43386ef052e37344c188c1169e3a344018d4f0a961b942ab8dd71bc637dc6738ab9101a161441986bf015a2d2443381030bfe1ebc34240ad99d6105c6c58dc91bbe37cc6658e9517ce318c77f8f1516f22bf454c8f6516823c4477d8a1d1dcd01966808b471ae623c417f8a3b017e16a4675879b137a2bea02fc53d07a610aa026c08516ae044c5aa88f116b613446c18c9f0942244c555859517aa067423e8b4910ce1bbc3a483fb009a260c5aa8b4915d21e8c286404d969614fc2d684d702ea02b404e82b91b020b3402f8065009a12ac08182190f9e0a141388b4500fe038c0728b650a5e14c4299848104da2d3c23d826b076e1514079416d9d423ab2089c11305ba2d3a089c16d16aa13446c18c9f0b2a06442b48113168a2d2437782970bfe2a7445e81d88b63)) (q (ReplayFast.packedGroup 6 0xcfc1c08d850b8e35ca529cb590e1e16520cdc0c5006e066a115c61d161608aa51bcb470c3a272c445865f0d4d15ae2b58b56941b2cf42738f1c940f07b45a48dbf16550bb613182ec940307bc22449e78b5e000c19d452b84fa222429549c3896e270a4f2c5470af9277e50089de93870b74529493396962c2c49949b596b60dcc2bb4091810e024439d497196b60dcc4974969969217e455b47d38806139a1f2c3ef07d90c3e1a0854484cb16fc18740fb96b6148c1f280e281eb1d6c429833d01e903e65a280f901f6010c132455f9dce3c0442686bf10b2157c3e949599682254e6958f1292a307bc58a492f96b62f4c28940e199d6038467448d991b21d22496cb5905de2aaa495c00916b10fe65ac83f90b29248e601859e85070d0412b41c98506016c0e4491d87f6138248dc1f103e61c3a2a3c547161a2d5a489cb8f055e0c0a47bc14f029a28ec35e8b4691d32d1c32289cb0acd238e16285bf11d117be5a782dd186d13c643c8869049d101e2038d9705f20cfc6b98bab1b3113a627884e885b30b642f741df83be2d22135c2db04d5045635b81148877246c6c84353805e0d4a067c0cf168d00be21d802e833700440cd407f96ae2d2c0b7821d00fe0c7a254c43b095123765ad83410f9920864108b44915b1e8c60940f381e62d62138c2dd04e1016602c8b4c8147028c5a347f58fea2d321dfcc0916b109a61df82689157351c5ad48959a922d6a446cd2116a5220e6208b588e332a4c38c486d91163412432c14f1731218e54a8b9e89b3134c26c457d96b615f43e6486196622d2a22ec45d1699175e1a385d686d721f41b5485f97e62d3241cc2ef140d0bd647b82f486770cec7834631969a07b431848218d662192306c60d0589206e45882c9119e2baa2f7c2a116fe22a20c7c5ef031d20165ac8595174a1282400c1ef0a5a143a01dc4ad00751fc625684a08fdf115c7888f130dba3b7c3eb47b190d619623cdcb491836151438a4793968a21ac43944ed83de13b43e6475f865e167a39bca2905911ca66c78b4c8e372c2c506470d85a616ba375c6eb06c914a6435852885670acc5a24709944a0b2236acabd0b291aae5a688d91b1d113e43c886b04a5033e1e780ce88972d5c2278ba10895196e0a7865a8d530abc1ba433b9e120e2c19d465b968e188416486130d5118a65a385bf0cb618a2348c2a107791a1e25b8b04800f04ac0034227892a089c505445d88c6302c22e467d90d61c8c55646598e461702324c53d1b5913a65a4852d09d218bc415821a8bef2d341b980d7133117d65ac819d0806125a2f6cb59095a0fa41f645d7811218da2d6cb4f095a30aa2d4c2dd16a115a6780884d0d7e2164437841d0fce1aec2afcf8b1ef62bf45bc8d271e2d01960328b4889632a2c258454996b212e424c45458a5a2ec2299c70b19c514c639384988a5f36146b9870b19bd14564b4897116cd143643a8c9a8a1713b43e6450389a63042280cb5109960aec19244c18dba3b7a254c02f1995127619e8a590e2912065aa82ad176d08ae4e584fe808b21cc2a4401b890e011200ccb4f096e006400d8c3a809b1c3c026422381122ac205ac0b5044608ac5b241d391fa074c16440e381c62d6a1b1c81b01690a5e15585090337066c5ba42939b922aec6f289e685032d2443a8c9084db2d142ff89bd09ed033e5a382ab019e015c033402f882e0e046c68ce31b9615cc0178b4884af0eac6ad42198f5e17b210bc4a9093508365a285fb19b613da0efc6030981076e6eb8ac483af31c47c141cd9e2232120c7c60f0bd905b65a485f7192505ae4e5895280f701fc03d821682ab2d3c1d38ac882272b345a74103896e2952004c00905ba2d3a01ac65f0069038e29f850a801300245ad40df8bf61a1a058c7a3169614f46b1400989a200245a784ad07d2128203ec07d083d026e1e6853d0e1101a604c894e80b321ac6bb4031938e15c2004cb5b0e4636fc0048d0102120e0417c8dcd10022d545a48ae90dde219c7af809b09a201a41f783f508022d5c2e68b4f016212e44e28f931812068c0d0832f1ae637fc6c58dc9006207bc3d180df168e2d2c04b8b4f0dca3a341fa8f7108063efc135848716223c7467a8ef31dba1b7402c40df968a17fc4de86510c5e21b433e8c57036a16cc45880e280630024268806916922d541fa8b57169e02c44e281a108020cbc1668a87151212e437788670062026c28a8555084a35e456b866104fa2d14243833101be23740b540df83be2d2c3f681950fde2234162810113a6271c27988d112b102c61f78009168e016c5aa8b4915d21bbc43380310bae22f406f87a30f5a306c5a582cb050617a404b8af901622d3c2688c0881631d2454e81570161037e5aa8b4915d20fbc37785d7117a0fd45ab8b4f080200245a3886700621a1447e85ff050a2d1402a818f0f260b3c57c40b1968a09b457b406996aa13446c48b49001202c406f87af0f462d2c5a78b47050607bc02d8b550dde219c01882810e921d3c03488c502aa24443af846280d32d2c2688b570b5a140c55f853f02ea364c03f82b9057612ac034832f058e076c0e440df96aa2d2457486ef10ce134447e8b4f01be134454240df93062eec16488c10e26308c5a48ae911fa249c12b820c81632d542688d8911e22d545a48ae90dde219c01884d10bae) (ReplayFast.packedGroup 6 0x16cc4ee8b488af72bec5aa8b570bf619845a3888f1456014c2bd45418a820b12344cbad16a115ee5a98b47139623c448c82c9119e2d4c5c584e30a5a29544ab4541831e0b22042cb510a822d4c04280bb168a26f447885fb00a62bec5aa824716b217242bd854116a62bec5aa8ae9169115ee63c8b4f096e19f2042c54116a623c42fd8661168e222c30e89cb144a138c2c3824716b62d445ab8b59010a168a2a0cb5116b215042658053048e125c5a7454195f62d545ab8541048a014c35089e50d4e17ec123870716a222245ab8b59184627843448abf0c3615ec24b8b4e8af72d5c26984d10f6e233c47087f68a83014c123854109a6125c5a74541848a014c4f2854116ae1c1c2bd454196ae1a84122805313ca1a9c2fd8afb16aa19845318767169e02ec5a28afb16aa2d5c53186a100a61a9c2fd88890a822d4430a82c9175a19f23b3cb47111618743e186b3968e187444586b28e5b2d64265872c8e3b2d6417585a28a0b18744e585048e37272c38d46a1848a014c311871d0afa2d6c57d8b55048e2d5c38386a1169d1cb617585948e3b0914029862316ae279435385fb0cc21c7402985fb15f62d5405d8b51168a2d3c5d6867d10d625a4164471d968e222c30e89cb144a2d2438386e68e1321a44b446e7859225d430a88108d6728dc4e581b50e111a9e3d18b488d432d5c53188cf0d422f7a2fdc053048e17ec24b8b4e8d4b1bf468845fb96a217ec5a280bb168e014c5ac8bc509a62d6448884cb0e462d5c44783b28d43134c24b466f9216368231ec88b143117ee2fd8b588c472d6c29f857c8c2334a45ad429f853e0ada2fdcb5100a62bec5aa8247169e172425c84b70f61014e0298b488ad71dd43b788b10e0915a645d82c487171dd43b787048583188447442658bf618f2010c331004108e6783838b0b5e0d341698d0e83cb12e42e0405380a62d62065c71d17f61cd2060c9ad183a26aa029cb4f0cc2030442788430f5a1ebc5ad840308022a5406b85eb168a08fc12283ef0f462d2c1fa8b47139624645ab8afb16aa28ac4588b510e32032c16e8c1909a61c1462d8053059226e44e088cf15d6336457a86290d4e306c35988bb11b5032e06087a31f7e2d6c41d88491086213c1f78afb1ebe2d5412386611ae60cfc17c800b16b20fd4201840116ae3dc454a80d70bd6218c2e68f1d168e33fc5a28ce91dbe26cc09d89cb1b1602fc48c8dcf10da200c55d8bf7087a3e4c13289cb16aa1bbc3d680cb18362c8c4d48b5103ca031411c42659b0a1c2c58f8ac316a23a845a78e8d0dca3ab474a880f1d8628742b442398e6a260c45840cb8dde2a745a880c589a22712060c0cb168a03140608b5901b717a45ad40cb87de2bec1238245047e19844348b0901b62d645ad83f50806100406b8b4715e2032c4288239120e311a11ccb4715e21cb44288b47139626a40ad8b4f108a24645ab8b5910d22d5416288d103ca08e45a389cb12322d5c2698611169628ac5f688b10ece336435042398936265425c86ef05821cd453188b10c4616d40b0874681972d645ad84030802035c5a38af107ea2c2443483ef15f62d54123866104722d6457d8b5507ea2d5c16780cb169e2d64201840101ae2d1c57889cb07ea036c584886915f62d54123866104ca100c20080d7111e2d1a132cbe5130e26242b58b47139624645ab83ef09a628ac62d82c9168e19144e58b870fbe0994162456b8936265425c89dd0cde1bbc35287570e9d08e6373856b108e08e42698bec84732d1c4e5891916ae2d645aa849b09722cac11c8b4e96570b145a7899513ba16d437788b10e6a22ec1cd82c88ad7223c5f2423996b2126c2d989dc81972d64201840101ae2d1c57883f516ae036c0658b5907ea2d5c57d82cf16a9032e5ff805396b205dc20184010bd621a433080d7168e23d41fa8b5707de2bec5aa8053168e2d5c46888cf058a223c62d8b2a80a7014c59888b080a7100c20080d7168e272c1fa8b5707de2bec1238245047e198411c856b0f6a2d2c2a38b0715ea336402985e905962c8c16289af0196211c58e81e50d4e1acc35a88da9663223c5154b2b8b7e188a46dcb550dde236a58fcdbf03bd036e06d80d916b617a45ac4b0d91de2d3a494c929168d2c265ac8b4f05ba2d4257dcafb16b60fa45ac45158a2a3c22436cb4917ba21b46eb456998ca3b9c2c28568827b309c09e4afb969e2bec5a882dd16b1189e5a783bb0082189a251c4ad09a2128a0b8c30b02e20c1c1fd84870f3d2bee12383f7169d2bc62f984668c7b1abc4b0863c94cf053c0a581511616212a1a9cdbf0e160d4a32ac65516910fde1fb8b589387148c20d82ad14ce10a2232c4d31009117e1fa89c280cb2d244338064869f0d3c22f846514152b76393859495af2d3c25b82dd007d0a3e390828e959b1bbc46c4acb84c60962226c16f0899165e16e8596954b200c2ab42b991862a92010c2a70611007e00f802116a20b7423882b909962e0255fc7cb030a1a223e0cb5905c62aaa2bcc57909da1f0255bc547179d2ac65d98b4a95572d642568d7a8cd312c43344aa58dc2152c5a58003184e0b1a54cc787151f16ec3be4a8b919e25944ab4a858b7a1e1c25d409b84f6133c04d4a7794ee34ea506cbf71572332c5064a5983de07b41d64a5596b6151c58587cf03da2d2a2e3c2f9080e))) (q (q (ReplayFast.packedGroup 6 0x42467f8b4d10da044450d487191be126a436c41719d2042467f8b4d0176218e1b9840a90a7361438586b880c301843194851968a19442b2484989620f12422c415083232aa421c7cf0afa1f342968b53121a078a1eec18507b920ee4538448903b31ec35648118a8e144a406cc1516b11efe5aa8c9f0dde142a386c8d10f7d0cee386833a901716cc55745158a2a3c1a261c26109862fa23fec80b1d423ab23fbcdbf05251f7e5ab8b0b1a6e1b9a204c41708111e3e3c787808f3b0abc3c0478f855e2f6a3b3c6510f391d5e3288bfc8e772ae44078ead0b0a2bfa361cb4d1c02281c66546c1966e263c67686808d73363467146a799ce2fdc5038dfe8197032c5aa42ff968a26f432582fe8d43042420b8d010c8a33aa344cb5b0682144a330c2e1053917ee1f783f515d5179648b8b4c8b8f2d3c1738b1681eb2d4c2d089bf01e915ee044873a8af306140da85668adf151c29f8b5716e21e0c25d456599022d122b1cb450c4215ba13dc26f04f62d92285c90316a911b65aa89e10ff911162698994807700ec5a74413969a223c2d2440d991e2d321c3cb5311e216821afc8970c3a15e211cc8cb11761efa0ffc7870bb5072e57289d281bb378c6fb40d984722d3a04ec6fb1745018e5a68b5901b2065c5ad809d048206a40d3806308fa06ac5a7866316921bbc5ab8b5b07ea027c5a589e516a2132c58c82dd1b12035c2f58b47168a272c44b861d06ca0bcc3ab8a6881b32d5c5ad8b5907ea2d3c24b84cb16a1018e5a68b5716b62d641fa809d16aa037403181f50afa2d3c5aa8b5907ea12b4616842f092d018e5a68b59013a2d5403180dd16ae0362031c00d002a018c4da40dd96b6069c0d4824108fa15da06cc56516a1027e5ad81ed0c4502765ad8b5716b22d347c98f730b8e002c7df8e0116a615ec0cb81a1034e06a46b98d850e160cfc6c686dd19c6373c40189b30a5e372c6248ce7087a037404e8b551ec2156c06c809f1d1503666a58a0c813f21ec5a8409d83963d7c06e8b4d0af62d640318abd013a027c5ad85c70016065c38581a11b0a35cc19f8d8d19c6373c40180d9136614bc6e58c491c02339c21e8b5316ae0fd43318f1d0dba3bcc0d58edd1f263dcc7df8b511d42132c6c484131bae375429f844b088a07fc6f4835f1d1a11b43c388311d6e0e1c7c28a7b15022d2437789830e9a0d9443b887102ba058c5a284ef081911b67af8dcb16a61b7476e8b4f0dca0cdc3c744139d420cfc6c68ce316a61b7476e8bdd19962b0c756880b14fe161463188331dfe1afc78a8b7908da2d047888efb14063b9a206c0bb158d0d7e5a884cb0ac617945c0805d05e72d1c44b835e839703745a6857b16b2018c55e809d013e2d6c2e3800b032e1c2c0d08d851ae60cfc6c68ce31b9e200c06c89b30a5e372c6248e0119ce10f45a98b5707ea3c7436e8ef31dba3e4c7df8b511d42132c43d88ff1d16103455c844b1d5a1b044058ccb0b0a29fc4198c631dfe3c545bc845908da2d047888efb1dce333c53740dd8b8e002c5a68b590af6065c38581a11b0a35cc19f8d8d19c6373c40180d9136614bc6e58c491c02339c21e8f1d16a62d5c12086dd1de63b747c98fbf09ea1b046658ac3199e3a5c7578be7101620b463188331dfe3c545bc845908da2d047888efb14de3b9a06ccb5b169a2d642bd8b5316ae0fd40d382410352036406480dd01aa0bcc54a861109ce2d145a38b5116962dec28583bd11fe1b0c30e852d055e104c25c8a2b0396138c47888528af72d5c5ac857b09962d422bdcb5b16b22d5c1fa8497169d15062f4891087330e645ac429b85362d621ccc2dd18310a6e26882dd077d091e16e8994848b0a6c35c8398826704cc5a3423f968e22c41cc8cf8810b21ac5a48c1b0dde17cc38a4053810a2d640298247169e125c2688b50810b2d6404285fb00a62bec1238245047e15045a28ceb019202ec78e8b4f092e3a342bd84cb16a115ee6c28407082e0e046c685331b9e2aec24b8b4719fe375c5a58f5f16aa2d5c7b8857b16ae17347b88d85080e002c20b83811b1a14cc6e7880310122d1c4e58cff1f7e2d6c7c98b59121a23c4779850f0f9a2d4c76f8b490a3a148429e82cf16a22c8c5d684c70c5235cc2978d0712821c2c5ee8b1f1e1233ba2bdcb5116aa17346c284070016105c1c08d8d0a66373c4018809092e134c4e5888f1f7e2d6c7c98b591ebe17245d68723098e133c25c84b31ae614bc5428bdd0b5e2fdc55c86610e163bcc6c285470a6e32cc6838edf0af519862be87cf16a614b42718cad16ee161c2b086351a2223122bdcb1f103915066c28407010a375c5a585fb00a62bec5aa8247048a19842bd80bb01aa33a420b83811b1a14cc6e78abb0a822d6c5ac84f50c4614fc4868b530f9e26f42968c790cfa1a245a74541969e2d545ab8f1d1f7e1a845ac88f10d1219f4391886b09c62d442e48b49059e277468d85b3117a230460d85408d433b7c5a88b551de63614203800b082e0e046c685331b9e200c7c98f5f175a1b9433e852f1d1a16bc5ee880917ee2ae4406858510661afc6628b791e2a3bfc6318ec31d423ab22bdcb5900a6091c5a784970af6132c5a8457b848e014c5a78661168e223c5158b590bf62bec5aa824516ae15ec2be85471396246416488b1119e2bac33789e111c223145a885c910d6) (ReplayFast.packedGroup 6 0x32a410a40b38a7e2d445a4845d04fa122c10a80b30f6610fa192c8a916a22d8c5ac8a471492290c51f83ef064a0b745a7432596b607b429f8b5912962b744a78b97139625744b083d5168e285c13c877d00ba140419286d5088612aa4b7c78719622aba37bc6f7142d25ae271894e91532d445b18b5916b6291c52189e313c20fbc5a9809f169a2be4454890d068a253c4a6896f163a240c5a4891b114e2f5456e8c9f0596231443386ef0432260c2e0874f0be225ac5e1496f96b62d4c454834513c2278c1f78b59013e2d3457c8b5116c62e6448d88a716922b744b74b9996b62d4c29f83ef0af92e3e41d8aba92df0b2c39448a992de2d6c5ac8b53169227844f183ef013e2d3457c8b5116c6291c52184f513e21514500891b11522f5456e84a1118a12e410c86ef10ce142c4c1874f0c7607540c6894e92df278c4b78b2311532d6c5a88b5912360fbc5a982cb114e0aec4548b4e92df2d6c29f83ef16a615f2172c2e512de25ae4b582c8970f2d34397866a96ff2d2437789e1153a02144624b7588121bd25b1cb5909962d42560cb4d16922cd45c28ac0967b2d6425b8d5e966b2d242ff8ae905012cc66ef8c00965737fc6b980c70e160cfc35c852e821304246718c25172a34c258fc11110a52c266b9870b1add14be34a883b10062aec29747bf8f7e2d62186c11106192c1e7628c62959b3b14632482d9d8a20b2561cec318c91ff656187fc954b2b0c7574aa195721ff253bcab91d5d27466fa8bf6926737d46654407880e3732438c4071b9d002e203800a85f30be46e6483b85f2373a34ac2f9001502fe05f86948d5b02fc3564453817e372a20bc41708a50e0620b83808213042422946698972134c250423984720b12017c02f163d11363348b54884b24cc5ab42d985b22d3a0d2c1a508490bee4388b5885ef0bdc17d4223802a088a0f4c83b16b5003600681e8851f32bc14740f193a22d62042c0f1010901ee5a58b5700f61132251c2dd0945292e6278b4c91c7195c47141df805e077a519ca33169128de51b8b4c842f085c5ac49b383da26ca26ac2db09a925066b68b58848f091c5ac47678ece2d32479caa1169d165e2cb8b5885bf29dc5ab419b85be066a228c45116b100ce06882e7035200ca300c6011689130e1dc84c28cdf272c337427184e22d3a2d8c8f30b6121b60a489408e7f3a3406f459f90ce2b322a8cd8d0e16338a299c25f10d914be6738bf0822304241c040df96a2037c6ff85570a660be4203833f1b0a35cc14d40df81be0cfc17c81110aa2037c19f82f900162d442978b491b7e373440188090526362c2cf8b5a822333fc0848d8b0222373c4048dbf05251ce65a58dd50dc203722cfc1091a02214c5ac82dd034200242cf891116a62d5c2f485d716961e8c3838b0b15d91ade30e8b0b17ad1a8615484868aa3037c19f82f9001638042ab88031b7e373206fcb5101be0b745ac40df81be0e0417c800b0aa22d446b9829a8aa3214c6e78803101236fc14945338016200c6df8dcc8a57026435b88e88223002c6e78802821f2d1c6808a3b0619037e5a8852f0a662d6c5ac86a1021233fc05d841719d634046b9825f05360e644cb89211636134c26583ef0bd210045aa8b4b02221544295872316ae07dc6a88707150a2c3c087877f0d1e2c4439f87410e722d4c31989bd01be22c2299cd73032e2d62297caa507020be40058b07154a0e0417c800b05be14bc0068e011bfe066c52580391b0a01745a38d8d0cbe14cc6e788031012274c55d4b078aae200c6df8dcc954b2a940848cff0022003c006804d16b12a960848cff0172015c5ac8d73067e0be40058011001a0cbc40388531bfe373c552452f87020be4005800d1ae6362c6e788030aae20246ff8c49033614bc6e54603995a212a016c02d058d076e30181da87d72f3436d83ea90e312dc4384aff82ba31ca17dc47105f601f256cc4ad176e2b62563caaf02ba12ea4b3ca131449076e6b881da8db72d3c1568b16868721ec5a741eb966e263c36d868081271f644b34087810e024c1a181eb16c52afe5a380bb04f22e9a540cabd162915c61f684a10e62134c4ea4245848a15c253fcb4701762b6a53dc2af18a5172e4e585ca946f197c2094a25808601043a4446d96aa2ba4236490392062d6a046cb45016e12540468b72944718744e5894c8e2f1c5c5fa86f293b3320c5ad413d98662b144ec813c92a73b7c3ec895284472d140618222943b2d1c2df888f1251286e279881f09c5286640f84f2916b2d242fe8c92808f2d2c3d1888b116900b60168047022d04765a380bb092a0472147c2c50dc60a3a36acb590da9283660d80648db3319c75086d889ab0ebc6ad442b87a61354215490f96b206a42d1455596b215544874a07858a000455e44d796ae0aec26b49d3968e272c17949d187d6247a283cb450ca2141a300ca230c0126ce0f787f5169126b62eb85e89357134400485f508fa2d4a4d4c87910ce094a4cac5470af9261e1e780d506820e8221fcb51088610fc0b78471170125de0ad8159097525a625c84ad096e2d5443a8976928305445ec41e983d2348a48bcb5905ba2f52481c3f50c45236e7508b510ffa203c26e8ab89197223c5908b071195085e263821691972a4c4e84173969614fc0b9411f8246014408f486d832e1642088c41719d2)) (q (ReplayFast.packedGroup 6 0x27c4818b4d03de07c448d8af916922b742508d890dde077443389830de632343ff8b21163a02cc5a488670dde2d646118ae90d0a24c459c8b4e816702cc2a28adf121a11f416588c50f062f0c2ae860f02fd02ce5a488670dde2dfc31d88fd0e2a05ec047828907b901ae1f780b516b2132c5ad8a4313c627845a988f102362b746c4806b03de07b45a48b4d0dde2ba457c81dd10ce260c3c1871111fa2dc41648981016501ae5ac84cb07de046c2508add16a606ec00b8b5b0a7e02645248a3f0f9e03945a7815902e6231430d815b0f0e1df43bf815f04fa0bfc215806b0429056e0dd8173118a183c30d83ef16a62d64265811b02b212845ad853f0f9e10542968d8915ba02645248a3f1846056c28588c10592285c1d9871f04fa2f6410d417f95160b220b9c3ef0376005c05a8b5316b2132c08d815911e22d6c29f87cf0a5a2d3c6c48add0132291c5248a43147e278454c839709c605cc4ab801f05a218540c28181030e0f54293843f130201e410a827d169a2d2418e845d0cce306a0b9ca3f07de02d45ac84cb0236362456e8b5302b20e5c5248a9909422d6c29f87cf082a14b40ad8d0b05920884285415b8dde2d220accb59001212aa08dcb5905ba2d3a05acb5b122e2d3a039c86b0b4901ae10d8443170210fc19a833300d601cc05a407783e205ca032cb4f02b201945a681bb002e1a6c34f8b5909962d6c5248a3f07de165456e877700ee0cbc166811b118905665ac82dd169d005e5238a43168e005c33788c481431cbc6884017947e2d645a3832500ca2d345ad8a4907de2d44050801705ba2d3a050ca3f168e2d445ac832500ca2d340dd8a4907de028408d8b4e802f005c0098b590ebe2b74688411b96b20b741658b5916b62b7468889ab115618745a540a1947e2d6419282cb00ca2d345ad8a4907de0aac5a782e115ba34445a8807792560ff45a9406593c2278c032865d0376291c5248a43147e308c1f78077148e290c3374077918a02845ad8b5905e2056c0ac894b0eee1df4587869d0f0e2d2c3c181ed013e13d45a9890100ed02865ac832516b6272c5a8861d169607b404f84f516a624042d389b1169e125c16e887b0356327c2dc843a80ef276c5b8406596b201941758b5080cb2d6403284cb16a101960dd807702fe0b345ac8b5b07de1654050834106922d4c55e8065169902860dd807702f605fc5ad83ef0c362d2c29f81cb04a22d3203bcb5907de01dc2658b5080ef20141f788c5054a2d1c03b8d8915ba046c5ac83ef0142252c5a6800916a1046e5a98b4916a2095c08d40a1918a0a945a3807707de36242508add059606ec5248a43147e2a6417781cb16962d4430a80a108820e5c1948b5b0506046c5a4432996a623c4685832906722d3a194c329170201745a386410c050bbe5a888c5054a2d1c03b8b5b07de128416582ef018e2d22177cb4b176207a4296841511422d2415787be82372d143778a9c81672d4c47888c11a2502865ad83ef0a2e27645a4852d082a0284450407796b22d6c1f78d8915ba16541658a471492290c51f890d06820d2449183950696139c5a98a990daa01dc5a883bd169a2d4c1f78add0376292451f8945130a178c0c0848b037625144c285e30302266c4f089e3169a2be45a98b5916b60fbc2508add0132292451f853f07a2215c08d838701ca23045a782c905de02ca245cb4b11120ecc3bb8d0b00ba20c419343bd93b62dc41cbccbf02a61902177c88916490a964628b5916b6292451f83ef064a165456e82a518060bbc6888b4c854b23140dd83ef15ba36241778b4d0c3a2d2c5d8852d16922dfc5a286ef118a0b2c5ad81bb13c20fbc30e859f1696010c5d881e90a8a211428582a516a10c962658b5085df28fc1f7894b03962ac2152c2af1141094628b8b490a5a1bbc5794249899221ac33c41cb96b22d6c1f7853f03da1f341a4834b0daa132c5a840a1855e02820ddcb49064a2d2c5a88b6316b6292452183ef14d209f40e581bb018d072e52486ef16a22d8c51f83ef039609243c3839712962b746c48cb10e99092619280c7169506ee5ac8197100a172417782e903760dcc12a805304b1072e1928b4b018e2d8c1f7850116c62d6c5ac83ef16a229241928a4314d2069c0d481a116960e5c6c488851132308c5d1825116a611f40d586ef148e28fc4f0894f03961e243be82d70e9a09240a989750915072e5b18b5b16b20fbc6c486ef16962d445248a430f6607bc1b987c9054a0ef44ba82af0a1625940e547b38aee143c296850b046206341648b2d10ee1562280c497169d122e6578860872f2d6416e8b4e84a329241928a4314d22d2c5a88b63148e28fc611848b16b2031c13e83ef0a0206ac0d081a7153225bc462883510ea1e1c1668397168a1df4387866302ba36241284501892e2d3a245cba312d50c965a88b5916b6291c5248a43147e308c1f7832509162d3404f81ed16a623c45a4850116b62d4448b8b4e8a032cd42558b45174625ac5118b4715822a6c0d5887912dd12ae5a68b5912960b745a7448b864a2d6c5a4848b03da031a245c3ef16b614fc192857d16a62d445ac8a47148628fc00488890e462c944ea896a864b0fbc5218a4716b222a41928b4d16b62d4459f8b6315ba2f5425084b9129e25844ae8a1703ba2d22059c53f01662e04193844300ba) (q (ReplayFast.packedGroup 6 0x2d3c7468aa1169236fc43380c71696375c0168529097a0d0c37a8b471f7e3a54552832916a2280c17886e5158601c45a98edd1dce3c0405488d719ea0cdc6198cf303fa1f640498f1708ae2bf40538f9304ce3c743e08203105e048466140a796a62d144de80a6815306a40cc81a31ae60cfc42987271b0a00b429483431bfe20ec2938ce71d1a3a545528b4f16a21b945018ac30016200c21e8aa1065200a40118025004e2d6c5a68b4910ce031c5a584bd00e23b747738f01109a2d4c5aa82f11f7e3d84165889b014e0ebc78e86bf0152226c5a68651193a03b447d8c31022d02a62218cf31f26099a053cb53097a2d1c0638b4b169a219c5a285070ca22ca464e85ff0b6a09b413e88fb08e6045c08a86cd05a60b24271841080e32d1c5aa8b4f095a0fa45a6852302262c14564848107722d1423886511652025462c827d0b1201c4095815a805b008c5aa8029005a2b245a981a30352009c0cc8d7316b63d841f48b4f095a2d246df84a111ae3b7436e833f10a620ec2938d850016200c6ff8ce7087a3a3455085851de620cc7df8f93018e375c6e48ddf16961c2c5a88ea10dca0f1467a8337184234b45c98eff14063c5477384371df605547888f1d08ae264457e87e50156080c2238b471a0220bc66187d7166e04846798ce9158900b60d48b4d00522d6c5aa83e9169e12b42508fbf17ea06640d18b49018e2d2c6b9833f10a620ec2938d850016200c6ff8ce7087a3a345508f61004e0094011802d113602aa016cb471a0200b4698827d04e60a1c1a188b71d2a07bc552832918963e4c5a78ef316a2280c37283c5098e2b0c1d18eff1e3a213435f8155160a0ee4626402d96aa0fa45a784ad09423efc5a480c7169635cc19f88531076149c6c2800b100637fc673843d1d1a2a847b08d011a620d0c74a8aa5065200b42918b531dba0e5c5018ee71e0221345a88ef30dba3bec78a8f11086e115c57e82031f063e142078479054a0c1a016cfbf16aa0fa45a784ad09422ec41c78f1d1f262d545a784ad005a23fc5a8402d9de63a3474a8f6103f62d545a784ad07d22c142408c2d014e00b407380a883f72d4c76e86dd072e20cc77f86bf1e2a2de43f28b411e223bec5018ee682ab2d4c76e86dd1dce334a055c1a903462d345a48867146e07bc1658bf5111e292c0148b5b16aa0fa45a784ad0942134c14a80230e4e2d441e280ab02aa15dc48681fb0b9502ae5a783e9095a1284269888f07662a145a988fb0156124c2a3854c81572d3c25684a109a62d4c47d8cad09c60bbc45c85a0815302ac01682a5072a02a41eb83d909b100b6033802c8a9b2a144e589ee82b305647b24529969a10246988ceb0a523402293cabb0526031c6e045179a5a29e458343438e1633543858dff1692031c6eb82df9bbe061214acb5516ae2d441a142918a7614d45b242679ec22d5404987d916823c5c7b28a5a84073e4c43d82de83fb3a5c7508a6f1d523b9c5668f01109a10dc36e8f1483f72d5c0fe81fb0406000438d89cb1696145c4ca889312ae25343da80990a4e1dac3aa86fd0d2e1a2c29c8295113e223c4438b4d157a0d1c0418b450b6a176c133829116ce21f44e0879e8a4f2d5c28b872703f62d5c0fe89cb0406265436389db1945145e0f78a59169a175451b4501950a212a25ecb4d0cbe19aa0c9c4bd169503c65ac8013001e064c07844c98e72370414944ab96b2134440244a39d2a29da245c5231761112e3848b4888872d145a38a3b19d634046ff870b1ae62d243048441818e375a21fc3e9094501c613e888900e22d7221dcb5513c21ef220bc1f71579012e5a2833d009613c42a644158e1618221f1ce970d950f762eb8abc8127024c4a9402180422d3a1e8c52d125d01ce0398b4c877b2d3c3728b5086530ca44164397960e0ca67508ea8864f2d1c1e78ada8337066c155432587f60bc65a784ad05e10c865a783310d410c7626984a085e32d3c19882a9060d05a65a282c9142e16d40b486d30bb50bbe44787231945093e43c8867049d0b7e7b8897a85770f8c26582dd0fe10a9618b8d2485132d543778ae51512142a110c7c30eda303a10dc6f10dde2d542918320839721245a741bb96ae1edc16f8c6c8357105c6718c25172a10220c3ca5d02b106166df8b49172624cc3708dd70de90606296851282ff151c29f87b482f727b4651417394ca22c427185fd0165056e29b853d151905665a089e71e21046e5a38cff027610d2072cce3039e042205acb570996112a00bc01716a102ce5a98ae90eb501ae00b8b5080cb2d6426685f4802f005c5ac82dd169d005e0358b5300ca2d2c5ac84cb037629245218a3f07de2b7405a8065169606ec059806b16a629241f7894b147e2d642658add100a2a6425084b9072e01945a581bb0c2a342c41888f10b2a069c0d4801716b6290c5b88b8107aa110415d832706e6035c02e87cf1086153c2968b4504fa22243fd87ed0c72094a05acb4d00122224592877713aa01745a7861511e2342c5b88339160502ce30d88c480d706ec0328b4b16b6026400b861b118a2d6426583ef00d62d245a782dd092e245c1e283fd15ba12e43778a9d168a2c4455e80c680d701945a5806b16b606ec0328b4b0c362314165837307fa2d3a035c0c7169101960328b59099606ec5ad8a4313c627841f780b500d6) (ReplayFast.packedGroup 6 0x2d6c268800916a62d3c5a584d905ba1652099c1330342031a099cb4f00ca01545a8800916a62d6c0ce847d034237fc39383bb1dbe35cc19f86ef10ce0b747df8f1d1696375c26c85d7065e0a8415b8dbf154e3bcc17c8cf701ba339c7c98e8d169e037c550858505ba2a9c37284d10bda36247af8983067620cc7508ab9139d01965ad8b47139604cc03280a28267071c5a88b4f16962d1c4e5800916a6219c16e84d116b6066c5a3888f11961c8c32f89cb0dde219c5ad8b1d00ca125c4068597026617841f7839b0e9e260c06582c90eca1d6411a419b8bca244403285f5080218ac0cd8099068e020a0e3cb5100122d3c0d08b470e4e1b9416e84d1097a3b7c0d08dff1ae633fc084833f168e16747468ea116b61c9c32f89cb10ce3dc47df85cd169e3c745908b1d1f26036c2f68f5f038e18ac209888f038a026430981ef026608542a38ef30a723c1c784896d128e285c2fd8c9f03b9028e5a3865f0145176e5a58dd50dc22cc2283cb45137a141a245cb5b0682122a2e5cb4f055a171a053c249014d16e6395872481b70f9406d44b58016200c6df840684d312d4134454187de2332032c5b700c912ae5aa8ae9186a22c4463440f946600b460d43ad972610d44c782e9845a092668b86d31a29055676f8d34821f0fec58240e59bd621b46f440db808e2d6a05fc88b0cae22fa032cb5b008f011c05f806503da07bc4338a36817f019402381ef017e0eb45ab40bf80ca2d645a5859d16a2011c1fa892d0b460ba41b980c680cb2d3c5a88b59168a011c5a3806503e6246c05f800916a61bbc43384d109b2362420740bf96b220e406d84aa80cb2d3c5ac8b5109a233ac1c08d01168a043c072883b0e721a5440180470d4e10f45a586e11baa2d1c51d8f9305ba0154495829b0bea17b41358edf1ae63d7c78e8dbf08a602fc3568a6d0ffa16142338dff18663a5c124815516b20fd4032415596ae3dc42e68fbf14de0552233cb5903ee1502180c5bf07e50a1e30785f10431080e157885483f720ec3fb86a6832b135c4534047808e24ac5a8416189c6230407a415d99ae0b22023cb4f008e2d445ac815d02c20a6c26882dd10ce1bbc1438aaf0e4e203209ecceb08122d1437a813c80cb2d645a782dd1222031a023c5db04062d645a98b4f168a119c03285db16b22d4c5a78b5109a20b74555804712063d7c76f8b450e7e3a84372880f0b0a17d46758d73035617341dd8e8d07023bcc2dc81a3034216744d58dff171e339c6108d2d1dfe213410183ef080212242f485d719fe0c040fd8f1d0186269c0ca8b4f0b5e0cec1698ad28b73176c43386ef16b22d4426889c5081d119e5a38055135a2d445ac8b4f168a01544d584d105ba2aac377886700ca2d2c3d185cb002e0f4425788fe860333ac5a283010861080e5ac8b4f16a20b7426886ef10ce36242074195969e2d443728ea11f262d645a98edf1d1a339c6108d2d1dfe3c5421b85b908ae3c4477d8ee70406280a023cb5909a21bbc4338b4b008e1e8c4458b0b0c3a06542ce88b111ce22cc24b89c507de0f1c06587dd1176119c65b88d88bb72d3c14d8b508bab0dec4e6456b886a0b7a180c8f70ad506965a7804107760ab43138bc1060101965ac8b4f16ae04ac0328b53034a2d3c5ac8b57025606840638b4a834b219c0d1847d07ea28043b881a484432d2c3d18615102e08822e5cb4b0ee21dbc3ba89350fbd146629b85188b733efc61e8cc484af0bac12b45b78b4a24ac5a845a58b4a19445a983e50ee221a45ac83f5013e240c0f787690de516965a58b4f0f4619441f2877116b222fc095459f9a3e06122c4c6d91dcd03b607682c88aeb3634072455f83de30fa026c5d700990b7e6eb82de8a9b0fa41fb4539971e14bc673873a8a532d5457488bd15a9145628e85370d110f965ad83e512562d4226cc055135912be5aa88fd08e50b9641482e4893f0ee43708c0088e722c458643e588e62d3c5ac8b5105ba13445a9865116ae1dc4434829b0436031c3b787630e4601cc3ba840f0ea207bc3d687af0962327c0a985ed101a0b141f2840116aa0714468832f17da1e842a3819288e721a45a88b4f16b213441cc81a105ba20345a9821b081f1d8c43f43b999aa0ee21ffcb5b07ea184214cc299192d0f666708acc87af032c29686a88773375c6ef81fd13a10a5614a85ae873f0e9c16d8d52872f356428b438f8e160612101cdd704050dee74a824881571c2c66a40a599420c3c39983c703a501b65a98b4f055a02ac2d6803b00da029216fccd505bd07ee7b88fbf1ebe3a845a78b510dca203c76f85851f263a345c78ce7184234b40aa8a030e1636fc0fd837599aa347a183c965129d0a965168538852b1e6428a415f96ae276c1cf40ed82be03b2143c16102ba1d1a139c3ff03d1099e33989dc84932a941cb42039b7e258c0fd41fd9b7e1bd20fdc70b0309055676f855e82572d641fa849e822b2d641f484ae821713344be410780820fec42840ed82ba1382073c5751f2616da055cb53055a148c1bd40a996a60ab42918374814f34040848dbf1b92377c5a48b4706a629b4049c98f045901e60f6807880e31a1c5a7402d820e042c124402986820e9c67e4023835206640d18d73067e214c41d85271b0a002c4018dff19ce10f45ad870b169a009c012802300520b2c3938b551ec2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x375c67484091b7e1bd45a58b45014e077a0ffc6b1106207fa2b2c5ff0ac911ae6808b470e1611aa1d6cce9168a0eb42cf45e790ea1bbc3f045a5969a191c322897289832d0c26085a48b4f1e8c40a86ff0c7913ce5a589210e4634e2118cb5309e6179a102c231040a169a305cb23127917d65a58615102e21822f8c51d0a6a144a2f6cb0b0e0e222437345e799721d4a252c4c7094a1282130cb650bce09821d4c51d0a6e144a12dc27b04b62d92130c3a904c22fa228cc51d0a3116e65a688890ecd16de22b8f5e8b4b1f644ac459d9a4e08d22cbc0e50d0116565a389cb1231164e2698c5a8b070fbc2b04573969a035c4c9455f968a190c4358c0c8ab70fa45d845098a1232ea2accb5905ba17b22a8c2f904410aa65a784ad05ba0aa4198830a8417017437c420784162e741034391942e25da08cc11907220b1a29cc6130acd136e38388970a9e16f45338b2519462ee434c86ce825b0bac1a583490da904665a3812d0231081e5ab88cf040e322a26cc8f113dd00a606a8028895f361425744cd99d213345a2438999d22d145a38cff0711046e674811b1689135e63f82c8825f2d345ad84f5025e0d2c1a48abc899b2d1c67f813b103912be6b9870b16e9120640582c487f3069c1fc446b931e076a1c4c13b07110d36783834d08cf16bc19d88d50b81118614a885d0b9a3dca22bc55b16bd114e1c08852889b21c455d4385939a0bb67838f09070a25b438582b90da109de28f82ec839f272c4788da28257073c0d5405580aa04ac0238b5904ee34221ebc551171d08ae483822a82572d5c0238b4d02562d3a1d2c3c907490e5e3808b2284ef2d340f6827682b33dcc5ab8ef302ea27345bc84591dce3bec0ac414199ca050423043838d4625fc3a3412b96b20684095437f8a4611f449740bd9df602f212bc815197905660ac8b431ebe22742ad825680ab2d640238b4d16a22d1c05d899903ee09fc27c870f169e015423340bd968602f20accef31ee63bec11a8b79187221740ac8396864f0dfc1c18b6484af21641eb41599ee62d5c7c58f8d1f063e144fb8f7708d6056205ecf6104ad011e5ac804700122d42036cb47017a0c9a023cb5b008e2d545ac83e916a6148c5a884d1169e0eec24082dd00da0d1c1a2832f0ff1073e0e786b8888f023420e4397842a0e5a084c08d0859028e08481cf0145095e7b2825687af08547c58397885a1aec04642579ec22d5412b8a090d7602342168593061f217414a855b1ee10c367b2825685773c4422342b78fc63e22152c58310b50a5657e885a84af2bf47be42359e023c5a111ceff1079088634a88028017002c40142159f7e21ba0f0cfbf0fd102367df87e68023004404641c78c66071a025c70d05890126024804a82e705cc5a940ad826202b20eaca2f05490726256844c811f023c5aa40ab821202aa03cc0791695068e5948b4c825f329c5a640138026088a006c0cd001902160978084817f02fc2b9419d8c9a16e2016c02d1689066e38b8b4c80ef01dc5a5418d85762d620bec72711c905d61cb8b50817f06ac22940a98fea33aa052ca4f14a2169a023c04716b1028e1868ce280d7161441b40658b5e1e5c14a4047808e00245a8404796b605d45a3806b0802019420180c316a6272c0238b5101462d3c45785e9114e0de404c862a80d701ac0048b50811f2304541871280d701945a7888316b601945a786ef01462d4c18780a905c602940ba8cff022235cc084883b10ce3b7c39f83af1d1a066c035850b055e36fc6e4829316a21c8c5538983067608b47df808f0f46375c7798ddf18022a842c288331ebe3b7c7468f93134a37fc5c9837b1dfe3c5421b8cc508ae3c4477d8a031dcd023e5a98065169e0ebc051830f05c602940cd86ef0152142c157886716a21c8c5128cab1306008455381dd0e9213440ba8b470c761c5447e84af18fa07840ea8673134a125c4f189e10592063442f80bf1396267c0be8a29011e2bd426d860a81532d4c1a083af0abe127405440a589720fb2035c06501462d4c1a086ef10ce0b8c266806b14021c8c6c489830149066e03280a316a60d045a78b5716a22c6445781e882eb05d40048b50832b260c47e8bbb059105d60328b5316b60d0412b8b508147028c0048b5081b7100c13540a3969601945a98b5102ea2d1c0518b4b00ca2d4c5a88175168e2d6c2ce871c8147036c051417585d60a0c5ad412982520b52056c14f0159011e2db804682672d6c5ac8b5707ea240c49681948217156427e406580ca2d62051c9cb014501965ad8065169e0a6c5a8406580ca2d5c085812b169d042e0858b4b0342031a085c06516ae0fd45a78133099a05d45a882dd0012135c3918b530bae0cbc0e4878b03ba12c4085413396b601945ab8b4f16a204cc0cd8b4b169e00245a983fd03460674197847d1155066e5ab812a82672d1c4e580a30b6e011a032cb5100ca04cc5a782dd16b6168c0cd8b4b0342031a0cdcb5b169e00245a983fd07ea027c2eb832f018e066a099c06516a200240998b4713962d6c05185a5008d04ce5a58b5b169e0b742d18b5b00122d4c5a783fd03460674197847d115501965a78b51053601940998b5103362c2c5a7805500122d4c1dd86ef10ce0b742688b5b092e20342cb89ab07de13642f482210112071c5318723124d071e1eb87328337) (ReplayFast.packedGroup 6 0x17fc5a78b5916aa12b405587070546109c3e38661102e056238dcb4f168a265c2988aac8e33308469a86a8881f2d245a2887516a619e44de85ff081d0f9e5a28b53137a2d640558b4f0c8a16a41f3853104c90d9e5a288750aca0d9c5b744e1968a16d4270418b968a2d4c4de85e3090a062c022872115591c5e5a286450d9621d44de88d301562d3c310858317591a1e35f8b790d0d16de2db8f608017002c095c12b10e115d62ba88708d0f30e414a86868d071a0c04644e18d6213820c2c37503091c4e19c8d0a8d7727342ce86dd0d751c462ad859d1df61fba085c61302151c3e4e487188cb704c432d42198ca217cc48582188e1b16c41f9416595fe05943be40b381662d4a0b4c14915fe05a2208cb5312ba1042076c0ab076603b437c470999d20e042298b8f19ce14bc7468aa08e0333a42298dd716962d144b18b931266309c0f5881c8dff2d4c5748c5b09c91bde4ed87368de72d340fb80cd0499193e32786268de30ff44b842f385e62d1a300c8b101390b6e5a783a705b511ae5aa86ef168a21d4055873311da22c42da8600840f325410382c885d3076c23582e88dd71f542ad42db85b62dba36cc58506f61c2c16f4539968e1abc29c469d87c61622320c09909fd11ee5a2864508f517b636e85ec8abf157c5a94621968a26f419487451229157e27284e30f1d0bfe5a288750dd21d0c5b682c8808b2d144de864b008a0bfa264c9bd168911264128a710e3d0f9e5a2848518ed09ce75089f884cb19045f083b2840b2d145a985ff0156138c27287810a5a099452a820484cb2d142ff8621059213dc3ed8264821b04344c941879872217410a841d011a1a6415a8f8513ee061c4f540ab88920f9c5ac8273169602ac5a38b57120607bc264444996b20f9c5ab8b5b07ea09cc5a5809e87cf2d5c5a783e716aa21ec5a844478d321a7422343e781562d1c5a283e7169a2d4c5ab8b5b16b20fd41398b4b0a7e2d3c5a88917078a1c8c25c89b30abe1ec422487cf120214b44de8c788da32174343c6990d3a0422227cb79003a10b21f3cb57169e1b645a28b53137a02ac5a3864516b62d5c5ac83f504e62d2c0f6844912020f9c3678b4f0b5214fc3e7852d16a2132c0e58add17161a1c36886ad00c6113a36ccb55031a2d42227c27d089d0f9e1f38b568da32d1c5a286cf14561ab2366c27d111e24da365cb4510ea303235dcedf19991ab650b86eb05911aa65bc86a788b2216410a801d08591a8604689eb056909ce5a78b5116ae2d6c35383fd168a02ac5a3861d11d22d641fa86a105ba132c1e285a315ba034c4878417169211f410d887513ba19b413946a796a22d5c5a786a716a62cd45a246a7831a2d52351c0e50d191a865a28b4d0e4635945a445658aca2d1234fcef30c850eb65a485f9075a07bc139401d9872004634c808c801f0074007801083ff16d40ff41cf829605440e7412b870204ac2294575963e04442ba41e19f1a078215acf8d05691a0e7c686828d3b3e2c0f046999f160ad234bcf671eed1a5674b8aa4842b3e4c10a467b9f261f42111cd750445190e41682228b0b1614111463d9aea20ca311c82d106518466ba88368bdb20b441b45a799aa31222d2c6d91599164e36c8ee88ab7338477444c98c7a2d321fcc7a30bd9046608c8b46825b04b45ac437f86fe2d6a154c2a9159d0eb63088b48865319442d242579616169a0f8c55b16b504ce265859281a70fe45ac401584ae2d22006c015001902f639189c113722d9c2ae8a8703b902ae34a8b5b16ae2d3c6748b4516b23e4c1fa84c91696027c5a68dff0c4607bc0f881f3169236fc26f88690e4618f468085db16a23a843728133122e034c6c284531ae62cac0878f1d089a02ac1d68a33101e3a346738e951ab23b7c19480bc8bb72d645aa83f70046307a264cb5b0d2a2d3c5ac8b5707ea3e4c6748381168a2d4475086e505ba132c43d891715ba2d546b98b090e1620ec1108b490dc2031c4a5809f00523a346c28dd509923c744048409021e36fc59a880f19aa347c37a8edf0bb629b433d427387a22cb2069c69516ae2d6c5a783fd169a2d144348341074e190c16d8cfd1a72354c06982731695117e46f845e8d2b2d445a78b5905ba2d5c2658b5b07ea2d4c5a28b49137a23c443d8917078a2b745aa84b915d221d42e046278c4e2d12345cb53168a26f4478865110e631e2343c86b155a196463c467b8b0a02f226bc4d716a502ae67480aa82070fd4081467996a62ba447d8c6e817b0dec41b83bd017905960b2867a817b3bcc6108d2d139a2de422c80bc8caf21d44de85c08c9b2d145a985ff0bba00b463a4647917a3272059c8bd01650eb66eb8ddf075a2d2a258cb530bfe21a40ee8aaf09622a1c1fd8a1b0c65190e3288b448c7b2d14321888f00e518e60d383f68b832d4c2ff839b0e961392087cb4510ea1bbc3298b4f067616bc19b85c1193612c4087444f889e2ab2179c5bf05e50c5618a81168c67244c3ad43ad8e160eb2174c2e9186507fe2de81fe8c4f16cc48a461b8f0a1e2437b40a38146114a081c2dd02050a9e5a78b4519ea33dc11682a70d6205c21f3cb59169e16a41f346118bf22ad2055c4090155183e3938d6482b30afc0dd40bd9d2a3aa46708ee702b202f22cfcce9168a2d1c67f813b0d59024e22683b91802024c21a40a79a02)) (q (ReplayFast.packedGroup 6 0x1b3c2c5887511e22d3c5ac85a913961b742ff801500562d547af8ae9166a1a145a58dd703de240c7b880cd168a00545a78b59137a2d1c2d4802b16aa19145a486cb01561b3c4588ae90436245432789cb16a203441f788ef008903465aa85490ac2142c462892516ed033678e89af0c4a339c5508b510dca1c9438b8d851ae60d4c20a84a307c6169430886a91de62732022cad5055e0b6a015cb590a9a2d3a00acb5b168a2d4c5ac8b4f002a06840158b4b16a210fc59a8b548057062c00a827f16b206845a98b4f03da2d4416e800913321bcc06885e9122100565ac8b4516922d4c2ff8ce9070236fc17c80ab169e36142298293019a35cc43a870b08120dd424f802b1e3a26f44788b5105ba00545a78b5916a20b740158f1d19d20e046df82f908a60a4c2a88b49019a1c2c6c28d7308120dd424f843d168a062c5a986dd1dba02ac02280d515d22d547b084ad0a060fa40c685311ee23bcc097814d02a20994286858b1d1a34041fd8aa105e20edc36086a903be1752097cb5916922d4c0c580cd00562d4402280d50a5a2ba45aa83e91de62d3c0c68f710156295416e84ad0a62140c7b086e511e22d144de8f1d19d20e046df82f908a60a4c2a8870b1b0a35cc2048375093e10f436e85ff1dba138c3c088db055e0edc5db842703d604bc38384db112234041fc8e0103c104be35f8b5311e202ac7508ef30dba3b746df8b4919d2375c097814f195a152c68080a70d1a05d466889cd199a2de477d8c3916861a82097cef316a61b7476e80ab0b16212c3548e8d014e175200acb4b1baa1b843838b35095e2d5453684ad0a060fa4608853102ca0a345738ae1169e2d4c5a28b3516aa06347b88b4910ea17fc4de80ab0e0e059467483811b7e0be422982930aa210f43fe8f611616193c47886dd1dba2d6477983b7025e1e0c1da809d002a22145358caf0ff613bc27f412f9de602ac3838b0b16a623c436e8edd1772271c4e48bc31d421dfc0ba8885139a075c35440d596a623c45a289bd169221d42ff8b5901563114242886509ca1de44af895b0a961ba4317881f01aa0fbc1fa83e9095631745aa8a871512144206acdbf19d203345a28b4916a617fc43a86e9165a375c257862f11e226f42ee8b4f16b22d4416e80d519d20e046df82f908a60a4c2a88b49019a1c2c6c28d7308120dd424f843d14da1ff45a78b5916a20b745a9802b1e3a1b7476e80ab081e3a34700837b186601ac34e8ca516f211643a1818d002e072c0ec40d596aa140c0c68c5d037e079c3dc83df07b627ca022c279168a26f443a8b590bfe0524098814b0b6a05a4439847b0a0e198c60284f916ba1c9c0d480970ca60aac3718bea80572d245a280cd10ea2d645a985ff01562d3c1718b51099223c415b8b53031603545ac8b4f05c62d441e788f109922d245a280cd10ea17fc0f6809b025e2d54256850307d21f042e48531098e06a40d384e716d22adc6b0804f188a1214158886507ce0e8c022802b0d921394169850d064a0b1a15bcb4b16161c1c59a8b55095a140c1f4818d0b9214c40d481a702ca139c146852d0cc2143a146cb49168a21d45a985ff188a12142e082ff165904be0c5827901aa2d245a2887516a617fc0558ae91716178c3778685025e219450b862f17120a34549874f155a2a2450c84d6840b0fa41fb412f831609e406a8b49168a21d45a985ff16b22ba45c586ef0d0a17744328a170c9a2e243a78aad025e27f437f40cd96b2062c5a28b4916a617fc5a7819716a20b742d1803912822eb422285e916aa0fbc0fb80cd15d2316c278868b166a34645a541e19d1a3a84674840916a61b7476e8dbf071e1ff41db86bf02ea27344fc81db16f233346798c391df61f5c1878b4308aa27ac15b81e10d0610b2022c64f168a21d42ff80ab0292194c4398169008a1b8c4ce8b610c820b120c5cb5b16b2062c0d08b4716a62d245a78b45137a23c432285a916a2134421f8b5515d2219414d8911101a0fbc235418b96b62d3c5ac818b16aa12b45a882dd01562d245a38b4516a617fc28183e9137a23c4322853104ca21d4270820487132d145a3813b19d233fc0ef8ccd1d4227e20c5cb5b16a61b745a28b491d1a33a41c08dbf05f22d1c09d8cff01460a4c2a888090e762cd46c2811b0e160ee45508edd1ae6077c1bd806b0bfe21d457486ef0c5e375c5a78b5916a20b7405588f10cf2287c0c5840f01ca2994700868d07121a743ec8ca51aba11643a188ff002e2c323a1c0ab0b9a2d3c7b88859042a10b4046869918723d7c2818a0518b513d61fa84f5099604b239dcb5b16a22d4c5a48ae901562d1c68481ed12421c5a39bc9610c651a8618782150d4210b2075cb4301d506ee0dd842685d31c2c174464f968a26f4327459799d22d1420a859718651cbe4348b7c85d334046df8b4919d20ba45a242359df608d45bc872e8c4f2d144de8b4d0ca2189c33c8c9c8e5f11645a182a5113a111a395cd2d1d1a3082318cb550762152405088c50ac103be04680eb861a1a62074c0e901de03ac318805304b51c960558b5516b20684062858312211c7e4e686a882b32d545a78b5903ee07d426f850303de0fa41fb8159082d19865a78b5916aa12b41f48b49018e07dc0fa84df0a6202ac28181ef0e0e2d1443a8b53137a17fc0b28159082e0fda0accb451692) (ReplayFast.packedGroup 6 0x2d6405183f51ee20fbc5a880ab16aa17347af8b4f048e04cc0b28169169605945ac80a3080600545a78b51007211f42f4800d067a07b420080d70122025c5a28b49032e02fc16e8217048e133c0748329098612dc00180cd113623cc16380790a6e056c12d807106160f2c48e835d0da62aca0b4c5af169e00540148f1d169636fc6eb8ce90536114c4b1838105f20a4c5ac86e500563b7c2a88b491d1a2b5c404822d18022a8477983b70d5227346968ea1184105966df8dd719d22d445a7829b08a6258c1c082f905262d2c0f68b59032e0b7410b8247099e03a405183ef16aa04cc2698b4506520fd47b880ab0b9a3d7c00a8551168e13344e589d10a7210f40b28ce9070236fc17c8b51169e0a6c22982930aa2375c4b184cd13a210f45a38b5901462d545a28b4b03da0ca40cb84b707ea3dc416e80ab0b9a3d7c0158edf002a2d240018a2b04fa223c3668e8d1c0209542288aa1126621e478e837b09460a9c619869d07c6167434f86a882cb16bc45882c9119e05fc0b28b59169e091c26782dd032e085c1d3834108a21a241d0851d079209820b2cf1d00563b7c00a8b4916b23a3456b8aa1045a29b41bd806b0d523bcc4e640a3969e2d645a882dd0dca02ac5aa85cd1ebe00ac76f801519d20e046df855105f22d240b286e1031600a478e81bf1baa1ce45d6891108a612bc4b189d114da3a3421e87fd06f6128c0518b4916aa2d3c5ac8b5105ba05a400a821b168a21d40b280ab07fa132c00b83c50b46243c069841708fa0eb41e8847281473dc475080a2837f2d3c00a8b51031600a478e8b4902ca2d6416e86e501562d542e68f5f00563b7c67483811b7e154417c8bad122235cc6c284530e1610240b4829306ea127c746843d154206fc00a809e837f3dc47508c211a5a3bcc11186a9139a16bc04eca650139062e5a28b470c8a272c5a48165165e02ac5aa82f3118a08ac1474165969e2d645a882dd12223a840b28f71015600546eb8b4f16b22d4416e86e516aa17347af802b1dbe33a41c08dbf0aa20be45a484530526258c0c584af13a23a3421e88db184234b40e180291e3a05a477982230d52273435d81bf0b5d070e0158edf169e2d443728ea11b7e375c674845312c60e0417c8293031612bc4e88b5516922d147468c211a5a154421e88db0e162d646b98d8502ca3dc405582dd0b9a3d7c5a38cff02760d4c4fc869f199a167421b885902d20854779842d1df6023434c8c391aba1fbc2d786a319e506fe4fc80e514d9062e5a78bad16a105a65a2887516b22d3c2da871b0f0e25a20b2c0151696027a051c9f9014504be0558b550b9a3d7c2ce812e82b307b45ac8b4f0c92181c28e8688825f10dc42c8ef3042a3bec2168d5d003904362ce80d58d3e1aa2051c69f199a167435440939ee21aa2015c02b16b501160558b45117a24fa015cb4516b200ac0cb8727002a2d245a7821b10ea194c0d481a708fa01141f480ab0a4629545a8809316b200ac00a81a9034e11f402289f081272d2c59a85770de20562015cb59008a2d3c01582dd16a101165ac8b4f16a20b745a78015008a2d440148f1d16922d145aa8b590126065c3938e8d19d20e046df82f90342114c1498b351b0a35cc204870b0772028c05384a30aa220243fe8b4b0bfe21d4574821b0c5e06a40d3847d1a0226f406a84890bd21014006836f06d22dbc2cd8b8281ab2d3c3728b55168a2cd46eb8dbf0e1633a46b984090dea2d242ff88750d0a07bc5a58ae90c9e3a3405585cd1ebe1b7400a8b5901aa192c32888c51c02092c2cb83e30b4a18444818f711de61c7a06acb45169217fc5aa88750d0a07bc574862f0ca62d640558b4f04da06d42878d9506ce12e40e488c10d59024e5a48b5515d202ac2e68f5f014634040228b45137a1b742ff801519d20e046df855116b22d3c06a887504362cd4342862f1d1a2d2c6eb81ef180a033413681b512063dc45a88ea10dca00a43928f1d1b0a114c38583d712c6024c40488db184204340558b5515d22d3c3108583132d04366b980a713f20f6430886a91de6273206acb59169e0b745a840cd968a07b46028873017f21e44348a7c814701144788b45137a2d242ff801516b202ac5a789cb0c8a16a4051802b03421c9c0d481a7122a11f42da8d0914b21b3c59d85d90d261a3c2b740a3968a19144e5804511e226f45a485ff002a2d640558b4f0146068439389150b6a342452c86cf1676086c349868f0ade12ec2be8405142d028e5a48b5515d22d144788b4f16b226f42d48645139601142ff8015015621d436786cb122a2cec10d8b350d0a2d4439283fb0d261a3c3178b4b03de00a413c89af109e04343798b130bd226541d881c313dd01165ad8b59168e00545a480ab019a06a40d3847d1a1227c45a48b471d1a33a467f8b450276028c5ac80cd0342361408d83811b7e0be414981971ae61c2c05f849f03be128c2a88809154202ac52c8d090c8a1b2c4de86cf0b16245443a88f1169e16a44e586dd0bfe00545aa8f5f15d22cd434288b11206375c7b88b511d421b944fc83d90c2203545aa8b590e4e04bc1f78489008904be5a783a716b202ac4ca8d9513de07945b740d59e3a26bc3548625194a105437540d1880a2652066cce9070236fc17c8cff168a2d1c09d80a3052615445a48e8d1012191436580ab137a))) (q (q (ReplayFast.packedGroup 6 0x268415a40a38c460f6438f407996f227342ce82ed0d3901465a380bb157e3e0c7c2846f198611dc23a847900a229fc08e83cb07a608244eb825280b734245a38b4b102e18542fa837d12a101560918b5c80932c7c6c28d730e1634c4664403380aa2d6a015c6dd194900a667f8b470e1604f200ac6fd14ca1e0c643400396b600545a48b5901562d3c5a28003095a148c15683e914aa00a45a882dd0e0e0c745d688ff0b9214c40d481a710ea086c23e8653115a26d460f82bd0bea1eac0dd4029802a2d3c5ac8b4b00060fa42568b510b9206a40d38c1e800702ac0018b0b01460fbc5ac83f516aa2d4401980290e0e2dac02481a1018a016c00a8b49169e086c5a288750806100416e8543014e0fec58985f6805333a41c08dbf05f22d2403c87390aa2000c3708dd5009235cc0d58963180210f400a8b4f16b22d4401980291e3a02ac05183f51ee21b945aa85cd1ebe00ac76f84af14da3a8446d8e8d02ea35644fc869f199a1674354404996b22d3c5a882dd009213441df404996b2028c0198b4f16a200e42f48b49168a000c59780ab16160fd41f782dd16aa1c1c2228b6b0f421c14468828f0e4202fc02488b11ad618545c240bf8262285c547407996b2028c20084030066035c055800316160fd41f78b5503da1c1c5b580791332029c5ac807916a213445a782dd077d029e5a2867d009101e605580031616028c1f78b5907ea2d545a880330e0e2dac200840301ae2d145a48b2f0dc23dc45a782dd0dca00ac76f801519d20e046df855105f2361422982931d4201e40558b0b16d62d3c2228d1918b61e844448d4107f101e66b988750e16102474680bf06ea2024600880f184234b40248e010ae62e4c39389f9021e1a7c666812e80932d240558b45089618041fc40339692000c5ac80a307ea0fbc5aa8b45168e19144e580ab16161c1c4e988970a722fb45b585bd0ec20572006c3b706f61c7a001cb4f002a2d4403c80291e3a2d640518dbf1bae33a40018d730356258c1c082f905262d241fa8f7105ba1b940558b550b9a3d7c0158edf0aa23a34404800d03421c9c257810f13a22a8477983b70d5227346968ea1184100365a5807904f22d6405184010806035c00a8b49169e000c10d8b4510ea07b41fa83ef16a20b745aa80ab0ae60b3c3918033018a150c54e874f07f61d943ac819f052e1c1423e82cd012e00346148927058a0cf446884e910221eaa019cb55000600545a78b5916a20b745a480a3080201e45a584030ae61c8c08780ab19d20e046df82f91ae606ac14985511d1a202438580291e3a375c4b183f51ee217347af802b1dbe361425789d11542029c5aa800316922d147468ce9070236fc17c8d7303560a4c2a888091bae258c25789d1154200545a78b5916a20b74051840100f22d2c20185730e46043c0558875017e00a478e80d703da0fd47b883ef119603345368de91bd633d4316854b045a208c4678c290066142405e85fb08fa00342a3804903020fec5868b04819b02ac5aa85cd1ebe00ac76f837b00d61aa477989cc814f029c1bd806b0d523bcc4e640bf8cfa2ab4393857280f3000c6b98dd7002a2d245a78b5901460fd47b88b5105ba2d5403c81a10e4e36140878dbf19d206ac4b1838105f20a4c2cf89d10aa210f47468aa100563b7c5a28b47027633fc1a9837b00d61c2c5a786e501562d542e68f5f1de6273421b8859042a10b40468699187235741c48efa80f32d540558079168a2d1c32289cb0a7222c40018b491d1a375c6df8d730b3e33a421181ab002a2d3c5ac821b10ea028c1fa8f7107de2d442e68f5f017e36141c580c50e662b7c5728ef3019a00545a58b4916a2028c1f78b5907ea000c5a7821b00f22d145a38645139614e45aa80ab116202fc6c280c50e6614b457288750a8616cc1c581ed080610042c68689059e1c8c46585990a8e2c8c2d586ac819b3c740668e010e46223c465874f185e24a2066cdbf1bae258c674838105f20a4c4e88551087a2a840158edf002a2d2449986d906f6128c3548385012102fe0518b5907ea000c03c8b45168e36fc6eb8ce91ae606ac4b1838105f20a4c2cf89d10aa210f45aa8e8d154202ac385813b19fe3dc42e68f5f00563b7c1a9837b094602fc0158edf16aa000c5a48b451d1a36fc6eb8ce91ae606ac4b1838105f20a4c2cf89d116962d1c09d8cff06a60dec2a8843d15421c2c5ac80a307ea3dc42018401169e2d4416e86e5015617347af8015152a3bcc2c280cd16a200545a783a716b20b741a080a30802100c54a83a107922d2c04d81ed04de03a4700823302b22fa424d84c70a2a09ea074c02b1dbe2d540018b451d1a36fc6eb8ce91ae606ac4b1838105f20a4c2cf89d116962d1c09d8cff06a60dec2a8843d15422d640518401002a100c5a78b511de616141d382dd06822a541d083c9013601e41fa8f7107de02ac2e68f5f082a1a742ce8efb086e216410a8159085a126c04681330d3216bc0e640cd8aa61c8c08789cd086e216410a842d011a1a6461c8d5d07123bea05fcf1d01221a3407285af00d61aa477989cc81231a741f1810c80f3000c5a28b470c8a00545a48b4f16b2086c43a80a307de2d440a4814b0b6a158c4e089b9168e2d1435885b510ea2d3c5ac82dd16aa02ac3c381ff0a8628ac4b48171150e227c44382028007) (ReplayFast.packedGroup 6 0x2d4437286e11dba2d4c5ad805107ea2d5c1f48b550b9a3dc420084030bd63d7c74680df1e3a00cc6c28dd50dba34247508b471a02203c01c8575023a012439c89f9180233341bd80cc80a32d3c5ad805100c62d2c0f6857d16a2024467f86e505ba3bcc04f8f7116ae00cc3858e8d01be380478e8d85175a35cc19f885310e22aec6738aa100de173405384ad0b960fdc0d38c1e814f3d7c69882df0946035475089f881230b740f683bb0176175c13c8a9b1212264c4d4826302b61c9c55e82a106160c2402189dc80df2d5431c85da80d300f419b806e80c73a345a780df1c0201440348b57013e00cc6c280631b7e101c39c8ce7154237547b986e107762d6c78e8cf11ae60cfc42989631726128c5a882dd0dca0ff426588ff031a243c2d18abd06e62b7425c84b316aa3d7c7798089068e15f42f883d10a7601f467580f9095e04e461983e301aa339409f814080fb21d4133828080d32d6c5a78051043600cc3858e8d01be380478e8d8516161c1c03481ed013e03142be8f7116aa3d7c77982110426173458a8b511d421c9c0cb81a9034e0b74372880f1ae611f419f8dbf0106214c2038293157a339c00082a1057a30843d580d50cd227e40c28d3108123404675866f153a035a034c0330dc234246808b5b1baa2d1c05d811d1d1a38046c285750e72339c2518b4f01be2a840288dbf0e0e2c2c10d870b07763c746788d731a621bd461983e30b4a2d4416e803b16aa3d7c2e6807d00662d3c0288d0916a200ec7af8b550dca0b7474686e11a022d6c6ea8b47017604747008d850aea1ce467384a30e1636fc6788d731a621bd461983e30b4a037c550869f1616086c78e8ae9166a33ac074855b0b3a05741fe88ff121e168c00b8373157a07245c68b11124a28e4034407d9dbe02447b883fd099623fc48785a30396005c1b98abd15ba12cc253857d01120d1c588853b0a6a071c04c8a0b14c62e1407c89a9075a249a01dc2dd168e02ec1dd8b5b055a16b4608803b062e01f2028c0511bae00cc5a78b5105ba2d4c47886dd1dba3a3406f8e011e3a36145d68d73067e214c4388abb19ce2a8407581a1006601445ad8b51169e2eb46b9833f10a603ac74680df1c0236144388abb19ce2a845a581ed0dca0b745a986dd1dba3c74256887b064230446258b571ee2131c2678ea1012630847798d2d076e27345bc8459014e2e4c2db89f90219029e5bc84590d5230e47c18f8510ba29d405341a196aa3d7c3778ae902120dec03586bf03423d7c36e80df1c0236145d68d73067e214c4388abb19ce2a841bd806b0d7e2d5437285cd1de627345bc8295042a10b40468699061a2d0c77d8ccd1d4227e20d0cb571ee6132c0e58add1de600344e68f831f0a2de4047846918720ae442e8215085a023415a89eb16863bec34e8c33033e33ac6df84ae833f2d4c478865682132d4c57480331ae60cfc4298b4b0e16361416f8b931a6210246f48deb01ca33fc675882b017609e42ff8b8b10ea179c1648b89155903ae6eb819e8127089461388c316020aa2028cb4f1d1a037c5a886e51d42203c019870b16a61b7476e8e011e3a36145d68d73067e214c0288b551ebe024c0198f1d16a63b7436e8b4f16a21b9474680df1d42203c5d680511ae60cfc429870b1c0236145aa85cd1ebe21c45d68d730dca36fc59a829319d6339c204872b030a01ac4fc86bf199a32945bc8295042a10b477980ea81273dcc77983b70d7e019e4388dbf166a0a4c6758ce7081230840c28d2d13f227346668b791df630e45a18461034101460198b5316b62d3c5a882dd095a14c443d8b571822134c5d683f7098e133c76e86dd0dc23a846b9833f10a62c2c033817b168e02ec74680df0dca203c77983b71ee23614438870b1c023c746df829319ce308469689cd16f211640848c4b12122c040198b4f16b621ec5ab870716160b7460884d31e3a2d1c55f8279055201444d482d301263d843d5896f116a27a2084cea11d1a3614438829319ce308469689cd16f2375468489631a022e4c69889f90dea33346198efb19e62d0c3eb889d08aa217434b810882f72c2c47888971396073c0bd4067969e2d6c43d8f7116ae0b7460884ad1d1a037c372880f1e3a07bc0f682410d8607ec20b823b14b217d41bd89f905463bcc03589cd199a121c5bc84591df60c5c18d8b4300ce227422d86d0834327ac084c215056a04220cfcdbf12c5029e15c8215172610b44fc80a683170dcc20b80b8812721ec049407d85ba2d6c29182ad07d212b443d85c918222d5c0d481a709a61c1c585847d136a15dc45182bd04760c8c3d5806700fa0caa01cc03910c505c60ed83bd0fa9039e35d87d516f2164c61c8efb0d32130407340d587b21aec06a416988a6361421a8168813f2d6c1fa809e82d31c2c66441658f8a0b22073c9eb0cf63e1c073841c81d73bec075808c82bb2d5c7b885cd0d5104f64e58b4b0d660bcc09e415993fe27d47af8f850d5105264ea87de823b2c7c700811c827b2d2c57683970a0904be0fb81f50486294a08ecb930d86102c024410d999a216477d8215168610b4008c89d002103a65a38a3b1a02380439e40d7918a0a3a066c06b194a1aa2062cb5b03da0fa44f8857d068e0d141088a80817f185c44b89cb11e22c2c4f7822b0e422a12006caa10019029e666808d1df6)) (q (ReplayFast.packedGroup 6 0xe404b8b5116a623c409f86dd0dca2d64019870b019a3b7439f8f1d1b0a03e41f48f5f1d1a02cc4478b471a022c6c58f85751ae62aec69883b915423bcc1db8ea1028502ce019809701f20fbc62d8b5916b62d4c377840500722d5c16788f10e4602cc5ab8b5316b62d6407c83e91d1a3d7c019809707de316c3778405007217347b88b4f16a223c409f86dd10ce1c8c3858ae9019a3b7439f8f1d1b0a28ec58d8d73023a0cfc2fe896110a631144388abb19d610241dc8ef3195a0502059cb470cbe272c0488ca309c617f42f080b3060105262728d1d137625e42388655154618bc0b78af9178608a410e8578828734bc0ae4141801a340401740f996ae2d4c478803300721c8c0a18b530dba2d5c7798edd169e2d4437280390e7e025c750880f076e2d6c478813f006636145d68d73067e214c4388abb0b9a3dc4391870b15d23c7451d80f9111e211c6808d311d1a0ee46108d2d139a08d43548ccd1ebe27e4017814119d503e65a986dd16ae3bcc76e8b4f16a21b9401c873f012e3a8440783b716b623c409f80331b0a2eb46b9833f10a621c455d87230e162ba478e83b302922d4c4788b4f16b22d4416e8b5b019a07b401c80eb1896304407c83f682933d7c0ae8e8d139a34b461083b91a6210246808ceb0122078a0a1cb47111e0244656803300721c8c5ab83b316a6025c5748e8d09c61b747798edd169e2d44372873f16b20b74750880f076e2d6c478813f1b0a2eb46b9833f10a621c455d85cd1ee2014c37788670e1603340f68f1d023a22c468588cf1716230419c893919d607241c384870812126444d83b9046e050c6108a251a5a273435481591ebe05fc20c87ce828326f42ff8a11033d04fe5ac82dd0dde219c019872316a62ba43d18889015a2c9409c85a3046e0fd4086c0530dde219c3918b5315d22eb40e581dd13062894086413996ae1c1c0a441238dde219c3918ae916b22224056809d023a101446087be823b0b2450b8ac681d317f427584e481bf2834162409796aa2d3c04b887b16a1025e01c80cd16b62d640f68b5507d2312c5a784ad01d62bec5a882dd0b92304411e84c7099e037c4478b4714162d744178097157a0a8c24340df96a61b745ac80cd00722d545a88ef31dba2d3c372873f00662d6c0f680eb07d2312c4788b57095a037c16e8c110b923a8440783b701d236144908d73067e214c4388abb1ee21c8c3858f611e3a03e45a38cff150a32b4698858b07723a3438c40f9899e131c11e80330e462bec50580f90262052c54287870df22d743bf85bb0132025c381857f140d03e60198723076608f4271811d139627bc2c385470c6a03e208ec23d169e0b742568afb16ba20bc04b8abd0546121a07cc69b0a9d03a65ac8b4f01d22d5c43d8b5081d300cc01c8723111203345ad8b5307d223c45a784ad01be2c941ac89d500ba05ec2718b0b07f22d1c5dc88cf04f20f542c740cd807203344338b5301d22ba45a586ef015a1c8c5ad8b4f16b203e41fa805319f623c45a882dd0396168c0ee8983144a08dc086c161142d03e65ad8b59007203345a980e916961b846ea80331b0a35cc19f885310e2037476e8b4f0e7e3c745ab809d077a2d4416e8ea1101e03e460086dd1d1a3084696806b02123d7c0ae8ef3139904265ab870716b222243d184ad07d2140c2b887de81f30274167886716a62ba437780ad1ae60cfc42987230e1622246c28049199234042048617150a33ac16488b10cf210144608b39058a037c6aa40eb878212fc13b40e996aa2d6c5a78b59095a0fa407483c516a103a65ad8b5516b20fa45a784ad006600e43918b4b11122d4c5ab80df06b2275402e8b2507f223c46848c551616053c04c8b510b9208f457b83d516e1037e577831c819b2d640668b4f16b600e45a587a316a600cc33280d702062d4206bcb4b11122d5c3838b0b16a20b745d6844507de1eac69f8424819b2d6c5aa83e9169e2eb45a8403980722d62062c52b01fd029e5aa85230c3e1b6c1f840918f0e3182034cc2719ee12540344051892a0142033cdd71b0a35cc0248d31071d018e091806880a301a416340399d1a2d3c06f803316b60144200840300c600e45a5806719fe2c7c6c28575157617ac299870b1ae634c46eb8049093e2a8470082df09460fd45ab83e916aa17347b88f5f1e3a2d443728ef301aa3a844fc4039969e2d443728b5b00a20fd45ab80330e0e018c1f48b550b9a3dc420084030bd63d7c1f78e8d01be380478e8d850e160274750880f007214cc6b9833f10a621c40338b4719fe34c42d38ce718422c2c5b5861d0d7a3bcc04880d480732d6c02883f516ae029c6ea8b4f1d1a037c5a886e500662d6c028840108060fd41f48b551d42203c3708b570b9a3dc42f58f5f1c023c746c280391ae60cfc42988710e72339c6108ef31a120354680811d13f1029e6848b4680cf0f742b940638066018c5ad80510802100c2f58b4b0a6636146b9833f0e161ae407583f507d22d547af8e8d1c0200cc5ab8d851ae60cfc38586b910e22aec5a78edd01be339c5a985cd1ee23c7436e88f102123bcc0064063969e2d443728b5b00a20fd45a983e916aa3dc420084031ebe3a3406f8f1d00c61b74750880f006617ac2998d73067e214c3858edd16a638046c28ef31912019a048c9f909520b046754063969e) (q (ReplayFast.packedGroup 6 0x4bc67d861d0afa279409e8490801b2d6c05981ed16ae00e45a7809700762d645a882dd00de0b3c02983bb0e46219c10d803d139602ec00683ef07d2009402e834706f2031404c8547145a18ac0c087bd0ec223bc15785ef155d01762698b5b08020fa41f7803b139600cc01c8723111e2a145a780970436219c167865f0bd22af41658807138a2c8c02e839b03aa18ac2f087350c3215a4164402596b62d6400683e91ebe0fbc019870b007a33fc58f8d850aea2d3c01c809700762d5c5a882dd00de0b3c05981ed017635cc69885a70cbe223c3918a8513963bcc37280530e7e3c7413280ad0b5e0ee4012803b006600e43918b5704ca272c465888f150a2d6c5a7809704360b3c32f82cb100e2c8c02e84bb125218ac2f08a150f12186445882c9058a233c36388bb12920a2442a828b0f5100962f48379018a02647468c170c522a847508b231842255431e894302aa0572006cb4f16b600e404b803b16ae2d445ac82dd00de0b3c05981ed007a02ec32f888f0e46272c10d886700a60eec2be89950a7a14dc062800d063a0ec433484b3094e277411b8a2503ba1d844948c070ce203da006c03b006600e43918b57111e2a1413285af169e2d645ad8b51012e0b74037803d016607b44ca800d13961c8c5ab888f150a0b7432f82cb100e009402e83b10c561784132861911620b244628bae801b0b3c05d8cff0cbe272c01a8dd7009236146b98d310e162c7c2ba85a7077215f429b853d1de6086c43385cd00a63dc41dd873f1e3a028c7af80cd034e08f411b8abd08fa0004150829f057a36fc5d885450f5619bc37a852102ee0b142df86291d1a09c45538c07013208b410f8a6d18fa003431784211dbd033601d803300721c8c5ab888f150a09942d78d85007a33fc5a78b5b012e2d445ac82dd00de0b3c05981ed017635cc698870b163e15d42d389cb132a00d41dc857d0a6e14f4779821b0b9a1b947b8873f1e3a17242a484b3094e341c75088db1d1a308406a863d13f2057401789cd19d634b454e8edf164627ba062c2cd06f202643148b231b3d02ee0298b590776097c0208bad073202ec02082dd100e0c6c03840bb8bd202241bc80c508fd00f65ad8b4f012e2d6410d803910ce1c8c05981ed16ae00ec5a882dd00de0b3c02983bb0bae2c6c02b85e90afa151c29e8537007a134c18e83b10cd21b5425984a7046e289400082a1068a0af4505866f119203da01ec0331b0a025c5ac80b3169e2d4402b8dbf080e2d6c58d8d73067e214c149803900762d5c16e806f03da175c2f4857d0a8e00d46eb896300a61c8c4478a8504f202ec16e8de9044a33d41168201007a047c58283cb0c9102ee6008e8d13963bcc0518f5f0dca1cfc78e82650b5e3a844078c210c7a05744e68d2d09b23b7a01acb5711961c8c4478a8510ce1e8c12b86b70c3a0fe40568035102620644678a91163a0c1c5b340b3807634245ab406f80de342201dcb4f012e00e45a3803b16a201565ad83fd01760eec5ac805507ea0b74265818b0e460f142d186d51b1215f425984a710ce086c11b8089144a14ec29a8a0b01fd01565ad8b5907ea2d541568523095a2fbc05983f7092e01541a38c5e816706a40d3824306fd01565ad8b5907ea0b9c1708abd06e6125c217857c80772d445a380bb169e025c1dd803916b62d6416e803b03da175c39188670436015c2f4857d0a7a14dc02a84d3063a19a436a84b3094e2894150834514160a744bc8311062901560198d01163e2d1c5ac8b5b00762c6c3858d851ae634c42ba85a7012e2d3c5a880571b7e0dd424f80390e7e0b740378e8d154207b42eb85e90afa028c7af8b570b9a3bcc13c86e51ee202ec78e80ad1d42375c61086f501aa27e468080490e1635cc5a38a3b1b0a00bc5368ceb1bd219f41008055045902b63918b570f46222404e813880af015c40340a396b62d641f483f713e20d1455e406f96b22d6c5aa83e900dd00ee5a78b5116b20b745ad86e51ee22d5c0198d851a0215d458f8b471476025c01c873f1e3a2d2c6ea873919f61eec62a87a311121c1c58586151de600ec2e6810901ae3a847af8d730092203c385872310ce086c08e8d311d1a127c09c814b1852233c5b58c210b5e17ec46280a30cd22a744fc8ceb06a500ee5a58b5900762d5204bcb53012e2ba45ad8b59019a07b401c8b4f0e46219c3778b5105ba014c47880b309a60e6409183f50a7e072c2d181dd0736260c512823709c603d408682af117a0b442fe80ad0291048e0198b5b16a22d3c05984d3073235cc5ac82dd15563d7c5a986e50072025c377873f16ae048c7468ea1101e04fc202833f10a636144388abb16ae0b3c5a988f10dba1c2c76e8f1d1de60edc0ae89cd1a5a30841dc8d310812340467582f5195a19e463482c5142e223c4bb413f80662d6c5a88b4f0166134c1cc8d73067e214c6c2887100722d4c5ac809705ba2aac5ab812315763a342e68f711ebe23c436e86ef0e461c2c5748edd0e7e3c7418e8669039207740cf88c119d6285c779840911ee32b41dc8140820733ac01740f98e46223c54282cf1162285c2948301097502ce5a988f100722d440298b4f16b20b7404b86ef10ce1c8c5748b5b019a07b409f80b307ea14fc08181cb0b4607741cd8983144a08dc27180f5021a0abc45e82d10bfa0522059cb4f16b6) (ReplayFast.packedGroup 6 0x2d44175828316a600bc03e8b0b00661c1c0648b550dde2d3c26a805704d61f4c0d381f50e5a0ec42a4824f015a1eac2368993049a233c02d816d04fa1c8408e403596b600bc03e800d16b22d441758033168e342452c84f5006a24840448b90806b00345ad8b59006601f45a38d09005e00d41f4848b017e2d4a01ac03300fa2d1c0178097001a03245ad803300fa2d1c52c8b590102093c5aa86ef1a122d4427a809b005e187444b8b0b0e0e0bac1d58341016a0e844e5803504560f242a985910422083c4eb88dd0106131c1f78a27101a2dac1658383195e1b9a04bc0bf16a502265aa80ad088a2d3a040cb55005e00cc5a3889700fa1c9c3d28a85168e225c58589cb04561974179860a80fb00bc03e86fb102a00345ac8b5105d62d5c26580d316b60fd448784e7012e0d7c5a3826b169d01f60068b5916a20bac5ab84cb01a601f45ad890f04d62d3a03ecb5116ae01f443d8b4e80fb2d5c5a8800d01022d540178b47112e00345ac8b5105d62d5c26580d30e4e065c0d486ef16b623fc1fa84b900fa2ba45ad84e7168e18744e588f115c6138c0b5895509da18fc0b2407d96ae2d545a9807d169d020638e8b5a80fb00345a88b5901920bac26580d303522d6c2738a35079a0f241fa88ff0972065c3778727005e0ff404986f1082e2af44ec852d015e02246d5807d13ae0f0c07e8749010226a204bcb5b03da0ffa021cb5905c60fda017cb4f01aa025c019802f16b62d44490800d16b22d2c0f6825f0192065c12c827d16362d1c21c83ef008629ec5aa8b5315d21c8c56a8a8511e205ca021c0bb168d00be5a7802f16a600345ac8b5105d600cc04b872301aa2d2c5ad81ed0086140c1f483f711e206a40d3826b09ce2d1c55b80a2808700341d7802f16a62d2c5ad8b5916a2026c175809710ce1c8c06a81ed01922d543778ae900862d1c55f827909aa015c1a5834904d617a455e85d30a9204b4565825d144a142c26382af12f20cc4417847102b6089c04f40a3911e2a141328602813f059c10e4043801a0bac01980871396010a043cb5510ce1c8c0a680f680870bd4391888f150a2d5457486ef05d6138c021890106960d244f784fd157a184c164840504962904318404391e232b44f782c90a8e10143e6402f969e00cc5ac800d012e2d6c5a581ed01aa2d441758ca101920eac4c38b47068228d41ea80d10066025c00683ab16b22d441758b5b130e2d1c4478b4b19422d54433872301aa00bc16986590f06099464d84b90cd20ed40218401101a021c2ef402f96a21b940068b591de600cc04b8b5b169607b47508d851ae60cfc38586b9089a0eac175898719fe34c41dc8e8d184212d421e88db1dbe34b41118dd7009203245a3865f01aa232c391888f150a0d0451a83d519422d542e682cf1ebe13d47b885af139a10dc42c8215085a023434c8c391aba3bec66689f9013e0fbc07a80eb0a5a06042a380c516f60b2c5918b5516b21c2c67f80491b0a35cc6988b47111e1c8c54280f501d606042a382cf10ce028c6c28d7319fe34c40248b47150a2d543858b591522075407f83ef01d62b7c57281810d8a151c01786c719d614e408e40ff83aa134c3778b59132a151425081c911de28f437b40a382fe1b1c468860d05dd027e5ac80c905d60d0451a83c90756026c0f68dbf0dea29b411280a3013d0346391888f150a2d54377886711e232b407b89ef01a20b2207bc1510cb2099407c83ef0cd1021e0438abc81eb33fc5a38a6311621af448c810281d723bc479805303fa29b206bc723111e140206acb4b16b62d5c5ac81ed001a2d4427a40cd8eb6259c31940979de638045a5800d16b203242998d73067e00cc6c2870b0d7214bc2268ce716b6025c2068cff00ce1ff40668edd16a61b741db81ed16a213d47b88b5705d62d3c74686e501660dec5aa8f5f139a173421b8859042a10b404686991872357477d8ccd1d4227e2066cb4b001a2d640648b5b012e16440f68b5101360bac1a08a35079202d44eb84c70936129c5a740b587522d6a051cb5b068207b43248d030c0d013e5ad8b5901360bac0f680c903e20fa4027851f01460e945b240a3894a2d6204bcef316b600345ac81a9034e139c0198b4b03da2d4427a8f7116ae38046c280c90a6635cc19f870b0d721134673852f169e3a3437284d501462a8467f8b551ebe019c2e684a3016a38040198d85169600345ac80c90a6635cc19f870b0d7211346738e8d16a22d6c0d481a709ce2d3c26a8cff00ce128c0f684f516ae028c5aa85cd1a620bac1d783a107923d7c2978aa10dca3bcc7b8809b1212375c04b88f300a636fc37a8c3307c633cc2d286430d761c4435340b596a63b7436e8d2d0b0a273421b8859042a10b404686991872357477d8ccd1d4227e2012cb5311e22ba43778875004902ce1028b5881472d640d381a9075e0bac06481ed07d2026c0758c1109ce242426383a1009e15b204fcb590942146426389d717d22d9204bc4890a32181a049cb59094e1314250406f824e04940828a0b052210aa02ecb57063e02d40b78be280ab0eec117822519ea33dc5938a0b064e0f82029cc2711862b4c67b403d92ca1ea201dca870f121d3201cc4cf098e08bc049402596a626f43298c78801b00e401d888f0cbe025c5ad8b4f16b2003404f83f516961e8c5a880550996))))) (q (q (q (ReplayFast.packedGroup 6 0x144c0db85470eba1d544488a16803f00345a6804f03de37fc0238d851ae60cfc38586b910e2149c6738e8d16a2004c0638723097a340403384a31a62012c5a7873f1542375c16e86e50776160407d80e31b7e3c745aa8f5f06da1bd4750801f0b9a2a9c4fc8cf707b230cc2f68cf30d7e164c2ce8b79052a085420e808d0d320c342608ef31df5015e0068b4d008e004c0258867009e07bc3d787ad1bfe36146b9833f0e161ae4438852719ce3a340638723097a340403384a3169e1cfc55086670ca220fc57c810108860f8c2d285ed00ae03ec0718b550a5a231445e85b1049623344c5805280af3dc45a88e8d169e33cc2c989f109aa3d7c78e807c80a724ec08e404f80263a340068b4d169e1cfc6ff80471b0a35cc19f870b0d7221c42938ce715422d440638723097a340403384a300b2110c1f185a50bda012c5ad821b13e213547af8f1d0d7e016c6798f710b2600d2026cb4f07762d5425680a68097004c5ab804b16ae2d6c1fa800d169a219c0278b5b169e086c0068b4d10ce1c8c5a88013018e2d5c1fa853f09961a4416e83bb009a2fd45d889f11ac2327c500889503d2024c28e852106c20dc41b68b550c76289451988b7016e2dcc037836312f209f403d8470809b004c5a88b57001a2d344338723018e2d6c1fa853f169e1a4416e83bb097a01345a88b5716b62d3c10d800d169a219c39183f50a7e132c34882dd002627c46b08bb1140207a45aa88fd093a18ec1b0836d0b8e36240de836302f20e6c4c18bbf00b9013622e8c8d04fa038c03f836d003e2a9c1638095009a2e9a027cb47146e2802026c077016d012e4558b5b07ea2d3c5d8889506da137c568401380262d62014c273003334b4666869f0b3a1a1a009c00d169a011c0638b4f16a60eec5a882dd00ae2d6c10d88670e461b9476f873f1d1a36146ff89f116aa3d7c2e682cf0052010400c8ad104d201c415782a1009e0fbc20183f51ee201345a38cff111e28dc0888a8503de0f5c19d80b519ce3a845508c211a5a01ac029800d169a219c5a38a370f5e1c8c25e865f066a0eec4d182c300960f3418b85d1143a0bec0a2801280a73c7435f8859042a10b4046869918722de477989cc809f00345a6804716aa0b3c3918b5b08ca15142858bd5167a1d0416685d709f62d1c447865f13962a143bd85bf1646231452588d102bd00a60068b4d00ae011c5a78b5316a227c45aa80c716b61cfc7468d851bfe35cc19f885310e2149c6738aa100520fd47b88083001a2d345a78b5307762d4416e805716b600a41fa8f711d1a1cfc6ff80471b0a35cc19f885310e2149c6738aa113e22d542e68f5f018e375c39186e51dbe13542eb8f1d0bd200dc05c80210912014c18283371b7e02244b1888f17262a141bd833b00d63a8435f89f9009d02260068dff169a011c6c28d73067e214c438852719ce2d4c4f88f5f018e34047798080810733fc041800d169a219c5a38a370f5e1c8c25e840308020fbc1678b4f05ba0eec4d1899f01860b0c044800d169a219c5a38a370f5e07bc39184bd163a232c4e5865f059e2d3c10d83bb018a15ec2a380990a4a18a42b385870472012c13a81b9142e0abc122875111de17ba044c5e9059600dc02582af162e0c2424483190dbd020e78e8ef3001a2d340238dff16aa17347af8dbf010101f635f803480533a340068b4d169e1cfc6ff80471b0a35cc19f885310e2149c6738aa100ae2d4c1dd8b5105ba27c45aa85cd1ebe031c6eb8b5b0436219c391870b1dbe2ec46df805b1ee201f4014800d169a011c5a88057169e2d4c1dd82dd16b6086c4f88bb100b63dc46b9833f10a6031c6df8e8d0e7e37fc6c288710a4e339c5508b550b9a3d7c43387230dca3b7c26a8f1d1de60204680888f150a020c1db86bf10b20854216808d0d3230e45bc89cd1a5a3a846104029968e33fc4478a3700ce34c454287af09da0dec37a80831de616144e68081086e3c7442c89a3133e0854216808d0d3230e46ae8efb0d3a00a461985d10a96231436340839e0e0d6c23340819ae636140338d3100f33b7c1bd8dd716a61b6435f8859042a10b4046869900f230e203ec00d169a011c5a88057169e2d4c5ad821b13e2016c7b88e8d0e7e37fc6c28d73067e214c438852719ce2a8406388670dca3b7c2f28b471a0213540338dff10e2149c673837b1e3a35cc5a688670bca34046988f5f018e3bcc36c86bf006a333475089f880b72d542a288670e46005c0e58a01078e2f440ee405796ae2d6c1fa853f16a62d445a7869105ba0eec0068b4d0e4622ac5d889f1112a358c0f4845f0a5a14845aa80370dde072c010886704a212740ee8543033628dc3c5867304fa2d1c031800f085602dc02e834f16e5013e42c8ccd042a167422740359de63d7c5aa859d1df62de4019c18718723e0c2308446805f2d4c271899109ca0e1c2fe8a9e801b00cc03e800d16b22d44175802f013a2d545ad804f001a2d645a88035168e2d6c0d481a704d62d3a027c0b3169d00d6019802f00fa02745aa8783102a1c1c0068b5916a2032444b8d0904ae187435b8b5b03f21e9c1f48909009e04b41da822b0e4100ce0068b5116b600d40198b4f16b20bac52b80db087100ce5a8800d006a2d6c5ac82eb0066015c0598b4e80af2d445ad8035001a2d640d481a704d62d3a019c00d16b2) (ReplayFast.packedGroup 6 0xa94008404b8d7e2de4019c859004730e4008c215002100160028b58803b008c05c401396f230e4008c699011a10b2002cb4f16a20b740198013001a2d3402388f1003a12b40028b4716b60fa45a6865f111e1c8c4338413150a13b42508cad009e212a002c051003a004c4788b4f16a20b74019800d169a011c4338b5b07d2001432f89cb0826012a002ce8d001a2d345a7873f1bfe011c6c28d010aea2c7c2938ce715422d44009886716b6135478e801d07d2031c6eb870b00a228ec25688f10dba0b740028edd1ac22aac5d884c7099e00e428d851f1b7e282c4b18b9306f601ac008843519d617fc32889bd0562006c47580e1105d01465a7801d095a004c4788b5105ba00cc0068b4d008e1c8c4338b5b07d20144447865f1396104c54284ed094232b402789ee80a32d3c5a8800d169a011c00984d51e3a3a3439f8dff1b0a35cc19f870b0d7221c42938ce71542031c6eb86dd000a3b746808d3100ce0dec0358010809f134c0a882ee802300745ad8b4f00261b745a882dd0066001476e8e8d001a37fc55580391b7e1bd461983e30b1232945bc845900223d840248b431de63bea008cb4f10f63dc42e68859042a33cc21687d916860042026c00d168e2d3402384bd05ea197c1678b4f075e268c18285b10e1a238c19c8a1d0d4a058c685401f9d42203a00ec033002600345a68b5516b62ba44788b4f16a20b7437280050e7e3a3402388670dde007c5a3865f1396104c00e8041096e012c1f7840501f217f439b401d969a1c8c5a3888f150a12f45aa8ae911e23b74043802f1e3a0072025c723111e2a1423284ed076627ba00fcb4f16a200cc009800d169a2d545ad84d51e3a1bbc02380c70b9a2ba47af88f10dba0b7437280051dba1cfc7468d851bfe3bcc00e8041096e20e45ea8f71003e0fbc20285e90c6e0cf4319896101f23a84680880f02220edc1eb86bf19ce216461082151a5a2734227401f801a2d345aa8b5b169e0b745ea8f711de6011c39185cd1ebe23c4232804b1a02223c4e5801f012209942a389ee80972d3c00680c70dba1b9476e8b4d0e7e3a340238d851bfe2c7c2268ce715420edc35f8859042a10b4046869918722de44e68d2d1d42308200ecef316aa1bbc0638b4d16b617347af88f10dba36146ff8d73067e214c2268ce715420edc35f801d07de0fd42028f7110b20854216808d0d3230e45bc89cd06f6019c6808cad01f100766ff8d851ae60cfc429844d19ce3bcc5a686dd003a2de44e68d2d1d42308200ecb550dde17347af8295042a016c2168f71003900de6808dff00ce00da024c30d061e0854216808d0d320ad47c1843313d500ce5ac8b57001a2d6c1fa853f00922d5c5a88b4f10f62d3c5a882dd16ae2d6c1fa84cb006612dc2504049803e2d1a019c01316aa2ba45ab8b5b07ea2d442658b4f05ba00140068b4d0e46219c37780331642128464f8a0113ba077452288fd032a051c460838680672d3c5a88b5b09aa3c747af800d169a011c6c28d73067e1c2c35c88710a4e2d5c1fa853f003e34046988013018e375c024849f1d1a37fc03384a30e7e2a8437286dd000a3b741bd86110d7e2d547b980371de600ca01bcea113f100ce4e68b7900663bec1de8ccc803f2d34433865f0826358a002cb59169e2d44009800d169a011c16e804b000a069456882af06da007c5a3803703de144c2a388f1195a2d545748b4d01ae15045d84037803e00345a68b470cbe223c45b401f96a22d3c16e800500262b441b682a110722d6c2eb88a716f500160258b4f16a20b74009800d169a011c4338b5b006e2d3c0068b4d008e004c025886716b6086c39185d7003e27c45aa8ae9000a2104478804d07de10142f482cb183622f42d888cd1312014a026c01316a200345a68047009600140f786dd16b62d3c10d89f1009a0fd402d404d9ee22d542e684d51e3a3d7c746873f1bfe36146b9833f0e161ae4438852719ce2a840638dd705ba1b941dd8bb1016236542908ef304e22a9c6df805512c62e4c251863d0d7e216410a842d011a1a6461c8b79139a0f6475089f8806f2d1c51b81ef13e200d64e580d0800b004c0068b4d0096219c00f89f116aa2ba45908bf516b6175c5a7821b16a20b741dd88b7093a220400283ef0802100c2f480b7006e02e42448303060a0abc19c81911466256c4db89c702522dca002c00d169a004c025886713e22d545748b4f16b6086c24e872316a20b741dd8bb106c20db4241863b11fa24c41b181c9000a121c2f782d306722abc3c38d0a800b11c447e8377142e1e2c0028050803f00345a6804700262d6c2eb8b4f04363a3439f8dff1b0a35cc19f870b0d7221c42938ce715422d440638dd70e460b741dd84bd1a02019c69884a3003e0fac1fa84050bd213547af8f71006e3c7401082b91b7e1bd461983e30b4a33cc2f685930d7e00d200fc00d169a219c5ad85d70e462d3c5a882dd009e07bc02b845d003e01345a8800d169a011c025804f03de007c7b8872316b602c46ff8d851ae60cfc38586b910e2149c6738e8d018e12f46808067094634c45a7873f1542375c2e68b5b001a1c2c5a782dd0dca0eec0098e8d1bfe27c426a8bb11b2a3d7c78e852106c23bcc1388aa71b7e3c1c31e80550dea3a8435f8c3313f221642d280e6809b2d5402684ad0226148c1688c2d0836)) (q (ReplayFast.packedGroup 6 0x2aac5ab8f7109a600e454282650b5e008476e83b716a623e476e85af1de637fc656858b1b7e258c5c9837b139a10dc42c8215085a023434c8c3900ae333475089f880432d541f48b4f095a172c010401d800a2d3c5a88b47001a2d340238dff1a02019c5ac800f003a2d541f484ad1ec23bcc746873f1b0a35cc19f870b0d7211346738aa116960b7437280b3155600845a98edd0dba0dec1db89cd086e00cc5a78b51168e2d5443d8b57000a2d6425683e9003a0b74059802116a61b7476e8f7115563d843728e8d00da00d40028b4f16a20e541ce800d169a011c2698f6116aa1c8c3728e8d026200bc22d8859042a10b404686991872015c6668ea113f100d633a8859042a10b404686991872015c6668ea113f100ce78e8b7900922d0c77d8037199900be0a58131168e04845d3811704fa082a010c41b00ea11f2007cb4b001e00840178b5907d22d3c25686ef001a2d34433872316a20b7400283bb121a0d145e382ad0b96044c2f788a708fa28942f289cb155e00ec54489ff16421e1c3c2887b016615f43348b5700ea151c214810b040d00be5a98ae9000a23e40068b4d008e223c5ac83e9169e12b437788670e462d4416e887b15562d5c2698a8504ca138c06685fd01ae0474685854711820ce42d08487137e022c20c8aa9114900860068dff169a011c6c28d73067e1c2c35c844d19ce3a346808067094600145a78b51121a2d6400784ad08ae2d2c779873f15420b74372887b01662aac5ab8f7109a6013c01086dd0c7a00bc574800d169a2d5c0278005121a0fa45a784ad0dde219c39182dd06a20d541ab83450b96307c08985ef114e01d45128c9b155e00ec4ca84291386284c4ff87870f0a081c49d82e509d500be76e805b06f6110c4e683e30b123bec02b845910b20854216808d0d32227415d8cf30fad00860068b4d008e36146b98d311bfe019c5a78b59001e12b422b86ef1de63a3439f833f0e161ae42268ce71542219c3918b5105ba1b940028b531dbe0d041dd82ad02260dec36c8f1d0bde28945578ea115121e1c032801193f227346668b791df60042007c00d169a011c007888f1ebe2d2c7798e8d169e1cfc6ff8d851ae60cfc38586b9089a339c55088670e462d645a882dd000a008447c86dd15d200cc76e83b7006a17340438a8509c600bc1678ae90dde2d6416e83f5002e23fc0e580a511de11b451880a107e500be7b8802f001a2d340238723111e2a142718ae910ce17944e5804f195a161c58e89ef023a1a6c57a88c1097615744db8386805f33fc033837b139a10dc42c8215085a023434c8c3916f23c7401785e4806b00345a68b4f008e00840028b5916a20b745a5800f006623e437788670e462d5c1fa88ff03960e6c4c18a25006a2d34391886713ba2ba444785e5146e272c59087ad00a6230445e82c907e6054c0c4403589c62d2c5ab853f07ea001447c800d169a219c5a785e5146e2c840f7805300fe0abc46082c905a217f42388d1d12f100ce5a68867146e07bc01a890316ad00860068b4d008e003c4478f5f16963bcc7468b4f0e7e37fc6c28d73067e1c2c35c844d19ce2a84433872316b22d4416e86e5000a2d4c76f834107763c7451b81ef12062d5c7b885cd150a0d341db86bf10b20854216808d0d3230e45bc89cd1a5a3a84610400f801a37fc5a680471b0a35cc19f870b0d7211346738e8d1a02019c2518005169e2d444868f5f1de61cfc55086e500b21b74574863d00423a340068b4d169e1cfc6ff80471b0a35cc19f870b0d7211346738aa11de62d443728d0100ce128c7af80590dba18f45748005168e2d2c37788670e462d6416e834106a20d541a28f1d154e1afc00785cd00662d6416e83f5002e23fc0e58903171a30d44c181ef03a500ce7b88859042a10b4046869918722de44e6803707b1008676e837b139a10dc01085cd0066013c57486ef10ce1c8c5ac82dd07ea005c47f81cb171a0e6c4c181dd050a298452f878501d100ce7b88859042a10b404686991872015c6668ea113f1008676e8b4f16a22d1c377800d169a219c023872316b23a346c28b571ee60fd40e5819f13060774221878b07c616240318057198200ca007cb4f05ba2d5c1fa853f0396240c51281ef114e00845198195001e023c02e4059801a37fc5a680471b0a35cc19f870b0d7211346738e8d1a02019c2518b4f16a21cfc55086e5000a2d4c76f83411e3a01bc2e6807700de17340028b5306823c74746800d169a2d3c39f8dff008e36146b9833f0e161ae42268ce715423bcc6808d311dbe1b6435f806706f60eec5a38b4b0dde219c3918dd716b22d4416e83f50396260c0ee8a2501b21e2c0108dbf139a01a437a8b7918660a541f1858900b101de7b880191d4227e2037c00516a60d0478e8d01168e1bbc7798e8d001a2d345a7873f1bfe011c6c28d73067e1c2c35c844d19ce2a84433872316a22d645ab8f7307ea072c4c181dd0f1636fc0318cc10101016e377800d169a219c3918b5315d217fc33e80cd09c60e6c64d86771421016677d8215168603bc216404396b20fa4482804280af35747798efa80232d0c0084055886e3bec011c8591aba008a029c6ef15d2219c39184b9095a27741cd898303ba138c1c3875b0bfa051a002c00d000a031c5a5405196b2100c302404f96421c3a008c459113a) (ReplayFast.packedGroup 6 0x2a744f08017118a306c52585f3010a1d744ef8adf007a02f42ae828b167500460018dff19d20e046b981ab1076149c67380c70a5e2d145a78b5905ba2d6c5a68b4b008e3a345508723021e02ac16785cd043621d43298dd716422c745fa86e511fe3dc40248dbf0066053c2a5806303de0044200840307d2016c7af8f1d00ca3b7c57489bd0c9e23c406f804500bd00467468ce91ae606ac4b18b9309462d3c5ac82dd0dca0fb42578c331de618f45a78b5905ba3a342518b5b11fe3dc405580470b9a1b9477980571ebe32844f88f1d00963b7c00840339b7e01245ad8b4f16b20b7447f8f711bfe33a41c08d73035620ec2938ce7018e14bc5a28b4b008e3a345508b4d01560b3c2e6821b10ea1c8c3298dd70dca22c4034840108060fa42478f5f00b63c7402f8edf00b207bc0f989b3065e3614257803505d200ca02ccb4f16b6016c78e8b59169a1c8c05582dd018e2d2c0238dd719d235cc0d58dbf12c637fc1c0883b0a4e339c746810f0b9a01642a3806d065e07140c9406d895e24cc02e405996b62d3c5ac821b168a21d45a687230ca602ac16e80c71696011c4588dd719d235cc0d58dbf12c63dc46ff83811076149c673852f1d1a2a8416785cd0dca010457582d301ca1e0c15f88d11726202c7508b81058a128c06f8c1b149627e423882cd1dbe2bc413e80cf00b101a65ad8b4f16b2086c5a28875169a1c8c32980ab11620b7447f84a100aa134c09981ef0e0a01041648073149a1d5457a888106ca1d4405e8a8707f60a642778b0512ca0ce43d482d5141e19b438a406599d206ac4b18b930946006475089f880c72d142fc8b4d10ea01cc47e82fd11022b7c0da80bd09ed017e327852901bd01767b88ce91ae606ac1c0852f15420dec03586bf10b20854216808d0d3230e45bc8ef31399016e1a0839e80b33c7400c40579de63a341f183d90d76007477d8cf30ab501565a78b5905ba12844ca8133008101265ad8b4f16b20b7447f8f711bfe33a41c08d73035620ec2938ce7018e14bc5a28b4b008e3a345508b4d0e46043c05582cf043621d46eb83ef13c2308c1f684a11b0a134c20483431b7e12bc02981ef136601cc51982e91dbe0124251837b07c61a7c5a78b5905ba2d6c0238ef3009901262a18a9d07f623145918b050be60ce44ef818f007b2d3439181dd0f1222045a288750ca602ac02486ad182e00f414c4053968a2d3c5ac82dd16b6031c5a580471d1a37fc67483811ae606ac41d852719ce128c0558c2313c20fbc7b8852f15422d34391810f059e086c37289951de618f40268a9d009223145918286809b02ac2e68b4f0dca2d144ff89fb1ebe0214462864f1d423b7c4fc85170d76333402a404b9b2a00ea024cb4510ea2d3439186530156077454e86ad1496233c3aa87b6808f2d645a78b5507d212b405982ad0a46107c03a85da8083206c055403b968a21d45ac856506a217ba01ccb45029a196a01bc44d19ce2d3c5ac82dd19d22d140d98e8d05e20dec360856a806b35cc19f8853169a1c8c3858d851bfe019c16f8d0101521022019c6951a5a0f8c34e869f0b3a012a007c91f0332003a017c7571699008e6ff8c3308822072008cea1002100863ec801d886e008a009c3d909ba1692007c0f1183d0036267805e800b2d6c00680c7001a2d3443380470e462d440078013034a2d4c36e800511f23b745ac83e91de600744478b4f096e01046eb8b4b05ba1b9439f8e8d1b0a37fc4e5819b094207bc48b804309a600e45ab8f711e3a0ecc0488cad13de138c5998547092636fc31984070bfe03746758ce708a62a844b183b717263a840084013801a37fc5a680471b0a004c5aa8b4f16a2003c48b8b570b9a00345a68047059e3dc45ac82dd00a23d7c779801d111e1b94002873f1d1a36146ff883904d6243423e8f1d16a63b7465686dd15d23a8440783b70d7e216410a842d011a1a6461c8b79139a34b46108ce7089a114c675867918d22e2c1c883f2802733fc58f844d19ce3a345a7873f16a21b94007891716aa007c3918b57003a223c54285cd1ee23d7c7798b59096e010416e8005121a004c65686dd1d42308431e80211dba34b44e6843710b20854216808d0d3230e45bc8f1d06960d2402684d305f500861aa8ad080272d3c48b8f711de601045ac82dd0dca3a345a98edf06820eec06c8f1d076e3a8435f8c2110b234b410a89cd002500765a7801d16aa2d445a58b5905ba2aac01c800f168e20e4002805108fa2d4c36e8e8d001a2d3439f8dff008e36146808b1f089a339c5508edd1de60edc1358f1d1ec21afc6eb86e51d42308469689cd16f201245a18efb199a27e45c98dbf12c500765ac800f16a22d1c41c8005169e0b74028847d16a61b74746800d169a1cfc6ff80471b0a340458f844d19ce2a8476e8ef3076e09ac78e89171ee22d5c6eb8b4b0dca173400e8f5f155600e47508011172636fc4b1401d801a2d340238b4f16a22d1c5ac800f1072001416e805108fa2d4c48b8b571bfe36146808b1f089a339c74686e51dba3bcc36e826b1e3a3dc42e6873f15420edc35f8859042a10b4046869918722de44e68d2d1d423082008c37b0021003e0068b4d008e0074447800f1ec22d547798e8d169e1cfc6ff8d851ae60cfc38586b9089a339c55087231bae2d2c5ac8b5105ba1b94002887b0166))) (q (q (ReplayFast.packedGroup 6 0x273200bc00700222d3c14d8003169a2c8458e8bf5002e2d1a01fcb59168a000c5a6886916a617fc5a7804303e2074442080ec807b2d4c4788b45137a17fc5a78b59096e06bc2af4035800e00565a98ae9168a00445a78b5b00062d3443489170bfe2d6425b82dd01562fd44de88f104da311458e8b210d1636a44398a1f0b8609d44af86fd00361e3419c8c87103e08c454886ff13fa0b5a003c03500062fd45a2800b000e17fc43489bd10e600445a78b5b122e2d6425b80ab007a00445a78b5b0016001c0558bf5168a17fc43489bd10e6041c5ac82dd00e20ce468586ed001e2ba42b284b7004e0054327874500c211b41f7879a807b2d2c67d8b0b1aca2ed4020403580062d3200ec8bd1199002e5fa8b4510d200445a78b5b16b20b745aa804709e5001e0018edf000e00445a7829b111e002c3918a850155002e3918b5916b600445a7829b015634246ff8edf17ea2d144348ce91b0a04ac22982dd096e0e0433f8dd7157614bc6738e8d007e2a8419d822d1d1a2d3c14d8b59001e3d7c05585cd122e3dc467484530dca3bcc6df83b712c62e4c1bd89cd003a3bec6668ea113f1001e680800719d200445a78b5b05363614095879508a62d1412484350b4e002c6ff8ce7087a02ac2e68035122e3dc43728b59018e0d0c5a58e8d00761ff400784a31e3a3d7c00c8ea113f1001e3918d01006a00f437680ab00222d3c5ad829b0dfa0b4c0a88b59168a35945a5800f1ebe37fc6748d850256114c55d8ce7070214bc2e68b21163a245c7b882dd00a212dc3728783002a11244138e8d0076007c78e8007015633a45a28a911d421714610843500320d0c4fc400798b60ecc1f7827d100a12640068199036606b40d8847d00e22ec41998317062611c428e8521000e0cb201ecb451aca340401a8b5b00223a3401d8f1d00222d3c5ad829b19d2114c1c08dff0a5e245c3728d85003e2d645a5800f1ebe04ac55d8ce7015617347b8803d0946006475089f8807b36fc380403b969e2d6416e805106820e9c02d840105b2201201ac03500062d3201acb5916b600445a780ab168e342400782dd008e0b3c5a2821b0e4626cc01a8edf0c42193c23683f2806b000c5a786e519d200445ad829b1b0a04ac08d84530e16169c0058b5905ba02ac5a38d09008e3a34404888f1d42203c5a28645145612dc01f822d06763d7c2e6813b19fe245c7b88dff0686339c1bd89f900d633346df859d0046343400e400f87d2003a018c72316a62d1443a8b5901562d3c25c84ad13ba0e6c3a58b550b660b241678ae9091a2e2a012cb4510ea2d640558b4f097212b44ee8b551b4a12aa008cce9070235cc0d5883b168a21d45ad8b4f16b20b740558003169a37fc5fa8b1d164200445a98edd0dba17fc06389bd11e21594136892b1d1a375c55d852f0f260fec2e78d8519ce1c2c391840915420b7c1bd806b00622d1443a8b59169e12e4256839b004a2d52018c0310e462d4c478864f168a26f42ff88750dde19e457485e318361fac242861b096100c65aa8f6115560bc426384cf004200ac357801680572d645aa83e916a62d3c6748b45168e34043048d15166e263c3608135026e0b1c4ae8c430f3a2eda010cb4f16b62d6416e88ff1ee23a345a986dd1dba1a74015801d1de63bea00bcb4510ea2d4c13688f10c9e26f42ff8b4d015628dc41086b5183608c42088a9105dd00465ad8b4f16b2086c0018b4d16422c745fa8b4505ba031c3918b4b008e005c0018dff19d20e046b981ab1076149c67380c70a5e2d145a78b5905ba2d6c5a68b4b008e3a3455080ab059e173410d88750e46194c6eb8b21163a2fd437280110b4602cc7b88f5f1b7e008425c8a9d164600c40a780630a96306c00088d108da3b7c0328f1d13360d0402d89db080613b2010cdbf169e2d6416e8b5b01663d7c2d18f711bfe33a41c08d73035620ec2938ce7018e14bc5a28b4b008e3a345508b4d01560b3c2e6821b10ea1c8c3298dd70dca126c024849909a210042018d85095e016c78e8021029e152c0328edf15d226f432788f101be22f410640219d1a375c6748d73035636fc4b1893308123d7c7b883810a5e2a8405582cf0b9a22c402f8ef300f1005e5a389cb136614e44818017097212b4018401796b2031c5a58b4d0e462d145ad8b471366240c7b880ab169e0b7402389cb0a72223c11f8875146e1ebc6748d730356108c1a1813b19fe37fc1c0883b0a4e339c2978e8d1542043c16785cd0436194c38586e51b7e00845ac80c71696240c5a782dd16b6011c10d83ef002e19a4029402180aa0fa47af805f00623b7c543837b00d600cc57a8a2112520f947508ef31b0a27e40b889cd199a0082019c0ab168a0104575878311a21202018cb45169a1c8c54e88750cb2077432980ab1162005c16480cb1176292c3ae87550e09009e1aa803a8023000c5a680ab169e2d6416e8b5b018e2d2c02382cf0e46086c5908b1d17ea2d1400884b9095a12240ee8a9d0f0a2c8c0138063050e07bc60d88c5120626544688aeb0062276a013cb4d01560b3c5ad8b4f16b2086c5a28723153a2c8c0ee878510ea194c0638b4b11621ab400b80cb0e6622ec56f8545058a306c52580bd178615741a285f304322bc413e8b3b1452026436b899516ba009c4534017968a21d45a687230ca602ac45881dd0f0a) (ReplayFast.packedGroup 5 0x33a400584531b0a001c5a288690ca229cc2268b5b18b22d3c48b8f7116b20b740288edf096e1b941c080ab1bfe19ac231852f19ce003c0238b471a0209f47af85cd001a00ec78e8e8d154200440cc847d016a3a84610801913f206cc0d8834300e210d419a8d33198d0046674800b08a60e040038b4510d219445398dff0a5e36142268ce716b62d3c5ac82dd008e19ac5a3803b1d1a2a8478e80ab0b9a003c7af8d01122e3dc425b86e50936172426983ef18b63a84610801913f236fc380400b969e0a6a004cce91ae606ac5a2865110d2001c5ad8b4f16b20b7405580090006002a004cb531dba17fc4de88f10a0e09b4004887307f63a346c280030b1600c4385872314e610242268dff0cd6189c2318b2b06862d2c6eb83b9168e3a8446d8b551ec209f46ac89f902ea2aac178800d0bda131c015802080172d640058b5b168a194443480070e4629cc5a58c590156013c2ff89bd10e6193c5a7821b05ba00bc39487ad0f5e011c48189e1117a0094574836b056600cc0138ab70875002e0018b5b168a194443480070e4629cc5a58c5919d20e046b981ab10762aec0558b4f16b2086c329858b1dbe004416e8dff005e19ac2318ce70a5e1eb43d780471206340408788b11ee23a34550801700161db43b98014802f019c251837b00d6005c6748d7303560e046ff883b1576339c5ac8b4b12062d3c200840307d2016c7af8f1d00b9005e4ca8033118a3bcc0268a9c802b0fbc3824011968a2d1c434800700061792005cb5b169e2d6410d82dd01e624b423e8b59169e1c8c5a28869000e2d6c16e80ab0ab213441f6855516aa36243d78801153a260c4628472800f001c0018b4c800f2d1443480070bf20b445a78b59002212dc5ad82dd17ea005c4b089bd11e2041c00a800701562fd45a2801711e20a1c4b0800b059e346c45e864f0589005600a8c450f022d5429682af07d20c0c17b801a802f33a40088b4f16b60a6c2298d85000e04c40a780ab029a0fe42268b4b17ea000c6ff8ce7070214bc48b8f7116b22d1443485af0bf21b945a98edf001e002c7af85cd002e3c74746801f1de60edc35f8859042a10b4046869918722de44e68d2d1d42308201acb45168e223c2ca4017815626444cd899f09ee06e40c184fc800f2d140038b530bfe000c5a68869002e2d145fa89bd10e5005e055858b000e00445a78b5b0536000c6ff8ce908a636145a68b4516b20b7401a8b55022a183c5a583e908ca1c8c7b08869122e3dc45a986dd1dba2fd44de88f104da005c01e81510f2200fc78e8ef3006e223c34781c0806f340438483b70d7e216410a842d011a1a6461c8b79006e)) (q (ReplayFast.packedGroup 4 0x1c2c2f28527081207bc2c08b4b1bae0ee416f8047187a34047b8801f0c12128c2e68f5f07c6004c34f8056801f242c143400180122d14328800716b62d3c0078985131a00e40ce8000801f2d1400485f90ca221a40038b5b169e23d40168b4700031aac000805a801333a40048b4f16b60a6c2298381168a001c00780030b7237fc2978d85089a339c7468aa110d22d4c2ff810716b20b740088b5505e20fa47b08dd7015619444de88730b161b7476e84b709321cc401e866b02a203945a38d011de61b041db816917260dec0108dbf004500465a28007001e000c2dc8b4b005e1ebc434865116a609b40048b4f0bfe041c28388f1137a2d6425b82dd0cf22ba46d48c9d11c21a2c00d85ef170e055c23182d306620e34060827d07260462007c007168a003c5a28651002226f443485ff10e600245a7810716b62d6416e80ab183224844cb8b5507de01c40998712801f16e45a58b5b168a19444348007002226f42ff887300122d3c083850711e22d6416e80ab005e003c02387af00e20ce46858015170e055c5a3803b152d005657480ab168a231400e8c9c80232d3c5ac8009096e2d143288869000e2d6c16e80ab122e004439180090006002a008cb4b18aa1eec3838b0b14e61e8c444872f0f962ed40be88d10fe5003678e80288017) (q (ReplayFast.packedGroup 3 0x4c40a680ab029e0fe45a580030e46002a006c961137a23c42838d1b0182055c3234001800633a41c08d73035620ec11080091d1a2d6c5a78b59168a053409885af029e1a04434800705ba1b940558dff0aae000478e802f0b721c2c2f2852703de2d2c6eb80471a02339c48185cd08622a847b883430946003c05585cd169e1b9449585591dbe3d7c006400f9b0a18241f180130d3e3bcc11a8cf30ab5000667483811ae606ac41d822100123a346ff8557029a04c42d78b45029e1a04434800716b62d3c5ac82dd0dca02ac0088b450ca20024007800716b62d3c5ac82dd01e600043b88723034500466c2802f0b72) (ReplayFast.packedGroup 2 0x169200145a8800100062d32000c001168a00242fc82d116b62d3c5ac82dd16a625844de88f10a0e311444685e307f614b41578b5507d22b62000c009029e04c40a68b450ca2001c5ad8b4f16b20b740558001006a0fe45a58003008e00ec00680010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40400088050000000a0000000000004000000004000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40400088050000000a0000000000004000000004000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40400088050000000a0000000000004000000004000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 122, 173, 175, 204, 206, 215, 219, 234, 242] 0x40400088050000000a0000000000004000000004000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)

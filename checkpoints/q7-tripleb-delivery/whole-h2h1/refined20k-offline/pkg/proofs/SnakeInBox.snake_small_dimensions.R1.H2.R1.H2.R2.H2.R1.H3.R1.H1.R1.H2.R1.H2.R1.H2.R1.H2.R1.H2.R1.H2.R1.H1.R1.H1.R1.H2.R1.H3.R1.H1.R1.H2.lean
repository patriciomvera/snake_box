import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2dc59837) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdf5b724c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10f18d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11e88c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x4f01e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xfbdf025c)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea394718c5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb155b2b4)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xecdd2254)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd159b244)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x15a29416825)) (.fork (leaf 0x1762d4598a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x106e06262)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be35c678c7)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x14585a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe5dc4250)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3a473867)) (.fork (leaf 0x15226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb956b236)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10d1a7) (leaf 0x1498e2))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xf45e1258)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x142854))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd85a9248)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xea1942a845)) (.fork (leaf 0x17a2e45a895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x10ce12266)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21d439865) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe2dbe24e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23a472869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11f88e)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x6d05a)) (.fork (leaf 0x15a2ac4682d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfedf625e)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb5563234)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x148860))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf05d9256)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x117195) (leaf 0x141852))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd4da2246)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x109e0c416)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 25 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1be36c6b8d3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x10e1a1) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1298a2)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xcd593242)) (leaf 0x1181c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x1e22c456891) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x103e00260)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11d80a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622a452889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf85e925a)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1121ef)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdbdb035e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x134838)) (leaf 0x1141dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2844f89b) (leaf 0x146685508))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe05b9370)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc3d802fe)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5b036)) (.fork (leaf 0x1d62ec558a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3a472865)) (.fork (leaf 0x102a03) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb355f2bc)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xee5d53a8)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd2d9e33a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x108e0a264)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 5 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba36c668cb)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe75c738c)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d638c658ab)) (.fork (leaf 0x16224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x102dfe260)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d239c53867)) (.fork (leaf 0x13623445883) (leaf 0x128649276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbc5712e0)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023f4768dd)) (.fork (leaf 0x15229c52889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12d82a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12581a)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x10de14266)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1d639c728e3)) (.fork (leaf 0xea1cc32855) (leaf 0x115623444))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe3dc037e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x10e1e9)) (.fork (leaf 0x11218f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc758730c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xffdf825e)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18628c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11b806)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf25dd256)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd65a5348)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e62ec59893) (leaf 0x151872))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x10ae0e41a)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e43a869) (leaf 0x138840))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1c62cc51883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xeadce252)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a625449883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xcf597242)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x10616d) (leaf 0x105603262)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc05792f0)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x85)) (.fork (leaf 0x1d22c454889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12e8ac)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x2023c4778b1)) (.fork (leaf 0x17627c4d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdd5b324a)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x110619430)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 27 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2dc53837) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdfdb824c)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d239c728a9)) (.fork (leaf 0x11318d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f23c)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5702e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xfc5f13e0)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb255d2b8)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xeddd4254)) (leaf 0x1101d1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x103153) (leaf 0xd1d9c336)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xde19c17827)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x132834)) (leaf 0x10e1d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 5 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 25 0 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe65c5388)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1025fd260)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c638a7)) (.fork (leaf 0x1922a444809) (leaf 0x13b846))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba56d236)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x110a1f)) (.fork (leaf 0x1161a7) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf55e3258)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd95ab248)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xa213c2684b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x152874))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x10d613266)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d439865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe35bf24e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239454869)) (.fork (leaf 0x10d18f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc6d8623e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x79072)) (.fork (leaf 0x17a2c45688d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xff5f725e)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14624c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb6565234)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2a4538a3) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf15db256)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd5da4246)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e62dc59893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x10a60d418)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 25 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x106a0b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239c728e3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c629c51883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe9dcc252)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13625449883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xce595242)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c456831) (leaf 0x168eca592))) (.fork (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x131832)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de39c63867)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbf57723a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023e470881)) (.fork (leaf 0x1d22a452889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf95eb25a)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x2023c4778e9)) (.fork (leaf 0x17627c4d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdc5b1360)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x154878))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x10fe18268)) (leaf 0x1181dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩,(bitC h 45 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394568a5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12781e)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e23a472869)) (.fork (leaf 0x19e27c4780f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc4d82302)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x6704e)) (.fork (leaf 0x1622b45582d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12f8ae)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xb4561234)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea19422825) (leaf 0x12b826)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x111195) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba15429845) (leaf 0x123896)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x10960b414)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x1378be))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe7dc838e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d638c5586b)) (.fork (leaf 0x16228448889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x121812)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1322240c809)) (.fork (leaf 0x1822c456891) (leaf 0x14d86a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1035ff260)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee39c71867)) (.fork (leaf 0x15623c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbd5732e4)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf75e725a)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10d1ef)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x153876))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x10e615266)) (leaf 0x3b83f0700dd1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 3 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 26 7 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ea1d439855) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da394668c5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xce19431823) (leaf 0x128820)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1111e9)) (.fork (leaf 0x11718f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc8589310)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1005f93f0)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb8569236)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12c8a8)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea15422815) (leaf 0x124898)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xba15426845)) (.fork (leaf 0x1722d4598a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xee1d439833) (leaf 0x1338b6)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d2394718a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc738e3)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12a824)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122894)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x105e04406)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc157b2f4)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x87)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xfb5ef25c)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12689c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2dc59837) (leaf 0x15587a))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x110e1a432)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 27 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6b85f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdf5b736c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1d239c728c9)) (.fork (leaf 0x11218d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5602c)) (.fork (leaf 0x1762b45588b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xfbdf03de)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xed5d3254)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd1d9c244)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762d459893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x107607262)) (leaf 0x3b03e0700d91a83204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 17 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de39c678c7)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe65c5250)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11620c05803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x101dfc260)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3a473867)) (.fork (leaf 0x19226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x10ea1b)) (.fork (leaf 0x1111a7) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf4de2258)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd8daa248)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10ce12422)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 23 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d439855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689510))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe2dbe37a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239464869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc658523e)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x72064)) (.fork (leaf 0x17a2c4568a5) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfedf63ea)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb5d64234)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf0dda256)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e2644b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd55a3246)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc598a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x10a60d264)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 14 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe95cb252)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcdd94242)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b448831) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x103e003fe)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1de39c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11d88a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722a452889) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf8dea25a)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x114a27)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdc5b124a)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1348b8)) (leaf 0x1151dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e29c4b837) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e638c59873)) (.fork (leaf 0x17e2844f88f) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe0dba24c)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19e27c4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc4581300)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x6604c)) (.fork (leaf 0x1d62ec5588b) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea39462865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11a804)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xeedd63aa)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10f195) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215429815) (leaf 0x123816)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62d459893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10960b264)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x13783e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac678cb)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe7dc8250)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12222408809)) (.fork (leaf 0x1622b454831) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x102dfe3fa)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de39c71867)) (.fork (leaf 0x13623c45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbcd722e2)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622a453889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12d8aa)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12589a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x10de14426)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13683c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe45c124e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1101e9)) (.fork (leaf 0x11518f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc7d8830e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xffdf83ee)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13224444809) (leaf 0x125643274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb7d68236)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c828)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x124818)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20230440841)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x133836)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de3ac738e3)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1111f5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xeb5cf252)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16626c49883) (leaf 0x140850))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x122814)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba1540e815)) (.fork (leaf 0x16e2d459893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10716d) (leaf 0x105e04262)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce31c53867)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc0d7a2f2)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7)) (.fork (leaf 0x1d22e454889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xfadee25c)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdd5b3364)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x110e1a268)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1358ba))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4d88f) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe05b924c)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2444788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc357f2fc)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5a034)) (.fork (leaf 0x1d62b45588b) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf225c)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a29451825) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd219422825) (leaf 0xee5d5254)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd259d338)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xee19c1b827)) (.fork (leaf 0x1762d459833) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1328b4)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 9 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822e45b8a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe6dc638a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14224446889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4568a9) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1025fd3f8)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c63867)) (.fork (leaf 0x11e23445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbbd702de)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1171a7) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf5de4258)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd9dac248)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10d613424)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x202384688a1)) (.fork (leaf 0xfa1d439855) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe3dc024e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x11018f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xc758723e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2b44682d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xff5f73ec)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18624c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x112a23)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd5da4346)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec598a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ae0e264)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1662ac51883) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xea5cd252)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16625449883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xced96242)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xda1341680d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x1318b2)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xbfd782ee)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5)) (.fork (leaf 0x1722c454889) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12e82c)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4d893) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdcdb2362)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4b837) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x110619268)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe25bd24e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x11f80e)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x6a054)) (.fork (leaf 0x17a2b45582d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0xfe5f525e)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x109147) (leaf 0xb4d62234)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12b8a6)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x114195) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd45a1246)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1622b41882d)) (.fork (leaf 0x1762dc59893) (leaf 0x150870))) (.fork (.fork (leaf 0x108a0f) (leaf 0x109e0c264)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 25 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba36c6a8d3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x129822)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x121892)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x15222414809)) (.fork (leaf 0x1822c456831) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1035ff3fc)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15626c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbdd742e6)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf7de825a)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1101ef)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdbdb024a)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd219c32863)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615428)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 7 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21d432855) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1288a0)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x120810)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130830)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb8d6a236)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023e4748d9)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x149862))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf3de0258)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1161ed)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd7da8248)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xda19426845)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61d439863) (leaf 0x10c611266)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239471865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x12a8a4)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd0d9a244)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda19416825)) (.fork (leaf 0x16e2d459833) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x106605262)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10e18d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e80c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4e01c)) (.fork (leaf 0x1762b4558a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xfb5ef3dc)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b627c4d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdedb624c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11161b268)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5c4f083588933095416444938d9622ca248c6d1116511be2e8846e891f101c4ca448584d6099c1614483931a0b2422f86990e3511f603e84c5131d11ee4c2811107820d3222cc26f08b111be4c4894b0c1d11b6088836288d70b542a085810a7511a60fa89d503dd119e0ba898488cb18a422f44638c92192c4d044619246249c171445f8e4a1c7c164445d931611dc392870088b710b42014431886225544c4445984da0b0a217c42d085e185222bc7191319107620e85e688ab25fc18280790175114e4bf830500fa02ea228c2c1057e0b0a227c2a305520b1a226ce171c4d0dbe1b78c5288930dbc628443b86de313a21cc36f189910de1b78c4a86230c445b3442b86222d92213c31116c510561888b60881f0c445af4337866e2d621ffc33716ad0ff619b8b5487f70cdc5a943f9866e2d4219dc33b16750fd619d8b3887e70cec59b43ef86762cd21f5c33b16650fa61a58ae487cf0d2c57143e586962b821f0c34b15bd0f7e19c8ac2867f0cfc55943db867e2ac21a0c34115490d3e1a08aa286572a541a7832b150d0f561a78a8287a725f435443d192fa157a1e5c97909910f164be848e876b25e423d40f392ee03ca078c97701e1020e4bd8082808325dc020438f8fca264211ec23d0d06264a1c6c9910eb50e2e4bf803f01750dfe292852713410dee33c88830d8d0dbe623800118910d7659e8551167d0d4630e861f0c42188c164873d0e7e26821a6c17113090d0e03c8074867b20d441b82c480a3262c13e805105090cee59782d516610cde5a68b4f0227044c4c24329967a270459f431796d22dac189c13f13090c465ad82d916b9002e0058b0d1635002e1a8831706962b9c1a38ad906862b2419f8ab9067a0c4c194833706760c440058e251c462922005c00b14ad0c461888a6486770cec5374337866e29f2194c32915190c4e1898a9c867b0cf4555431786960d1c19c833f06822be457d8aeb15ca2b5456b8acd158a2acc552834d06560c5c5428a87150229d40ac8a72869b2a541a68a9086a32bf4585434f869e29c41678a72869f0c5c53a434d8a1e26021a5cadb05ae2b721a3c33906862b1a19cc34706960ce41958317152e2a645488a85150e2a0453a815714e50d2e1a08aa6868f0cfc55a434386860d0419e8aa886870cfc55b4341953e000c550433f955a0b4c557433d86260ce454d431386520c4c5454329866e0ca453d433786760cdc536433b86760cf47118e21148d0cf60058a5486770c44531433986260cac544431386520c4c53c4329866e0ca45354337866e0ce47108e1f14890ce60058a52866f0c44530432b86260c5c53b431386520c4c534432986520cac70f8e1d14850cae0058a5086530c4452f43178626299c18b83291c36386451f43298016293218bc31114b50c4e18983171c3a386c52043178016293a189ca5d062325ec52c400b92ee292a004c00913f6002a186c00913f2002a180c00913ee002a176c00913ea002a16fc00913da002a003c00913b6002a002c0051362001a16cc005135e001a16bc005135a001a001c0051356001a000c0011352000a16ac001134e000a169c001134a000a167c0011346000a164c97d12f22672163c97b12ee266a162c97912fa2662161c97712f6265a15bc96b00150a7e4b4800a8537259c005429392be002a148c95d00150a3e4ad800a851b23f4005428991f6002a13cc8f9001509de47b800a84e3205c0054265902a002a131c81300150986408800a84bf203c005425d8d8a001a12dc6c3000d0966360800684af1afc00342558d7a001a129c6bb000d094635c8006849f1ad4003424d8d66001a121c663001508d62bd8006844f15e400342238aee001a110c575000d087e2b98006843b15b4003421b8ad6001a10cc5350005085e2998002842b13cc003421389e2001a105c4ed000d074e27580068397139c00341c1896a000a0dec4b1000d06e62578006836f12b400341b58956001a0d8c4a9000d06b625380068357129400341998946001a0cbc4a1000d064624f800682df11b4001415988d2000a0abc4670005054e00384650009052600384630009050e0038461000904e6003845f000904c6003845d00090496003845b0009048e00184590001048600184550001047e00184530001047600184510001046e001844f0001046621c8008822f0f54004411587a60022084c31300110406188800881ef098c00240f584c20012071c25d0009038612b800481bf095400240dd84a6001206dc25100090366110800081af087c00040a984360002050c2170001027e0928004813b048c002409b8242001204cc11f0009025e08e8004812b046c002409382320012048c1170009023e08a800481130374000408581b60002039c0a1000901c604f800480df026c002406d812e0012035c095000901a6049800480cf02440024063811e0012030c0730001017e038800080bb01bc000405b80da000202cc0690001015e033800080ab018c002405380be0012028c05d0009011e02c80048057015c002402980aa0012013c053000900960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xfec1f78b42869f0c5c5b7417187c205c429383db069e0f5429c44b78aa6261a259c03d12fd0e3e69a8d33071e34cc1838d34871f0e3c4c740e585aa0c7407580e486ef265420c84b286af0b5425b422d93260ddc1ab4225800208b418d8224881b0b5409b810d01c9069e0cd81a686f700141bd408383da27340f8405d80ba12c4041412785b20ddc083817f01da049a203c995081a2754203440b88162652201c4031329179e20689948bcb185c4c445e38c2626222eec5eb130d176e2f489868bb317bc4c345d78c2a26222eac61113110b8e171898e8ba721444c94301860225822e8c0050d8d112e389898c861b0c3422540bf817e25fa1e8c11307a10206258897b0101173e25880828b97000411245c98e06262a2dac71d131916c638d898c8b5f1c5c4c645ad8fa626421a9c353132516a616a80e485c30b844c742e585ca263a173c2e7131d0bae175898e862b0b7c18a42e985d2263a03ac2d300e902e605c897e8187030c4bf40bb817625fa05ec0bd12fd0306060897e84fb09f44c5402d859e00b20bbc177130909ee13d898a86b70d6c4c9435586aa264a1ebc2ed07ad05ce0b9898482c7058c4c1415d82ba260a032c00300c9057e0af898282c305844c1453b85aa14ea0d7c1af13110a0e141898a84ff09fc4c545a790a6264a2d1c8551325167e2cf89828b4316844c1459b8b36260a2cec8571325166637e898a8b270c344b645198e02262a28bc9131329002600489728a2b179c4c34513909a264a202c4051329144628b898088f314444c043f38a3226021f2c513130100fe28a8980807b00fc01e898b08f2260a1a0c3f307ca2c9c57e8981161a2c44580834115d22bac2c8c4ff13210f9658683e48b1f342c2618d0c82b7056c4c1458d84e609d416145398a722a4a1f2c3e51629106e20d8dea8afb106c6f445278a4e2afa0b8c171159d15ee47088b68af31bfc4c5457799760aac65e457597e218945f94573930e187c2a485ee8ae3342c3d88d0c8adf20044c0456d800a0b1a2b5cc2d041e30aa2b4cbff18022fc45f98be513ae2f722b1ccbb0e4e32f22b0c60f13110a06140898a811304441b54085811202141a6448d891a2602284c8c70a1105e60bc89848abf1d2c3a7845b88b626522aec97f018626d405f4557932608e420c83528a8f0f0c09783908a8716042c382c488ff258c23f420f841e262432e89808a0b07ec0f6447183f607b41f3c1a503460b0a1efc4e10a210d2e17b87b1131d0d1e2c4858b05890cee16784708673262c36588c50e050cde4c385ef141e17aa194c9890ab2187c30942b399760acc65e431193221f4c517400b8652150c1888337067e2d2c19d83e707be002c19c834706962cac5968afd0a0a2ba458e8abb014e25fa282cac315ae151c5758b1f159a14144c0454795ca2b4c5718af7160e2c3458b43df87be2bcc57e8b0487cf2bf41f38b071632002c5964543862e2dd2194cb89170e150c5bb832916f1150e19f8b4707fe10ac1fac31716e50cfe1fa854307ca2c6419f83e71611150e59483e5161a2c521f2c33f15fa2c121a0c32b15dd0cfe19583df15e90cae1f285430a8e0cfc1a085390655151e2938ac08a8705c456845398a722604547848d152114e64c689851522013c54745379872001c61d453598e6001463a4533932232043728c828a6326446a288031a851276298849d132636f446b8dba8a63262c298849d132636ec46c8dbc8a63260c6dd83b31b7912766dd83af1b79106e20d8de7050a379220dc993093a379c20d8de4893b12744ca452f9c0e0c3470443e99c1e002470843e787be2bdc1f48171068e2b521efc3e70a5e149c1ef452f82e22b4a293cabb130e2af423e897e8a4b1494633824b18c914964c68c650d4e319a0d4c1a9131105d6083817f02f105c656584b1159902464c28171012205d228ec2c905ae0b1a28dc99304a20934426450f88362404206450d8c42187c22f450b91c6230445a4509916e28ac45845078bda261a279c54f0bd913c640686ae85770aec393898a89df36641be8d9a89db264c4298a1f10a913ae273862b08dd13a62f2898689cf18bc319845e89cb0af415a82c68837106c1428992881310244ca44e3904620941624285926a261a028c98b050a01444c9835b06a603d404c82c689bf0e4c1ce899e86eb1b6436f82c4856f0dd41bb82c68487098c12182b713410cd605180a505850cce19a8333058513761ca839f133d136e39d87410591134e427899289a336644438d9a875f0ebc467898a86af03b41ab44cd825611a2265c36d138a0d9a264c5b10b5a2682263c091058d131636682c4893b37946f3849d124a263a261c7c10f760b22260c9c302ed00be017897e897f20bc41682c4897b2e945dd44bb93fe146a250c319094112e64c2817b138a119a25bc5430a7512d66e782ed1ba112ce18f840c8963138c4c044af99be33ca256cd5105be354a252cdf1094912ae4f5840a895318644c444a7863e1012043c0871bf512960438df8893f127c4c744a3910221fc4d044a1883210320d3c989034e128c4c3423f847e1282251c61f0c3112863408992853b26341e1829c893f0b9c4f082e886f336641bc8d9a893b37942118de6810f37d41808df680330064043417b82f6261224dc8050fa511be390872313410d66237898886af)) (q (ReplayFast.packedGroup 6 0x1b160fd812b03dd1aee4c3861f0d751b0e6c283790cba36446d286968d83315411f8c568d7f34cc1858d3486e7315411e8c5686e30dcc1b846b797e218c45f9453d8a7a14ea30ec61d0d6d0a264c4861f05111af62a7898289e707ec4c1820109e6261a35dc987040207ec283854913051ae658f8b1d0196034416342218442141a35bc623134101de6818d1880eb01dc03a46b598aa08ec62b46b3827a07aa124c2490b9506b60d6819107c906c62cd81b10b411abe46088cb13411ab62a188b08d5735f4354cd911b491a8e35288e70b691a861a582c68d3f37141e48dc68d2f183c30680870c220fd4252842a86e30dc44cf46958c420b22349c983119a153c33985430b3d1a465e78be48d1f18842eb43399316117c16486790671136631084d90bad1a3633c87390a311a2e0f589cb03e106d62cc81b50b91096e4c988c5103219da104c39b0a8d07e60fc820908d1094e164825b04a6144a142c937050a263a105c5150416141a343c7330e62268233bc9930cde19da342c9930742260c2a788d90b4519c633889888d07190c2bf863e847708f411d898e851315642f2427784ee0a24459468191c619fe45f88b88cfb25fc01a80d10179160e4c1815d137e058a069c0d501a6267a2bfc5830afe0b1233dc47506750cc641c83311329072e0e582130a2119de4c9859d0b4619e42a682c884af168c12b84d287971f7c3f384a280fb263c03e83ca8ceb190c2c2863e8ce3135431084a91422175a337c883110a0b2203ec07d12fd13064c284c108cd19b62c288c71175128625089948cd718fc0cd8655131106860d0819f058519a608585a88ccf0cbc19682c28cbf05fc0c182c68c17262c11c83ad04f9108e10681fb025607da142c2850846264a284c5850a110506019814100590c2e18587eb131d0c1e30587e5060e263a305c7e9131508f611e867f13150aae39d82ab1315030e4bf80c3137602f2304c2c7056e040c1b4460792fe032c300c07b017d17fe6ce85268bf735d46c444399aca34e421c45f99a2234922fbcce719f517c66608cd687b70f6c65545ef992a32aa29bcc95196114ce29b85328bdb2fdc60545eb97ee30422f4c3f917c115ae5e58be08acf2f2c5f343eb87d62eea2a9cb7d172d0c5e18b8b908a6b2df45c845318a5e367c3058d868a5f14943058d8a8a4b14bc29286091acd14be2988d768a4b149421c86071a75149628e86011a4d147628e85ff1a25147625a85fb19f912d625a85f919d112d621b85f719b110de1fd856b19850fee1ed853519590f6e25a83db07f610dc62e44b58a4a325a1edc49d07b617c4611449d892e17bc6064497881e17b45fc440f87f217ac5f143f987f217a45e643f987d6154c5de43eb87d6103c5d343eb862e0fe45c9434385a6004c2288342862f0fac18b8b7e857b0af43968735056a147221ac65f0acd0f3e40687f2877723cc348430f92ca125a046c30f01190d3e1e783ba81f70f3c07d40f9886a03e2195c32b16220d3c2978b2487d70cac1f584b51625106e24e841a8c271274309460f8c1e184a332cd971b55198e6ca8daa8cc3365c6d4465d9b2a36a232ccd6d1b05195e6b68d808c9f34bc22446479a12347a320cd071a3d18f66838d1c8c77337c67a4639996e333231bccb9199918ce65c8cce8c5f109c650436f982e0dba316cc1906dd18ae5f78c028c532fb4601462797de301230ccbc317ad002e0058bb28c2f002c5d8432b8c2e0cac578461795da2c0a1f4cdff07d110ae6fe83e887ff37fc70143f59bfa380a19fc33f17350f5619f8b9880170cfc0058b9c86830f545c0433f8c2e0fd421583ff06820cfc5a4461787aa2e1230ac3d517050fa670083e8810f37cc043441b9bc6106a309cde1083515f66ef857c8c2337742be449d9b721272307cdb7093914e66da85388c1b36cc29c45279b62149a305cd730a6318246b144499a82112221dcd3f087512b669e84ad0a62352a256c4ad1ab1182630386091a6e14c46a34609895a3552303cd230c03343c2ffccf90bf733942fcccd50bef32fc2b5cca90a6b1494649442798c6109a20acc6108290ff662f83fc8a67316c1fd4525886e14cc29a8c590a4a31a229ac53518ed14ce2998c8486df30a41b743ef984e0fba1f0cc2507c114de61083da886f17c421b8537183e15ac61745378a6e30f22f8cc090bdf2fd42f6cbdf0bd72f242f4cbb90aa72e8c207cb8f07f30c5c5bd43eb96460d3a18bc52f062e103c1fc8b4116420faa18bc31716d914be58784b595da2bfa0b8ca8102e1113653f817087d311341f4852f1c190fa61f48e14889b113425a852f1c1512d61f48e12893b12d46e6849d1b8512d625a8dd68a7314e46e5849d1b8114e625a8dd48a4f149c6e4849d1b7d149e25a8dd2889311242988d4e889312b46ae443b887614c46a6443b895a356a21cc4390a62352221cc4ad1aad109e21384390a4a31c221cc53518fd109e2998c8c882b1054213852518dd109e29a8c7c882b14cc64543fd87fa10542928c6c882b14d463d43fd8a6632221fdc3fb07fa149463543fd8a6a31e21fdc533190d0dbe1b783fb0ad630da1fdc53718890fbe22483ef0ad630d21f7c53718850f8621d83e10ad630ca1f0c53718810f6e21c83db0ad630c21edc537187d0f561ea842706822d141fe43d5862e2dc21a7c34f082a) (q (ReplayFast.packedGroup 6 0x20ac202480d8276200e026802c8fff12cc06047f98a8a14ea3e9c32106460b0a28ac9870fa614523fbc9870c9a153c3e9874a8fab1f544c947f592aa252c203831913291cf6090811d0b721cf2327c64f0cad1fce6488c9885631b444c542af855e0ac44cf47e58fca15c44c7404f809e26123f8c81911ce19b23bccd15095b1de469484ac8fdf22346cd47eb973e06545d047e9844e0b223f2cd0b05fa34323b5c02300421ae44bf4751932635bc6bc8d930cca183c0438751094a18443b5860c856332ec1588cbc855f32f465d82af05721f8e4c6856313150aee65d89e919790ac615d82b1131917e62fc84388da726443af44c58da613123eec985027a1e92280c5030a0212fa3edc589105e22ba3ecc98302c626dc0b04285850a261a3ebc981090e14a401f4135826604d416147718ee225fa3eac54f118e134a3e9ca1509d11f461b880c9019e0ada3e7c98917b615d45f28bfa8d57183411f86aa82eb36943064061860e25fc036806100761f3a030c98f12fe01b403d80310ee201c4030849e81af05d44c2406181ae018416147cf8fc2262a3e6c36102f11f2e1b180e106d51f164c3861f0bb91f0e3ac875d05891ed615f822b04ce17222b4cc010ad22f6c5f247b183e626f40f547af93221d6a3d6c2c3066a00b23d5c381133d18c65f8863117e515464c181fb02b90a064c5828113ba09fa077c0ef0aa2260a3d4cd191b4a34ac6c8843b0f4f08fc6be47a587860d323d1c64511a2164a3d0c233058d1e7e281850105891e6e4c7823705c908f618387e105cd08ee11d823d13150b964c782eb13760b9216fc2df13411e4e32a856088fb11f44bf478d8e92000c163478b8076056a25bc8890ba103be07784b7132516462c889808f1332944c68cc5198e158c64885ee8b7f0964164419d8b7e06744c4406d817601b405e44619242118411c89928f0f056c04a815c807f260401f8a0307e51a9e07b82c6894f260c2a788c70b3512364ca8419094d013e027848d1319092e353824b13191e16586832a8f07122c33d4781931609ec4f382828eff2614083817f02ed1c6616c82c88d2f1a5c34f87188d2f264c34f8d930cca1dac34b434186ba2e344c2898316f2061c1a08b9517511b0e34f86c28efb1a7c34b452f871e1ad40b8837306ba14ba327c38f0c9d10e635a838f087117fe34f85fe8a4b0d7435a838f02e20dcc2928d8e895b0e3c256461586ba1852299c3730a650ff61b983fc882b0dcc20a462f86e618ba1eac35d07a91dee1ae8340867f0d7419f44b582e20dcc1ae84b519f50fee1ae837302e20fea1edc17106ba0dcc1ed45e986ba05c42f4440f86ba05c4207443782e20d741b9843719ad0c5e0b8835d062d12761ae81710939125e0b8835d092e302a1f5c35d02e20faa195c35d02e20caa1fcc35d02e20fe45f3461980161862307c69f0c1d106e34f841a8c271a7c30945398d3e14e2306c69f0c19196635a86588caf1ad432b443b871e10ea224c38f1a6211223bcc6b51ad108fe35a8d6a847b08f411f898e8eef043c2d4476993221da23bac13702760b0a3b9c111035d18d62b48bc5179d18c631a863105910c561538315133d1dc606089b3017d0af665d82bd19790aa64c582a9006e0a0a23ec47d130d1dbe09e876d841a07ca3b5cda51b4e13446c28d8c8ecf36643a48d9a8ecb05c41ae8b8d07d50a9e15282a7133d11ce243847306751d8e4c2820d022205e23b0c577195e323c64c4757998a331c2bb8c8f0bdd1d560438611094a1d423a9c5d5142a15822dfc5bf130d1d3e46686ac8d83188426a85e289ff13fc06143cd87860f343688617918a22e2005c35d0c2e1b045c586bf0e9e002a360c3d500151afe0c38b768d6b357c1988d6086bb2cf435a8b3d167e1afc1ae89868d7f03bc4c146b5932612dc59f469f8d3e26120b8c17112fd0dce1b9898f0d6a1b044c5438f92fe0e3c35f898a8ea338141f4474f86820cfa031c06700c602fa1dfc3bf07211d364bf80a503f600c405d474b8402113428a4749912a224c16443c987920f04459404b8326012c25c474585fe0c244cf4743827a04fc45841c187920f0445c4159838205641624741930213de27b84fb05891cfe12c824f0f391cf616284bf0ab611aa26cc4d913110b764a589550bcd0b6e16e82db017d1cee018802c8e6706640db83e48d1b1a344c547318a82166a347c15902ae11e20cbc511032e11e2022c98909aa1a3a017c02f008a00b2397c3c1072115364c3861f0a9a141a391c6a510f91c8646b871f875e264a38ec22f0b911c6e4c2804d130a0f1c088813b0699172612385ca8463264c118822b09a623144c5452181ee0bf4163451f8a42147c4d042ad9316117c16486790b9101fe15682c680eb01fc03a46b3841a1aca38ccd930cca1a5c38bc3791b490f3e1e788de8e2b36346d04713973e064c5d0470f971a14d2386c16b0b051c2e1d4870988420c322eec9870bb6282c2ee432b95fa0caa381c28d13411af603d865e889b07ec35e898682e3113401e81708e03331464c8cae8dff2e7c2d58ba08dfb366444a8d9a808f02fc02380ba830f2e7c0c38ba08df7260c163865f006a160a351c6a313191be61b389e306d51bae5e38bce8a7b150c29e421d8bae08742b046df919a22c236cc3c913091b364c685af1442115a363c4890b5d) (ReplayFast.packedGroup 6 0x56e4c1803b02b5033606687d091d70b6416348df98260fba3b7cd990ede366a450cba911a5227e4598a37115d223666288da90f300ec2a8483585b220ca404c5350979166601e803b0b311b9637289908a5f1974681852e8fd312f45e8457d897a15aa252c57d09491ea666288db19d51a5e34b88da8a5f1ea4297477d8f4e376c3be43e1981e0f823becd911b4a1d5630687548ecb206430b46c38d86236a24ec49d0a651aa6354852e8eaf36644688d9a8407080c0ae44f58ab61fe2273c4f5058a122c19d419f833e2282232c4e708c91d462bb8c8e8be317bc2f841598b36056428a45938c96164a395c5b90b760b12357c6d111750dd61ba84ea837f2fc40df8bf2800f001c35747039302201c27085108e0332ec3438cbc8df3083c3d8466d903219b2361cca7131a262c64885770e011ad646286cb11751a5e653898d193632bc3ab400990120022308c2d705910f6e1ed85f088af263422b89ff0b69147639682c884e309c43814411932a104421285e68873188430f861d0e560b221b9c61109490d7643c84270d2e1b0c3f441718df2223444f883508720dcc0b8835d0a3a349234fc8790ea114c644f888d0ec914be43c877c8a4f227c44686f9106a14ba1c7c6f9113e223441a869f06ba1ad41c7837302e214c429345258df2227c44688350a4917c637c85f08c771be431d44af8df212ba25ac6f9111a227c41a84b487b7223444f83da8bd3223444f85e8881f223444f840e862f223418b449d911a227c24e4497911a227c24b43eb911a227c1f5432b911a0caa25ec89f09790fe644f888d07f1186644f86188017227c0058bc317b1021e43c8086894b21e425248db8df2336a46bc89f1781234e44f8bbe8d2b1be466e44bb89761442275c98d100e11be245844a86bf0d6c1af85e688cb13ac232846e886f187c34a43fb913e1be444683fb0be2228c21b475590f2184c3aa48d18ede0b5c3a448cf918e1614458478b918a262c1d988c70f16260a465c8050db616b245ec03d067522d62b585eb8bd60f82075c983007603aa456c3b3116122ae4f2827a81d7260c075815b875a056a454c8c7116d19d646288211161040e04f82c680a719542db8674804f009c02984b88133027404c816281cf040c07385a8914f262c1d6827a9147329415d8ca690f337b41298dee8df333444c8875e8ad32fac2b442358226094c43c86f8844308d411041bf8c4a06fc4c448a181d619a244fcbb5033a2eda31ac98917ba2fa431a430b8616262a44ec053058d226e6c6887b9a2a21ea36ec7a71b211b5e36b86dd058922662f68532912f264c11c841906b522562fb85f883772fc40dd8bf2911f28c43ce47858f0a2236574859115d5215e5e88be510ad222e21d8cb29113106418f848d13a6179a36ac8110d551b3e36786d50589170e2e085c305891036333840c8a77162429d44e59976139465e488787c22fec607487f99761c6465e487d81360b1a43dc4ad1af101be171806f05d5043e08780e487c320d41f04533906a14ca1f7c83507dd18b641a862c86df20d41b743fb906a0fea1edc83507b510de41a843687671c841d9898a90e30c144c7486f91ce22e21ccc39907211af617582e704661af220bc413082e209a436c41706191ace22386b290d325fc01a80c289f313e412b82350591219e02d805f03512196027834c90c726543ad485d904a1fe2375cbff0ad215d4375476f87060e1416346b38ede26f4359485b973e16cc5d046b78d6e261a39accbb0e6a32f242bcbfd178a15aa3f4cd6f1af11e361c2878c874706c43f485a085670e8c390898a80ff32ec65e82b300fd03be077898690ab0e0c6cd485388fa176a428c00505911e361c1878c909f02641ad484d8db2239c23644db9976136c65e4847875e0eb415888b0815f02bc0568282870f1b641c388b690730f1c23643b3875e0ecc4c988c7130511ee4c2820d027a11ea41bc9891282188e31185e2906b30741038c1a867f0cfc5c68b949067148c29482c8906313840cb40df81b6037c174482981ee038c17445d39306190c253446d885a11b227cc9930ba628742d144f589ea13e41624827830a06044cf481d9172284c457473b804e014c0b9473187ce1f4c2d446ad96f2154c4c18ba91756061c5c585348cb3083c10685d68caf26443ad464d918e1ab2315c9290601189e315862717e22fcc5f48bdd13ae2f6a224c6e311610a3e269828f0b4d00b639d8983059e00b4162803d0e6108fe224823e87fb112432b43e187c20ff21eac3d517590cfe19f8bae847f08fc32c4427847e35fa20ac41506e6109c65145c7882a327a21dc415193910ce696843a84a725542198988840f094c103897e84a7260c326898684471f0c4c841bd930e264c4c1854f11b2082c2d08507037a088c129444d8b8e1614321866a840307ec100844d0b411b063608988903707ec100844d0b351a1618d871c846308bc118426f87321a120a0c26f028102262168088868700341a1432784e60c9a39ec1230e791ed619687b48e331cb427287350e311eae6cc8d9b09de1eaa385c3030e15205e06e80f506c91a2611d89790d11154e30a8552902b083c32a84688c0318044bf47538ea626221d4c6e30dc20b121d2c3a9074a267a409c995088e10122e4c3330b950c9e19385c8902334ac21d480f8662)))) (q (q (ReplayFast.packedGroup 6 0x8141d545679312159c2f240098cb60022206c00f08191a863508d0a8cff007c00d871280430094010871281b3238433f40a9815203641b1450f80da197a218c4310a1d1d563aa898a8c0318044c744c785e6131a484c19d08622424201494985b2163a481c197059121f60bc802910f90ac648186e512720ac2481c6db131908c61178993050a08c42a28986849f031c12747d1842e240a3ccc23706b51e5611d82e28d4334343f286a08e6b1e543cc83f28c0308ac171453d8092119a066c61f0e69031e3e880cd018e0ada127c8690c020ada126c24d049e14621bac5550a790d564c688e706e906ce117835480e713040bc8049129101ae039806b036526664738819103922be01b827a805305e4014834c900b264427e8805062114064738501115d1cde39b88b2932f25144bec9c902e525ee46388c5130600ec4c54979932a1d6a2e4c5c905850896123822492ef199c4bac24510711b7e2c286de921b3414323864f0cba183c1ff83730c1a36946c887a7102223664868d1a8e3f236438f49739a1a342c324864b096b1edc3df89a082e312d42fc81710ae2338a1fcc3f907c1137e68b84ac898f0bec26f405580aa131a4b8c58f0bf10146037805092df262432a875292db261409783c30e11088610582210591253e4a7899492d7034c01f43ab86120eaa39cc4910e6f28ec45843518e721cdc1a840c992fe01ec17f80c901711a2e4bf830500d904d619a868b034a04d2266c1fb099925a6161848510071dd4401496793221b442d6897f00f608f23f7c615130a2e345ca87ee8dd72f3c31a8beb0dd504d60fd8134915326343fe86db0d4a112a189c3131151259616284f70cf523e61d788cd02c10fe63c28615172a22845e883f911f2261a0c0c1811305258e4c281790f96197a4b0c8c71161257e5ee849682bf057c4c14729991e1ca24aec11302f1256e029812b13051c4e5cf8ba1130a1c4c07149598b061e1c44e4957932a1d6a4aac54311751c260c1804909810eae1d587088ccb361433247398c3a1ce41a8494f885a123a427cb0d062d0d4e4278352929b26443a34945841e251241ec4fd00a520ee6cd883b1079252608282c68a572c7c2958b1c907b366c3ab883d0361251e270898886fb0e8c2d140e383160b1a06dc0e301b506261c0837d133d036e06d836481ff06244cf40e991ca2682009c0e901fe004a38acd8506f21c524a2c11306991fbe38786bf114112ce3f78d98808312cc020494183161cce0838172835b06b4399859e927f11cc16247f18db61fc249ec04f08f124ee4c4842d022206a23b9c989085a1dca49cc3a10a8d1c3e2a9870f0eed0f7e32a83de8a97264c0a181530a960e8c289442b978a2f3c2158986926f2fec1f749159312254c48a48d38876234a273c347104a138c4c0865509cd24d61a382029197232c4c84933803a006c00f86fa9263332431d492d913215d44c34927930e17a4493492b8ac63242493c57511311f660bf87d890f321e44c14729931a32942b185f088731ca421c4925800a10da491c07f05ae136a3e7cbcf0f9d247e4c68ca70aee23ca26ac4d509510ffe1ff83e8923b0fbc20a44339a2a10ca48dc5c71965246668b843291f723ec26d4917840a21b22b3ca07095110ae2b388f887eb0fd421548fd8f9e0f82419cb1f10662c72273c98109c2201c34784e691b727cc20241098212267a46bc32b0a69234e659889b9992207a3b6c12b0ed91cd64c08833086e12241f245cd886e176a29fcb1f01a62c7229dc8250b9a14fc2aa853a8bdf223446d87350bde18c444c4755991e1d52444cd151b2212b4213400992a200223aac537111a236c2b18ca70bdd1cc644d8da0826b04d423446bd9b321e346cd469f8f6a11541614665884e1a7c6c883791b4a19943aa462d809e11e200bc98f060a1af2009c01700261cc2206c1a30026103220ac62d08290dbe1b784148c5f18b4317469586de18ba1ffc08707fd0fd604383f48c771a5431d481f8d2a33ba1eac3d511ad0cfe19f88d687df30541f747779756234a335c19d0cd50c8e4448994833f0c8c0cf44f5903e13d21c3c3b3070d03ce07780f281e303bc07843c5809e0f121e9c24b07a5043e08788fd0eed1b3e1a386cf116524562ad879291ef2c7c58e88f70d711e4e4c484e10f25090612085ca8a6704b409482c2892f125c29949139b4a376c3aa48af8db622ba488c1a900d206ba487c0ef0fb117ae5fd85ea91f323e442b490d99ee33fa297ccf70a5d242e4c4855b0b72178a483c7d308090dd64c686a506e924164c4875308f2156c481c16f05891aa632e86a8920312f42b348ed87660eb41c38819132504ce099889e82bf05844d9815e86830d0446946ad8d5a234a46dccc711b504ce46285890b161b3c47640eb930607ec09980ea91f323e45fd48ff930a2e340c383fa906b2c7c58e88350d7123f607785a286b7264c1ad89bf06a90a26338828905911c364c1812b03861c3247dc2d900fd23e62ba8bdc8bdb17b429948f7800a20ca47ac7b108d202941f3419f8252067a02cc0590175080e36d889e830306041014809884e36422f6c57d0bd913d62dc84f48a3b32ec65e87350a391e265bc8983130a2e340c3880882b7260c0fd815a8577236c15d878891e732bc44648f1963e035458e48ef8cbe160a476c4e31171) (q (ReplayFast.packedGroup 6 0x1d46653898d0c6618e43a8843a90df1b6c437486d866a0046161858d006200423ecc2530ac11e9637588de820b261409581048b3b04bc3d2421f932613e410f89c70b3918de4c1808f0fb100e601c89828763252435040e1930a022423680e100d10c7618e8d0a83fb07f421f83b110d918ce3198637114632ca431cbc50dd50a6e3c286ad0f120a6a422c7850a6920ae08881e48fdb263c03d82f105fe0ba23b6c9930cf2220c2d34115980e04541f04769972a22821f7c11507dd169e2d389928537261c5e2842b033622d2148c29b04be0a444d045cb84da172a00fc023004a007c4c984190fd916f60cd876c875710644ca89870b7a20ac1d5476589c624e2357c6db0da20ea44c6898b05aa1ed4161455f8a6e157a31fcbe917fd17be27189608bab26444d3875d075105f6462817c8b9b261c33c88450b9917064c68ca50ac623ca2afc9bf0bdd14ee4ca819b1391135e42d87688793264436883cb0b5909f6368876484d3231435741e98dca09a444f4105820a05fc0bd41db9302135c28882150f3905f64bd83b304fa262a0b0c99103b626242e081e903c205840ed89890b8207a40f0855e82c3263c4e4875a813701240c1817c80d3262408880290ee624ec034887c807300e40c1815c812f025c04d816086b30ecc1d088b683b7076c4c789910e8d0796455898483b725fc1e48359131a26443fe85d503c207a42e089b10a760c6c4c981e503b6164419a8981121200043c9804f130a26ac3ae81130fa20d341e08202879326441ac898d0b220b544c0890913950d661e485d503c207a42e089b10a760d6418d899303ca076c2c889810caa13843c985d712fe2644431880104261d6c3ae87590ebe0f7c3e88405009e261c142863f0bbe095c462898b0f6a273c19a43c99322260429d85d503c207a42e089b10f26086408988010636264c0f281db0b2228dc41183df0eba1f441d48865079226124d5c793022616444a583de8427260427086550425240e0d585b48bab17544c8875a8bab07840f485c11391084e3e788010426240a29dc5b7130d116e4c4865509c208721acc359131a116c4c4831b1326164429d89811212122c111435988b626242e081e903ca076c2c88991130220041ef8985009e2624270865502a604c41e3834d02260d644ca89890da626ac2ea49cf930a0434455c3c70699116e2e081e903c226443ad875f08b509f6455827c9397122c3e149c9932a10b42554241845209023eec04f02261f724e3c67905910e26198838911590a8e18783c485070a8c141427d876625ec13e49c5931a329c03f86388b83261c2e089849297013c36c834c8b83252c2e089c50445169e2ce8a0f0b4d27160ed81e1129616dc2e28995059e016a4d3c5ad146116962a785a492970c6c4c9897f014a028c33388048cef1b4446287368567162427a426f856609bc33b898a900b269c4ca460b934224a433b405b8cce016c49d431d896a343218dc60b063a182c18d833512fd06ee0dd88f68adb06ec2b686308e4f1b4c188848d131d06360c6899e8c171c9c4c781e903c21ebc4ca8419132210143af43ab850a10641d5441f819601ec05c42e193160c1401d860a812b263c20f82f905c1023e04a808f02f5024e04e809302f514f64c281830a79126e4c886c90935102e129894b08151c9e4c887468aa3264436d880486771b8c19d43bf864a0efa15ac727056a262a01ac2c70cbe00d42a849c38fce18724e0c54f0afd26fe451888c937732bc401c88d100632f2141c233050525be43381f492b333ac47d888c898b264427b84c50b5921a64bf89830036007c01a895910d124264c0880707bd175625489090ba91be64b786f90ea5227604e889c815702ac05382e293731d1c4c84033814a00cc008417b930a05e44dc817a936f20b42a189b70dc61cda416c82d0dc222e24dbc543097e22da3e7c98109c2200432a84fd0a211da637f86110e250cf64588769067904560cd8987178a1f3a084c11502110c360ff830c934f20844d349b5930604ac43c49b38b1e000c350487d90fa041c163437d9306264c2a788c71272150c1be43bf87420efa4d8c253129612aa4d7c7e70fbe18724d6c7e70fbe26824d5c437130d0efe13483be916b26245ed8575116926a64ca83e70919269e49083aa8d6b138c35a422d845a1e624d2c8e311d218721bbc25314660dda4d1c99109fa26024cec11310b9266e1d0845909cd25962c6854682cb05fc0768164928f21846c246c7931a1c94363434b846e0d2c17049399326153c463825691bb265420c8319129d236e4638200857b008415e480b9302083c106894708f1200e44685ef0e5a32ea204c99511b610223f6c99306321e664c982c7056e1e62058c0ad01620b8a2bfc9830afe166a397c04f0efd1c864c9839b0459057e4c180ed02fe057a273c12f0e5d050e0a48143106626021eac3d5173e0cfc3bd8b7916ee273c5d04465931e25fc4c583050fd90ebe4c983af11b90ede4c58721076d0ed64bf803d0769117e41184e683972604232845f1016072a039c07313090fe6262896486eb04841ba40118022200a1f5c3eb07f1152e2a5898286ab046c1aa47098e12261248bc7471321004e007801287bf0f7c4c045e584d224e228bc309122d12ae4ca84ab08050eae4ca8517146508961338224840b) (ReplayFast.packedGroup 6 0xac410f8980856326444c789b1131a0f1c41188250f3e2644368842b060e16dc4bf804f13021f3c270845b0f26256c0fd851d0426277c0b080050c0e197a128c98f13222314158883104a114be6ed852e8b4b190c2c285a4856326443ad848d127909464c8898f04a2125c3ad425184a2263c3468991064a0ac4353845e8d1b0c941e0804f043e2602201c99102de16243e14251864a263c4c8875b13921a34192898f0782013c4c0821f8b6e26443ad89b10caa1384400845b09b224f428e82c90fc6087c12884028d1b263c346842d10411a36192868c914b16dc3c982190f851a364c685e513220ac41e08823104a22943cf842b0fce1f7c4c789b1009e1d742718157130216dc32a84e108b6002426c851d05921a3430e41ab835623ca410c331104212aa201c4e1080626c44e4842f008a1e7421b825d043d278602786d90d51228e4c18b770dfe228a2afc8990abd277e027811302ed277648083e0897b013c08984bc93b712d431549d982261aa24ebc19b02c2108a441cbdd110509be4c9820b0cde09ba07bc0f706b50c0649483008f2b169c142879493a7231427188b093a301bc116407180e2127a0a2c14b028a12e24e5cbc50dd527064e084ac938f1d6449a49c18d4234524dfc239083201ba4ddc8471357263c18280790a8d18ee48d863a837f2f740df8988932f32444cb49a799321a424cbc2bd13761bfc2be42bd9922262c65789bb111a0af42be418d9a1634341d882fb05e60632460c98f04721064175806f103d220e3f489968e1f04441e386a88d231c3c44141bf978a1a441f081bf110d1c1e47188c111651c1638287070b590a8e151848085d7263c11c841905d5151e4c7823908320b8a0fbc12b088e07dc2a381a5034616323dcc4190da6101a249c3ad0766124c4c547618f7235e231dc89b0ec218ea4cbcbe507c11c062148425133d0f6e38083da927b1d7c4c8492193060e6c0af48a991ce22a248fc4fd060e232a101c2030b161f0a48ec76b0e2524362c488b091f7060c024806491e7064428c41eb841e19540f548d987ce1ec23f0cceb19da17c467187e119210d961b289f306d10a0e141898a9063260440084fd0caa20c22c9c8d5125e1f9c2c9487d8be21f0447d47e3850a248228ec5d711e6178a272cd991122366a26dc4db0a3a262c2bb898c80ff01fc27287e28c6724c443e86329147235c2be4883913618ec43ec8a3195d215e4b08992908f00cc161431f888e0c7c1c846659326167411645538aa61ddc5c688448c8f35bc68186470c9e264c6c28cff11b224344088d991b361bf433283850f711aa6441898487c32f141f0898686bb18f43278d851136340c1ae8d1919fe204467587a7111a1aa46578383193215f42f548418afa2e3446b43e1910e0f842ba8bdd0af9037e41480df06c9207e373865e8bfb17f4347872a902f16142e947bd91321c4c2be47b9895a26cc68a46bf8afa1afc29846d78db20f0c45b446f8236263436b846e8adf15bc49e425984aa096428c46358dbe18d23d2c995088e14ea180c3010f7a1ee416447a3908a15f221cc439086d1a9e4c8875c86a7225c1a986a680bf2f9449b405980be0162195c32b0eee2e3446b47898c321e921b7c56b0dbe189c2b6836e8f0b15ac36f86270c6a0dba31dcccb103d18ce665863a8b8f171c319470f8b8e32d221dc43b0c650f865fe83e087ab0f545e9400b87aa002a19fc33f17a51b7e19f8bd48ad70cfc00545318a6215aa356c53117a1154e3c285528c2b1e1430a432b8656154a2e6c8410b990386070898880d301a44c24035825600d231bc63713090d2e1a5898e8b3b0e6c423453590fa262225ec59d130912ee2a2898686eb24bc3d1426b8e8e2642019c26b0065048e091837481cb04a40724303897626020fec30303f910ae4d3899086ab04741aa4013826e004a029c0530f0a185419f86ad102e1e2448f842b1239014e4c88981130a12f409587af132a1fbc64884fd0a6a066c1068053119a161436881610846111c24887390dbe1b6419880e08a6b260441e8988897b26043c28615067e2ddc3878bd5102e260c5c68535097a260c41e8990897b26245ee8635123a215c25e81bf17f62f945e28bce92fb260c32189c092bf2e540df88a08f4b189c3d2436f91be0dba3d2c7a506dd24b61958614923f2f545e8856889cf0c94273456d93122f6c2ba863e837f06fc33f885b0ad9240e11982e2902f002c5ea862682cb0eb40b247ef8f0a185419f800b178a2f4c313862f0fde1baa2bdc0030edd036e40b80db04f5039608680e4881f103c2bd47298e52262a2aecb1f0a5a2c72185c97f0aba0c2c05f48f3930a083c08989968af724b44af4461931e0c1423082e3047608e43ea4527918215ea292c5250a4e368a0d9c1b313252136426898490fb2614106819b027a23ca35bc03d0076166a24bc87d132906ee44c84970d6e06ea225c903089521c64c485b70caa19c21c1cd991b36224c1c184d71306061c4c242bb923e0aec446460190e2180241cc24710710d766c28d030c8e346c327881106ba1e9c25686a91a2a252637e858e9243248420446e785ea0bbc41345af8dce1bc42d7457f9306047c08d88d508ea15fa479c98513120f0407041f1840e190c0f848b591c222fc45d48ab8db20f0444f488392fa0d3243ec3251391))) (q (ReplayFast.packedGroup 6 0x12cc272837f03550d76647898b131a32942b188d286b321144c5898d0ac63294647857d11321ca42fb85f90bf6368c29c841b07ea12942ff8359071d011602285f885f332642e042e78dd21bb42d3427f873e145a022c899008907de37f885b03ed07a62958993163e2c740a1855d0a52182a05ac9910ff61f7c2d640739316113c4c1803b10320b1c32f82e700e60be436c88ed016a07a413f432f8b0a142445583310f9601a20a4c88d02620524011835c81cf0cbc073435d906a103a15dc2bb19d50d666cc8d9b0ed6050c3c642b5994a263448d82b4861f23dc49342f98e120e1c01c42e7889e23ec16342bb8afa059644c8131993632bc15d412583f600ec0b24025824a17c2011c025004601fa092c1250262136a0a4c14902a6136a00dc01b003a01fa15ac89b1256269a159c9950b8a2012151c6e7002d07de428871283c315f40f041d78dce0b92022c7290bed004602281d70022260c4c0883d1321075e0cd898881eb263c41384170cbe01ec17c82e6802301140cd899101ea26044c481f7002201140ce89530f26075c25e40f581ea262c4c480111032231415988a50f8509463f3837481eb26244c08991002209444c7883101e909464c8874683ef01140cd899100222634128898d002207dc4c78981091203d2128c403131507de4c6855113010046008899083c3226439441ab9b32366c25987671122147a0b7cafd12fe22344018cbb197a15f415a872d00b320d418b4011808a01644c586d10022262408881ab02de162422f41ab83ae0782008c98109fa01644c586d1118a1d1c4c78045033a25fc32a81fb054626341878325002205bc2c4845e802319ac0eb8161033606940d180110fba07dc15f8247064e0d443c98567073608ec12984310bbe06ac12884ca86a3188426a430f808a260427e80590caa262c36888c5033a0c3c0b7858908bd0c3e33581d7116622c4322819b13c2044c3c9856712a217841a8875d13a6055c24385cd0a310a8e0228059033a262c368804f061e22ac0eb86a902262174151430f8b120a8e4c0848b08bd078602788ab0d5101660228747131e07844bf898d0f6a0c1401d81fb00b205840d1896883c31d1c4c78045009e1b6c4c08489054613f44bf83050076067445581fb03ae1aa40898111020e262432a895b08ce07840c1806d058e001421b856685c3107c4bf42a38b12260424587c2843f0c944cd41998f6a211a0c8cb8d11ad01164c88747132201140c88199043e25fc15182e113050a8e02288311311087e46385a4808b01144c841bb804223da029cafd108a25fc2be81ba808b087c02980451306190c2a78983118e1fc42c2859b02ae0a8c1da405380a62642170c1610845080e4c5803b060a08e417089e5114d03d64c48953056616dc40c897f007621c441e845b0592001442783b3074222943e140539302014c341897e80a7087c4c5898f008a20644c482b3131220f432a85b712fe00ec4a982890f26001443b884f06b205bc3e14045808a064440b8991008a25fc3418831131101164c0898f043e25fc0278053008a260c3218585094e055c1da8481061e0f144c886db08f501164c7898b0472106418c830500760b8445389e5131a27fc0228657139101164c485b70caa1384205804508b60b2434c879d127a130c175405380a6264206ec0c90cbd014e027898f00a6263436d847b1306087c24a83b301ba044423f86a70eb224d410689e081bb25fc4c589830076263436d8305131216dc32a875b109e0d740028233086e09ec2b380dd01ea044c1b286d911561624101449580a626344c7897f092a087c4c5875b06ba1b6c245868d0e911256341898888ff195c24b447b907a2624216882108f6233a1aec4e10caa20f42db897f00760c941d084ab109e24942174053932225fc10f898b131e0c1402983b3118e05f44bd89830466213c341898880a7087c4c5898f0bd636b42bb8d6f19c625fc0298c910c2a34843888ca708fe18e408d811f02de055c32b84af12fa11246ed8b8d030e0cc44108b95114227241298bc50dbe26245ed856d19ee2f3c2ba85b7107a2f9422d8b79126e163c422888b06b911fe690821f1316263c2f58dad009e33dc34687490dca0f1424a847f0bd20ed43cf89830b0a174a2f4cb8d19c625fc4c580530aee329c31c84af09fa0f1c4c7830519222bf430a898917b615d43ad883d12b6376c4c18b79030e00ec2a986df0ada0a0c3bf88450d721fa43288be51116226c3238ceb0bd21b0a40bc817130522960b78448909f260c27e897f060a256c0fd815d0cbe01ec05c80cb0f9d1c4638886a7138d1e7e106870e8e9324343e1468d9042094c21688a5131117ae02783250bca260c41e847b131117a62f58b0d0bd11a0e0b084228807264440c88e7080609a2328c18715fa18545ca88a1126e2f9442787e885631944341421f922e264415886d1118a087c4c4842d131e208448688b102de117e3e189908563087c1588989092e1eba158c98f1299087e10f891684a31d24289421f843e260c4c8883d1301087e4c882511062087a128c99104a21b4446284030d4e117c458421f9322094436888c5131e087c2168821121a22c40b787c2843f26443ad898f043e1064204893c843f264412886d1118a087c198890d116205bc3e1421f931a0f1c462898f009e) (q (ReplayFast.packedGroup 6 0x7ec034412d932a256c09689890112068415b444d889a26443ad44d5801a263c22889ba897b04dc006898f0f6a11444d58774896f1c04177879a895b35c41eb85f70c9e137c211441b87d21c5c306808708360ffa254c90b0f8506864c78995083223740d0806e894b33ac23f418d9b4a1b74408807701ff063400180fe88830e3c2204497810e0fd224ac2730e3911fe1eb8cff0c9e0f7c23f4493931e0c142a3444d8022264c4c78991130220f44c4899509fa113446e875e890f004c4234481934e14ba23fc65d10221df223dc9a719320f5c657864f0cba0e3c1fa80870c1a369436e881100ee0f146868cff0f822562211cd7908450bf64c7807b05fa127a237c38f1b4a110622083f4887b0e3c408843d07e905d60ba808688bf100c3be44418c1a021a213c38f00ee109c1ff443d8d56021a213c6d5010d108e6b8899307d21c5c306808707ea106e20d837908051086652898d0c7224ac21d40ff9a16343435082fb05e603fa06dc98b191e036a20bcb8d11ad103e2fd8da28817109c6c944038f4e19821f4c7a71b250f7e6828d1a87af340c32043c59a06346a1dac56b0c510e8630c8628872f15ac313438f9bb6183a1b9cddb0c25021e6ed837280170e3c1ea877b172a21143bb8bcf0ad2237c445889b1a06346440887a71b222f944438c99195e22346758cff1a2a12b46bc8d8d1b4e14e4252800b0c4e18bc21d84af0c7a193c331841b07d2021c70243898f7226520eec86b03b909be137898686ef27444c7435189da0f120e7c4c1039d00d601a8982824b04ac0924345937e263a197c35113110c46415898486130e6c24942f98e1e261216fc11d08dd0ad649e837684ff11041844033887a09fa006c00d00650ace31d82b4854f154c35642a3881e1d52145c28b07ad03de07b879a834308bc0d0425b854a09420f4c8c510322c7c58e814303d214a4497825a821f199c430810f050a253a128c251131d025601d8094850f0c6411a834505b9037e088842d078e263c4bb807901bd01a64c484e10caa16dc40389090e06065c397867d0c0e0b1c002843700d106061968838812b0eb40af81810129094607a84170545079e48182c683131fb40c441dd90c223742d341cb9316323c17c414d829a143a0d7c98d100e16c2099c8a9131901a62b3842f02261f2a008c1e700d2264400887af132a1d643ae81cb0266079c3d7899504a20042099c8c50da20d1c09988b10cee274c36c8331059e02244ba8839022210b41cb81a1041a260440089e1076a244408181ae8397264403489810eba1d643d78995100200444c686c90396077400841cb918a0d1c45889d30662122c0e5830c84a3111c4eb40db9932036a0eec917131e1ebc4ca83250f49072e4c886d1118a22c44e988250a060cec37785d481b71704675401183ce01a44c8898912f216dc0e589810f9e20c440084fd122e138432a81fb076a1d643ae898f0ade04ac00886d1068e10ac0b081dd11560c1c30381e508ce197c08980da812b263c1828239050e113c153807b0129072e4c4899112f2079c034898d0ffa1b243538981076a13f405a804f00221d640e581130fa222ac0ee86a8839726244c0865509c213f42db82510f2612a44a887970f22187c10981cb0c3a19e425b42b18966139416f87aa83cf260c321854f00d215fc0f389830b0a190c253899100d21b442a7857f11aa094415988190eb219b445a85c311ca260440084fd016a10ac3ae86f3056220641e489a112522162159c2b3064a100c29a41e79322161436889d30eb9073e0bb84670226083c3a941299312250c31140db924a159a034c0690b12162c1114069932201a43a340738cce20e41614069932201a403981fb131600ec2108989041a1b6c4c686e50566263c18282831312044421683c70e1e1ed4205804d025214cc433869e80e726443a3899100d21b9436d898d02c2174c01e8421131208344c5898f060a0a0c15983c70f6a073c205406987be264444f86d908422624159898b1302200427e842b0da60c44183898f03ce00ec06d898d00d2206439b896102fa08cc0fd812b02c20834082868b00e501a64c5803b00d1036e4c581e70076227c36c82b311ce01a64c4842d022204ac106819b01c201a41c480da83cf263c4c482b3085a260c46388cf03361cdc198882107420acc4c488c70e6e233c216898f033620844c4842d0222079c106832e8743263441c81e70741108621085891322162c3e14421884216dc4c882b308461d744c0880109fa15441da8311131a013c00883a9078e07744ec885c8847108c4c5842100762644159898f13021f3c40081fb076a05840fe868b009e0044061844503ba035425c865f082e1b9c00b86d2884704ac210c991130620f44c041cf839e04ec09b869e883f263c3e582330dce0f641f682e4881726244158069009a0682201c991130220041da844700210f7e4c8875b132a0c944a6898f07be26444c088010eb626541da844700210f7e3d28988878b1e542d1401b803617c21dac98109fa0f7a1d0c3c71312083438d839e81cb068c072405f93122f6c2ba805e873f26242168111034224ec07080690cce015c06f4397878e04ac384430d931a1b342d8824b10990c261cb842106120c321c3cb8d0f4509d609e83c304ea0c7a1bfc13119d50dd6183849a8357) (ReplayFast.packedGroup 6 0x1d6c27086db131e0c14403849309421044385847d08521d742f784fb09160cec1f98479007a196c05e80d30a5a0bb430e83bb13410b666b7864f057a33ac0b28b1f163a1dac29480d10ede0b621ddc9290bb90df640384fb0916202a16cc3b105b1082e0d2819d07ce199c22141bd850a054e105837c823f07dc2be411b840e06c40d2819d0eb613844c68cf707ce199c22082850d76082c2c7876705b101f60de81ae804b32945e28b0d125a0cfc5bb832b0dd6237c648888b1ade231c2a781b10eb6338c3c48421095e2f3c6c284e1131e26344038cf70236047c27d848b07e62e340e980cb01a2235c1be807d0ece07dc43f83b112020f8419884cf113618f464c853b077600940a986890a9505664c18807023a047c245858702b2202a1d2c73d0f850bee36c80e085e7263c18c8b770ef62f1419f830519c636b44c18ca505d6124c23e87590aa61bac5e7878911be1084257875d05e61fdc421864c85e70eac17982fb06e20e9444b43ab9ae2338c4c78cf71a1a18f43ad864f11ba01a447e83aa80070bcc00144b586620c6442b446f89ee24fa232cc9116ee260c652898d19ee301c2a98845022a0acc64c83d7132e0d1a22fc757087b0ec417a42e385ca10f41714399878211641cc444d8eb2113222dc983118e153c4c7841909c2067422883e700021104226c75d0a85110e4c188c70a9e263c35b844108a61072220c98f0456180417282dd087b11f421e42d99b0a01dc1fe865d071e0fd4043860d1b4a1b746908810847b0bdc25a82c70a160b6441284e3098613dc239418f973e2e840c7823c887b260c0d885d90ae6108e261843708371a6444743cf826e068c3d843af919a1b4439c40e99306153c40c81b1116e149c324864b01d10eae40882b300ed0d1e3278ceb05790cde20c84510811040e088842d01121f2c0814323926218cc2b187f283430af43bc8d6f10120de40d0431b8eb2150c46a881b09ea0c6a0b8cc8f19ee32942988171113219fc39483b111290c6e23a87c282eb0de40ba43098752193217ac65d00ee10f2178c6670a750af667b8d8519fe0f7c40886dd0cc605842204025992232944c689890aea2f6c2be82bd113233ac67f83df07fa19741c783f5010e18346d286dd0866009448c429f9306264c463854f040e071c40d81b10fc611d414f86730cf21cac21b84f2853f264c3ea88250f85000e11c841909860bec001829e856f0bbc17a899e853f0e941a940258b1e00942fb416586562f3c4c48bdb11fa15d4298816484ef323c4c4857517b6338c5e788fd193217046758cff07be04b44088809047e198c4894261991e262c3aa8ceb19fe0f7c408823f0cba0e3c1fa80870c1a3694404877909be34343f2887d0bed08f64c784190fd612dc3894237931e00343da84bd11b1084e4638207131e0c1424982eb08fa15cc3a58337098621244258843125e10dc45b869911d210e42e841a18cba11ba0b0cd851b4a369c6cc8d9b0dfa36341c28760825f35c4211412d99c6263c3bc84df1a1634343f285f705ee1ef439440f79ae2106c4c94011802226443a340f580ee193c40880699ae2264c6c2837908bd018636184a4802301844c8801113260c644ab4061889a260c4c789910022264c0308203025a260427e8069025e1b444ab841900661b4c0b087af08560c8c07b807b060e110c11e82f101ea0f0c260804d03410586034844d130604bc030898f0022264c490812d08321b4c07b896d058d01a64c8898109fa11344c1898f0022264c03082030da21b4c034842b060e0c6c038415f995e1ea423f4069802211344c18993131e264403489570832018410186d10da603dc3ae8759068e1cdc1d9815f089a04ac4c1415f82be00d2096c44d1306263c008899300c2080c0348991131216dc4a9898109fa200432a84e108b6175c2b7812d025e24841e186d1039e060c2888213000a0b1c03d80cb089a260c4c884fd03f6004411b8992825b26444c489810caa13f403084e10ade01a42db8915100211344c1898f0022264c10186d1075607ec36980f70a2204b403d80cb02c20c2c215412d80d211344c1899109fa07ec4ad812d09c2254c00889930cbe0b1c0e780ed0db223e441686cf0eb908de215831b061508b61e3877e81ef263c4c9823701ed01864c8875b045a01a44c88133132a263c008844d13061c844c9839b025e0f0400f898d0d4a1b6c3fe88e70b6a0c6c0fd80e51346111c01a831f0e0a1b4c030848c845b01a44c686a513221b6c3fe88e70b6a04cc2268011045a263436d88e70fb6162c3e1422d8a021cdc13b8705053e09843768465079e0eba034c011132601a418c89950f5d01a63d7898f0022264c4ca841900d2262421686d3080d01a622689830022263c4ca801f132610644c8806904061b444c084fd0b6e195427081fb12b60c6c369842b080e0c1c2178625024e01c437d4069932201a43ad407180e2263a096c99109fa260c008899303f6256c49940698022264c18d898d1322263c4c0891f089a260c008899500d2264c20c812d131210b43698406825b1f3c0fd867c80d300444c9831b131a26444c78981123e00444c98995083211344c180690db21a9c3698759068e0c24116807180f601c43b840699322263c4c0891f0022264c4ca841909fa11344c186d3025a01a4216840680d3))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc211413995fa0c5a08fc991023e263436d83250969047e0088981131a264401286c506fa1d740d281a30db6266c2f740d5802207ec095875b13021384403850503e6164405280a3041e0df433381971362196406a875d0ebe10dc27187e3127103366c28cf708f2065c02784b90306117a03ecca5131a122c33d8c91193232bc0b7402f8632263c20c84e1100e0b7403e86590272065c06684fe804b264408f8ce30022301c586892d16ee0cac01280a513221d6c4c780a305e20dbc36f856d11be10842578981131a00bc3ac8b8d11ae34842ba8ca519ee1cac1be8afd079e1ec419b813d178a35bc6d68bcf11fa0acc08d83d7068d047e08f85870b021f0a08fc93d002226044c68807131e13844c8875b005e009405280a30cce26c406a89bd118e153c3f181410022263c4c8875b005e009405280a305e203546b78d2119ee338c6038b0d125a2ddc195836f0dbe15b446f8421095e32945e28bcf11fa0acc1eb864f171a235c2ba813d1b5a0af408f8cea828307cc107837d0cb206b421b875d0ec9047e57e811a81ab1064204893c804b264401285810b0e1f0a012c011005e26444c0898d131e035401282bf05821dd43d8837d0e561d62012c0d5005e004404182070a9e231c35b89910eb626044c686db131e0c1460387e308121fdc20c847d0182047c27d848b02b219ec01287b1027a36b208fc72b0eb1035601780110106081c463854f036226444c0898f127a02ce3ad84e1131a1b6c40387e3081213cc20c84370d3224e4198882513621cfc3e1848b035d00be0d1802f066a000405986a70a8502ce67b898d0022301c586892d16ee0cac0cd836f0aea1b7c43183ef0842329408a891b0646338c15983d71a4202cc6b7864f131e26443ad802f171a235c0d18335065a08ac15f81c903aa16445e281c7033a260427086db100e0354324864b15fa047c196822b057e26346038b0d125a2ddc195819b06de1b7c43183ef0842329408a891b06462f145ed819d0eb6002427086db060a201c24584730cf60cec1f98465007a0b846d685cb0f02092c0d7871908721a1c0e983ba823f046c67582bd1b5a0f042e5824b0eba1f0c27183570246044c08f862d0699047e270898d100e180c4a2879d009e0fcc0d781b9042a16fa08dcbdb0262059408f889881ab263c11582bf118e153c18284a703621104142841d0a0e11f421b82e90d3224e43dd8825111e17cc34787c2816700440d1802f066a0cb44c7822b057e26443ad8b8d0392029467b898d180e2c344968b770656066c1b785750dbe218c1f78421194a045448d832319c60acc1eb8bc517b6071c0d28d211b0a2604004830506f21064385845b068a0bac250839901561924325818f1b5a2c7457e816519d633fc1ef8811047e19741c783f5010e18346d288090ef2137c68685f70f7e0f6a017c1c7002226044c68991005e11a41be80b30b021f0a059c011131a26440e3802f08d208440fc8cf7180e2c344968b770656066c1b786df10c60fbc2108ca5022a246c1918ce305660f5c5e281a5034634840598d6f0c9e064449e898d1322071c0178981100e153c2708815118e0044234837d03f206940d1819d0eb6263c35b820b04da046c0a083c108b20e44027839d0726202c1f284ff08a6035420e87010bcd06464c8875b1a4236144c0898d001215d4671898f161a33dc0088c070c92192c0c88ceb19fe0af41ef8dad10220f04192845907221b741ce866302c20ac41b983f5010e14e46d08d8d1af21de468584c71a190026474800883232bf45ed8ca50262059444c876b028607dc0c8857c816700444c0846906fa06940d186db06320e643ae85ee80fb263c20c819b033a0bac25087f5085e087421b84c3083500be4c8802f0b0e16043e1402f99ee26340088c07161a24b45bb832b03360dbc2ba86df10c60fbc2108ca5022a246c1918ce305660f5c69082131ade193c10381c7178a2f6c0d281a313221d6c463854f1b0a263c0d8826d00fa1144167811b08b200bc57e87570762197403b88110dba36941b983f5010e14e46d08d8d1af21de467f8ceb0262059444c876b028607dc2be8b8d108901f635380111302338c4c88207042635bc2a788c7038e01f408d83c1034a068c22c8391072606c467b898d180e2c344968b770656066c1b786df10c60fbc2108ca5022a246c19182b307ae348432781ff03f22f140ce875b1b0a13844c7830509c606f41f3802f0eae0ec432e807710221b746d2837307ea021c29c8da11b1a35e43bc8cff19d62bf40b28b1d11e2050c059870106a2101c1d18285127109b60d283250cce0b3c08d411f8ed6050c08f41bd800206f4220411b931a1d7436d85ee80fb35bc1038cf7131a00446038b0d125a2ddc195819b06de1b7c43183ef0842329408a891b0646338c15983d7034a068c0ce898109c2264436d898f059e122c1f3811b045611046d68285078209b42e48391049601f2109c207034626044c689910632116c16782130b021f0a109c1a3038e069418c8399131a081c0ce88c70a9e06c43698212838f33dc4c68011180e2c344968b770656066c1b786df10c60fbc2108ca5022a246c1918ce305660f5c5e281a5034606744c8875b1a422604270898f027a04fc0ef813b038e1dd46d684510cce110c324864b15fa0b640e381df033a) (q (ReplayFast.packedGroup 6 0x98c2a7898f060a10643fa82eb092620fc421847d0a2a192c12189a513b500ae6b78bc500560cfc0c380d70b2e1da403f86eb179e18e446f84af1116226c017828507b214544b181d302221af45ed88fd08fe01f4675402f971a24b43b48bcf08e6123c4a78bdb11fa01f4675847f1b3200bc3ab402b925a2ddc19586df171a235c3f7803d15fa15d46718ca5131a26040088c07178a1bac5e788df0842222c257802b0c9616540d58ba11202221c1598c9908fe32bc0a48cea80572ddc1958bc5179e2e3446b898f060a0b8457e854f0aea338c0088c070b42029c14284130a2a11f40e980b910fe07dc35e896b113624040ca847f110e1d8c08d8cea804f26044c68011004a264436d86a7088e009c266837d0bde16043e14027804a00442238991131a2e343ad8d2113021b6c3538d8509c215d44c78ce3161a201c6528cf716ee0cac46b80271ade00ac0668011130233dc4c68ca5100e263c67189910aea13846c28025088e1b6c3538d210eb62c345bb832b171a235c0138d6f005624b436f843f088a275460381c5178a1bac3c488df084212bc0688011180e2c345bb832b125a1b7c5e286eb11be2f3c10381f9171a235c463854f1a4236b42ba86db060a260427d848b0b0e11cc33d833b08921b4c57e83f3096a22ac1008c911116029c14284130a2a0abc23e81d311361ffc3b380cb12d611fc0fb819519d624043b18887023503462f785810f850336234837d0bde16043e140a796ee0cac49686df0dd6237c5e78b8d11ae253c24788fd02360acc675847f1b3220ec017c361005100ae586892d0dbe36b436d8305180e04fc0e685ef09f6122c239867b06760fcc648803d0c0e1fbc05e80d10a462f143ab81f710fe1bac5e789010c72237c44384af056632640af4027927a00444c68991004a009c0fc8d2113021b6c353843f088a27542238c0705e61d64234854306fa17ba013c98f0832231c2a789810db61a9c223800909c20c14403813f026e04ec0e687430e0e227c2f78451104a20fc411884309f6122c19d868f0fea0d1417584930baa0fcc01e865308fa098c05e851501a2192c12189a5047a18aa012c98109c226344c886db131e201c0088025130604ac0fd802719c600446038b0d125a00944c181fb0b7a2de4195836f0dbe15b446f8421095e2f6c4c781fd007604ac0c38d210aea26441828ca519ee0a6c0d181a505662f141eb821f1b5a00ac0528451171a235c2be8899026233ac67f83df102208fc0178983131e1d6c15e8d6f0b06128421488c0805f264c00f8125068a1bea015c025130600ec0fd812b131e0c1405d807b005626444c68011004a260c0fd81a3034a087c6d68cf719c6301c586892d0b7a2de4195836f0dbe15b446f8421095e329414d82b307ae2f145ed81871a4215d43ad80a7130200444c1812b03f62054362819d0076263c18283190e1a056c2c1802f069205a41f8836a814f2e346b788d70c9e0aec15e402b9326007c09286fa804f14140f98591014a028c053820f06fa199c4c9819713621d6c3ac84ab0e5610bc21b875d0ebe1f0c25d86990e7e138c3f1879d08ae095c3d988c3134900964c8898f131a00440128993004e04ac06a89930632263c1d68557029608e420c835b01ca07f401d812b131a264436d8305034a266c08f859103aa02940a28451009e11341bb802b04f6233433d833d019a128208fc01103f61b1410880c7017903560538504804f26440128027127a263c4c9841908121d6a066c35f0f99029e4c08011014a029c16a83cf06fa1f0a053c38d066d009e6c2802513260de46b88d2119ee26340088c07161a24b45bb832b03360dbc36f886307de1084652811512360c8c67182b307ae193c32e8bc5034a068c18c898f08320c144c080a7073236b40138401071e0fd4043860d1b4a1b744088077078a342c6868cff05961eec1a58ceb106a2bf40b24027804a029c4c980110346069418c83991b5a36141bc8d711a4233dc4c68c07161a24b45bb832b03360dbc36f886307de1084652811512360c8c67182b307ae193c32e898113221d6c01340a79b0a00944c983791ae2348467b898d0022301c586892d16ee0cac0cd836f0dbe218c1f78421194a045448d832319c60acc1eb864f0cba068c4c78981027a04ec6d684510cae009e4c7830513260bac5e28b7706f235c46c28ce3194a33dc1c783f5010e18346d286dd102201dc1e28d0d19fe1eec17b8ceb106a2bf40b24025930226444c68011004a04ac0fd8027033a07cc1be872b0eb1009e012898d1322263c06a80270b0e16043e140278aea2c344968011004a07ec2de8bdb076a04ac0c389910eb634846c28981131a002427086db131e0c146718807194a33dc60381a3034a2f1419f856d11be105421084af023e16440ea80a5066a2e34228866704561da44cd81151b5a0acc1eb802719ee338c00881fb0b7a24b45e2833f0ada15d45ed83b5180e237c20a8421095e329415983d71b5a263c5c681871b0a26341bc8419024a124c055847d163a2bf418b857d113204c46758cff07be204411f865d071e0fd4043860d1b4a20243bc89b30ae61f144b988430a15009e6b7864f057a33ac09888990afa0334053864b15fa0c5c58f8b1d0a5206ac013843c814f153c09c84e1163e2c7429480a701560ba414285070a9a) (ReplayFast.packedGroup 6 0x338c1ae8981131a262c4c88afd0aa604540e58ceb19ee33fc1ef8563194a323c2ba8bdb076a1a5431c888b12620f5c6908811047e260c36586a70eb22e34422812d1012198c4ea854301721d7c05e898f0eb6067400484e1100e0de425082b504fe369401785390e2a35ec06a87590a861d7c6718bc503362f6c0ce898b119a26343658cf7180e070c40d84750f86138c35a83570aaa044c2c7894b0bf2120c2fb82d70e52063c2f640d583de20541be8659161a136410e86b502e20ce4471855d138503466b78d7902c2363401785391b42103c37e83830b1e0112066c65912b901162be8044817b2634001898b130626444c088cd0d9604fc3a18825104613dc3c187c2817333dc652898d1316158c6478c0716ee1dec19f83970d2a18e467184af033615b446f835d07ae2e346d68d850cea154c422811504ee252400b40a79b42103c37e89708133338c67b88d7025a35e46c683591292368203ec92d171a1da2017c373092d005e6528016804f13844c68d0b1a1a1e443c787bb0cb210dc2868489035d005e0e580068017361433182bd071e35bc0ba83f48007000c4c88746800f361467b82b300ee204411f8ceb19fe0682001c981131a201c008898f060a264436d8003131208340cd86b3002e260c09581fb007607f426687b1088a1b4c35380071326002c1aa88e70d4612fc111827d10de0b541d98335136a08ac01382508017263c1828011002e260c0fd81fd0256000c4c4820d03361ec4222803b130226344c886db099a164436980071ade264c46586a7071a028c0528d21030e2f746718c07022210b449d805b171a038448884070962173c17d83bd0826022c5e2853f01f601f42168d85130600ec5bc8b0d131a201c6528cf7091613ac1f9830d0b5e092c34c878f037232441b386311a1a2bf404c802f00fe33ac005407d8446138c16a81c107661e2c3c380f2804f0ae413d400b801633fc43d8524802f0044001898903361acc4c689910db6260400b835511ce1a9c013401780062624216898f002e264c18c86570711009e25f881c804b1b6c4cc40178022000c4c4819b041a10b408889110ee61acc4c689910db6263c00b88c7085a04440cd820d0db60c1409f8743096a22ac410810303c6073401b873b0179005e00b85870b021f0a00bc4b505f6227a001c98d13221b6c4c78981100e1384004800306aa1a9447386a312a604cc3ae83a50f86112c39f875b0ebe223c02784bf130616e42ad843704ca1c8c30d890b0cb20a4c14686530336044446e89a10d52264c46181c08007263c1828025088a10fc0018983025607ec01d80a70006260c0958981131a00944c8843f088a263c182802703b21b4c3ac80b9009e122424584b904461cac12882d50a8a0cd411587ed0cbe00141778437002e01f417440b999c62c34496800316f20cac36f8983030e263c4c8875b0022009c5c688d70fd215a41cb8c0711be105421084af060a0094222843f025607ec01d8981131a201c36d85910da6001c6b780a3014a199c4658d21088e36b46c2800909c215d46528cf707e62bf41708bc51202221c159802f19d611fc25984e50d7a1dbc0d582430c42074c0c1892f121e13a2053c993000e1b4a03ec28510a500be19588d70fd22404443898d100e32940a48131195e226464c857d19222f6c378830c804f000c4c1803b002207ec0958025087e11142238d851322263c1828ce3161a26344c084cd102a08341be80bb00f62f140138d6f0632160c0b58169083e197a013c011180e24b45bc832b0dbe15b446f8ca506de1084257875b130607ec0958d21131a1b6c3538cf70eb224b45bc832b0dbe15b446f8bcf11fa0acc2718bdb1306061c6d685750e560b145c688d70afa22640988ceb08fe1af43b7832f0072085c4564007930623042c140038022009469084471b5a10fc4ea8d850aea26344c7830519c62c344968ca519ee301c01389931ae20de420c82390632000c369838d07122e341a280ab129e063c3b48bc5163a2f6c36f836f0dd62f3c57e831711be23f435f842112360c8c159802e8007009c4c98319131e08e420c8025087e1114182800303f600ec1ad80c70179000e0138993004a3484223898d13221b6c21f844513aa2c344968b7706561b7c0038003002207e46908981131a301c1be86d305e611a2001c93d002207e44c98319131e10646d6898109c20c144c68ca5180e0bcc3fa834505d611a440a8bc50eb208343c486eb179e1cac47e88df043a171c48d832300060eaa017c89906fe11fa015c32b125a1b7c37588df179e23f4159811b0949001e586892d16ee0cac36f802713260c644c78239083200440128d21088e36b44c0898d13221b6c353844513aa0024270830519c63294603813f026e04ec38384510fea0d141758493178a1d6423e87890dd62f3c46f8421095e0eac3df87b708c6001c00487b70f7e118c3dd84e10db6201c08e84fb091611cc19d868f0baa130c21b86530a920a4427440078e560b142b985410006001c17140278022009469084471b5a26044c689910db61a9c21f844513aa361400484e1131e0c146718b0d125a201c6528cf7180e153c463875b171a009c2c881d103b2078c05280a30da6232c33387590a861934383889f115617bc245867b06761a3c1f98c91007a194c17087ef0056))) (q (ReplayFast.packedGroup 6 0x237c03e835d022a0f5c0e5864f19d6197467f83df10221b746d2802f0a721c546bc812d171a0c5a00bc9910e8e338c652898d0006262c2b18c8f0022301c3af875b0012264c18c898f0832101c21689890aea00fc586892d17b60ed434a8639095e260427082531ae21d643ae81fb0256061c3658cf71b5a005c4c8875f0eb600244c983190e8e263c20c8407085a00fc6c2800319ee34845c68afd0089005e266881506fa1d4c3e1872b0432009c3a78b8d0c7a2de41a088d70dbe272c3f488df11fa0d740e5807719d60ff467f843300d100264c88747131e1d7c3ac875b0eba004401f81fb0256000c4c58981131a201c46280170012111c3598325091a020c0f987e3131212ac4d88591041e0df427081970f861cac2718545085e136427c4009802e2634001898b0d96260401f89911a421d1c671898f0ebe1d643ad875d00222c3449681fb0256061c6c28563100e329467b8c071b5a02cc21f805916f20cac0298981131a000c4c589910eba1d6402c8b791b5a005c01f88c50ebe1d6c3a3801103f604ac3658cf709c2002404b898d1316260457e8d2119c6263c0088b0d125a061c6c28563191e32946038591093602d45c687e70ed21b7c1cb86950c7212bc46b87e90ad2237c1ae8099017a23746b78bc5014211fa05ecce30022301c586892d030e1da436f856911be0d74652898d1316158c64783970d2a18e4257804511fa35bc05e4097899a2054106837d0f861cac27189d30d02085c3a98567065e1e5c30f850d035e12244d782ac80a71e1431a898917ba18e446f820d022210b446e84af06ba133449d8773122225bc6b78591014a016c2e7849b05f6258c5c6808b0c2e0ef446b834f09c62f1444183b705be014c0e5809704961f8401a84cb10aa11fa059c8c5002207ec09586cb1302201c04181f30b7a164405280a306fa262424d80b51016199c39584e309c21f9c02789b10382185c4d2851c8143277406d4099896613940d589a10ca60c0a02cc6cb0c9a150c06684e2808b338c652898d1316158c6478011180e2c3449681870ed21b7c1cb86950c7212bc2b688df06ba0f5c4c7837901ca106419a822f01562f1458e831704ed005e4c6800313161b2c4c0803f13222bf4690874719c6263c3ad8011161a24b40c38d85191e329467b8c07033a066c4ea898917b62f142ba84e100fa0cfc43183ef022a0dbc210888b06ba072c19183d719d633fc1ef8811047e01641078211004e1de400b8b8d101236b43318033013235bc15a821d09c215d40c38cf70022301c1bc82b51b4a196401786250a72049c38a88f71af60c5c02240998ef2361467b81611af200bc6c685391b42103c6cc8d9b09de17e41c0853f01a217da02cc9910e8e338c0018011033626242ba803f161a24b45e2833f131626344c08afd030e01f443183ef06ba04540e58ceb19ee33fc1ef8c0706de10846528c8f11160c8c1eb8d21102208fc5ed81a313aa263c3af875b03f604ac6c284cd026a16441ba8b8d00b236b41e0803301ae02643a3898f0022133409583c101ae00cc4c0859106ea27540d1813503362624270819d0ebe1d643ae81fb0d96201c2a180cd0d6a1f0c271846b02262784014817907e605440a784e705c202a405082c707ba10a40eb409996f2235c09688090cc602646b78419094208bc499842900de0b9405880b3058d034618b81e081671b9c2c1405999c60d740e58ceb19ee33fc1ef8811047e263c6c28ca5000e002c6858d0d10120bdc3dd80590259026667b88d7025a338c6c281611af200bc6c6853906b2368404c87e50af500fe4c6800313161b2c4c0801113062644059826b130226344c880031316260c46686cb007e12243928477035e15e434e875d0f92150c23785410b3e06dc39a40b39312066c35987470eba1d6c3ac875f131e150c3a788dd019a138c4c9403f99c6263c01f898109c226445bb877b13062634001898b0d96158c6478ca519ee0044603875d0eb61d643af80b90a8602cc2238dad0e9e34842a986df072e1a5431c84af019a1f0c4e98219132635c420c89cb11ba1fd446f85e306ba187c1eb858f01e902ce01f898109c226444c1898d0006262c3658011081210644c980b30106164405280a3093602d43c186670fce274c35a89b1027a269432c87b0819b13ec3c140bd8396129205cc5bb0b721cac2a1848b07f100fe1358cf7131a000c4c58563194a323c0088c070aea2ddc3bd819b17b60ed434a8639178a0cfc2b688df111624c4671835d07ae00fc4c983791ae227544c88d850eb63484327865d0aa604540e58ceb19fe0f7c40886dd1b4a00bc29c87151af204b45c68844807f26443a3819b033a26044c6899100121384001898b130623343658807017a1a9c01f86c70e4a117423b86d90af21a4c3f387df099216cc4d28943019a04a201fc981131a000c4c586cb0d4e02f44c1854f033a26440048807017216440ea849b016a1d643f385430f061f0c27186b506ae155447189a50226252c241803f0a3e074c49485da81730044603819b16ee1dec5e2833f0ada237c0018ce306ba26344c589910aa604540e58ceb19ee33fc1ef8563194a323c2ba8bdb076a1a5431c888b12620f5c6908811047e1d6c4ea8d85171a211409688090cc603446c28011180e066c5bb877b178a0cfc2b688df0006) (q (ReplayFast.packedGroup 6 0x1140108ca715fa32bc0038317111a008c35c40178006068c0058335048e00040d280a50cce26442c8807d131623144c786d11302066c4c484e1033a20041e389830a9e164c00e804f009215bc1f986530cb6005c24a832704761d742a183f9104a217414785a7022609c41b4851908ee234200ec9830a9e000c0d1800b066a091c00081a5014a199c4c7899100a6075403e898b118a1b440ce83c7130207942338113002e1634193824104761d742a1885d0f8611bc0668475053a167c28c8055055616ac30840178022002c5868b77065604544c881a30006066c4c4875b171a235c4c18c07178a0f542b688df066a3484671807d17b62604010400b80a601f44c588c5132200440d18003034a066c4c4875b131e1b444c084e110020f1c0138001048e0cb400b801d03f6133440a82110eba002c027816d0ade0f941b184fb0f9213dc1298753042e274c4b2832700660e5411d80d3014d002e00889910346000c0d28053004e007426682111302066c4c481fb0eb60cb4123801703f2263c27083c7001625942c6832700660e5426e82410e8a05340e7825305ba0db416d81090141002e6d6800b13220044603819b178a0074586892d067e15b446f8053130226240fd8815030e009c03e80030eb6338c4c784e117b60f1c5c6822d1a421da408a802101660cb40cd8989033a23dc35c861f034e09042178113015102ce57e8316814f1664061400b99c60044603819b178a0074586892d067e15b446f807d191e0a6c4d38c99131215d40c38bdb16f22e3446b857d11321d546758cf719fe0f7c0018053045a0e8434a843b095e0f5c0fd89910eb63614690800a81430404150401d804e0cb400182470002014c03e898b118a338c4c780111302066c4c484e1178a2f6c0ce899110020f1c603898316ee153c3bd833f0ada237c3ae8543171a21142a98115003a013c02483f9104a2174089836901421254193823b0b4e234423b81ad10362052050c75b1a42008200eccf719c600440cd89890aea2f145ed83a1180e01f4647869516ee1dec19f856d11be10ec25789830a9e262c02988c5004e00040d18003034a26443ae854315fa154c08a89a707ae32644c08b8d108a0cb43ad898f09c206744008d851a42008424a858d1ade090432780a1041e06b458680b311321d546758cff07be204436e866302c200bc29c8099003a19fc35c83fb0bee137c6bc8d8d014d028623481e51036044c23a80a0816715f448e86be814321743e1402199ee15d41d08c8f0d2a10ec25789a707ae32644c58d851b5a0082013c05300fa262c4c880110346000c0d2819b13121d6c6718575178a2f6c1d08c07191e1a546c28cf707ce0b3c0268027030e07ec4368b0d1a4236b4496833f0ada237c21d84af0eba138c5c6822d0ed2045464c89a707ae02843ac875d0da21932050cb7911ae15f444c875519d633fc1ef800b902208fc15e800b1ade202449989c0804f000c00883e7009a0b3c02981f900fa262c4628991034606940cd89890eb6338c4c78575178a2f6c1d08c07191e1a544c084e1033a20041e38cf713062ddc2a785930ef60cfc2b688df087612bc690875d0eb21f0c271854308d6048c57e8113128a154c0f28177022a070c64c89a7161a06b41eb858f00ee204411f80270eb21d744c586d10bea10dc33c873f0a321d3c01e80a0804f19640598951050e0c946b78dad004d02ce108865908620b7414382350b461774209811711a211f43a28046814316343d640998eae0ec4398407d8346000c0d289910332263c3a3405395fa00446c28991025604f46d680531ae2264c1bc8cf70006066c4c48575180e2f145bb877b067e15b446f8bdb0742105403e898b191e195c0d287750e8e263c20c875f045e0b9404b8ca70876338c2578d210aa6045464c89a708f60f5c130876b11322c34298409783362f145bb877b067e15b44c4857517b60e8460388df082a10ec3a38ce3095e34844c18cf70aa6045464c89a707ae193c32e838f07ea021c3068da50dba204403b83c51a1a1f9467f87c10f7633ac0fb855f0afa2e34422407d86f234840d28775048e04ec333812b16ee04f46d689cd178a066c5ed81a3078e36146038199046e0894670857108020fc41b1855302ce04545c68b9f0b8e21142be84af113218f464d864f0d220bd2029cd210022066c5e2812b16ee1dec19f856d131215d45ed83a1180e237c20a81a50eea260c09e8dad034626446c2800319ee26043ad8747131e338c0cc898b191e10ec5c684af0aa6211408a8c99134e0f5c010c045194e32bc029867f00421bfc3508923111a001a029c57d11321d540038d0b1a1a1f9413087c10d7901164c5875d0002016201fcceb19fe222400540279b0a0af44088ceb0dba1d54331838f11320fd42988087163e18340d58da4802f10942f38119099500264a1895108c5000e4c0898d100e0044001898b0d9600241aa86a31322005c4c18027041a066c26685910d4e126c25f86ed0d6621ba013c98909c2254c28684a8802f239c00888cd074a26240cd86b30d4e26da004c98d0006262c2b18c8f194a33dc0088c071b0a00fc0c38b0d125a26443a3875b0ebe263c6718009132635c400f837906321064203842d13122f6c2ba83b50d2a18e42578017088e204c3908bc50d720cfc690856d15fa) (ReplayFast.packedGroup 6 0xf7c408823f0cba0e3c1ff80870c1a3694404877909be0ec400d85f6802f0d0c03c80630176011c020804300320202003c991000e1d1a005cb0d0ef61b7c2b688df134e23f420b87e8800f001c4c08991000633dc0088c07131e338c690800b002e24f2005c98917ba08340c086b3085a0f3c3d881351b5a0cd409f813b13062ddc04181f108a2154c3bd8b0d178a002c3c28635179e264c6b788df17ca1f8c2a78821118e236c25384d304ae06c42d18631044e221c5c6858f1066171c46b8afd095e1afc31e88990c9e326c348875b057a33ac3aa86970dee32442af4017803a35bc4c985750022001c00b87b1041a2f6c586892d076a083c4c084e11a42338c4c789911002000c1e38d8519ee301c3ad8bc5003e0cfc0c385050ada164405280a311be065c2b78667171a10544d88769039e2f3c0c188fd0eae0ec42e384af0c7a193c32e80211b0a05440a5840d033225946478dad090100865bc88d70afa226464d86910a5e01dc6d68811077e1b743aa8da519d600bc67f8026803f263c0038991003a264c3ad8bc50fc635bc00880170f622c34496820d041e26042708d2119c6200400183c71b0a33dc603898316ee0cac36f836f0ada237c2a788c7179e23f42e384af0eba1d642a181ad003e07b42c880a50146202c2b78667136212ac37c81cf0046260c4c9854f118e138440081ad004210dc21785b901721cac23a859f04360b241e881db0aca13c41e94023931632440cc89a705aa0f5c3e1864f06fa055c361859f19d6086c0c98cff0b1e1d5c1ef8433013219740114027813214e2011c6dd1b4a14e40174021932619e428d851304ba223a00fc9830a86264c463854f040e206c347872b09c6054a00ec007131e264418c8419080a1d6a00bc98109c23484671898f000e264440080030022301c09e813f025604dc4e6898316ee002c4c98d6f0fc6153c4638bc50eb20074008812b16ee1dec4c78007132204f44c080030016264c3ad8bc5067e35bc6d6813b026e04fc2ba8d2119c633dc603829f01062bf40518553161a01cc0cc8b8d0f122f3c3758bdb11fa017c64788d70b8e32644d384af07ae193c15e8ceb0eaa22642be80170d7d00764c58c910aee1ed41828199066a0d0c02b808303e2206c0d886b701822bf4033801d085a20841a882570bfa088200ec7ef0ef60cfc2a986eb11be10ec2578bcf161a1d6c6d6857519ee2f6c47e8c99134e0f5c32782bd19d6223429b88990a62050c0fb8840802f228c0dd400b827604dc4c783370cad001e4dc80110346263c00389930632106400581fb040a005c15f8451066a04d401882110186031c1ad82cd05a21d3200bc007132600440cd8989131e002c586892d003e35c4671807d191e262c029898109c226440018cf70eb634840cd898908321fd40d181a50632005c6d68575178a2f6c1d08c070d2a0cfc2b688df087612bc0c38379078e36145c68769022a269c1eb864f0cba0e3c1fa80870c1a369436e881100ee342c3f2865f08f6073c653804d052a1a141f340178b1a0822005c93d0022069400181a30016163403e898b00a6260c466898f000e264c20c831913221b444c0819b131213840ce83c70fea125419a83e7059e013440681cf007a1d743ac87c30a861504016859f040e16cc47a8659086e0964126888e8017001c4c98011033626246d68ce30aea2f145ed83a1180e01f4647869516ee1dec19f856d11be10ec257898b00060de46b889911b0a33dc3ad8b0d065604544d383d71a42193c32e838f07ea021c3068da50dba204403b8d0b0fca025c653847a800f24f4029807d131623144c880110346000c0d2819b13121d6c671898f0aea2f145ed83a1180e323c34a86d1130213840ce8801078e361467b800b0b2202940ea83351a422c343338001171a24b41ea856d11be10ec2578017030e035c29e87690d42045431e8c99134e01dc408823f0042013c2b783f30cb6001c24a8965064e35bc11d86dd0cc61d7400e854302a2008a00ecb7911ae15f444c875519d633fc3bc81611af200bc6c68539013236840da87e70355001e008800b03aa000c1e389910346014c0cd89890eb6005c29e80d70d4233dc6718c07178a2e341ea856d11be01f46478b0d125a061c3b48115134e01dc2ba8bdb07421a5421d84af0c7a3484408823f19320cd46c28dad003a26440088b8d125a061c3b4811500060f1c029853d01ae1a84603819b178a0f542b688df00fa2f6c4c480071301008e1fc899d02f50086008800b03aa000c1e3898f1322068c0d28053033626243ad80170a7a035c3508cf719c6301c5e28b8d07aa15b446f807d191e2c3449681870ed204544d380770aea2f6c1d08695087612bc31e8d21102208fc64c80a50cce0cd42c8898b118a1b444c084e1033a20046c281e508ce044c0948021092a25941938d6f02a208ec36e8b790cc6235c2be88990eaa33ac67f877902c235e40178d8d0a7202646d08197036a12cc329865b135900864c080110336262400581d50006014c4c881a30eb6005c1e3853d01ae1a8467b8ce3180e2f145c683d50ada237c03e8c8f161a24b40c38769022a269c03b857517b60e8434a843b095e18f46908811047e326419a8d851b5a001c00ecb7911ae15f444c8755007d001e6d68c8f193215d41d08695087612bc67b863d0eb6)))) (q (q (ReplayFast.packedGroup 6 0x1ed43ba8079000e27541a181cd19221fbc182857713221d644c184470eba150c3af801b13261d6c4c08ce316ee35bc6908dad078e36146038d99002e1b6c37183a9194e138c39587f9171a18e408984af06ca09140044017839a27344c184470a86231c2a783c70bde12d427d838b00c6011c2cf833b002e013c1228941058d005e4c783650996041c1ec81e6801727344c185430bde13ec1c58063008e02fc19d82c7113a013c3994009992233dc0318553108a1c4c3f4800b004d00164c887591306001c223875d0a862604270898f0036264c463854f1002000c1e386d113a601642488021023a13ec23984750cf6081c26280b50b3e013c1838279001200144c180070022111c4c887590eba150c00d89930da200844c089d309f602d446384910a9e11d42cf82790012338c6038b770ef620042a9836f00b21b7c2b688df0ea212bc5c68845023a1314183867b009e081c23982cf096a1d7c4c789d50066005c09b8007088e26443ac89830eba150c00d89930da20084103898113a613ec23982cf131e000c34f802b006e1d5a00bc0170eea000c1238c8f002227344c08007088e264436880b50036264c2c9875b09c2231c6908dad10020f1c603801906c200f44c783d906c205cc0c9818b0a420b944b3802e807b05cc44781930b5609341e988d1086e1ac43158435005a0f443a9401989c215d46718d8506c6044c0b38bc50ea62e7c00c84e5005900ce6718011180e2ddc3bd8007088e264436889811002154c1b7875d0eb2006c4c9898300b21b7c2b688df0ea212bc2a189d3171a211408e84c5060e13ec010820708e60b3c3ad8575131e34846d689d500060f1c6c28d990056323c00b8775048e0d940b38b9f178a0062002c815039e1d4c2888193031616ac1e886070aca0b1c278800507a6076c164402f84520b1a015c01119c6301c5bb877b000e111c4c8898115fa154c1b7875d0eb2006c4c9898300b21b7c2b688df0ea212bc5c68845194e1d6c2ba8d6f1a4236b46c28cf7178a2c34015402d8ca6196c4d0402791fa018200dc9910e8e006c4c4800713aa26444c780238eb61d7c46e401b93221d1c4c084e10632001c223843f088a27544c8880100060f1c4c78419003604ac0fd80e504061b443ae875b0eb21d7c24787f5129e1094011859103b20cd4215853d01ae08bc18380b105ca01bc16387990dce073c2c1804f0a8619ec4e94023931e00440fd812b078e26040fc88150ea6044c01182ff0e8a209c1b883a7039e0a2c1b24023931e080c36884190632008c27d84f700e2085c10c89d30b3a1d3c43486648047044c1e384790a22277c303824f0cbe09141b2401b931e106418c800713aa264400d875b0ebe253a00dc01b16ee1dec4c1898f0832338c2ba8379063200440038d21088e36b421f89d51322000c1e38d851302301c011859103b202940518b0d06561b7c1b7856d11be1d743ad87590ebe1abc2a1840708562e3418388d7004e00445868b77131e2e3446b89910b22001c05180a5088e1abc21583070632106420389830a86301c3bd832b0dbe15b446f836f03b22f6c67183791a4236b421f89811b0a000c67b88cd09222bf400e8335003e08bc64780ab00de10ec58e8bc5031e12bc24e83eb07f6326c3aa89a719da11fc6b885ef00b211cc00c4027931632443da8239003e124c1a2843b090e0b5408685a9010a2f140c7844f095e11bc05782950031008e4c7841900461fd449e402380362ddc3bd8983131e1064671857506f20c6400880071a42111c6d6843f13aa264400183c71b0a2604603875d0eb61d643af8543080e009c18c89910eb600444c784190ebe101c3ae8983000e111c3ac8543003607e45bb877b19c62604270857506f234846d6843f088a27544008003078e361460386d1119a1d3c2a986df06de272c46f802d041e07143a9811304321f0c27b84c507f211bc5c6837d08ea144418389df108a1d4430384af031e00bc4c783190f6a26ac175801f090e16a4077859f032a064c011402f991e2f1400c402d8022301c5bb877b000e111c4c886d11302154c36f875f0eb6272c46f836f0eba260c3ac8543119a124421f8319131e10642038bdb19c60de46908dad13aa36140018cf703ea081c5e28bcf11fa171c257801d003e323c64c89a707ae00846b8847f0c9e33ac03487551022226403b87e5031e0e1a013c98b1922003418289ab0926007c3f78bc5161a0d1435782d5021a0cfc195818f0f8611bc2b688df171a10ec46b84af00320df40fa89cf005202dc14a829905061822011c2b7058d00864c185ef08ea129a00fc98f0f6a135200ec2d5021a252c1fc401b8aea2f1400d8ce30022301c5bb877b063204ec4c7813708a2106400389d5130226442238983000612f44c588cd027e1b4432b894f0aa60dbc64786df1396237c21d84af080e1d0c0f181cd06f234846d6843f1b0a208c41284f708560c1c3ae805908de2e3442280170eea08bc037818f178a006200dcd7119c600446038b770ef60c6409d898f026e114420c800713aa111c00184bd0cae253c2a9836f191e1b7c4e588df087612bc5ed840706f234846d6843f1b0a33dc5e788fd1932269c1eb847f0c9e33ac03487551022226403b87e5031e15f45c688448033329c5ed8cf7179e23f44d383d70afa226434b8ceb19fe) (q (ReplayFast.packedGroup 6 0x274c4c4875b09c2263c6d683430eb21f0c3958217065e15843c88d0d00ee204436e8663071e0ffc043860d1b4a1af43d582ff00c5007627188c50eb613844c783c70cce009c089810d0ea60b0c22882530002091c203836d058a1cac14282310a8a0cbc00e85a2804f264c36889d3131213841e38667004e26240008247058a1cac1b182170fb1009e16182d50f85008667b8183030a03fc03b88110dba198c1c783ff010e18346d2876f01921eaa00ec1890f1900664c08991000e0044223801b180e33dc0018d851b5a35bc00281fb099a0024006803b131e1a7c16a87c2801700144c781fb1322000c00586d10752262c16a800d00761a7a005c007000a263c0fd812b13aa000c1e3800b0022001c223801b1326001426681fb1ade36b44c089910006361467b8c070012274c2c087c28017262c006803b060a1154345869f0cce039c08685a9089e052c0aa817704f601243d04009841a26243ad84e1041e338c4c78b0d125a04ac0c38d211002047427d837d0baa15bc2888b8d045a329c18386070cfa1da4350876f0dbe0dbc2b689c511be12bc31e864f0cba0e3c1ff80870c1a369436e881100ee0acc47e8bc5179d00164c887470036001c4ea8003078e00144c4820d03020444216893b0ee6244400481e3014a028c02d83350b9e0224334808b013e03ec078400993221d74008800713aa00144c4820d001607d410380030302263c223801b13220f1c004898b001a0c1407083f7073d002e0038011088e260c09d898f026e11440018005131206043ba8079132226041e3801b132627541068773085a044448881cd05a6002c368898b0dc6138c00c83050aee338c6488c0716ee1dec2a9863511be1b6c653888b11361e143a884af161a35bc6908dad1b0a33dc5c688d7037e1b0c675847f008e1dba00cc3e308c1002e09f8983118e1d0c25a85ef104a040c27d85d5060e011a002c98f1306001c4c089911002000c1e384e1000a08340c08111001616440e881e3014a028c19a89770cce0c443b1802905aa0224027809d058e17541f983070eba1d643e187c705c2150c45e400b800a00441068991000e006c4c9875b1302263c4c189d5000600644c5800d060a00844c780050032262c64887ef060a000c2bb8011001a04440c0820d1322001c223801b13261d6c4c084e119c62ddc3bd8983118e153c6b78d211b5a275440083c71b0a33dc603813f026e07343ba845105a60d0c03c855301be01d458686df0e26002c36d86e10dc60ea465384e30e561fe40918b8d0c72181446b84af035a1fa42c785690c7a237c327888b113601dc40886dd0cc60e3c1ff80870c1a36943ab80370039002e09f8983118e1d0c25a882300160222010c1f903ea00843ae86e1002208340fa8111131e0f1c3578543058201d43b1802911b6037c07140218eba263c18284e1088e264c21f844513aa20043ac842d022208341e3864d0a860cc427188db08da02244ba84fb10ca024c36983110ec600a424783f3052e06541638119019601ac18a401d8e76031200cc011041a260c00d8993000e111c4ea89811322000c00c84470da204440c0820d118e275440083c7027e04dc09d81cd0eea1d0c25a845105a601e403a882309c62094044897509f619ec262804f061622740b9401983ea081c3ae80098da2264c4c180210b0e16043e140059322004400384470036264c3ad89810aea338c4c78b770ef6260c6b78d211b5a10fc2228003078e3614603875d0eb2150c002859103b2078c05280a3161a1abc5c6832b11ae17bc36f836f08e615b446f80090022301c5bb877b000a2c3419586df0ada237c4c08983132216443ac8007088e1d742a180a5131e028c357801b132617bc239836f118e22cc3ad8b8d11ae078c0ec857519c6153c6b78d211b5a10fc2228003078e361402c801d08ea19ec3a881990b3e013c02584af191e024423387570b56248c5e280168013262c64885770f6a211c21d810d095e00a43ab8bc5002d00164c8875f0eb21d740088007088e006c4c9875b19c6263c5bb877b1306231c2a78d6f1a4236b46c2800319ee301c002898b192200342bb83050fde009c00486db0dc61abc1d48ca709c61cac03c8123171a18e41a88829095e224c1c284d713661da431e86df0c9e15b446f888b113601dc40886dd0cc60e3c1ff80870c1a058467f8ceb0d8623f45e28bce8013004400481f9000a262c4c887591306001c223875d0a86263c00d8993087e111400189810bde006427d84730f561d5c1528049006e033c03280c30326236a013cd99003300144c58c910fde000c2bb80111322001c223801b0eb615d46718b770ef635bc6908dad087e11146c28c070aa61b7c2b688df087612bc5e28017171a211200bcbdb19c6263c67b8bcf11fa32644d383d708fe193c675865d111a0e3c29b83ff1132021c2be860d173e1fac0c64009800a262c64887ef0006263c3da83050aee00444c8875f0eb21d7400384470036264c3ad8ce316ee1dec4c188c70a9e35bc6908dad13aa0f1c6c28cf71302301c0e68775068601e4004882900161b6c37183a9194e138c3958123171a18e41a884af11260e1426b89b30ed218f436f864f0ada237c445889b00ee204436e8663071e0ffc043860d02c233fc67586c311fa2f145e74009931e004400180051316) (ReplayFast.packedGroup 6 0x257c31f402b8b4e08ec154802a805f04fc4c188c7103211243e1402b9306231c2a78819131e168c1a8828500f60b9417b88eb002d007e008800103361acc001899113060014007898b00560b5400f402b9322066c359875910322644184875c802f260c46387bf0f6e03a4261400f8cee1604003400b802200040cd86b31306000c4c880050e7a1d640058011132200144c1873d0eb200040cd86b310320c243ae400b800e262c006800b0eb9001e1d785870f8500064c18003132200144c4873d000e262c0068001088e1d640078991000a260c4c4873d0eb20004223881906121d72007c75d0017263c4c589930472106418283a90a861b4c39b89ab05d60d1438f87d300a20d4c4f288ae8003000c003898b001a26044c1898f1322001400580a3127a005c4c080030022263c4c8880100161644002898313121cf42ea893d0146001c4c5800d12a6138440c88c70eb60004007802b000e262c0518003131e04dc0cc402b8f621be4107855900321d743ac87c712a9005e4c9802b0eb6003e20c89068003231c2a7800510322604001898f132216444c4873d0baa24f4051800d12a613840ce81a303be0f9c0158485000208ac3ae83a90a8611bc32688bb0dae005c199839111ca23843298249111e097c14885a304de192c251400b8006001c4c5800d000a260c4c78991130200bc003898b000a260c4c4873d1302264440c88c7001e231c2a780051032000c00689890e7a254c4c084e1131e26440ce81a3034a0f9c194848508a20004115875d0752150c237864d0e86002c36b83330722005c1248815111e081c261826f050a0b92007c00f027a04fc22487c2805f264c20c802b0eb61d7c4d589068057263c4c4873d12a613844c8819d03460f9c19484510002002c3ae83a8800f00144c189890e7a26440038447075e161c3e14007800a000c4c789910da2260c466802713121cf44a9898109c2001c2c8893d016a10ac3d7875d0eb21f0c2a183f908de11d439b804f0786073c01587e71306233436889531032153c13484a7116a167c47286490c3a118c2d583cb060100ae4c980290919001e002898f1322260c46689890e7a00ac00289910da2260c46680271302003c0028981131213844a9819d130623344c886d10e7a200440c87590e8613dc0178991000a260c4c4873d000e0b3c3e14007931e10644c080031322200436880051306262439e87590da6233440c874309c2254c0ce8329034a068c3e98007045e0b943ae864d0636150c237858d102a0a2426182490e7e0dea017c76d005e260c4c8831b0eb900be40a8197051100ae4c9841900521d743ad87590ebe1f0c2a1848d101e1122014c003132200144c4873d12a62604270819d065200a416787c2805306940d1898f083223344c886d10e7a254c27087d307ce1144000822f05ca1d742a1846f0e6e130c2c68249111d009e09e813f0e6d008605180031316068c0cc401d800a264c40c83050022000c00681fb0b7a26244a9898109c204ac4c888010a0a2054238819d0ea60004115855b0e8205f400dc197002d00660cb887310be223c0ed84990b4d005e4c9898912a6138433882890cde1a6c2d38255111d002e005875d0a85003e46389890e7a13844008011010607ac3ae87590f86150c347881a8017099c4c7822b00020c1427082eb064209243ae888f08de130a004c9930a9e04f409b87750626114403c886106a1001e4c18005131200441f3808306361d72002c9910e8e00140fd812b000e27544c089911002000c1e3898f001216440ec80a50146199c0058111085a25dc039809b05aa039c33485d5058e0c1c48884e105f21d8c027814705c20fca005c9910eba263c0048991000e0294051866703b2164400280030d5e10ac3698307002e26440048591000e00442158307130220043698c07000a2c344968187088e006c4c989890eb62e343b486df0ada237c1b78003078e076409580d70a7a1a8427080a50146199c6718d6f1a4236b46c28cf7016a1f9c0058c8f087612bc31e864f001e061c4968769178a2f3a007c8fd134e01dc00740178016262a007c8110dba198c1c783ff010e18346d284b309ca1d5c01681968017263c0fd812b087e11141e3803b033204340bc841f01ba0942004c0031322001c0088445087e111c002812b03f6133410689890012262c0068ce3180e2c34496875d00162de4195836f0dbe15b446f8c91087612bc01d857700361d6c2ba81f9131e35bc6908dad078e361467b868b0d3e2f140868bcf11fa269c1eb864f00422e340bb88d700921dbc00b40098022301c00284cd041a2c3449689811322001c22381fb13121d740058b7906561b7c2b688df06de006c3ad8bdb041e04ac0fc8ce3131e061c6b78d211b5a10fc2228003078e361467b8009171a235c3f488fd0b8e12bc57e8019191e269c64c83d70c9e0074007804d00621dfc010817702ba058c089802705fe1eac3ac847f0e5633ac2b387550c3e0c3a013cc8f131215d46b78dad00da01fc5e280f3002e03e427783b9076d00760088c07130233dc0018d851322001c22389d5088a10fc00d89931ade00140c381fb161a04ac0fc84cd041e08344c4875d00162de46d68009003200746908ce3125a0cac36f856d11be0dbc3688b8d11ae1fa447e85c7095e323c4d383d70c9e))) (q (ReplayFast.packedGroup 6 0x35bc586892d0256061c4c08ce319ee301c36888c5079a001c13e87af01b210ac437870916f20d044728b8d020a2bf40f48ca70dbe1a841f582a7072e15a446f84150ea20acc25783d700ee193c4088403071e0ffc043860d1b4a0fa46bc81dd0ef21bd467f8c8f178a33ac64c82a280170024000898f0006003c4c5800d0016111c2f2801d01460cca005c0010256003c009898f13160c140fe803b13020014001899103f6262427089530eb2005c0048993002a111400c86e5003626244c080050006263c4c8875900321b8c3958001001e262c095800d03f613844a980170012264c40c800b102a028c357875c8037231c1d9887904b60a0200cc981000600144c78991000204ac0fd80091326262427089530eb2005c007898b0076004c00a8445060a07f440c875d0c9a00641d9817d0f0e21e41198251019200d200cc011180e00040c38b0d125a26040028b8d0ed2000c4c7899113121d640048993103204ac40081fb09c2254c00b875d0c9a2de446b87e911fa10ac6d68d2119c60dbc36f856d11be324421d84af13161d6c2688d6f19ee1cdc45c886f120a239447080270ca620544a380a3033221d4206888f01de0a442d14015860a26243ac895309c2206440080110f621be4107880b0ab614443e182e10eba1b8c452864d076605f401c87870f41004e000898b131e00244ea80210039003e4c0800500222644000812b03f6262427089530eb2005c00489931032200436888c5001e111c0098993118a2604002812b03f6262427089530eb2005c40c8801000606740d181a5001621b4329865b0792169c11d832680271ec437c820f0ab21d7400c89051175003e0048993118a00444c886d1180e0004586892d030e26040028b8d0ed21b7c2b688df06de04ac0fd898909c2254c3ac80170eb615d45ed881909a235bc4008ce319ee36b406c867704fa21bc4728ca70ea207a42578d21085602d457e875d0fce0c5c2a18905005a1fa45bc8653110223f4493831d0b4e0b9c15986970c7a01dc37a8cbd19d6193c4088c8f19fe100c5e28779071e35e41ff840b0a4a021c6d285388017262427088010035002649e8009000600444c789910002080c368841903f604ac005820d0b7a067c2668445087e164419a842b045e0c1c172806f0162207c2c1400b8002000c4c7812b0016111c1e1839b063e09cc3d782751351002e4c08005000600444c78991000204ac0fd898909c2254c3ac801719c6301c586892d00122de419586df0ada237c1b78187171a235c3f488fd0b8e12bc2ba8bdb1266080c3688419100233dc6d6800b1a421ebc3ae800f002610fc222812b135603ac24280948027323c4d38c9907ae004c001898f1322000409582030da2260400281fb131213844a98759002e10ac18388190cee09f406c88e50006263c4c88989000204ac4c080050eb2254c270800904061b4420c81fb100210ac05a875d120a1f9c3298815005a18741e4862b05fa1efc24f879b0029004e6b8864f003e03b40bf80130b0623e40188737120a083c40a809301460cd43e981b2803f35c45bc88d719c633dc3508077102203dc6bc877919fe33ac3aa8899178a15f200bc9890b2213dc40a855b0ea5005605688ee801f020c20280a501461f4a005cdad19c600446038001161a24b40048b7906561b7c2b688df06de061c4c08005171a235c3f488fd0b8e12bc001898f132226243ac895309c215d45ed812b03f624cc10186d119ee06744ea8bc50afa226464d869107ae002c0d281a3131e00341828125075a0d1426a84850fa6090401a400b991e1d546758cff07be34844088afd047e002c0008003131e080c4c880050cee26040028003131e26443ac800104061b440fd812b103209f406c88e51312254c270800f0ab6242c3a988150b2210ac05a89c2801f26244a984e1131e106440084f7085602d43ae87c30fce2414167861d0ca600b41f383cb0c5608bc3df82e48017005400588c9117e156c3a98837102a003c016401599ee0f5c6b883fd131213844a983291b5a1d642ba8bdb1a42204457e800b0ab620bc360886f09b6329c2f887af0959003e2c880b480173484586880119ee13dc3d787c3095a04bc47f8779163a1f5c1d84009800600444c789910002080c00280070002000c4c78203119a26443688981100200144c480290e7a1d6427b80090eb21d742a140098e6e111c3d78726800f2334368819b0d661cdc2c080068003263c00489930002066c4c880228013002c008800103361acc10689830006263c4c88005003e0024007898b001a00541fb83ed057e0b042288775021619a40d48911011e03c407e808d00b900566718005000600444c78991130600040cd86b3001e262c64887ef004a329c2bb8639095e0c1440c88c7171a348400f8d6f0a9e13440058dad16ee33dc603875d0eb61d642a18309136e193416a86e5002a237c445889b07ae193c017898f13160c146b78983118e206401584d11b5a22144a380170cba342c213402f9a1a01dc4088403071e0ffc043860d1b4a1b744a3819900f20d42013cc91134e018200ac77b002a2f1419f401597ba00ca004c0050022263c4c8800103361acc00f820d0f6204ec0178121027e19dc4c188c7004e2064357898b131e0c140028011033608343d8813b1306005400440338c6a) (q (ReplayFast.packedGroup 2 0x133405180a50eba1abc4c7400d931e262c182803b041a133405180a5132207ec2de843f088a066c35988190256195c3ae87590c9a18dc00683b302fa00e443c823304a20324163400d833604ac4c788b9021e0662003c0110002002c10684cd0006263c4c885911a42066c3598dad000a00244c9881909a2) (ReplayFast.packedGroup 1 0x4c3897f130a00044ca8656800300044c88746800324f400380030022264400280010012264c005800d041a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000880000000040001000000000000080044000000810000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000880000000040001000000000000080044000000810000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000880000000040001000000000000080044000000810000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 59, 86, 90, 103, 156, 174, 211, 215, 235, 250] 0x400080000880000000040001000000000000080044000000810000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x105603262)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xd259d338)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13866927e)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb2d5e2ba)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11be3026e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe9dcc252)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1546a128e)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3544e895)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x110619268)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdf5b736c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x145e84286)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0xc357f2fc)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13c848)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x12e82c)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1656c3298)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10ae0e264)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd9dac248)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13ee76282)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xbbd702de)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13a844)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x109145) (leaf 0xf15db256)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x15deb4566)) (leaf 0x1f63cc6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5b8b3)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe45c124e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x104a07) (leaf 0x14c691520)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xcad8e240)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13365f27c)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0xda1342280d) (leaf 0xffdf825e)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x16f6d729e)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 4 (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 49 5 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1622b41882d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1328b4)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xd5da4346)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13b66f280)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xb6d66234)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x10615f) (leaf 0x11fe38270)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xeddd4254)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0x13623445883) (leaf 0x1498e2)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f636c5d89b)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13583a)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x12789e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148e8a512)) (leaf 0x1ea3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc758723e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13d8ca)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xfcdf225c)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x1696cb29a)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 52 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023e440879)) (.fork (leaf 0x1422744d895) (leaf 0x2b3))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x10d613424)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14267d284)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xbfd782ee)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x126e46274)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xf55e3258)) (leaf 0x2023045e8b9)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x161ebc296)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x117e2844e)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe6dc638a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x14fe9828c)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xced96242)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13f84e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x102dfe260)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x151872)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 29 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15a29416825)) (.fork (leaf 0x1722644a889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x106e06262)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xd45a1246)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13a66d280)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xb4d62234)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11de34270)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x12a824)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x15226444809) (leaf 0x156ea6290)) (leaf 0x1ee35c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee35c5b897)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11161b268)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x104177) (leaf 0x144858)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x11f80e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12ce52278)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xfb5ef3dc)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14d86a)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(bitC h 58 0 1 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10c611266)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdbdb024a)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1428d4)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xbdd742e6)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x125643484)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x12c8a8)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x15eeb656a)) (leaf 0x2023f47d8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c678c7)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x116e2626c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xe5dc4250)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x14d693524)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x121892)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13466127c)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1308b0)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1508f0)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(prev h 49 7 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xba15426845)) (.fork (leaf 0x1b627c4e89b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xd7da8248)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x141852)) (leaf 0x1de3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb8d6a236)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x121e3c272)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x12b826)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15b6af292)) (leaf 0x1fe3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc578a7)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11462126a)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xe35bf24e)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x149e8c516)) (leaf 0x1e638c59873)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x120810)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x130e5a27a)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xda1442684b) (leaf 0xfedf625e)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x16bed029c)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x2bb))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10e615428)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12681c)) (leaf 0x1722dc598a7)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x143856)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x11e80c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x128e4a276)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf7de825a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x14c868)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xb0d5a2b2)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1378be)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1478de)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xd0d9a244)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13766727e)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x103e00260)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x1776e72a2)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 20 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14227c1081f)) (.fork (leaf 0x1722644b889) (leaf 0x153876))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x105e04406)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x123816)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x140850)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11a804)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x138840)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xeadce252)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1488e0)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2dc4f897)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x110e1a268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xdfdb836e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x146685286)) (leaf 0x1de3ac678af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xc4581300)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12be50278)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xfadee25c)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x16224446889) (leaf 0x165ec4298)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xba16c2a853)) (.fork (leaf 0x17627c4d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe615429843) (leaf 0x133836)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12589a)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13f6774ec)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xbcd722e2)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x124e42274)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xf25dd256)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x15e6b5568)) (leaf 0x1f63ac5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f63cc5d8b3)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13683c)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x128820)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xcbd9031e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x133e6027c)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1005f93f0)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1706d929e)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 40 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [117, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 7 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xea1cc1a833)) (.fork (leaf 0x13e2744d88b) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10960b264)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x124818)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x13be70280)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xb7d68236)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1398c2)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee5d53a8)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x15a6ad292)) (leaf 0x1fe3ec798eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da394568a5)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x113e2026a)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xe2dbe24e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x14968b514)) (leaf 0x1f63cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xc7d8830e)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12fe5827a)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12f82e)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x14e86c)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023fc4087f)) (.fork (leaf 0x13a26c4681d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x10de14426)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdd5b324a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x142e7e284)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xc0d7a2f2)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13b8c6)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x12d8aa)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1626bd296)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3cc728e3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x118e2a26c)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x20220430841) (leaf 0x150e9a28c)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x122814)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x136e6627e)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x1035ff260)) (leaf 0x1d633c6584b)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee62a2)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x620bc1682b)) (.fork (leaf 0x1b22844c889) (leaf 0x154878))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10760740c)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xd55a3246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13ae6e280)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xb5d64234)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11ee36270)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xecdd2254)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x157ea8290)) (leaf 0x2023e4748b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec4e89b)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x111e1c268)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x148689288)) (leaf 0x2023c4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc658523e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12de54278)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xfbdf03de)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x168eca29a)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 43 4 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0xee1cc33863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10ce12422)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xdc5b124a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x141e7c284)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11d88a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x125e44486)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xf45e1258)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x160eba296)) (leaf 0x2023fc7d8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f63ac6d8cb)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe65c5388)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x1468dc)) (leaf 0x1ea3cc72875)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xcdd94242)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x134e6227c)) (leaf 0x1ea3b4748e5))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1025fd260)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x1aa2744a815) (leaf 0x1736df2a0)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 33 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 4 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 74 [78, 106, 10] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xba16c2684b)) (.fork (leaf 0x1762744d893) (leaf 0x185703604))) (.fork (.fork (leaf 0xb615429843) (leaf 0x10a60d264)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xd8daa248)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13de74282)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xb9d6c236)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x122e3e272)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xf05d9256)) (leaf 0x10f1bd)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x15d6b3294)) (leaf 0x1f63cc758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2ec5a8b3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x114e2226a)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xe3dc024e)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x14be9028a)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xc9d8c240)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13e8cc)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xda1442680d) (leaf 0xff5f725e)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x16ced229c)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 49 4 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1348b8)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdedb624c)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x145683286)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xc2d7e23c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x129e4c276)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf8dea25a)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x14224447889) (leaf 0x164ec2298)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb1d5c2b6)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11ae2e26e)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x15369f28e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xd1d9c244)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x131832)) (leaf 0x1a233c6588f)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x152874)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1422741081d)) (.fork (leaf 0x1422644b889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x105e04262)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xd2d9e33a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1386694d0)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xb355f2bc)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11c63126e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xea5cd252)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x148860)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3545a895)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x110619430)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x145e84506)) (leaf 0x1fe3bc758af)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xc3d802fe)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13c8c8)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12e8ac)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x14224446889) (leaf 0x1656c3584)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762744d81b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ae0e41a)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12581a)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13f677282)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xbc5712e0)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13a8c4)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xf1ddc256)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x15e6b5294)) (leaf 0x1f63ac6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3cc5b8b3)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x115623444)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe45c1380)) (leaf 0x3703e0600b91682a04c038)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x14ce9228a)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xcb58f240)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x13365f4bc)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0xda1742680d) (leaf 0xffdf83ee)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x16fed829e)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 14 7 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 7 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e2744d893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x108e0a264)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd65a5348)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x13b66f4dc)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11b806)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x10915f) (leaf 0x139842)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xee5d5254)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x19623445883) (leaf 0x159eac292)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d4568a5)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11361f26a)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xe25bd24e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x14968b288)) (leaf 0x1ea3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xc758730c)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12f65727a)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xfcdf23e2)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x1696cb594)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(prev h 52 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ba2744d88d) (leaf 0x2b5))) (.fork (.fork (leaf 0xb215422815) (leaf 0x10de14266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14267d4f8)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc05792f0)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x10a163) (leaf 0x13b846)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xf5de4258)) (leaf 0x2023045e8b1)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x161ebc576)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3ac728e3)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11862926c)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe75c7250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15069928c)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xcf597242)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13666527e)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0x102dfe3fa)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1518f2)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xde19c17827)) (.fork (leaf 0x1722844c889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x107607262)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xd4da2246)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d4d8)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb5563234)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11e635270)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12a8a4)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1576a7290)) (leaf 0x2023e47b8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x14227c4e89b)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11161b434)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xe0dba24c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1448d8)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12d653278)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xfbdf025c)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1686c929a)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 6 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x20238440861)) (.fork (leaf 0x1b62ec4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10ce12266)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xdbdb035e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14167b284)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11d80a)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x125e44274)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xf3de0258)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x14b8e6)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de3ac678cb)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe65c5250)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x14685c)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xcd593242)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1346614c0)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x101dfc260)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x172ede2a0)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 8 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xa213c2684b)) (.fork (leaf 0x13e2744d81b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x109e0c416)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xd85a9248)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x1418d2)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xb956b236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12263d272)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x12b8a6)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x14a864)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1722dc5a8b3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x114621440)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xe35bf37c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1458da)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x120890)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x10a169) (leaf 0x13165b27a)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0xfedf63ea)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x16c6d129c)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(bitC h 51 0 4 (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1422744a81d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x134838)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12689c)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x144e82286)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x11e88c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12964b276)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf85e925a)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x14c8e8)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb155b2b4)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11a62d26e)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x129822)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x152e9e28e)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd159b244)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1376674cc)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x103e003fe)) (leaf 0x1a233c658c7)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x1776e75cc)) (leaf 0xba16c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x7a0d416825)) (.fork (leaf 0x1b22644b889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x106605262)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x123896)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1408d0)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb4561234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1388c0)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xeb5cf252)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1566a5290)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be35c4f897)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x110e1a432)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x146685508)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xc4d82302)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c651278)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfb5ef25c)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x165ec4586)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xea1cc2a853)) (.fork (leaf 0x17627c4d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1338b6)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdb5af24a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142854)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xbd5732e4)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x125643274)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x12c828)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x15eeb6294)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3946a8c5)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1288a0)) (leaf 0x17a2ec5989b)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x14d69328a)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x121812)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x133e604be)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x130830)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x150870)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 49 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x20230440841)) (.fork (leaf 0x17627c4e89b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x124898)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x13be704de)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xb8569236)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12163b272)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xeedd63aa)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x15aeae292)) (leaf 0x1fe3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3945a8a5)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x113e2043e)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xe2dbe37a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x149e8c288)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xc8589310)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13065927a)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0xba1442684b) (leaf 0xfe5f525e)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x14e8ec)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 2 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2744d81d) (leaf 0x2b9))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x10e615266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdd5b3364)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x142e7e4fa)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xc157b2f4)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x128649276)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xf75e725a)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x1626bd578)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63cc758e3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13783e)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe7dc8250)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14785e)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x122894)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x136e664ca)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1035ff3fc)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x176ee65ca)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 20 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 50 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b22e44c889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x132834)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd5da4246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13ae6e4da)) (leaf 0x1de3b47586b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xb6565234)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11f637270)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xed5d3254)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x149862)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec4f89b)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x111e1c436)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x12781e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x148e8a288)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13d84a)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfc5f13e0)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x13625449883) (leaf 0x168eca592)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(prev h 52 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023c440871)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x10d613266)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xdc5b1360)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x141e7c4f6)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbf57723a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x126645274)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xf4de2258)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1616bb296)) (leaf 0x2023fc7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c6a8d3)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x117e2826c)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe6dc6250)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x14f69728c)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xce595242)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x134e624c2)) (leaf 0x1da394628a5))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1025fd3f8)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x173ee02a0)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 5 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762744d88b) (leaf 0x15687c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd95ab248)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x13e675282)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xba56d236)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12363f272)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xf0dda256)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x15deb4294)) (leaf 0x1f63cc758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3cc5a8b3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x114e22442)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe3dc037e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x14c69128a)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xca58d240)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x132e5e27c)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0xff5f73ec)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x14f8ee)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 5 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1422744681d) (leaf 0x63e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10fe18268)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdf5b724c)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x103175) (leaf 0x145683504)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xc357f23c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12a64d276)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xf95eb25a)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x16224447889) (leaf 0x164ec2582)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xb255d2b8)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11b62f26e)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xe95cb252)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x153ea028e)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xd1d9c336)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x137e684ce)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1318b2)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x1528f4)) (leaf 0xbe16c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(finish h)⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(bitC h 57 0 1 (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 20 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 30 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7a2adc35d0e4d14ee258831e8a4f192418f41f583ea0cfa283c5d10c29140616f833e892312443e244ff8c9e0c7a269c51d0f95100625487c6837b10043e141b7837a06dc18c43ef8b9e1872037c06f07de1f1224dc1c90935131633a82b90cf5130e3e187850a81130628085070969115e22b87ba897f1af436287d6897b1e243e144b58d0612d225dc6b30d621f5a25cc27304ba12de114822b063112462488667096b1a1c19f445b88b61eea259c48d091e126e0e08318868b0d142a344958192032c19e44938c6618dc18f43c187d20f0413987ba89231f1433182bd0ccd123e3dd848d04f20c640cc81e6843b088410e8318891b1eec13c848580c60292241c4b10f85089e3dd827900de0292112c227044a0c62230c209041e0cf222ccc2f187d0e4e1c98a9e88a30e4c54e444d87262a6a220c393153110ce1c98a9686ef0ddc4d9442f86ee26c220dc377135d103e1bb89ac881b0ddc4d54387870e2692205c387134510261c389a0880f0e1c4cf4405870e26721c5c38b130d100e1c5898487db0e2c4c143eb871626021ecc38b12fd0f5e1b3897687ab0e0c48f43d3870624721e8c38312350f3e1c18918879b0dd447e43cb86f623b21e4c37b11d50f1e1be88de878b0df446e4385919e0e141b788c087870e1445e419f8f66067a1e0c3ef07d20e9a1dfc5cb0f8d0ef6136825c877713a441e84e6874f1eec01f80a4872f13b425084ce872b120c24287d687272a4c0008a9487231b84371831e871f1efc267883709990e3647a88f700e30fac1f687c100e21f121c5c97b069625f21c3c99913360dfe25987c286f32624404898a86ef269c1a789a886e3259c4b28939100624ea1b3c92306ce0e041c1896106d2243c48f893106ce0db61c1837512c20da44b18947129224e449d892d123a0e1c486436992a2253c48287f7120d0d9e1c5838d00170e0c490838112260dfc481837b11e60de41b4836d06e20ddc1b3800b187a30ec441400b801622421b3c367113d0dde1bb88a886e30dc445b436d86da231a1b4c36911ad0de61bc88e4871b24d4491438b87060e041ba894b129a24e449d8923071324c448f8911070f23f447a87f511ed0e161c288ab068e22b21c2c36b115d0e0e48a834d122d0e061ba837f12010dd61c0838306ea0dbc1b588d111a6232c45f88c1117622bc0a388ac87070df4470438186f623ba1bfc37f06fa0de4471437f86f623c21bec8d90006236a1bdc8e7069223a21bcc36906ea23521b4c36d06d223121b6c37106da22d21b8c37706e2229a1bbc37706f230ec61c888086f3002c447437786ce22721bac36906de230a1b4c36d06d222ca1b6c37106da22921b8c37106ea30e461b887e86eb002c446437186ce226a1b7c36906d622c21b4c36d06d2228a1b6c36d06de30dc61a887c86df002c445436d86ce22621b5c36911420dac1b68c33186221e21b6c00b110d0dae1b3889486d30da41b58c35186621ea1b5c00b11110da644b83678f6e224a005c7b311090026004883500150d8e004883300150d86004883100150d5e004882f00150d46004882b0015001e00488170015001600287e7000d0d3e00287e5000d0d3600287e3000d000e00287e1000d000600087df00050d2e00087dd00050d2600087db00050d1e00087d900050cfe3dc87b50fa50cf63db87b30fa10c7e3da87b90f9d0c663d987b70f990c563d7800a86271eb4005430d8f52002a184c78d00150bfe3c5800a85cb1d3400542e38e96002a170c74900150b7e2f3800685bb178c00342c18bc2001a15ec5df000d0aee2ee80068573176c00342b78bb2001a15ac5d7000d0a7e2df8002853b16f4001429b8b76000a14cc5b700150a5e2da800a852316c40054277898a001a12cc4c3000d095e2608006849f12fc003424d897a001a108c4bb000d081625c800683ff12dc00341fd896a001a0fdc48d000507de207800683eb103400341f38816001a0f8c409000d06d620380068367101400341b18806001a0d7c3d7000506b61ea800283570f4400141a9879e000a0c9c3cd000d06461e58006831f0f24003418d878e001a0c4c3c5000d061e1e1800682e30f040034167877e001a0adc3bd000d055e1dd800682ab0e5c0014151872a000a0a6c393000505261c88002828f0e3c001413b800e0e340024133800e0e2c0024131800e0e24002412f800e0e1c002412d800e0e140024129800e0e0c002412780060e04000411d80060dfc000411980060df4000410980060dec000410780060de4000410580060ddc000410386de0022080c36d001103fe1b4800881f70d3c00440ed862a0022075c29d001103a614c800881b306d400240d78366001204ec1b10009026e0d78004812306b4002408f83560012044c1a90009021e0c980008107062400440818206001203fc101000901f607f800480f703b4000407981d6000203bc083000901d6040800480b701fc002405780fa001202ac07b0009014e03c800480a301dc002404b80ea0012016c057000900ae02a80048053014c002402780a20012012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9d45b543db86920f741ed405d8692018402e45e58b521f8a267c7bf09e21d3a254c7bf0e6a12a42674415868e10522adc34b0bc914d636185338d9e098a229c7bb083a114a209c3490825116e1ad855a872f0e5c3df44558f961dac36e875c86531eec22a884108b504963e08535108614ca091c7bf0246201c09243258f960ca44148324810b0d3404245b986521f2a190c3210f950cae19587ca857f0afc3e445498a921f0a2a2c5450f8514c629887c08a5f14bc3e045478a8e1f0a2a1c5430f85001e00385b889a313443df423f847e1f122e1c0010b851bd637a87c68bd30d843c74365800a17a21b1c36306c902a605487ba88230d3420846658cca1f120cac0010329058e0b187c081df0d2c077416182c21f02120c2410f89090e12187c4904f0d2402e40a381461eea056c0ad0f75029e05387ba815702ac3dd4825868e00ba163c2c70f910b1616287c885870b0c3e4481d82461efa02cc00300b1047e08f87be902f04943df44978696125a0c5c0070315057e0af87c082cb05943e046f98df21f1a266c4cd0f7d1ec626787be899313243df46fb8df61f1a3d5c3630f551d7e3af87ca8ec71d8c3e5400980121ec23adc75b0f9514b629687c08de31bc43e347658eca1f2a3b0c7610f951ebe3ae87ca818b03143de432386461f2a235c46b0f7911be1a483da88db11bc3de446588ca1ef2234c46d0f79119e23387bc86e711a43de42cf80120dca164c2c9059e1f521e8c3ed0f5e25bc4b8896712ca0dc440b87af12de0dc44b2896712e211ec4a883d0902f1eec068894f07a325541e847af8f5e205c40e87af12461fb61e58941124e0f3c3bf838d07920f143d683c311721fb445d481d8f5e24ec1e8481792720f4649f83d08c972d243258b4a824304843df41cd839a074c18c481593ce13d44f4480b80560cf23d6c7ad11990ce619c8c0290130ce460047af8f5e256a1c6c38d11f11dfe3bf8908900b00ec01681e89007070c0e387fb8e8a1c8a3fcc7c107ce1db63e085530a6108861a482210ed91fde51d855714791fd63e08551094214d23f7cb490d122d2a3f5c1e7012207a23f3c4fd02820cfc002833c8b5729e42d58a768a8315043e140a58f7602923f2c5a90ae11f8e21485708fc31cd43a547df8b461f0a3eec261103a096a3edc6850d021f5a3ecc7bb015a1fac05444c38f860ffc26147cf8616043c1744289850e0a243de85cb87fe1192200c5cb0f95091e12386890f890e661a3839881ef03dc20087be8c7b1f0429a88570a6118ee24f852c87af18f431d831e86cf1f3c3e88377070e1ed44cb838b06ce248c1e6892d07ae1f4e1b8894286cf0f5c1b883d3128e257c1b389788fa326d44df47cf93a627443e7837993820de44e147cf8f6a1f364c9840b085e1ee64da89bc8f6b100c3da87af0f6f257c1e383d312911ed64ba87af0f6725644a7895112e6259c40289648f5f0f1c4a283d192460f2e1c28928878f0e141e6892e870b0f443d787b307960f1c3d683848f670e3447d47af8efe242a3d6c8c90772232a3d4ca85000e2a1a3d2cac1000a2b0a369cacf038e2b42146c6d30f7a2ddc1468b788da72ddc3698b788e731e943e38bd50e722f5a3d2c7bf17aa0bec5eb43398f8e2ffc19c8bfc8f2b307c1b18c2087ab309c0048c2887a70f3449983d50efe0e0448743cd87a61e541c683cc8f2b1dfc486438d91ea1e5447a838d0f7601b447b47958f8223dc1c6806f0f751e3655985d515691e2e3e0876b0f07129c296416f947605bc51e477f920a06f4483477d92ca259c2458489067d1db6032805c8eab0cfc1a6833c8e9f0e84268474d8daa1d3c19546278c42189a3a5c72b10d61c923a4c5330f81189e313833e8e6f1cd4394473184e617d220ac415073e0e622fac5ef0bea0972166cbb9059a2eea37ec4e30de6064c19f46f78f8e1bdc43386f88cc319843e2452b8a561f02379c4e103fa138a377c21b04260cf2371c5ad0dc312c427046d586721f1a193c3270f951af63de84290d3f16a4232469d8db21b6c18f44cb89961efa19cc77d0eda1f0419c87ca8d371ef423481b10d3311d419f4697892a00e405345918b2205ec3df469385d60bbc3ea46918b0e16142c587bb0f7e00f4053468b815202bc2c68673807a1efa338c495067a00e4057466d8bda17cc18f4669855e0ab418c42ed85da0bc43ea46678f8a199c433866883631ef423481b108c9118623081e88cc7198c3e2466b8de61f1a280c67f0a0219d232cc06b0149194634d869f067d114e1ef845289ff194427f46498b1a192232bc58d0ae5192e34b8691067d192620b85a90b6118fe4f68a028c3b20ec23746038cfe211c33c40c7818e1ef22fdc66b0f89179e33f88490cf9179624e849686af2f9c1ab8be88bc7127418f4501836a14022f0c75f10ca1d922efc25f104a096a2eecb2316690d465c183511709175e60485d68bb7209c194454b8a961f0a2ecc6430c9a096a2dac5b51825175e2da8c108b970cac40a83208b8311ac41c846c84231efc26582110991104e20983da8b7f0cdc19345bd89de13cc3eb45bb8c3e20f430e45b78d261f5a2dacc0d06c2303a2c1c5830f7916ce2928523063d149e32585268b6315d4432857a8b431f0c32184c30f0a13142a381ff067d160e232884b08cd15862c685a9082e1e942ba455f835e)) (q (ReplayFast.packedGroup 6 0x12bc1dd495389da0cfa4a4c67511f619fc0da833e928328ec2ac8a3c90a71f042a983e707871f0429788530a610e161c28371078524f65728af88a0b279c28289e8925f2ee43868bba804f02a401380a48273279c09c89e883ef07dc3e1492b8d0e0fd433d4929973e2eba493c9e709fa27a2490c6d10d821f5a48dca111431246606587bc8abb28ec2ae8a3c8ca32d243288b4a83ff151c0ff85408c371864434861a922f279c27d89e8922b000418c41f787ee19ec0fb854690ef1254053475f8ec221dc3af490b8a9e242a186c3b70f790a5e14b830d0fad03964b3896501be039419e4913892e0c7a485c5550fad24265a08b528dfb04bc09481710df9240e14387bc92032a840ce8aa2830f01344504157830e055c23348fb8b9e19fc16e861e91f3235c479c4b50cf523c62e7861e91af21241fb88d691df09bc12e4189899206243d848eb97622f02474c28704b5091e123833c91cf22743bf85b5107621142eb884a91cb05c40c8846691c7154c19f48e18aa61042410c2611042097246eca19145d236e46d8869075e1d1430d48db875e1d1430c467d87c211ba16fc2df0cf907d63de83ff0cf613140fa846a91b3154c1fb854691ab1ef436688d491af12d419f85cf0cfd23563de83ff076e1192127c66b049e1bea469c7c3095e15442a448d18f7a11cc1fa846a919b0cdc19141f18a5a07c43a448c78c5a18a43eb43bf8b0a15ea0cec3bf033a1f12462c2f3007a079a461c399063d22f63a0800885ff0bfc3eb48b98f7e1fac44f881c916f0fcc23984708dcb044418c42b78c2a186415b86fc85571b943e582ab0f9122d607988b381fa03ba458c7bb07ca11cc22b42c18df20b0433548ab894a14ba454c5850af9229e3b587ae80e301c43dd403b8f7e04dc01d8122914b1cd439648a3838620f232cc7bb02ee1962450c031021a2092406c7bb02ee01840524577830615da153c2a9054e0c6208fc11f101a048244fc135026e0cf242bc7bf02ee03cc090483d8066045c41246df884a11ba36ec6dd0dbe0c7a41cc5d10b851ade35b827b0f8920de2c285788fe710b42b840ad8f7602b43f980a6906b2e745d644ab97262dbc2554833969a2d72418cb2b167d20be5958b3a90572c2458e47e795c22bd23c6cae115f516ae2d5878c8f5b290452a47a99482296a34bc69714551e9e50a8a2a8f4b2854518440d881a280a0dbc1b713bd1e564e389de8da706dc4ec4433938e2762207c3eb0f522c2a1f5c3eb0f4a2bda1f5c6d307d6103c2198aa88da71b4c57143eb8f2a0fac41b8a6c8f2b1d5441a8a568eab1d544198a428eab1a5c4188a2c8d2f1a5c4178a168d2f10344158a04881b0f643d689ee87b306dc20689da836f10141ec89c8805f007400d87bb0d2d003e007800d068e01240db802e851f1b3c147421b8436189431782130ea91ce627d813d0fcd15962d484270ae10a563d3856485270a5414941a1852a06821c2c38510ad0f0e1c2895507861e544b64405870a101439c8956867320e419c435786ae20f244ec8391079226e5db8bc691332ed45e34897976e2f1244acbb51789224e5cc8ba891232e645d3488f96ce1d3a446cb4716b1222e5a28b5891132d1c5ab4887968a2d5a442cb23166d220e5808b1491032c0c58a487f96022c5a43ecb03162d21ee2288aec872729841c9487994c60e4a435ca371499219e51c8a4e90cb282c510436786ce27ea431c36713f1215e4aa8404870b215c1c2892a90af249c4a043d5982e0f52425cc1507a9211e60b8c1a908b305460d43d187a2278a3dac3d113c10d9e1e8836713c90f3e1e789ca87a321143dc842f08160f443da8994908b0f3c4e74843879e27321eacc1907a916d660585b486732fec19c483d97f20ce2404cbf7101120ee5fa880886af2f4c1ab483997a20d5a3c7cbcf0f1d1dfe5e6878e8ebb2f2c3bf474f96ea1d721a8cb730e9d0a365b88351051a2df21a8c35117111ea657987a58da62b7a228cab108a11136557844c88832aac220478d954e103a369c4330da61e94552878d156d1e963d28ac48da71b4c569439394ea0e4a204ca730811101e53784068b5729ac1f54433906e10cc3d48a690b5629ea3d4c7a9151120de5298835947e20ce5148831942620be500882b93d61eb64eb840d87b22712202c96b07850f663ca87ad081a10144c6896907b11eb64da89b68f2b254c39cc92712790e3645d838c88b322e41c643d588b20f543ca8c2487ab0f54616445988b21ce43ca8c228e730f54615435786ae2f9439c8bdc86af0d5c5f7478f8f1e2f8c39c8bda8f1f0d5c5f6477f8efe2f8439c8bd88eff0d5c5f5475d8eba0a345c0475d86a22e323a7c74f051a2dfa3a7c351171512ae255828d16f512ae1a88b8688a31144255878d157d12ae3d28acc88a31b4c56d444d889a11443c68abc88a31e94565444d8da62b62220c441089a1e3455d444d8f4a2b22220c6d315ad103e20784410f1a2ae2220c7a5158d103e3698ad487270e4c20785ab1505103e3d48a908813114420485ab150110263d48a8e880f113420385ab14fd101e3d48a8c87d711041f585ab14f90fae3d48a8a879f0f1420d83d10793264420443c5936a26ea1e1c3c3081e101c1f5898e878726d44dc438d879e1dfc1c683c9078a0f0c3d640f7895603dc3e043a3874600fc3dd43dd96da) (q (ReplayFast.packedGroup 6 0x1b7e28a83e10dbd22d608588b4907b072441e4989808e2282459c6250dde18bc4c442d397722eec16682d2854b0a94459419f833a067a54cc7550f292a5e2fc85f7063d1dbe3b78760952b1e143b042a385460a9418c4a938a2e1eba548c7cb0cd20c8a547c66903292a363b487ca95170a843e44a8996c60d42543c31f0962143424f4a85876a0ada541c6350f0a19ea3d5c7bf073e276a24fc49f092d1d7e3af87ca89cb13c427247798ef21eaa42dc76f0a222832296c7c110b614b252aca550f8d2a061cd839894ff0a1c1334a7d8d3a1c9253dc3dd1121086610a82190fa929e61ec840d0c7e04e44ea424b84961fbc3e240538d6a1f12025c04b00a6059253bc7bb00ce1f6253ac5eb0be226a2539cb4f14e327145af828c94df16345344077935215c202dc05700ee059202ac05500b605924a9c4f112a526a628d8519063d264612c833e84972d241258b4a81a7008400f896712ca039406987bb135a1ef244dcb9b173e2ecc44d889d0b6a26442eb883b13521dfa536c5a50f7929ae3bb87aa8b231644534c575106721842b94219960a08645834215960e08545824823960a208c58344ab906612aa531c5a30af129862fb85f9063e14642b948f18d8623c252dc7bd0d92119252bc6b50d5d21362b8884d0af1122606884890f75151e2a388590a8902ae05587ba94ab129c39a866a90b7216c29540d781ae0cf2529c7c3144a1fdc5178a4493b31eec49d89d8949f1f1c251866a949b13b425784e694971cf43a187da94871f0c4bd81ff03e919163208645063d0b2632283fd08dd028606680cf0592125204fc09f01421fac24a4a419496289451745c18b821ef251fc3b514730e7c1cc4a379282157419f42d385a61f5240cc0f3025507ae0f5881903d100a6014802b014520163f58805067928c65a98bc116c62ec41a88a2d937e2e8a2c5c5850b161efc0888a0494571f2418382be94531f2418382c494430b543e44a17885a10ac18f48b3822a22ca37dc42d0df528562c2852c81ef1f1c07b86f094271474506c7850ecd1bd62d2854080e31bd43e3406d80da01c2502c7bf05e6048242ac70d00060cf237dc5850ae51bd637a88550df5048601e812088c306ec2304a0380721fc2500c7c101e605dc0b049ef84f223124f6c9ed0679174e2e982be93db085c13c803903d1246601c833c903b161c48c881c8abf157c3e049eb8b461fca48cc421085224643dd48378b4620da40ec7bb0b0a162c3df8037014d205e14f88168f1716142c5881c8abf145c3c5429f81ee1f1a0aac155053e157a4efcaf1161e2b743f34141814a0154053413d93ce27a409e814106791a66239869880ff048403f881c81030584040816486e70edc1b940f9819a033c3ea40f181e203e407749db8f7e129c39a84c893b30e142028983129d07b60f2881f03d9275e19b823e93130d3c19f48e786ba15e2470c8e1067d21063e288410cc90e361c68bb3113626a4473488f882e15ea421c38d11cd0ce61c6833887bb0f7444744ab93120f74255475d871a1d72146c3dd05191d5622c88428b5724042d5444192021102020c45900821d5452d444d9202113243dc90110f51ed622c87b4879f11641e741b7808211640db43d188b20f421f5c459120201041f5469788b2010434b440f80821164480840f16391b4e02084590da5272602084590eaa2952206c459008210321ecc45900820f62202c459008210121c2c45900820e124e3c36710c922761c6889c86af0e341ab478f871a1e3a3bfc38d0efd224e4c4889291232624448435187ba0d423a7c3dd16d21d3a4e2c989172926fe4c48b96937b107420f831e937715942d4831f084a15c24dbc72f0e661f5a267c7bf099e0e8427889b68fd31f0428585530c7902ae05587e9015126e604d833c89a31efc26889b790aa132a10dcb0504362c1a4dac7bb04e600cc052420f947605b451e406f841e00e40f6406d80de01b43e049b3837e071418c49b18f9614743c2875a935f1e7c3fd49ad92ce11ec4b249ab81ba036c349498f8dba263c18f49a997862eac5d745938f7e0e7c2c984c8934f2ee43868bba934b010422c83d9102a18fa106c1770149082e105820d0fa9268e36186ae8cc701ac03686628fe31eec05387f101550e961d2839d073126863dd803d04f219624cfc5b51076175c4c8499d86ba266e3cf87ca93330b5c3e4499380d61f024c7c7c70ed2218e2e3866a86cf1164431899313aa262c4c7836693271ed41b3498b827227024c4cb8f05562e4222cc9890f8e03dc4c5438d8e8a2f7a020c041071a0e8c22c40418f7e1164020838c932330741ea498f879e0f42028c051009602a24c6c30505d1261e40a89c2930b0c1415f470d8e1a1c2c19f498392ce03444b248d984de099a0d4c1a902920c7a280c5010de119fe46c87c2809301244c042bd8f3a1b5c3b342b5857a0ad433f47898f0a1e241954981806220924bfc167031e119a4bec149028e11924bdc46b02b6119216fc2bb05bd25ce3e587850ebd210642085fa907f25ac41f88aa8d371ef419f83ad0d350fce3de847307e611aa4b6c30705d1104e1fc841291571f042a888aa92d71f042a884a50e9125a63a283b70c29258e296824d0a611aee0d3819484f709ec35d87c48b0700d4412447f8f7a0ffc2c1447d88fe11f43eb495789da) (ReplayFast.packedGroup 6 0x2ee459b8bba808f011c41e498995560c7c1d98398904b262425b427f806620920bec17d04fe0cd25c4c51f0ae12e1e5558b848dbf0c7c1fdc3fb0dbd2e162d487e510ba15d25c1c3310b712e063f3882a835313240d4852c96ff1434287831e8f071f043bd87828aaf28ec2ab8a3c918f2c144638b0696fb0e8423a832896f71484258849689db1efc39a84ec84b71b3c363825a937f04144df4b798d320ca25b5c51b16d52dde3d1857296eb1f043bd84a70a59132e3df84f10742132a5b9c6d50b712c764ea8b1c96e30a0c134825e96df0fa431dc77b0c7523861a58b6e91af1a0c46b84b511c12dbe3368b6d883e26f42498b5c893f12c424f4b6b87fa1dd258ecb4516392da625a83e50ccd2d9e1da8a8691c7105c21088e296cb0ed41cc4b638c6223e25b0c5190a3619b44d4869d16b92d7e13d86b504bd20e62e386d910712d762e3883896b31e7c3f24b1d8c7e261c49148d18c622342209c3df082513ee27d84fd067d2c6e51d8b1d14792a0654b86c70d5d03ce1d48a81063d03be07980ee82b7056c0c784e2919b1f2c10f88cc95f70d3419f4901876e1b8a41dc625067d188e2a985511216188c19f40ed9076175a074c0ed12021f54074825e959727f457d438d96361144565838c924727f44918a7891372c6c44d4b5793fa248c4d248439636210a415cb1910552d36491804193fa0102442cb191109177658c85dc836f248c0db4b4792461a5e4fe8696968b248c3694b3f924627264fe89c89677248c206c9fd08190f6649183d89447248c1c2463f93fa18fa4e3c9fd138d0d9e4fe83671417282c51145b5963616d22ebcb1b0bad2c7e58c8b1e941327f45044a0793fa281a590cb19164123462f788d08c3b1874235445d882e1a6422e48e38f7a23a201ac55111c5003e01a800e934700d456c49698d9a25a2468c6b50f4610844d1469b8f7a105c36688d10d35231613988c4881f27f458c892307d70fac4158b23081d267e58d8357133d2cde568834d0e192cd65238a110f4d048617d873502421efa4c9c7690ed6264c3e2416982d21f523d4c7a9080d2cae14f82a495271f2c3b58a929037206c0f24b258b4a142c454402b80ea00ac06b4ad787f217c20d8c1b115ad2c8e4118af09637301425e8c0696332c645918b190c722c6a591c7c504462c6a520ca351481177e20b89030bbd155e2ab87c2963b05b40b5833c93ff0d742b949fd93fa27fc28fc51f0f852c5e367825a8edb2ebc5a7876c962b09cc5774b0b8fba097441086cf038e16ea584ca2d176117c62f585f1063d1b9608986e496071f9c580c7ad0b552bee4918af7902a1efc09e80d314f12bd63dd806904f202aa579c28704bd2bbe143826295db248c3de895113060f622e1c31f0c8a170a575c22d04b527664918405880a2762574c28d15f926b613782608a2b144c28a831e880b10141c289ad12a12b8e036806b0cc921b6395886d0e512b8608a8117096d2b7e0898111096d2406134890095b700ac56a46ef960a1bbc5834aa3880e291452c4879960a22cc583476d94e22e7a3b2c7650eb5165e3b68aa280af08fc02b8242880f165c20345ab8b2e16aa204c597081121de2cb88788727165c1c943eb8b2e0faa207c597081d217e3dd807f10ed1d9642f87648beb087c13685f495b3011c4124ad78d920ada1b1c33306c52b563dd8037015928363218a0c893f1b6c24f491b949229043fb891a95a71b6c3f04ad19442266419e44e5875e139217ac2f50ded2b3e2f88a848a13279c28489e88d07173c34185e6959b0edc2d486f28c5f2c143178b0695972e6c5cf4855933221524c8c18913221ec246ac8d50b5a1ef219ac33506c52b2628585a3106e21441df4ac78b02163c3eb4ac5875e13c42714ac3800a0cfa42aca2110a9015602a8a769583019c0574abf8f922614182807d80fa0b1a55dc3fb08c9299e28e8484938b1f1434189c4930b26143e443f1820e046424e84b115750f6e1f883da8dfb1bf446d4a658f76032453b42fb85f61f1c39a87be8b2f299c0bd8a6487a3165c1e88abd902627721e8c3d113e9204e4f389e91026275255dc6dd12252ae61ad8ab7843e23ba243c481090e0cfa55ac79f10992ace2e883b3063d2ac61ff897a890b168c2b841a38f760c64242419583460652557c50b0f85276e3df858513b501260898048955b1eec13c803d01492aae2128427063d1dd61ef846e8aab1f5c2aa87750a6119de33a886f0ced2aa635481c704b92a9e5a08bb116a62a245164aa593862a643df89f113e604e44ea84329547258c19f4aa18b4a105c2354a9f8fde2d3a346c7450e5916de34685b689db1efc27684a30f612a763638a9b8d9e097a51fc06b02c127162e48840937f19b451f490184e21f52449c6550cd511fe3de86cd08fd224651d816b1479219e2d285708bd31dcc2f447b590ce0c565128a3285ff0c5417f45b18b6215d41ae87ca8b2b1094213839087bb0f742ca474f8e9e1652220c74f1121101e20384408b331ed44fa459787a227da2cac9bf112511464df8ba48307060c5a68b60889b1134480845115dd0d462268aea851b11345744183851a27120bfcb6506a105ee0bf817b0f82165c0c187ba82ff1efc2ca87c102fe16643dd4a878d3a2a1a530c86d14c1263e4c787c690b718d442d488f8b52223a41fc83f0f81)))) (q (q (ReplayFast.packedGroup 6 0x133261bc9a910cd30160f08b8986b62d86139882084ef128c10286f083c32a2c3d187c706b6073c3e487350f8616942148b89009a09cc36383ff047218c4615819d06161f8c2ba85190a36163454b86af04ee2b8412984b712da022407881e10fe22d8441c8495180909de1ad81cf080229fc25e897b0cf612d43e78205840a09dc2a14c35897a180a11cc3b9009e1192051c9ab014508be11c822f06451f3e3e3865f096a128c37842ef85e61f3a0bec2ef02f930ce54c88150e4d02462d285ca81130224048820698631f1c098813b094626443784c2f9082293c25a4c2d822a0c62615c79f0c6a1f1c3b486d714261f0a026c04d114530a636b8a128ae7145c2c28573109e15e243fc587084215ca296c52d0f811896578888310fe2c14583862f15fa18941468a37148b291420446ff9332086a252c12d094a14da2aac6ff0aa9309e20b8bc4984b1b6c34e8c238f7a16946024c21835e052434e40a7807a09cc0534aed8f7624ec5764c1f9622221211ecb3d04792b5e5be8b470d4f1fdc58046a58d4e1a942b846e38bee1c8a311c55d041e1ce2310c6210c4506c62d187bd08520edc3718ad7036130762d1817b181621442bc4c1b84e6097260cc9bd178909ae135828304c1294e094865092d3286452948778ba225a22d7c3ff0cf50ef610e83bc80131b143c385af0011072e0e5887694b71da43e3430d861a296a4efc7bd12a2277a434ca3700062c6a2dac9eb0db90f562da83d48cf319ec4348678982f161c2108c0891a7234c3e04c158f86168c285855098271ef41db88d50dc62aaa1fcc3f908c930465a7817e8d9325043be41b18f7a16a436481b092c70d4457e48d387d2161c4b1436383020d8a2a8c7c3095e15444694c0f9092152a599c42b0d39058e0b187c093bf28943e18a110f8227544e1893913b210cc3dd89df0f4e2cca4b5c50b006a0492296c3e90b0e14b2455c96b115605ec606c06d0149302e0bd8c08964301fc19e48c58386231229bc50b006a14da425c6d50ed20c8a422c8451095003e0078b209813142c603c5a30af52b2e56e8b0d161e2c145838acb0fcd2b5e3de8ad714b528363d08769141908f65a98b4f151208f20adc15b067d234e2a5884911a513e65298a5889ef13dc27c87d6980b1ef41ff86cd12fa2622601c3e707ee1042600c8cd105a16fa5ffc82d06452ff60dc8a7e96672c044a0820f166603564b389650efa03540028b1a96df1f04289858716dd177e36c85de97f705dc0a780a497f303443484237866608da5fbca230865199e223866697eb2c445034bef967220ba2dfc21f0b7d2096412825c97db00f413980a497070d045c144ad8f82144c31d44978db6146424c84ad092d2fae0bf874e88ff1ef41db85ad08fd08f6538838c846f1eec11b823d065e03e40554be996862d4a5beca11167f289459f4b6b8a162e4245ec78711790cc61a0833106492d7625a866682df10745b54169947628f40b781689667270c3df8b01167e2cc62ae87398e72279a44dc76d177921565dc885517750af63c282bc88a3114444d4b21850e2a8625b87dc87570eac271487784521aea079c41f020a03ca1f8c1270a420fc2226c87708990e4e1c9844c90f721dc43d4847872621ea2dac5b5108d21162da8844910b2c844424a5f96422cca503cb21166116662cc8a0887a30f44504440994be10224f9c9f3140d015602a87c08d1705ec34549bf96fa1eea2efc63316b9166e08389be8a1b10842ef449f95421ef2158c17b0b3504de15582b080b3143424f4043806e032c09b804300b12f9e4d18bb7936612e24d6c21f135903964b38965176e03925f2c21f04de208237ac7c307fe1bd25f1cb5316722d024d1c1c5134518ee31d87c08cfb16944bd407387fa19f202fc07300bd2cfe59f85aa962b06e41398b1517c320a457949a3821a268a5efca5114b12f76285857c97b7168c28585708f5329143d44bcf843e2f3a5eccb391679058614f816097af087c1de4b4d969a101a5e2c50b178923ae44a88ea963f18fc3d24a818d6a10645404487890e1fc2552caa5140d27fe473884f13fd2c3e5878b1e97ab1a442bc4bd382ea1f525e8c42b152d2f3e1368262979b259c06a89648bef17e42fb8a869797142c43348a187722282433caab10cd2f1e065813700b12f162c3857a8eeb1dd418f45558aaa1f025dbc005090d2ed63d18bb38bde1c8a3f1c5a50fc52ea62288bb0972b19b43914629960a18a45834acb8c4a084c2d58b950f5b1d743d649df9272270c5d4863f000a2b2a41dcb05160e18bc41d4823963e208c4ef4a5d94e60e324f8ca5d081121ce5dc8ad11775035e2d189a9109900b601680d68e4f27c450347238e4e21cc3914bad924e28da5d4c9390f76270c3df863f1246245e48b877c8e731ce44f44b0d961a2c7a014c02906792e9e219863e9607050c0a283188827146c20948078a3a2ad20b1c163100e0592404c63f14351d7631f87a68baf1d7440485d690572c0c4154ba58fce21e441549b7936e1caa5d1cae715f12e7659e8b99961a2c7c5964b979636001451b4b9593ce27a409e834d09f52cd650d8b349727147c3e18b918b46213259aca2514a628bc59a4b8f967a29ca52cca59080d0cd631f8a1b145d017e02f882682f305e419a4b8d912a28b4475c8eb10852e2e2d18956907b) (q (ReplayFast.packedGroup 6 0x133419483a300ce028a0a8c0550e3e1f1c36c8c250f8501563e482a5053e03f41a587c7010a19ac2c785810b8e0c7c17a87c30b4a0ffc02a814d02a21334048846d04b20b9436082ff031e12d459b82670c05015617a83a5166e0b0c16285d5097a180c34282e080971f24026808903962c0c07b82a5053e03f408a834b04e60d6c3e3830b082e109c4278aab10421a742e382f5010a19ac0bd85850ace1b5402a87c315a20ffc02543a186b609cc116863104b903de1ad80f685c31f0c1ff85a5114a0bd41708205124207d64bd81f4868b012418c4317897a19ea16cc51b0ae109de1f087828417161425387b083e70f9c29b419f8b3e1f6a0b6c95309d5051e4978b69134d03063e387c116ea129c3bd83e70dee0b044c8405d81820172038cbbb107a1bac0c4400f93361e8c03887bd050e073c4ce8147055e1f1c4748aeb15c212dc39a834715b20e8c0f087bb0b1a2d7c229800f0e4220e42f184c8828f051c0b6807103c105b63e4816d0f76073c4ce871d0e420c2c57082e900e21ef4143825f0f8e078c56c84b706962db20b6c7bb039e267403887bd050e097c5af87c70f7616340e7899d04521c74390830b15c20ba410f822d0e22067c17781e315b212dc41c834b04162c0c15282d902da12a418f825907be2d720f0cb150f79067e3dd83a105dd051e03887bd133a067a038c79f00e22a2a07bc1cf009a12e2038c7c7028e1eec0e7899d05de01c438e8345039e1f1c39a87bb0b1a105c4df82ef0f86169407b88cd03e60c5c25b816d0d9a0ffc2d287c7082e163413b81e083e71eec20b858d0f86169407b88cd0f8e26fc4258c2f138a171c0f9839f135215ea1a2c7c104161dec1a243f38f8626a437a43458b8e295218bc1cf15c205bc1ff85a50f8e1cd420b858d05de1b341a387c7062e128c24e84b5063e19ec2e384bd16e630ba18bc7c709921bdc1d181e115b20fca0f9c7bb082e16341088468828f0c5c3e08585162a073c4ce82ef0f8e1cd4253871d09921f043e3877b0dee19ac16085c713220fd40f883e70ada15bc28a852b028e07cc23643178afa2b8402684b704522c0c185899d039e1c7438887c705d209cc58a82ef00e2022418b87c307fe1694185899d009a073c57087c704521e6438e82e9160612dc13980890ad615a403784570d8216140bd830b0f920a9407e8b83053e0bd425d804a862f01bc042416d8dee0a7c15287c8810b1f2415280fd053e12a417a818904b22cdc25a82c3058a175461a404b8f920b0c1628329062e0d0c1a2804b1356019c02d816d0109115e3e183ff0b4a1f1c4bd8a430f9212f415280fd053e28a459b82f4865303c40d2833c8627105c49d42bb8f8212843d882570249082e3e083e90b0a1e0c3d5851480e3073c4ce87c70e6a18cc31b820b00e21f0a105c7c1094e0bbc105899d039e08b460d420b8f762dbc2c9831e83df082c34981ee80e31c742d281cf133a0bbc1168401097a18dc31987c70e6a15f43dd858d082e03dc42580710b921954329845711621a6425186c480e31eec20b858d07fe1f1c038866b149e127418f839f06521344234847708f20b9415d87050cee0c4c3c887d68d8b264437c457d933a073c60d44698f7616345bc446788d2213c23344bf8f96147454a44bb8e121c0c56340dd81ba038c19e43098f96145c3b742db94e22e745a740898f8602243e586350f0a02243e5851d0f8e1da43af42678baa0b0a044c1cf0111077e1398266811302243e0819d03be0aac3e3877b14a9077e1ad81de8533124c36f41df81121f042c2819d0f8e1cd43bd84a70de20bbc6188189096a0a640ef8aae85331f1c04487c10b0a0a641f48aaf0f050a660ce87c70e6a02243e084a70ef619ac3dd8b150f7a1b6c36c871d15562c943e141df8c621ec417287c10ef607c43a4899106120a6415d87c30bce1b1425f84bb0f261de208bc57d084e1a7204ec117185902260e7835b0112234448187c905b62b84150898d03be097a044c2db0f8e0274481835b06161ef402780890f921eec3de8b1505421cd4177897f85421eec0238ae104a212dc0a180f1054a0a7c01c4903813a240a45ac2a1170521860a188b485b70d6c16d470d8b3e15e201cc7bb092a1fc41d1803909920cf4033868a8a8b02d434543a187420ca40c784d085b7073c16d809d0f7a234447442db85b61eea2a1c5430a8a21843e14413828a017216fc34306821a4a16dc09d0f7a073c117c27314fd067e0e788e8813b1f0c3e4819f045a02743dd84130b4a0d6c3e38735039e105c2c689bf1856067415080f705de0b6434e86cd07fe09dc11742d9868e0e7c25b8b2b099109de34388b70c1a179a117c7c703c201c437b86d509460c9419f84bd0989078616f833f094626420d0c7a3152e1aba0cfca8b18560d6c20087c70e6a02743dd84170b1a26fc0ce84bd0f8616941ff80f7045e212c0cf84b5108218cc36683ff0cee16943dd84170b1a06742bd857513520e7c194869905761c74038419f84ee1f1a07bc51f0af50276366830b0f920a840f0835b039e301457082e9045a08a410f87c70e6a1f0c1ff85a5185606740268b1505de0bac25b814301fa0a940788331053e055c07b84bd0cee19ec2ea84b50586081404e82d9033e068416d40f78f8e16e45158a290daa175407b85e70d0e1c320abc15712fe) (ReplayFast.packedGroup 6 0x2bec09e47058f461f8a381c7c1141e25a237cc31f0ba2170a2c9c6d70b251bde3dd80c915e91b9e3258003048d1b7e25a85cf0c620bba0ddc2f303751b4625e8785064106ee0dd898c8b271dac2c946c984de0a12360c1c301e11a7e1a58aaa87c71f041f187e88d330bcc01e87ea8cd71e8c3fd42c18f8e129c39a82c0875319944208c0c873b0e741ccc3a90731197e2af821a87432cb45a1888d14f622541d088428cbb29c432acbef16a1072e1ad81cf0395177e2f685de864f1f2c5ff83268b070ee42c141cb843e072a142c7bb092a0a1419e44bb93b212ea329cb5712461efa2ccc55d0f8510663de84190d8e1702119c59913ce0f441e789c3138220444f4416184660582301c6d91849178e32e87ce8bc320fc45541ef967607ba17acb3b05e90aee15d87be828f051c3e244a5827612922edcbfb0f7516fe28e8a0c8b7725ac3e042bd8c860af2079c10901e501960a2806486c722d43e540a7814e1eea048c0910f7909f613e836280e718dc03945b38b7e1f2a2d7cc010f950cc619887ca86431f2c2ed83208b271f2c3b188710f5d151e2a387c288cf17843e541d38f86303c2a441d188ce1ef20c3c1d1030d01260e9804882df18dc0b743fb8c6e0fea123c247169115f66198aa48adb0d6c2b4c1c317ad159e00e80190279157e011801f027914b6611831e8a5700f442b44ff8daa1dac4c98a0089d71b5c549411f823e1efa191c51f0daa1d4c19144d1897a1d3223bc4770f8905460a887ca899b0d3c32544bf89460e3a25dcb1d057d08c64a983ba82c3067411881610cd511863df82f3007a09e423081bb00fe27bc0cc86e4895316a42d98ab4848f2d2c125824689431ef41d884270d3d11e605c80ae88ef066411f446d85e607aa234c57510ba15c2232c26f15dd0e961d287ca88af1cd433942438842268202bc46501a211c2016c057005a090a229c7bf0b1a133a1efc7cb0f42190c1d2c4bf10ea26c216eca8f06310ae615c82dd0c2d0e8e5a1888d14f6225444e83d501da1dfc1d0cbc1176228b4544835397b22d5213bc2770f810afe4ea87bf138220545d3407d80fa0afa1a2c2fd060603e2194c68f0d2a1f5a18bc4bd0f0a0c82185cad705ff1b245804197832e065217ac1ef14b10bbe36185e685cb083c09e42e18d86141a16ccb5114e10b3e3e08177147d0b1645985ba826b1eec09a889f092a0a1603480aa839b07341a2420d884208343dd426782f616142c38aad0f7d09663dd8279028108e650c87c3146a246a104c66d131107d63df87bb007a050445c41ef93b21d540f1c9dd0e4e2cd20f0cbc1031f1dfc0c741cb84de29fa0d2c7350e4906863de895113062d120c7c357133e03b44ce8844830b1f2c27f879d0f5d0196006822500ca209a0bec6c70b5d04f609e88150f7d054628e875a822f24ec3dd87bd12a2260c5be41158d6629aa07bca251699039644880e481e31b9417982e8818307fc479400f839e003a044c42901e1017e18c8b0300bd00e62508536801f1f1c39a87c700721f0404487cb0a2e16142af877b094e003c36b88930f5d022654580390f82030455787c700721f042c2800f0f060f8404486fb0d39022601c87c10b0a1f1c3c183e90f7602240f040c18f8e1cd401c87c10b0a0d6c17780c10f85022601c87c10112003c2b940f18b4a2f72051c4291649022604487c700721f043bd84a70a5a1f0a044c7bb014600e43e083fb0111039e36381f48113022446287c70072003c39a87c30f8216143e380c10b4a142c08b40a38f960d6c116863116c101c65dd86e700e100e63e380390f961da40078635097e1f0a042c7bb02ee2fb2037c5dd110d00e63e180390f761f1c1ad806f0b1a003c419806f0b1a003c2ba406f8616105c21087bd11c60a1c570822b0452097c54584170f7a107c20e82e90d3a078c56c88e1063101361a9817c80731f0c01c87bd162a1b0c03787c900721ef458a87c7010a1ad40264085962a18c400786af009a16340b78a6080df00e43de8b150f8e1f24210804c80ab0614167404d85422c54027830b06b609cc1438a7f0e6a0bbc051897e8097169416c4039951600e400787c3023a046428d886680731f1c1d0804b00721da43e1851d057900e602586c7085202243e483a1009a072c581830b0f8e1cd4462800f010a01541a58115054a03c434e8a81053e1f0c13985a507fe08e401c83b1012101563e187c9009a02240e58b03001e012c04282a5053e0c2c1ad811505d20e8436384290696068454080f10f8e1cd4139806f118a16941ff823900aa1b5432f83170649015602a8039850e00e4051c1a50412081a042c35b009a072c58188b50d8e10a41d0817d04e612dc18c81df17fa1004030841305020a1425e87c3037a07bc2d2846b148605cc0738519150202a2025c0890f920e8402681cb16060c2c1ad87c70e6a09cc03788c5001e2c5407b834b022a0a94174829f00961da436b898f084e0152025c089118a2c543e4804d03962c0c07b830b06b6045417483a10f8e1cd4139806f001e22d4025815101122314139806f06161f1c1ad87350f920e840e580f7022a0ba40268b03116a012c58a86d50ee21ddc19287c3097a0d0c04286d90e3e3092042c7c307fe16943e482a5053e03f408a830b05ea0214102817b0b1a16040fa86d10d821f5c38182e50586))) (q (ReplayFast.packedGroup 6 0x2aba0acc15902ba02921d1cb9b1682223453d87c717562cf41a983a315122ee45dd892f08a226645624afb8f82142c3fc8bf90a1d2bd64438a7b17562fd45a0899116a62cf45448b2d145a2c344758af909fa2b943ae87a88ebf05ec3af4ad98f7a0294057841708f6187256ac50b106d252636189488e5726741ad872a95a32c7c566caa114352b1653886e7169d2b06393898b0be119963e2877b0cc92ad62c6857a942b100419587c10daa129c50a420b84161efa557c6cd0ced2a9645b875c8c43188401a4aa1944a1d722a0c7c30b4615022f8c5f10e4e27cc4098bf693bb2a5c4ee89f31236270c5fb4a998eaa20244c34a93952e190452fc95114fe24ea4e3c9c7120506de54b81b6940f2c4c5034a599626297a442cb13110921f65888a5e86a30d4443e4a4786a22bfa146c28d10f9288e1468afe8813291c2044a1b948e2962119c233143927661198a1e86cf08cc1b343d187a22872430c3d1143d1e961e883668ca7194c3d247658ca61e9a3aac65314351be64ec8a988c8327643aa45f194462a622e1c5c3063d123e0dc848f04c5160e0e28582855b17c437c41ef855a1f2a07bc1ef01ed08be0dc822e81df044407740fd81fa21822e6c6410b9919ce2c386728dbf04ec36f40f3820e03ca275c4eb0f950f6e31b83da8c3b18743de45678eca1f2a287c3f70acd01ce287807294fb2b74324431386262542275c79f09d5240e3da8903072519263e1864914a2211a324c64913860f3c1e88a93154a288c4a889d9127616b41b387b5143a309c508464994fa0f443aa8a2313b2254449d8649082e16a42c6857b0f862a7e28c851b12f610fc4c443b38be60eca54bca230ea910563cf86d70fc10ece1d9841494fb294453e88468c930f441e787551386288c4ec8951129e24ec32485a9082e16343e585750f462c5254ac7c3144a1fdc38340a38f46028a549c367143e1ed2547c7bd12a2260c0db4a81892a02ba144c28904bd29fe2d28c2694fb28943e1836710d61ed43fb8a1114391cb654b872c8e8f1d1c18384e094d72bc4411caf9104501960098064900f168c4034a6183722f3a52bc2730386097a4a4c171129128063e0806b066e1f040a18a0094ab070c25c40378f820b3c0bb80f5067a125401b416b830e0c620afc15f02d61522527c831153d19f63de8aab0cf915ce3cf85729493067446244678f9618d43c2846694871efc0cd82f3164128fe01f803d099128d61ff86c70ce921462bc88510af5195659488310ca905c60b886148acf0f9c2a98687082113f64f389e90ace13f441e482390462c32519c64d0f95014e2f78647043e014c357445d8b0e0fa422e4a2b8a2a09da196c35b05420cb23f3cb0d161e2c8c3f3498f931e1f12514c5670a122e5a506c7c5131e2c0a261c7c30b5a12c426149bf87361ef208ec11d020a046450b80768edf1ef4363876e933f1eec030808493232eac5a0888d16aa29ec544838d145a29c44758b4f125e192a382c76b064d0e6e4d487048733070c1ad82e8855f0e6c1cc40ef855e03ba42cc42114dd1396562885909c912264b3896501a6122443c45598ab21f0a184c7cb0c6a0c220f0ca2d03c1263e13c84768afb15f42c689c28afb15f44ec8939086e110c4bd87c293130824336887692ff032c01bc037015d25ee1db85ad117122d61db88b492d709cc0dc8af292d31b5c3a5492381922b02490c03d05e609cc0e187ea8b6f16dc208491b93aa20544204903847227c20cfc7c303a6169c0cf42fd85fa0c0c3ea44bb89761e9a454c515115121861bf87df09c11336266824686530ca45a442a985522182474c33711c71f1c440c5df0f8921f643e888116462bf21b9c3730f79238625883f2862b292418a48b793b210ca15bc3b70b5a22dc15b48b987fe22d636684709163161c1f4877b094922ae1aa83590fa9141e1fd866d0a0d224e4d18aa08573173c15c86150bce08b4398487f8f462e4a438c41f083a2a1a42ec5a300b23062427c7a310fd1c0e3818bde908718c452b470396061c0a420c9dd0e4d0fe63de8aab07f20c7a41fc9b3183520e652889f08bf726cc5eb42e78556097417383a98e8a1ca213ac5fb04ea0ea2247c1f903d107d65ed80590e8a10945ca410d8f7e07d4085810d091d20ce0ba80e115a9141e36685070531209e2d4857a90371f2c3cf8150902316942bd47e38bee29f22e6c6c30ba219d22e2c69d0e6d170e2e685c50b851f3e3a28bb28e0f28cc52447018e021c1c3eb47af979a2e5a3d5c69d03491de636188f88edf1ef42d685ca8e131424384476390f22c32395c7350e551d7e14f811e8e9b115c17d874c8c3f16e447c417182e2187a073c7bd0b4a0ffc07347538f3e30a22a6c33f006a0fdc2a641ff8f8616941ff81fe8e9b206c0f3439f8f7e1cd41cf84c883cf0bec22b81e688ef1f14035833708ed19ae2f7866a8b27164c3e5432986522d2a2dcc4bd0f0a16e20ddc2a1037509de3e0858504ed0b4659c87ef167a2d4c5a78a8914e20b2e3a784508143028416582d101f1056e566815a861b1ef42d48429061919ce3dd817b0b0a19cc05245eb8aae2c020f0cbb1112e0782170c5eb05c11c963de86cd012101de2d180768a5714ac3df42ad96060ab420041b38a9206cc2a0471f806a12d4601833e88d71ef41ff86c70b4a10a423547098a0a) (q (ReplayFast.packedGroup 6 0x15de28585a50aed14262e48660827b1414284813c8aff1e8c59b424f90fa093c52c4109820e04245e545598042007c00c87bb0d91122e4b3848b12c907861a883150bba0782297c7450e4514a62c287a316ee1bec59987e0877b0ef459543f98b4a0fe226ccae7104512962bf870c88cf28f42ac8a3a87c3008c01086ee871b04cc09d883a8037006400d86ee862b2b745b742d18dba119a01cc03904ef1f2c28b8b7c827b2b0c09e42498f8a050c1128a0c807313641db8038842f1e7c4b440398f7609dc3e282d10f7a24ec3208a8f12a22b0443089ad051609bc59c821f0e6209ac12e8b5b0f9200e437389a3037e2a543818839173609f459487bb14fa0d442ee87bd17561f241dc8add16de2d044468a7b075e1eec01e87c504de1b1418a8b4916961334124802f178e085c5e9431597922d4c5448a2d11d62e745f9427d85f209f213bc3b705a21f243738bc90f7609cc01e8a7d0f8619545f987f70bbe1fbc3bd8b5b175600e428f893b0c821ef44a88a8f0bb6178458a8ac11672283c57d8af114a2218418a8a191076220c41c84f912c6307c443827716022b9c5358b7316822d4c544874f071a29c45a78b3d165a2c9c37b885511d62e6c516423d96721d7c5968b4116a208f213bca0f0f761ef44c18951144a1f0c49d8765138609dc5b343c395122fcc5c642d18f860b4436d86d9142e1e8c5ed42d1972a1f22165c7a30b121ccc08a41d795f60cfa0bfc77b160a05fc0eb85e080730edc01c417f8436007c0bf41d98f7600f413981b913662bc44068ae9141e307c3ae88870f522b9457c8b0d10fa2d045a98a890e9e0e345388b4f167a2cbc5878b8082ff2c1443c81d907ce154c1e1403989b21f0c0bf85df16ce05fc32a83af0f921ef44d18349054e1eec13983fd02fe18dc03983e1007a142c3bd80390ad6129425a86790da216e433281590b92165a01cc17f059618dc1f087bb007a142c3bd8585094e09dc01c8537134205dc2ff42cb93862fcc576817f0f760b2c3de87ef16722b7458a8af114a224ec3208a8f12a22b0443089830a160af452089f115d229f414687c90dce17f460f88870c6e0f843fb877b144a13e45178ae50b3e0b44341803485a31eec3de8b1515e22be457687c90dce2f2409c850b16722d6c5b98b0d16820b445968b2f164e2e044d085290a5d17fe25a85c904e917f658386010bfa1c8a2cfc7c90dce2f2459c8b1515e22d6c36785ff112626b458382a9164e283c5cd8af485970ebc16543218fb60bba165c4d90f861f2437383b70f7a268c3dd82730a1600f40bf877b0c6219545da860905de12d42f082a902b212dc19342bd8eaa20dc4e142838c262ed210acab10f7905fe1d784d916521eec53e8add127619041db8a8f12a22b0443087bd0f8a2684507823914a227c414685dd143200f413c8b9b050624ec32087bb076e2a3c4a88ac110c21ef43e289a1141e08e452889f114322b743d18b9b16521eec53e828d0bba29443e289a1141e260c49d87c309f2167c3fb850b057a2b945b78b010f1a1f9c5968b43111a142c3dd87c5134200f43e48279043e1b9c1178705064e2f2457885e10666192c0bf82ab0cd505fe3e2835308822fcc5d587c916520c8459c8343167a0b2c5a78b8102fe085442d428396b615b45eb89ad043e071c59c828305161f243828bc917562ca43e287c309f2142c2f08b6f0c962d044448b5314f62a245168b9d17e60c9c47583330d8913663df85850e6a129c26c4b9d8dae26ba5cac6e70cd5216e51686c511d520ce3e287bb00d60212373c30708d70a8441940df81be11aa2cfca250f861d9456489c2800f15fc2cf854f000d19563cf86d710b50b2e59e8bab105e19541658bb9177624bc4cc86e68a53289428587f716021d7450785a309ba14a40e94b0f94a22c020f8c7bf0b0a129c0f882c09067043c58746c58f7620f441982d2807304b409d803885831f1c3df8735094e0b04362450d837214325c2c9a3096d2e0e3f38b2c96fb1e7c2c947b19216074a26cc4d90f61107620f841d0d390ef600b801513660ef25bccb0d14b129861438a608ee71dcc463482b843620aa15ec76b057901561a1828b00a92dd60cd81e496e72fd443e8b27161a2f5c57c81b915e12dbe572875e96db05bc18f4b5d90122c7a503c78d0fcd1d7e5238a0687432ca41d043c38f821dec31e83c30ebe14ba34cc6c300a5197e3b28b0115ba2e0432f840e86e716a41b940298f7600f41798699005207a25abc6350ecd2d4659c87ef167a2d4c5a78bea9057155c4154b4d92a22c92562cac5173d28c64a88b7c831f2d04518818e83c32d044448b5314f62a240f04b3b94222b4232ac8310caa2d540bf844103c10b2e5aa8b4f030605fc1654b3788522e124ebc06b13ad2cd654a8a110471288e5728a2296571f2c58185ae889301b422487d8964b22dc3ae8b0115e22e04244840e96472b9c3c64b21827a202258ec1c3149f09cc58e4655949e195258ec35b04b92c4e3de86c708522ac62d28ab08e0b1b5438248a7914e1f2a0cac319043a0652588c1c3183500ee3df810f05e600ea587c2f307312bfe60f824f11092bf637c8aaf9236270a4eec9d513b91c26384875c940f2fd4503824f96462be20c5c24f0969054e0a9818a8df31be439389f3102622da228c6cf0a6a20a412f415d87fe) (ReplayFast.packedGroup 6 0x2c3411e407393662092021c99d007209dc2fa87450c361ef43d189ad0516087c135826f127619043d280a102722a3c39388610f6a1e7c05187c9144a305454a8839089a01cc2b5804301120284051899d00723054039856b04ee1e8c08a8745057217d430d89ad0516087c137850b0f321e443bd821300fa0aac01e89a115f6066c313833f03ca18ac0c8819305ee242c0038237024a1f6c3eb8789029901f63a2872905f6115c5ba4043826a010c0858301055608dc195834104fa1f5407c817e80870284051899d00721ef460a80730ad624ec3208139151e1c9c4308a950f4a1ed413b8a251072113408a85f50e8a18542ea82b90c361564137850b0f321e443bd813502160aac4d08afb1166189c19f80430c5606440c982851216001c03e81250fb61f5c25e814c82ff05d4053414d8dd617a2085c0890e8a26743d187bd167209dc55b85f504de028409c893b0c822a3c393898312a2142c3fb8b5b0f3e2fcc3cc879101461fbc3bd8bc90e521cdc56e82fb0e5e115c4e189a102fe2bec1468aed0eaa189c517890b03b20494085881680e7267413b81150e8a0ae42fa861b00b209bc2ef877b00e6230c01f818d0cb2075a051c0a3011204363d187ce8147053408686db0db21f0c28589bb04ee1f140cf80a30f8507f63b18b2c8147053404481f5029a2dac04480a1021a29444a88a9714fa2b740a686d717e62d6c09c8bc9127620cc5478a0f0e4e0f4411c8a1913e213e459c80a2829b1f0c3e28277043e2674477810d0db61b6436b87c9014204e43fb850b167206fc0e283bd14a22a4c42e8a0f144a24ec1e8870713e2053439381d3151e16145558826829b267408686d703fa2d6c0a6410d811209dc050810d03fa1f1410f826f007a1d2c17d848e83fb09dc3e2821f04de07c64ce8820834b266441540a396520a342ee8af115ca2be4594831517362eac1d18b2d161a006c31780a2821b022413b80a1034a0d743f0803d0f86142c3e2826f0b462dac3a5880311ce0bec0bd810c834b022413b8b5b034a1f1410f87c311de06fc0e2873113860f3c59c8a5103a6218454a89f1135e053653e8add0f8a1f240448bc917e62cac5078b9b1432136c0a641d3938617c437c85a303a625420a6cb29051a17745788ae515f22ca418a8353029a18bc58641e197ee297c45b41d3984e24ea0d2c0890e6a09dc3e2821f0e620ea20a6cb29062a2eac1a98b0d0036028e266883d03c1028604484d704ee074c1ae80a101461b6436d8b15170e1ef2051c08904ee074c1ae80a30ef602843df89db0e6a129c2c281a5029a2c543de89ff0a2a218a0e9c0890f8614a405187c3014207c43df85850e6a129c0c481d283e3276c13b86d90db609cc58a81b90f7a097c1ff85a505321b3c4be40a38112135c3e2808904ee028c1ae80a10f7e16140f8851303fa087c13781b915dd07f63de87e10db22e1a0f8c9ff033f29843de40a38f8609dc10f826f01421efc5f280a317fa1ef2050c7bf01420aac39a8585094e06240cf81d38ef60b040f987c2833f022413b87c5043e1efc05082ab0fc226743d1873504de17d417340a18f7e161405087c30a16298a08ac6cf0d8626b2050c1150ef61f0c3df87350b0a129c0c489db0142067c1f4844f11620e8429b419f8f7e161439a84a7031204543e1877b03e61e643c8899d0a16082c01c87450b461354279895303a617842e786210d7e185a050c0890f4626743df85850a16105439a84a7031209dc55b80a1135a12f4367819f119a05140a189b2833f1efc15d87830cb623e208ac0890f4626743e2826f0f7e16143e1850b04ee087c13086cf0bea2adc3cc87910f92105439a84a70312276c08a8435088e07141de83e30c7a1fd45e2833f0c42137c1f7411584ee1f0c3e280a1097a1e8c4ce826f0f7e1614285821f04c21b3c39a820b094e062401c8c150e8a168c26a82b90a99028604487a3133a09bc3df85850a1609dc10f82610d9e17d43cc8791082a1cd4253818913b610041958a150daa111c0f8874900721c5431086188113022404fc35b04ed02263e1835f074a02843e486e70f860d7c1d280a1013e1ef41fd8089042a109c3df84a70b0a1dec39a818903e61a7416040a18f961e14184409f8f921b9c3df84a70b0a1f241838055074a1dec1af87c304e6070c39a820b147e062426481f308761f0c2c284a70ef607cc0e182730f920a8428586310d86045436f833f006a16ec29b834f116207f4281819f009a1fc41e085e7019e0334050809f0baa0b7c163443b9622114431c868312a502263de87c306be1efc0e1858501122ae21d2c7c504de0d7c3e1843b0386097455b8223074910ee3e1835f0f920f7c183846b0f7e1f7c2c2850b0af108563e2877b0f7a16941ff86cd0e4a085430e8039087610fc22288b108ba0e8625a850886a72ca45968353167a04a44c843539682223453d8b2917562cb41d08353167a2154544824b14b907ce09981f286bf1f243d1835f0f862c4452b86cf04ee15b4373822d0e221f143df871d0ef61a0c2c284a7031207cc16045e18f86142c3d840918772024226dca5109f1135e3d187bf0e6a082c26d84d710da1c8c36c86db0bf22f4445445298f7e142c294436184320d8446340918f7a10a40484475875a11d445c45db8be61c8a06dc2d301b621522cfc7091601))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0421d87bf102a27544e088b714322c7c26d844d04fa1f0c3e387bb08a61f2423f845d02de1fbc22888d1056e02844a88b27167217744438a250eba2b7407b87c116720284593895116b61fbc18a890915121d3c5288af115ca2be45d5893914220c2c1e18b2f106229cc5d4889908dd10ee3dd845d0f8611fc0b782b712a210ec528848e887729443e387bb08ba23445ad87ef08a21f0c23f87cb0a260d6c59c856d164e28940b782b712a214a418a890915122eac5cd8b091272190450883d1077a08e40fc844d04fa1774443874f07de15ac266895115e2275456e8ae515f210ec5968b3d14e60bdc5cf8353175e0cac13b8bbd00362f342558b450aef20bc2078b808ad711743f784510f761f0c23f87c70f96144c1ad88d1167215b45938a2502de0adc4a88529062a242449c864114220f441de823903f2113413e85dd110e2d6c544874f17562bc44ea89c313be13645968b3d14e62ea444c8add08df2eac5cd8a73173e0bdc5d7835304ee2ef425584fd08dd144e3e187c708ba1eec2ef85130acf26742a6c52f0be6035a247ca1112720ef450c8a25145e1f044ea848f0f7514a65088939077a2864517864107a208e43e087bb148a102423a84ba8a271f043e187c908a21eec22e88d108fe0284593816f056e25445788a1112720ef450c89d50a2614a450883bd0c820f4429bc239107114a618a8add15d22fd42448b450a4f29441e0451388ba1f0c3dd816f08a223443e4847f0f822eac59c8b9b01422c9c15b895116b62f243f78a1112720ef450c864107a208e40fc89d50a262b7443d8a5113e20f0413e8b450a2b17740698bcd10e60aea289c45d0f8e1eec22887c90f8224e43208a1107a20ef428942b78e8a105c3668901056d144e4688b9b01422c9c5ad8bc90fde2bc411c8a51138e13e64f884f90a132be456e8ae489f32eac59c827d0bba221c15d830117722eec49786ff161913ce5fa82ba89bf2bc44f88ae9062a2fd455184670435136e550840885a31da416844d78f7e270440a8aa489ab136459644cd8e8a1392264c7350d19123e24783c0887725443de8a110f822c3421d84a5803618bc5cb448f968a122e551847589161eba237c30b105d0f0e57884d9161a122459f430b927222dc5128a110eba1f0c57887bb164a119c2ae883b17020c2c09783c288bb1f243e3845d0e8a2ed43e287bb0f821144050846b933a14bc2f985ed01ae1f0a050c7cb01422f5a22ec7c908a21f2c3dd87c50ada115643f87c508a21f2c3e0835b0b5d11463dd8447900e1f0a1fac4170b520fd207bc0f7088b1ebc3d4443b95e22b741de8a19145e2a8c5728af913aa2c34565848916890fd61fa8473116910d628e8b90881f284427e89a70eba166458043fb95ba103a15bc66d056d0fbe5d5889887c71df43b2414d876a053216cca7305b2092c5d2882e878728443e08b010f5e2cfa1e0ca25145e1f0c551862315a10ef63208afc87531f2c3278454874b1f2c3c286350ec10e8e3e587850a4e159a1d0c31517ea13e41f08b20872b03b41ea429997920a621b9c7f114ee24621b3c395067d0b7e16f86f886bf2f243bf43578f8e1b6443143538f1e0b1a195c83d099a226a190cb9b12510b1e0eb82c686032ce418a890915121d3c596830081c721cc07182d286131884478430197360a0e59c8bab167a093c5448b0911320bdc1414183905e060a17bcbab0f922f045e18bb9177624bc5d782d7158900e601c87c685cf169c45e42df93162102165c1b707a90a0e0ec8282858f06dc42242bd967a18bc5cc40898be2262c04442bb910e242453d83c2853307645e08283908a1dfc0db427d95ba0a320c1cb4f030509de41a8bbe84c328b444b424f96862d5211ecb41111508de5a08b54842b1e94435421386ce21aa0fcc7a50f6907ce5f8889c83cb2fc41ab40ed97e203b20eccbf31139075e5f98356836f2fcc076419f80da11ba0c9c12903e506462108698831f142c252405586b201520c6c3730f7905fe4eb87c4829b107c51c41358216194a077c14301dd049609786de81e717cc0794115933a2aa2085c6f90ea904262d2841708e9028e0308670814307141de4089836e1c9a021cbe115dd00e605180390bbe21743e140398f86045408580a1007210a42bb85a507fe010c3638089014e0a0c02b4039811209dc01c8829008606e413982630f86045405183fb0216042434e80a1007a1d2c0fc82fb03d100e60218038822b022405187c30216010c13b87bd162a0b2c318850b176a129430587410e760c82085c043133a1e8c01cc0390146177c3e1896b0f7a06e413980a1030e09dc2d282890d3e12e2021c0430f86042c04481f4821728943e187f7127619040508139151e1c9c43087070f7a260c4a88089014619545f9850b00862bc43f78bab179209cc53e87cf0b462d6c5ea8a51057a2b7406580d1019227c427c8b39051a2ba457288730a1e2bfc57c8b9b10f2221c53d8b0d112a093c0c740438f86267401c80a30bbe028402185a507fe1b3402c8aab181601f602b80a680e71774444404384e602243d182770f7a267459c893b0c82028409c8a8f0e4e218454a87a50f6a20e42268c1500862c9c5ad879f17e6028c3f7877b0f922f245288add051a1774443807d0552267c039407d95e21fbc5078afb143220ec27c8ae515f2) (ReplayFast.packedGroup 6 0x29cc3ae859e8bd717ac26a459f960217e2284caf112c61422122c3e1071a17fc2cf41998332091216ccb27072a2cf416c42df954628a430442db85be276210dc21b05b518265ae8acc8bff0f8400d8b1a85332a245d4829889af242426b87ef0c3117f654485fc85b32c9c16c45fd8e9e1822284caf10ade14222d4caf11746186a2aaca2511b907ce53d8a8903e50ca65c08328847b2de411e85ff14f62ca444a87ef0b5113565918b8284c31fbc2aa41f3961209840f942d98bfa04c416c439595e213520f9c1f30bae0e522fecb270f8a29cc52982d995e20b622fccb2317062cf20fec1fd049d144e574893d16f208f42fc8a7b165222543f785fc86732a242898b0912522ef419c45f99732184c26b85f8800f001c3e1461d8d0a1a0452589b6867322641af83388c372b7424742998e9e0a622ffcb791732184c26b85fe8c332ca45cc45a790621db219cc5a706720f5225fc7bf12a612fc19f46178d3a13ca003c7bb000e11fa30acbbd0bed184e59c85968c1f1e8c42c44f3935213ca2fcca7b112a17e214cc899053118062dd8bf512122a243a78ba317322cf45398ba91132166c30088448bff29ec54485fe8c132ea444c859b07aa18060db832106bd16a6484859b151216a41ea42e394220b8c09e45ff961209842fa85d7059517f648485f98b362a2442285a99612175c0db424f967a093c5448b0907de166c42281b70bae0d7c42a85a912510b7e32082df077907965e181e483af2f0c0eb435f97860d7a2fbcbc30f1d17d65e081d68baf2f041af45c997422eba2ddcae7148d169e5e485d68b372f240ec41f3979207ca19ccbc9067108f660f823c8b2f221411e456f910a221a2aac885111114364048a40891f1f9c52c4329961a2cba187c5f70b4d0b8e17183c082730b8c09c42d185a21f2a004c79700110156187805485c7022454c417193e2271c13e40078f86001c09ac8070f7500263a18008800f001c3e340f78d8623ec3e18949067e17445bf832e800f1f0c3a287bb0aaa161c528835d01ee10d43e489390c822dac3fb8a7f182e21742858c0905ce1e444a88b5b0ada02842ef85d10bda1b64286821f04da2f245078b2916161cdc39487dd15e20f442478add05c6270c0e986cf108e08e40b889f10c4209f431e85dd0862259c5cd813515460c045a48b4b0c960ca4347869509ee001a2aac0f7086a087c2aa455b8dca06ea2aac7c9086a0d743e080f7066e0c9c05085538f462e4c3dd435d886a1f1c3e1835d0f760d6c1fa441d94de10743f0454f8c622baa298c60f09c10f0e1e187c481ef03dc3e344f38ab60c7a07bc7c50bbe13cc3dd87c302de107c07b43b38b1a105c1d989a91021107e2c685a30a6215ec20f89bd0a9b1a742ad45318ade166c4d444f38f8e1f143e180f70987177c3dd8a6f083e035a1fac52f0bda153207bc7c30f8a10d43dd87c70bbe03dc1f1c35d06b6153207bc2af0f761f1446887c306ca1f1c1f480f714a22c9c49c89c30df219044308a11138e08e44f887bb0f861f143e384350f7e1f243738add051a17742618b9b17922d6c50c87ef16722eac3ee828715e20c045748a25145e0f8c2988aa307ea0e34107885509e514c649c86f9142228643dd8a2f07c612b65518109146d03de21a87c506ca1eec46887bf0f9203dc14384ad03762b7c3ee44ad8f860d943e380f70f761f14468828707d20abc52887bb0f8a2b745e480f70372270c49c89d5116e2d6c37c8a1114321efc21a8b5f15d62e6c1e08b390f8a1fbc59389390df219044308a11138e08e44f8828d0bba221c53d87c717562b945b782bb05062ee45dd84fd165a1c2c50387c712721eec49781470efa042451843e98c6a1b5c3b4879f14250d963dd85870f861f1460487c70bbe21c2157c7c50f820abc3bd87c6855f1f043dd87c30f8a0abc31982e70b0e142c43783e90a621f1c2a7863b092626f40798a690b2e1e442e485cf0c4219841b286b90aa90abe3e187bb0f8e1f140b787c10b0e142c1f484ad0b76177c3bd87e9138a26f433682af063d0c0659c8b6f11122eac180855305750b9e3cc82e68bd3124c4de8774872f1efc3e287350ef60e5a21ac7cb0f3e10d22f0c72f0bc110d621a87c28bc31cf439644358f9610d43dd450d8a1a1eea1cbc7c507d20e5c2658490834b2ee45dd892f0349022604483bc855f0abc19f403b80760cf22e1c7cb0dae18d445342e78d960b9a2ddc77b11a50ea63e587a1075116a61258a7286032b9457c8b0d06021f1a2d3c0590d3a170a09ccb3b027204f22adc4b10ab515ae3e5856b0eb5103e42a8129081d15ae43a87608aa7006c317883c8217042c5174511875612d20c2c7cb0a221dac02c81848a8f18bc325432f8f860fdc2a98546865b0cbc1a0832c8a531c3c30d452193521f92289c8310cb9135e5ec824e87f30fe43de44c385522e120c8c7a30321130626087da88bb11743e1413d9422270437c8a190f7e04d41ec87c11546083c5088ad11546166409e43e3942225442f88a19145e1ef43e0893907c62a8c50d800516362f343b243e38be2286449c87bb145e2a8c50d846707c5123e1e881f888df147c37a445d8a42130a21dc9d509ad0f0e5b4833e81ef1f1c22887cb08ba1eec3e1816f08761efc07b830b933a0d6c2978ad30cd903de49c864114220f441de823903f2)) (q (ReplayFast.packedGroup 6 0xe43a2802d0f7e161403c8573076e1f2c10f87c50f86142c6038901084e141a03cc079011e1f2c28b879f0b861f1a047c079005a08b43df87c717361cd4253877b06ae027c5ad8829043e2ce407f879f01b2038c3df8585007213b403c84a70e6a06243288b2715ba29f452889d513820f3c40a884113b225445fb850d13e20a340378a7b0f7a260c578893b05ea24f45b7814f04e6276c01f877b0f7e064c0478bab03fa03243f8414f944e2b74528803913aa27041e787bf102a21044ec895117ee14344f8858509da1ef44c182f5164e2dbc03c84a70e6a06243288a7d051a01bc53d8611034903fe3df8ad50f85038e4ed87bf0b0a0e5a06cc7bf0b0a1f1c3bd871d0582064c3e1409f95921f0a03cc02d0f8a088c03c807b89d61f1a03cc7c5043e00b2031caab0f7900b63e1850b005a018c13981b915de1ef404f807900f5027e3e5879f16b215942ca845d074501ee016806304e607c401680630f8606e41398aef0f7a1f1c0fa4079805a2e24031c7c30a161e8c4f5811d00c61f2c1c881850f8d018e3e18ac90f7e00f42858c1d0b461e8c0c789eb023a21442c4806300f201ec3e387a300b21dec371869d150e0f5c3a185c70c3a09d203dc7c30b461e8c234850b10a200b413c82670f8e08ec3a684f080f300b42bf81810f79018e3d187c500c601a63e787c680c71f0c564802d0b46142c4288c1d04ce01a40318460805b1f0c01c809f038e0cbc3e38079013e070c1398b5b005a071c5d587c90f8629f456e803913aa2944297899d0f3e09ac3ee8b390d9e0a2c60a87ef0bbe217449d82db152a27c4146807b15e22b74528803913aa1f0c0168079013e070c0e3852f133a177c42e893b05b62a544f88a7d051a0ef42d187450dfa30543ee828b16721e7c13587990ef606fc0e28b5b17561f2428587f7144a2cac50788dd1546023c2ac80e301b21f0c5828b07071a18a443c862d0e3e19fc3fc8781052d03665cd851280f72c9c037807b007a038c06c8159010a053c19340d9964e29444ea87c310ba24ec16d8a9513e20ef4297879f133a01643a28af10fee28941098add141e036446e89c31546078449e823706be0a642af821a80f71f0c01c85df10ba168c3a286fd0fde305459c852f133a1dec28589d50f7e276c03d83bf0b5a1cd42538737032600fc61081590f120ad2071cbb9177628840ba40d98ef6168c2858853150a14c2047c0590b46142c3df89db077e052429840798e8a01e40e1809e805b00e404f81c70f860cbc3e3802d013e06fc0e281c316b61f1459480390e8a071c5d587c915e21f0c2d187f7144a29f456e89d514a214bc4ce879f04d61f745958b390516283c60a86fd0466192c54a89f1051a01bc03d808f15ba29f4528803913aa08cc54a89f1051a01bc5788ae90a5e1e7c4ce87c300b2260c3a285a30a161fdc51283bf0e6e1b644de8aab127615644a8810b077a2d1425d83a115462c04484893d1706180459e83e114e605d414c408f9386074c0f088dd154624f45b7836715121d3c5cd859e80f729445078233152a27c429787990f221e7c4ce87c300b21d1457885a30a161fdc51287bf138220542c283bf0e6a129c39b83cf03c22104304875d04161b6458084ef03521dcc300402d80721d1404f87c30a16213c3d181b117b601e43e287c315921efc01e85a30a1621440bd80ad04f207040e4881f005a1f1a03ccbb50f8d00b63e18ac90f7e00f40a0881d0f92142c3e2848d09661b94151834b0b1601e43c5885f00fe290c50b807b03da00b41d4832d01b2023c19983450585027e3e3825904e61f0c02c809f08da096404f87c3007201641398b5b17561f2457885a30a161fdc5128a7d15ba275452889831836267459c826317b62b545b5818f0af214bc29a8c1505ce164c07f87bf1386074c49d817b0b121a44339815506aa00f44ec814101760334068806d01c62a544a8810b06c227c43128aa315d224f45bc859706721fbc32a88d7121217f44938a7315ae0ca219cc93b15e21f1459489a109ae2e645078b9b0882197c19c446d8f7a11b44ce825c88db14bc2f68b8686530ca459e409f9622027a12cc7c70f861e8c56485a30a1621440bd811d13d6213c3e78a87000222043df803d13de11b42468adb04b2151a2f4c745076e141a2d3c07317d229ec54485a1912a2c242cd85d70aa306dc1eac845133a0f520c0c35b045d05d65dc8bbb05ae1254053818102ea0b4a2a3c6e5148514063de842901cd0cbe3a287bd10ee304a07bc5510d860cbc07b447d8bd2029a227c6cf0d86295a1afcb2713e2113413e806f062a2424544874f0eba2c045cd835e872f113c1cb41f783ee16820c9c4a70b0a064a15ac33f0b9e0ad428043679212151c26b430988fa0d9a0f9cb790c26135c0f94035861200d207bcacf01ed14c6515831e89e31e8c216842b0fc513563618b62875713c41d5435f964e27c418a8395049e04a456e8b270f8a13542cf8531049d06965788bab0bd62fa45448b091132166c42281b70bae0d7c0d285a68b5b0aac39b87c68a2316b452685108c231ef44a88983168d126e24d88048a6304c432844f589ea139a15ec6110a6108de5938b6f127a2c9c3e28909046e0af4328410b92a227744ea81a10216261c19a45f996de167e4848a89161222642cd8845036e175c1af84fd1252) (q (ReplayFast.packedGroup 6 0x24210807e81cb285c061c7a30ae1021602887c70eee1dc400386d500f61f2c00487c106b600a40de811315be104c3728669152200043d184d106461f0c2d1848513d62134428842b142e120c2a481b300ff1a7414887c1122613cc24c82b10b3a0a542b1814b010901463d180071492070c1798273007a07a43e4800700a201ec3e580090f8201fc0bb803d04e6248c014809b0bde1b0c421808515c606d433782c481370d6c0c08adf037501fe01e82730d42198c106407b805201ec3d087c70f8614742df83fd0b6901ee3d0800700521f14137807b0012087c3e0803502ee01ac19b819d0f8625fc120851d07fa27ac04d807f0dba1f1a03fc7c30a3a1e844f585a30f820ab40728b91050901ee02880290f861e8428e878502a20ff44f5839080a3190c028851f000e1f2c1ad80090f8218c43e285af0f9101463e185a30d4900a601487c307be1f1a014c7a300fe01ec56f87c306b6121428f814f0f8601ec03f84850a32168c2ba8adf000e00243e0817706b6070c01487c300f602a403f84850a3e168c2ba81a915be203c089800700121f040bb835b0386014400380090f820d6c0e1841300c202d2028c669064623343e28a490c62062c343811d096a09cc01e818103d2248c4598a7511b500a63de80c30ede1b1c1d886450a42039c51a8001069e0a7437286af0826018435b8051005104762d184af040a150c12b824d09ce1c3c37840b584e615140ef407f835201ec56f81130f86001c00487c106b610b4210807f023a26a405a411d884201ec3e1800700121f042a084b1142e02d6000899f0dc901fe25e81ef029d01ee3e387c3000e00243e08177061a06c4139803d124601ec00380090f8205dc139803d12460bcc2d1835b0386087c0358a01155a2364121897f015e2ad43e480b9016a01fc52182a1034a104c0ca849480f71f1400382730b4600243e087a3023a177c46887f3133e1a74279807a8363001c18681a900121f041ad851f0f920d8c2d787c50542001c00487c105e609cc01e804d07320d1446887f08353001c3e187c700121f0400386430a3a1e842d18273007a1b5c5098993041a15c20d2c1131301064e595819180121f020c7c2f102f10296057847b0149053e5458316815302a43e5810f8dce1f22054c7c30a3a1e1405487bd16261b1c2d2814e81530bcc0e1800704e600f40f489210f8614743d080390f8205dc0878923113e00ec09580f50152108432b403b80721f040bb810f007603d4502403b80721f04490803a831700f413a418587fe12d4541417f8f8a08944c74165890211cc05340fb8f8a0cec0b280fb048105d604d817e82bf09cc18c89b300661faa0acc5a307fa14ec27040d994362a8c06c876482af0b64016414f8f86190c1ff81f680b72c9c4f88af106be17fc30040278482009c02d89b882831f0c09388e0826f055c479412387fe05f454d867a820320b40808137051e0a4c159411f8f7a1f0c1ff811f094214ea08fc7bd0f860ffc25083f282171f0c257854b04ae13a2061c4370886170420c8b168007000c4ab8778816f09cc019827f016e030c3f8819104bd03fe11c817081ef05ec53140e58f0a12c40728b7a807300e400340e5853e057a071c3d104721c1c172884081b3119c07240ad94da2b62036c6f911ba0cd4508806d116d02ae10a81f90fee28441e840a9814e0504405409f909a2682047c067019202a203dc7bf02ee00f4179852b00fe126c091406d80722752034c2fb08ae1fac3f087f103d21efc08f80f5101500d63e2826f02fd00b658485f512520362004c02d006a00b410f80090f861f1c3e2803900b31d142ef8c12801300b4414800912d61e8c03487c9005a20a400482290456156c3df802d1052002404f896a801301b401c8009005a1f0c3de874512020162036c02d006900260168035005a1f245d5807b133a1e8c3cf87910f322d6c10f8b390f8a1f0c004808f0f8d00263e28b2713062b7449d800915e2294401c89d505b62a544f88ae90f86168c28587f7182a28943e287ef164e242411b8bf515462c14583862f071a20ec085862d0e3e19fc3c0830880131f1c3f78add14fa294401c89d512760b6c54a89f1051a01bc544874f0f86142c5128b9b001201b42d0408f8bbe2172036cadd14fa0a340378a7b007224ec1de8273001201e401e89d514a22ee45dd82d705aa155c24a86910fe202ac507806d11ba1e0c55189c3116e17e203dc7c3005a01ec10f87c50fde2c9c59c827316b62eac4c1800900f200e43a28af114fa2b744ea8a510a16168c56a8b6b17aa270c0e9893b01a203240f089d90a1e21e439c88830a1a01bc4f88ae917ea2424047821f0f8a0fa43e3408f8bfa29cc59e8b99127a0bd44a889010aca17a203dc0690013002401c87c30e8a00b43de8901006a01663de821f0f8a235421385e8801300b400480358f96193403d4009805a00243e2822d00721f0c2d180790e8a305401a899d0e221c7439086fd118a06742278683067e0f9c04740358f86168c285807905e600f40168ad516d615e40bd827315be248442f400980721f0c2d1850b00f200f43a2802d044615b43e387a30bde064400489eb183a047442886fd182a0c3c02c818f01ee02b4113869d0b1200d419f884901a217842db40d98c2a1542047c7c50f8e1dec0c5866480f3) (ReplayFast.packedGroup 6 0x3a409f8031016e0d140a9812a809309740bb8adf096e1d14024885680eb1f0c3e5835b089e1efc00487c10f9216bc3e2807500f70b9c02880010c621e8c2f784cd17161abc2d184d50d661ac42b887810b7a14fc1dd4075944a00243e087cb06b61f242d787c50fde2c9c150833117562ce450889c1079e0f440268add038609cc5288b5b04ba01ec11687bf06b6070c13983ff0b4a01d412f80bb01060244051812706960ecc25b80330fe1028e041835b089e09cc1db8471131200fc21f87f080eb16941ff822d0f920a841ad844f11aa109c03a85b902ba174455589a907e607ec0ff80c1026e0eb447287130a5101ee3de895113062dc42f8825f047205c414589f100de028c3e38b9b0bbe29ec05689bd127601fc09e8765062a24245448b09113201ec07282eb018a05a40338b0110e6055a03dc7bf0e6a1f04266807b107a055a056c35b089e08b434187c90f7e01340e180ad02de0ff428d819f07b6031407284cd17160cfa056c5df0f7e08b43e482a106b6113c02681c304e619b40568347008e0c7c2668b8b11d2187a056c4b7063e039c57082a512da0a7c17580ad019d039e1ce8b8b0b461d141da8b6511f21384271853f098e301a072c2a106b62b844b640c585d6031434940ad8b1a0e7a051c7bf020e046409386170f8d024628d819f0d162042041c273082e10943f8803f006612dc1a5898880eb109c21287bf11d21f1c55589a90a99017e5cc80cc806b001c0c880910f3e00d43ac85230a4a19b43fd4035800e002401a40378632017c051403581221f1c01a87690f8a10543df89a1088d00d601a879f0f8e1b5c3b387850f8500d6073800704e608b431a87c5006a0cdc035819b048203bc3df803d140202bc03a8083038a26cc3e18249044200dc0de80ac8107001c31a87c500d603941168273066e090407387510eae00d407787bf007a02bc03a80eb0336097418e816301f60584040808311560bec4f640e7800e039c077c091082a1f1a073c7bf02ee0642072c7c701221e743e740cd96721fbc5c740b584e60dca04ec175048101563de842900a902463e380910f8a0d6c2b487c30f42014453340918dae1f0c28e87690f0a1e7c5ab40278102009a01dc03b0f7d01b6004800680a72aac55d831e8027001c006801314a90126077881906fe13d2000c7c900721f043e5835b00521efc36187c30f8e024439a81050002014c3e380b5019a17bc31880290f7e128c3e180490d6a163442c838f04221e4c3cd85030982199a024c92f0f96294401489c1079e00e450883d10f82014c1ad82a108022894233870713e21efc09d806d1546003c59c8add0c920a343f7850917362c9c18a890908822eac44a8af1127a18c4282834f025a1f0c1a18341097a1b0c0268051013a01241398b0504321bbc0ee817300ce26ac057404997322cf4608802d0f460b9c02486af14d22e0435886b30b022c04380875d0bc6039a04ec0390f821f2c318834f025a014c1ad82a108021f0c25e86c300521efc0e1830704e601441cc87a305ce1abc53485910d621acc2c087010bc605f433d87bd037a01fc5328413067a065c04e40b58f9600e43e0835b0542100425e82730f8a11dc2d78b030a3e011c07c40018f960d6c02981c30f8e00e43e082a108021f0c1a18341097a00a43df827300a218c426a8501008e02d43e580390f82014c1ad82a108021f0c25e84d500521efc028800101ca29d41ce89a881cb1f0c3d18484816b03941a4841300c206f405a85cd14d20624354849d0205039631887bf0542027418c87a310b2177c4b682eb01c904163e282490b5d024645180470121040e1ce831e81f307fc3de40cd80721f043e5863100a60d6c15084010f8612f413981c300a20cdc03585af0a3e05140a18055008e064c066819881cf05f4576406d8f7e1414098812d138201b425f893a819b08d434482dd0baa0bba02ac7c30f7a07fc07340538f921f0c3e5835b15c20954150896d05d617bc01c87c10f461b0c0288053019a08a4128864701f22c0c25b83630696039402a87bd01fb012c29640f9868e011c4df40e580721f043d185910d8617bc357804d0696033c18f89a907360b243de80f90891033e082852d01f21fc401f8b64819b1f2c10f88e2818f14f429f85cc818b03e4054c1730fb1021619b821f0f121f0a03fc0cb140501ee3df881513aa27045808117172e10dc26540518d5a014401487bf0d561d1445287c680a310ac216869d0f8d01263e28b270fde060a014c0490f7a00a41ff87c2809300a40de81c3000e01ec3e5835b00121f040bb80c70f8601ec3e5807f000e00243e0835b04a2063c1148253010a014436a8029037a070c05483ff0f9203141dc80cd068e01243a282e102b1033600381c3005206f403d87cb00121f0402886d5010a01fc129822906b609440c783ff0f9203141dc84b701de1d1407e40c78f8a09bc10f88d9066e01ac032803104922a42018c113006211e44c040c58f960a841ad81a5018e031458180cd019e0c9419882fd02060bb4174407f80f61f2c545800700f61f2c00487c1005206f420987c700a20d6c42584d1064601fc03d87cb000e00243e08143010a070c0008b03039a26041dc874505c101fe3e185a301ca1f0c2d1848301861f0c2d181b30a920464083885100a21f1c3bb8771000e)))) (q (q (ReplayFast.packedGroup 6 0x1f0c34585df07661fc401f8a3f093a2aac104851b1021018e03680a114a2018a050c0df13820f3c2f88861142214da031cbab00c601b43e080a10f8e037c3df87a301fa1e8c3e180df0f7e21643e1806d0f821e8c00380a58b220292031c0df0f7e001c07b806316b61e8c03687c1022e1f0c2c8860f0149018e07a80eb144e2c9c56e8062822f2d6c3d181018f8e037c3df80fd885a10ac35587aa81ef03d455180df138217c40368a110aa9018e5cd8b390496037c4e083cf0be221840fc839306a201bc53d87c70f7e0d3400c800d000e2dbc484812715122c2407d8bb9177624bc41e870b10762e6449e8af10bbe168c0868745075e05b413981b9162a12c4031828881eb155c10787c081d72e6c5938b390496037c4e083cf0be221840fc839306a201bc53d87c70f7e034c00c8add00da2dbc508890902962a241ec8b09127603ec2c684cf107903a63f0816315a61c5c55580fc81cb12f40ae40df81ca1ef403680df0f8100d64b1803481cb1f0c03687c101be001c0bb806704e600f42d283ff15b1037e003803d02ee09cc49140c18fde2f8a02fc05f027502be49e8b99062a0542013c28d144624f4247856f004d029653280df14ed027637387be81031be42be893a806b24f401a405380a61ef203cc8b706262fda006c00d0f8d01964e087bf0df222dc0bf402794f60092006c027001a040c3df402780ca1f1401387a3000e26740068be50f92033c03c87c080cb009c3e2802b02860192015c06d0f81009e03687c1004e1f143e1800700d600ac28f80f7136a0922013c00d0f7e1f143e18ad5000e0cdc035821f04de00ac013859101ee06b428c866d0a5d00ae00687bf083a1f0a012caa701f500363e2802b001a1f1c003806d0f8205dc0358279007a2684057899b0a5e071c2f985ed004a125407487bc801b01b43e0800d005603d400381770f8e048408b402b8056001c03687c514021f0419b817700d60194040899d000e01b43e28a010f8204b419b817700d609e401e87a317ca087c0c880e5018209043ee8a81015e03ac0804065933a01b43e081450f4617ea015c06d0f821f1419b800702ee01ac0328081000e01b43e087c5066e01ac13c802b030a125410f809c80cb01b43e08b93134100ae3e387bd000e01b43e0817700d609e401e821f0f9e14bc4d080a5038e105c0c68532801b003401581c7006f14bc3e3402b800e01b43e280370f820cdc006817700d609e401e821f048226840578b9301020b3c015811b03d500de03687c10f8a268408287c2804b001c13c819b03ce045a006c99b000e01b43e28a01001a2674003806d0f8205dc3e2899b00ca00943d18ab6801b26743d1821f006e003441f40658f8a1f0403583370492020201bc7c5043a01b43e0817700d609e401e812d032200dc18c81a30f7a019405281bd0f861b3424f41918f8a01ac19b821f04de02720c7c4530785062e5d4882f095603b20c4c6850f0219e20c2c03d0f8205dc3e2806b04f202ba076c5c901da2e6c13b85f6808f0d6c00380390f82011c5888b15018a00c20bfc8dd05bd009e013823e825b004400b817e81db03b409681e4806b07cc01a823c83070ae4003407980f2001a05ac0b50f75036e06d80068283041c0a0407f80fe1eea047c08f0f7505f62a785d90f9504e609c8156806300c4003417583aa06920b9c1cb000d02ae05587c282e31ef4366869b090e0742092c60b0c1a1382077c21f0f8a03bc03dc00706b6113c03d40ef800e09cc0e187c905420d6c58a88d514ae0974100817101dd031e09285a30d021a1434384b5046213941ce873f158e214406389a882e30c6c55f4137921224f402f813682c72b4c39185df02c32aac025866c805b017c01641578f8227545a282e282572c2407dc8950256175c076c0ed07a903c601c82a90f8103160a184b6810f08b45194049818a0ffc11680870f7e0124007892b098a19dc33d89530c161442077c0870f7e012400782730386014457980590f8d039e36786a304bd031626981c30092039c04387bf001e168c139899b13621c6406287bd15e601442b840c5949a1b341d5815680931f1410f822309a6020c4b9881b00921f1a043c0c5055603c431c80c5010e03bc115855b0f9103be15580ee81e31f1410f822301df020c40d40c581e2070c139802915e61ef41ff87c7018a087c111821d01de03ea062c7c5018a05841a480130d9a1284168416183860bcc372898d0f91031631c8229018a03ea078c02904e6070c0068011034a03c4101825e81db03b401a81b6806300d4018407b806a01ea0abc1850f95000601a8000805b00d4016415394ce1f2a02dc03500b5054601a85a6829f00d41af414b806a167a09dc035053104de01a85fc825b00d40eb412b806a166a093c035049d028601a80a0822f085c3e54113806a2caa082c8070f95040e20a87ca81f71d4c3e540f9806a0c9a077c4ff0f9503a625487ca81cf18d43e540e5806a16ca067c0350b5d031652d87ca818300d446640b787e21f2a056c0350801028e01a832481071e143e540758dae1f2a024c8750f9500c63e5835b038609cc00487c100ea00a4179803d03d21f2415086e70b5e0cc43e287c30b46012437385a305420d6c014801302ee00f4179804d038609cc00881130b062c74360825f0f8e1d1427180590606) (q (ReplayFast.packedGroup 6 0xb63de8951130627742f88089138224ec3a283f50f92267413989a301e220945db81c7069205342e2402b800200343e385df0f9203c43e1801f000e071c13985f3104a014c08c861680531f0c3668182804b1f0c00389c30be21be44a8893b082e02044478a9e804701b43e080d704e601fa009c7e115a61c8c36c8160801f00342ef80e90f79002609e80ae8007000400687ef1672009c593806d1422007c5ad8a5101fe08e403789f114f60c5401240018f8600040078009000612f4424806d00261f02010c7910b1e15e2009c7c905420d6c0568087000e00d43a2801306fe26141008a568027168c15e8125077613841db87bd0c0e059c33a85e7002619d400387c90106179c0e587c50d061a1c4a9809b0f7d004e00980830f021e1c10f87c50d0212d427b8791006d004e009899d006d004e3de822f000d000e01587c90002073c1ad8009001e1f0c2d1800700421ef4143817d0302026c58a87bf000603bc0038b1500a209cc0098495067a019c34587a30ae9008601087c300020d6c00380230a3e1b340244023801e00843e180010012001c0ff802304e6021c0e7835b0086048c01480510bca1efc354879b018d008e37a837f03fe1f0c010808702820ffc00081cf060a0d6c1508009000e008c13980068047048c54e84b50cee19f42e9831b009100860a087c307fe00040e7835b0012001c12d80210f8600041ad82a1000e146c191822f00121f0c1ff8001039e001c1ad825b0cee050400784a1023e124c14d811d0a022d82010c0210002001c0c040218942124c02a8b60801300243e2400f8002073c3e1835b00721f040108001001e02743e440218f8a087c0b987bd07fe096c01084dd004611bc06787c880470d6c54580848043001c35e8ab6800300840038001008e008c3df80270f8a1f0c3de88d5084e10943e385df0c2d008e0878021800e1f0c3e482a1004e1f1403687c10b460d6c0e180310a3e050c0a28021005205dc3a284b914ae0d1c00881750d820ee43e380590bbe1d1c05c8159096211f2010c0310a3e0d6c003844f038609cc3e180270f8a168c3df8b8b0042163455a8851087209740438683031e1f1a010c0270f8a1fbc59c8a5113aa004c512806d14221f044e083cf01c627c459380310a3e1efc48d8021062a242411980ff00de20540a1835b000e113c0e182730f862eac49d843b005a01445ad84b904ba295c5448033010e1d3c3f8868310d201ec580898300fe032405d839510e625440668895004500b60368a11144a24ec21d80270f8a1fbc59c8a5113aa004c3e089c1079e038c4f88b270062147c3df891b00420c54484823301fe01bc40a81430386001c13987c317560d6c46a807100fe299458d887316020e5459e8c110e9e225456e802d004e00d43e2402d96b612e452b80cd00662ea407687f1095602ec5a6882e80470fec0c540219422289446e89c10f821f0c2d18a5105be019403c8ab51275004e3e3803b0096001c01387c500262c5400ec0590f85004e01d804b000a0d6c03680310f8201ec5d58027164e1f14010801d10e6012c003835b14ae0a2c588822903862dc459c803100da1f04512803b13aa2844119804d02862bc40098b5b003a008c12383e1000a294456e892102be19243df89c105d6220c1e78b9b02d201bc48d806b14f6237444a8aa309be2f8c016407b8f86168c28f800704e61ef41ff83b70216018c0198170805b24f4544802c80d728943e189d5166a1c1c5d688408077070c3e3803b000e012c527403b80721f0401d87c3000e06442ef806b0b4a0ffc366800500f6012c023407b84e600c40628347114600cc1dc83f9092e05c2035c04b008e1ef201dc0390f82001c0c88021001e00ea025c00700da1f040c887c3006b00a43df807a804f00ac02587c3001200d43e3899d0a5e17cc2f6806d0b4626a404f87bf1736009a025c009006a007c10f800711dd00d63e380090f9206fc0e28113133a071c2974009800e00243e087c906b60cdc10f80f90f86147c2d1856d00a2030a013ca5114221f0c4ce841d127619041e889a113821be411c89f1138e001c139821f003e098c3678bab0fc21b641558ad3144a2d6c00c800d00d60cdc59c804b0fde260c232807f15e203fc4398add004e001c13985a501762aac34585b0804f2544576813d006a0914013404b8f7a169455588670096172a038c17b180d018e0a18145176d012e28f851b0a32028c55980e4803f04343e3401981be1efc3e381030f92018c4ce80df0f7e0d641aa87c315aa1f04047804b000e019c13980df0f7e1f1c1a68021003e006405080dd0d1601c43f0408f8f8e037c20e87be809703d451280df13820f3c3df8063133a1f0c56a8a1107a21c1c0558a5113e211343e0800704e62e6c3e380d3001a1f84569841d0db22eac49d86f911ba2a8c1a8804b12a2253c5558591011d012e3b28b010096001c06f87bf133a2b543e08b5b022e0292025c5bb01b61f1c031899d01be1efc3f086d915a61f0c025800704e62c5408080a880971ef461b8aab009617cc30140db95e216a406d85a904962f8a06dcba3151209841ee812a81531f1c06f87bf0fc21b6420e8ad3000e2b543e080670b22023c1d387bd00960822050c2d301b602a2031c0df0f7e1f1c39a800d000e01b43e0806700c625444a782730192) (ReplayFast.packedGroup 6 0x1c1e5400d800625da005c94f01662542001c00312c2253c4a8800900060e041c1896106d2243c48f893100060db2004c8011249000e004800b07060e041ba837b06fa24d449b8925123e243c4888905120e23fc47688df00060dbc1b588bf118222ec45781491159000e46788c9119602f4001400987060e041ba894b129a24e449d8389000f24ec49c87fd1249000e23187bc80031f0c007800100061f14003806d0f7e1f044d040038f8600243e380030025001e3e18001001200743e38019001a007c0aa800709910006000899a803f00040a9401d8002020a00cc0010ad5004e00083a4801f0004082400d800202da004c00109a5001e000807480072a34000c0270f8e2c9c009899d000606e400382730002007c41482630d9e1f24140835506b22c543de87c307fe00240068417093e110c534400d9276000400680070006007c3f78b3915ba1924528806d14222c544a78a9707a208e44f8828d00de2eac3e487c10f7a2d6c00c800f0f7e270c0bb80a7173629ec51288dd01b22dbc0608a89161203ec43980e105a5003e0008007003e000c58a800e8013001c00181b90002007c58a87bd07fe09cc41482630d9e267403687c1129e27742f889c1138612840c380f10ac200244cf89148027001c000801f0006003458a801d000200340038003003e177c1398821162a1ef43e187c900261efc01188d4802708a41158003000e03c40b54009804601da001c01300da2844528800913860f3c1e880ff166a289446e87c7004e2c9c3e08001003e2d6c00c800d0fde2ce40378bab00062a8c2cc889110aa2b7426f8024800700045d5801300da284400489c3079e0f4400687ef005626740148b3912a2000c4ea8bf7004200ca001c00117561f24015899d000e00a43de801f04e601b4508800913860f3c1e887c10f7e05dc0098019134603c45cd8bb7000601844bf887280531f0c1ff86cd0b4a00ac4ce8001001a1f1c2ef800700da1f0400487bf02ee007c139803d0052105c555880d014e0d2c24b89b3176e097412f808701761a0c02c88a102e100a63e188d5000e1f0c2d2802b133a01b43e080090f7e05dc0148001000e007c3e480090f7e01b43e089a301e2018c25b8bb700ba1f72014c745076e25ec014816502b500ae3e1802d07fe16940158001001a1f1c2ef800700da1f0400487bf02ee007c3a283b70a5e0fd42ed81c704e6029c61b803d04be00a424b80bb02e100ae015802d97561f1c3e1800117360fd400382730f7a260c4a8806d142200244e183cf07a21f043df81770026000400c8a5112762bb4017813910e6000a015c829000200343e385df000e01b43e080090f7e05dc3e1801f003200ac20b8427084a2aac34e834b0e9609cc4cf80a71366098c03480bb00b100ae3e18001001a1f1c2ef802b0be61482015c001006d002600480010f8e1f0c00680070d9a16941ff83b70bbe008c02b83b300da1f0413987f1007e00ac31b80908057185c08389888047109c21286168043009c593801300da284452883d101fe2cd44f8831500e6289405587c70f82000400f8b5b003213f4207805a80132944009806d1422254454b83d1166a27c407f80070f7a00043e387350f86009c5938af1003e2d6c00c800d0e8a168c5d58009133a1cac22d8ad30bb61b6456e866d00ee26a40118ae9167206bc0d5802114c621cc3f782e700de06242c088c717ea00964848a890e9e03ec5cd8b08801300045d587c30b461d14528801300da28444a88a9707a22cd44f880ff000e1ef44c187c7004e2c9c578801f16b60064006800900022eac40a8745002601b45088951152e0f4459a8a250156001c3de89830f8e1cd43e18027003e2d6c0068a51006200b44ea8b8b099a194401587c3000200c401684cd001a2e2c32889d5000e01b43e08177175620540098a1112a22a5c1e88b35144a02ac3de89830f8e009c00f8b5b14a21b6436d871b1672009449d81a102ae053c4488a37172e001406580b480571ca40e382730bda17cc08a8b3901ce185c043816f0d0624ec51b81a102ae053a004c41d0fc22b4c2ed872312761b6433680771352071c139873115ba008c0d781ab0042298c12f8b3915d221cc0c485810d9e1fbc173806f118e1a0c01a8a37099a0ebc5cd802b001100d63f78b3914a2087c5128b2711ba2fd45518136806300045d5881514a2004c0368a1112a22a5c1e88b3501fe289405580070f7a260c3e387c3004e2c9c3e0801f16b6006400689c100621b6436d871b16721fbc012806f12762bb409e805b081e00ce5cd8002806327040008bab102a1d14528801300da28444a88a9707a22cd44f880ff144a02ac00387bd13061f1c39a87c3004e2c9c3e08af1003e2d6c00c800d0e5209cc2f685f315ba2ce430b87ef00de05bc49d8aed00fe04f4439893d062a053c48485ff00bd00b600087c90e8a1ef43e38735003e001c078803100021f2407880070f7a1f1c00f86d90db600b418f834917cd00c639481c704e62092016c001001a1f0c3e386d90db61c6c03687c1004a0d1c000801f000e267c5db4025829a2db2009c7c70f86000400f8007004a00b400087c7004a1f0c03687c1001a001c2d2801300021f1c01287c3001a177c1d9401392761be41de89c10e8a0edc0bb8013133a177c36683ff00561cdc36d8aab00f9))) (q (ReplayFast.packedGroup 6 0xb2a00dc3211785005e50887c10faa05a4023803a800f0aa400b4005942225440158a19145e1ef43e08939000e2a8c50d800516362f3401040078056286449c87bb145e2a8c50d846700ad000e3e384510f9601343dd87c302de006c3df830b1272002c508800700a208e400187c100361efc40a89d5138200e450c8b1f09b6113413e87c30f8e1eec22987c908fe01340b787ef08a2234415b801512a22c9c59c85dd110e28943ae8add005a1f0459c8015164e25445ad87ef062a2424544874f14a22bc45728af9175624e45088027005e2cbc4188a7317522264019401b8f7601343e1847f02de0adc4a8801b14a2014a00dca510f8e1eec02688d116b61fbc22887c308fe1f2c02d835b167201545938a2502de0adc4a88037062a24245448bab17362c2449c800b1422001c02882390006113413e85dd110e1d3c1f7805d099a254457889d515ba2b9457c8059165a2cf453982f7173e0d4c5d7832b04ee2ef400d8bcd095600c42bb405d809a1fbc22887bb0f8611fc3e387cb00b60d6c4688b3900aa2c9c512816f056e254401b8315121224e40058a11000e014411c8003089a09f42ee888716b62a243a78bab15e227544e1802509b22cb459e8a731752226456e803397562e6c5398b9f05ee2ebc1a98277177a12ac27e803280b71f0c3e3804d0f76177c02d856680a7284449c80511432289451787c113aa014c3dd4037942224e40288a19145e002c00382390f821eec522840908ea00da02dc7c10f861f2422887bb009a234423f8015164e05bc15b895115e2284449c80511432275402d805d1422014400580070a6d017618a8add15d22fd424480310a4d016e02687c30f7605bc22888d10f9211fc3e08bab16722e6c00a8b27056e25445ad8bc90fde284449c80511432002c00382390006275402d8add10f629444f883c104fa00c428a405b809a1f1c3e187bb08a21f2423f87c11272002c508800700a223445cd8015164e2d6c5e487ef15e208e4528800909f1014e02983c080b325443de8a110f822c3402c84a480a700c42454033804e20ba017caf109b22c34244802e804f24e401c8a2514221d743e18af10f76009c233855d10762e04019812f00a501363e487bb00ba1f1c02d8745176a1f143dd87c108a211ac00ac7cb002a013202dc7bb00b6017623f87c280b71f2422887cb0f761f1402a8454805b00b4222405995e22b740288a19145e2a8c5728af913aa2c3456584890061015e3be802080a728443e08b010f5e00ba028c00b00a1000e00187b4802b071400a404180821f0a025c1db040d005600a8b2a802f025c25b4015802e00544d9804a808725440214035877200d2013c0390eba2c045788b810912009a028caaf003f007c39389f3102600e201ac04f09c100ae015872713e6204c02840098012240a003c0071439008e0038a1e8007001c001402180421e9a00fc023003d002e011800a805700ac00f402d805a00d201bc0370f4d004600887c88073008c2194037804600e2010c03700421efa00ec133025204c400e402d805a014a024c6050091004e099801280ab0d6c0e1804c807300e415f403380660bfa029c0230016078a01aca25006900ce02180330d4d00761f2801c8097087402540258f7a254401240418032022c46a4025944a1f0c50887c113aa270c49c802308661eec01287a716022504107804101a901460158432809b087c025c26d0051012633686070dc1011e4f3813f13d1010e508802f944a00ba009c1310252004a020c9c30f7e2c040178b30807f279c27d89e8803b0cfc25a8410800f001c50440118022007201ec2f9007900be01785aa806b00d4203403b8f5a16aa012c939138600ec31f8005004900f61aa827102f100ee49c87bb13861efc31f8021122d00e64ea80310c7e261c010402593fa0092010c9fd004229e201bc9fd0042269201ac021008100ce010869680630084369402f80422722016c021081900ae0108384801327f4004400393fa000c50540298ffe0992013c9fd163200841f5402580422bda011c4050043006449240138f8a004c248400780422af400389f48043001c4fb401d802a007200fc00b0f29007615386ba8033024c21187ba80270f9419f400f81161eec211857a80171164005400788b2001a004c86500071164009800f13aa262c0048002801f003c00140098012001a001c00313f5004e00189f8800f001c4f1400f800e2782001c00700062792004c0091395001e00787b9085e102c00380131329003e00489ce80172734004c3c508360f24003c3ed000e25bc4b8896712ca0dc4004800712de0dc44b2896712e211ec4a88955127e0f2c211892480131eec068894f12aa24fc1e580931249001e003800b12a2253c004800b129e0064003800f0fd90066005894f000e1eec49d893f001e0f2a004c939127e00241e5400f811a2492006c097012a0c62005c00f12b1001e007895a800700643e88377070e004c4cb838b003a0034001837507020e0c4bb896512f2001c005892512ce259447a88f7013210c43dd400b91fa2444005892512ce259448289070162117c3de400b923e243448e8933128e002c4ae400d879a24b400687d2803b00341b883d3128e257c00189788033274c4e883790f9a004e2018013001e1eda009c9750f66003e1e389451286) (q (ReplayFast.packedGroup 4 0x12b2001c4350f8a1f0c1b287c707d21eec4688b5b1272002c4e1801f0046284411c8a5113e200242ef816f14321fbc59c87bf055e2c9c5d587c913aa000c3a285a3007206e4143801303760c1456f8111005200345cd8011034e0f040ed835115ba081c2ee8ae516de011405f8035110e242401284b114f62a24503831f16122cb40798899167a0cac17b835280271f0c3df83650f8e000c3dd87c511a206e44e1893913aa00e40b780210e8a10d41f482af007a2d6c005801f0046284411c8a5113e2002450c87ef16722c9c5d587c917922b7414685dd110e025404b82a700262f245938bab17360f045b782bb17761ba437687288027004c116802908022e6c1348343068229ec51283c115ca2dbc15d8283059a2cb400b8a0680271f0c1b28a510f761f1446887c70bbe05bc21a83e90e8a00840018019012e06e42d18b5b16722714009827b005212dc1a5831f01e60ed45b284e10de610f4225833f0af60fdc29c801c80271f143f78b271272270c00f800b00462844004823913e21eec3e38add051a17744438bc913aa00e450c8bab138a004c01f8b3b15ca2dbc4848a890e9e006c5398b3d165a281c0138b9b0575009e3e389390f7624bc0a3877d0212010a010c5ed0be6168c54380490005006e5d48899003607643bf82c7133a) (ReplayFast.packedGroup 3 0xe02087c30f7611fc3e181350f861eec00185870a16168c0074003800610d410f87c9086a0d743e08003066e0c9c00a855280071f1c3e285df000a1eec3e1816f0006107a002c7c70f8a1f0c26180038f861f1421a87bb0f8e177c1f187c9086a0abc3df87bb0f8a23443e183650f8e0fa40018097000e2e6c3738bc905522d6c49c800b1386007c0118a11047229444f880090fde2c9c56e828d0bba1ffc04a800d13660a9c0148401097a28940028311009e005c008400595e20c0400280130b9e057200bc1a70095004e49c801f142228643dd8a2f000a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x84000809000080084000000000000000010084020000440000004000000, 0x84000809000080084000000000000000010084020000440000008000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x84000809000080084000000000000000010084020000440000004000000, 0x84000809000080084000000000000000010084020000440000008000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 0
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000809000080084000000000000000010084020000440000004000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x84000809000080084000000000000000010084020000440000004000000 (by simp)
  refine peel_all [26, 54, 58, 77, 86, 91, 100, 170, 175, 187, 204, 207, 215, 230, 235] 0x84000809000080084000000000000000010084020000440000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000809000080084000000000000000010084020000440000008000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x84000809000080084000000000000000010084020000440000008000000 (by simp)
  refine peel_all [27, 54, 58, 77, 86, 91, 100, 170, 175, 187, 204, 207, 215, 230, 235] 0x84000809000080084000000000000000010084020000440000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])

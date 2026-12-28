import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3646b897)) (.fork (leaf 0x10f18d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x73066)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1111a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1422644a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba334658c5)) (.fork (leaf 0xee1d439833) (leaf 0x122814))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16625c49883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0xda19416825)) (.fork (leaf 0x1722dc53837) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x18622c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2f45089d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d236464889)) (.fork (leaf 0x1de1bc3582f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1822844f891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x11318f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ea2e45a895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de344678c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124818))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3646a855)) (.fork (leaf 0x13a2444688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c460881)) (.fork (leaf 0x1822c457831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1de39c53867)) (.fork (leaf 0x14227c4d81f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xb7d68236)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc2782f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4e899) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43a869) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3746688d)) (.fork (leaf 0xe618c29833) (leaf 0x123816))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2744a893) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea354698c5)) (.fork (leaf 0x15226444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c53867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x138840))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11a804)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0x10416f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844e891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c23646b859)) (.fork (leaf 0x1a224446889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x128820))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ba2744d895) (leaf 0x115623444))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822fc5789f) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d432855) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x5602c)) (.fork (leaf 0x1822c456831) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e26c4781f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xbcd722e2)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21bc3584f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19e27c4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x104177) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x134838))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da374688cd)) (.fork (leaf 0xee1cc29833) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be3746d85b)) (.fork (leaf 0x13a2644a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2dc53837) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x10ea1b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c718a7)) (.fork (leaf 0x17a2744681d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xb1d5c2b6)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1822844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a899)) (.fork (leaf 0x16224447889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c2344668c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239471865)) (.fork (leaf 0x1422744d88d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3646a855)) (.fork (leaf 0x19a2744688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17e2844f81f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xb9d6c236)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12222408809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x13623445883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c4578a9) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb5d64234)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021c43786d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14e29451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b859)) (.fork (leaf 0x12e25449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ae35469853)) (.fork (leaf 0x20220438861) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2bc5382f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3d479873)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13225c4a889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d454839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44680d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x5d03a)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11d88a)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23a473869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c63897)) (.fork (leaf 0x19e2444788b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15229c52889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22644a889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec5989b) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23646a899)) (.fork (leaf 0x1a626c49883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xde19c17827)) (.fork (leaf 0x1ee2e45b837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x18624c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13a2544681d) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xb0d5a2b2)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 0 2 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x14227c48821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x12223c46889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ea2d452895) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c234467891)) (.fork (leaf 0x104a07) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e63ac71863)) (.fork (leaf 0x10f19b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2d45689d) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21d439855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac6786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x19a2444688b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee39c53867)) (.fork (leaf 0x17e2844f88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xb8d6a236)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 2 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1822844f89d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a25449815) (leaf 0x106605262))) (.fork (.fork (leaf 0xd219431845) (leaf 0x20230440841)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1922a444809) (leaf 0x12a824))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x110a1f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb4d62234)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x108a0f) (leaf 0x121892))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c64859)) (.fork (leaf 0x1a228448889) (leaf 0x130830))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xba16c0e81b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2022043c871) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x112a23)) (.fork (leaf 0x1de2c45788f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x13a26c4681d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1da3ac668cb)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1338b6))) (.fork (.fork (leaf 0xda19422825) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45a839) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15a2744680d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x5a034)) (.fork (leaf 0x1622b448831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4b88f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xbdd742e6)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc3384f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c64869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c698c7)) (.fork (leaf 0x15e27c4788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d6394718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3446688d)) (.fork (leaf 0xf61cc31833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1622b41882d)) (.fork (leaf 0x16e29c4b837) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba35469895)) (.fork (leaf 0x15224444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xb2d5e2ba)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e3346584b)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422744c821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14224446889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10615f) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c234466891)) (.fork (leaf 0x1021fc3785f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea39471865)) (.fork (leaf 0x1422744d81d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822fc5d8af) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3446784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x4e01c)) (.fork (leaf 0x1622b454831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xbbd702de)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1c22844f899) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x11018f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15222414809)) (.fork (leaf 0x1722d452895) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xf61cc3585b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x10e1a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132834))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19623c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc54831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14227c4d88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xb6d66234)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xced96242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c629451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1a625449883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc53897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12622c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x17a2844e88d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1722644b889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d44c839) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c69897)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x6a054)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x13e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x79072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1dc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1161a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1722644a889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62f45d89b) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19a32c6288d)) (.fork (leaf 0xea1cc29833) (leaf 0x122894))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235464859)) (.fork (leaf 0x16626c49883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe619431823) (leaf 0x15a29416825)) (.fork (leaf 0x1ee2e45b897) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e635c69853)) (.fork (leaf 0x14624c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1f63cc758e3)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1c22844f891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11518f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2d452895) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c64851)) (.fork (leaf 0x102a03) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45a8ad) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d439865) (leaf 0x124898))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e2644b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722dc5a899) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15a2444688b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1be2844f897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xb8569236)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4e891) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61cc29833) (leaf 0x123896))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1aa34c62895)) (.fork (leaf 0x19226444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc56891) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb4561234)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0x10616f) (leaf 0x121812))) (.fork (.fork (leaf 0x10613f) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227448821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16228448889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc5382f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ca38c52865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ea1d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4748b1)) (.fork (leaf 0x16e2bc53827) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133836))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12c828))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x5702e)) (.fork (leaf 0x1e22c456891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be27c4d81f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xbd5732e4)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21bc3582f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23a473869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c69897)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459833) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x105177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22a453889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61dc39853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63746d85b)) (.fork (leaf 0x16a2644a893) (leaf 0x131832))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x13224444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c71867)) (.fork (leaf 0x1ba2744681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xb255d2b8)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1c22844e899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1a224447889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xba1540e815)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xea1cc32855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd219422825) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b899) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2b44688b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x87)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xba56d236)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x10d18f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1322240c809)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x10e1f5)) (.fork (leaf 0x1622b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d639c71863)) (.fork (leaf 0x1762744d81b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac738af)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x13623c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce38c53867)) (.fork (leaf 0x14227c4d897) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb6565234)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1021c437869) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16629451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c4c859)) (.fork (leaf 0x13625449883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b837) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x20220430841) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e29c4782f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da39452865)) (.fork (leaf 0x1422744a81d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63d479873)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x116a2b)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45a899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x6604c)) (.fork (leaf 0x10e1b1) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xbf57723a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 37 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21bc35867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be35c698c7)) (.fork (leaf 0x15e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12689c))) (.fork (.fork (leaf 0x10614b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a453889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a23346288d)) (.fork (leaf 0xee1cc31853) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b23544c859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2dc53897) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1111d3)) (.fork (leaf 0x18628c41803) (leaf 0x129822))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xb155b2b4)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1c22844f821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14224447889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c48851)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d2394718a5)) (.fork (leaf 0x1422744d895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d439865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x105147) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235462855)) (.fork (leaf 0x15a2744688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x85)) (.fork (leaf 0x1e22c457831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ce31c53867)) (.fork (leaf 0x14227c4781f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xb956b236)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c22844f89d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x18620c21803)) (.fork (leaf 0x16a2cc52895) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22e454889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744c895) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd219431825) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea35469855)) (.fork (leaf 0x11e23445883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc56831) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c71867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xb5563234)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d633c658c3)) (.fork (leaf 0x10c16f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844e821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x1a22c448889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043c841) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622bc4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1de3ac678cb)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc39837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744680d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x5b036)) (.fork (leaf 0x1e22c456831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e25c4781f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11d80a)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3382f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c54869)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae34c63897)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc598a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43b869) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3346288d)) (.fork (leaf 0xf61cc29833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3345686d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2744a893) (leaf 0x105603262))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba35469855)) (.fork (leaf 0x19224444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c638a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xb355f2bc)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c23646b899)) (.fork (leaf 0x16224446889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e234466891)) (.fork (leaf 0x1021fc3783f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ea1d439855) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2744888d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x4f01e)) (.fork (leaf 0x1822c456891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xbc5712e0)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x14227c4c821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11218f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x19222424809)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744a815) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3646a895)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023e460881)) (.fork (leaf 0x1822c457891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1de39c638a7)) (.fork (leaf 0x1be2844f89b) (leaf 0x139842))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11b806)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a23346588d)) (.fork (leaf 0xee1d439853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x13625c49883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd619431823) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744681d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1de3ac738e3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10d1a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x202384688a1)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45a839) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10e18d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x6b056)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c72869)) (.fork (leaf 0x1be27c4781f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0410b43a583c623cc1cfc92904510e662eb8aec87172bcc50f86c486f32bcc3658b990d890dde23e847f0ead0dd607980f5044d0dc654b8a8908b90dbe45988b7043d078e57e88ef03c623ca1b6c46f0e510ade15b82b3042d0aee15e82bb042d0dae7d18fb285270a4c6f54369852637a21b1c2931bcd0d761498de486b70a4c6f1425384a633fa1acc25319f90d5e1298cfa86ab094c67c435384a633da130c26119e10d361308cee868f0984676433184c233aa197c26119d109961328cd2865b0994668432b84ca333a194c26519990c7e1328cca862f002c661431584e231aa17cc27118d10bce1388c6685e309c463242ed84c63122134c26918710b8e1348c3684d709ac615427784d630a212dcc1b04ee096c60642d784ee302216acae70cb50b4e575851885972b9c27e42c995ce13ea096cae502590ab640589e885532bcc3658b7f0d910a8e36786510d550a763f989fb1045011e0238216852b03a457742939bbe00046f0429199aa196466b428f8ebe1d843b18765045222b44578b0e8517252c1898300850f06a4579427395e21aac5ba86a884db310462182678abe2bd2132ccc704663322130cce519ce19da12accd51686335a129ccf3047233d2123c59b15f103666598cb1190a2cf464340cf9936033c64e400b801632b464d8c9d048a002c1378271195a036462d8c6b18fa002c1388263195a03646578c93192a32146438c7918d20a1c62c424598de2cec63840d9993a326c6288b3118a5002e14580d904e231b41378c5f04da313c1348c3f04a6091c12a826104ca09140058fb11f5e2f3a005c00b17b909161228bea84cb09945fa426184c2300a12ac2551825091e1238c2284a7099c61840d984e209bc131826904d632046418c6f18e231ac62d8c5d18a2314c6258c391856036412d8253181630346038bfb01fa2fe206ccc1b182a305c06c8272851709c41378263192e32646428c8704fa31f46358c5d050f31246208b2d188509f66438c8518de2cdc638427784ee2fdc1158bf884ef094c5fd42738bd62bba138cc61046e318a137c26304da3132131c26f04e2098c12d8253183a307c60b8c0b181a301c5fd80e317f109c61358c2c84df09a461d426d84da09ac1338c2e84db09a461e426b984a000c6134269986608c461a4267848e098c610424784aa091c608425584c20954600426184ca09845f9426584ca099c7d78fad1799099e0058bda84cb09145f44263848e096c607424784aa091c5ff425584c209545f8426184c2098c7d68fab1795098e0058bd884c309145f3425b848e094c5fe424784aa091c5f7425584aa096c7d58fa91791096e0058bd684ab09145f24253848e2fb412982551f4e3e945e2425580162f4a129c24517c1091e12382531f523e9c5e3425380162f52123cbe3048b2ba45ef400b95ca2f42004c00916e6002a121c00916e2002a120c00916de002a11fc00916da002a11dc00916ce002a003c00916aa002a002c005163e001a11cc005163a001a11bc0051636001a001c0051632001a000c001162e000a119c001162a000a118c0011626000a115c0011622000a114caeb15ce2c2a113cae915ca2c2210fcae715d62c1a10bcae515d22c1210ac00b15ba0022108cadb0015083e56c800a841b2b5c005420b957e002a104cabd0015081e55d800a840729d4005420194e6002a0fdca71001507e64bf800a83eb208400341ef903e001a0f6c81d000d079640d800683c7206400341e1902e001a0e9c815000d073e40980068397204400341c7901e001a0d2c7e10005068e3ee800283431f6c00141898fb2000a0c3c7d3001506163e8800a83071f3400541818d2e001a0bfc695000d05e6349800682ef1a4400341758d1e001a0b5c68d000d0566345800682af1a2400341558d0e001a0a9c685000d054631c8002829f162c003414d8b12001a0a5c587000d05262c28006828f160c00341458b02001a0a0c57f000d04ee2be8006826b15ec00341338a86000a092c53f0005048e29d8002823f14dc003411d8a6a001a08dc533000d04662988006822f14bc00341158a5a001a089c52b000d04462948006821b149c00341098a4a001a083c4dd0005041626d800281fb136400140e389ae000a070c00709aa001206fc00709a6001206ec00709a2001206dc007099e001206bc007099a001206ac00709960012068c003098e0002066c003098a0002064c00309860002061c0030982000205fc003097e000205cc003097a000205bc009096e002a055c009096a002a047c4ad001102362558008811712440044089891e0022043c43b001102161978008810709bc002408184d2001203dc247000101ce121800080df0904000406d847e0002035c23b001101a611b800880cb055c002406382aa0012030c1530009017e0a8800480a30534002404b82960012024c11f0001011e08e8000807f046c000403d8232000201dc117000100de0468004806b021c002403380de0002018c06d000100be0358000805b01a4000402b80be0012014c0370001009e01a8000804b00cc000402380620002010c02d0001007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x362a31dcaf50ec21944398415395ea1d8439881530eb118e6752892b1d4d189e37281d50452188e00282268c4337141178dc28c3b365c6c48d8b16a5185e728889d1ca5145617d8b350609017602e851515dd185657d855b12c6183e1e485d5045106c60d88af28c0f08bc3d987b515e62bbc213805b050d180609f83a98f662bca191c92712462c3a18bc8b511720be61d48b0285db0c2418d830485cf107c0b083f684fb20d42758854845f2be413e822f0f7a2bca13ec7c115dd09c6190832315de09be2b9860284cb2bcc338853e84c72bec08a811d10a50986173892b15f9095611584de84a72bec4148a3d10b9033e57a8731172a1cb2065c64f0e51028e33487610ea9002e12a860104a609841348ce304ca0be4176800b04c609bc1388cc319623314637827d019631c46378cb31962310462180a30b4e2bb2065cc4918ba033c6388c6f196632c46288c530196176c57740cf98d631646348c7f1926033c65442ed85da31e418b80d9191d0be618b80d905f2324c655800b198918066808d0a84ab347c68e86011a1a0954687460184d2337c1a68359065b34046844269865a18041798cab04d20be464a460199820bcc6528c9b193a32fc6598b3f19610bce1348c91191e09f4135c25b18e909a612d82ed18f5096e17986010c0e09a413585ff04b5181e1368c468c03178462b45ff8bfe2bbc60a8515182d17fe60a805d182d17de6e880071ba517ce70580051c1917c670c8afb105a386a25cc4b915de3b7c1938ee089733b7c25c8ee089233d2c2a18f4c88db12447bb846d1ee912462488b028bdf3e4c1218f94862b3e6c0048f9c85f30bb463f83150bc209bc62d42ed85f217bc13682ec8bdf178462c426d98822bd4621826d00f22bb22f6caff1bfa20346ff45eb95ea2a1c2f4c6570e51179e33887b30eb10f4e57981bb009a0f4a2f0cc51086e314a2eeccb1196606b6319862d045106a67258e5f1cc239447298e4516be38f2028caf3035201440d645d7846e089a2eac7f110b9174e57d885710ba13c40e382288b97257c4ac8b0e8b9311b453c845e8b8f1d8c3b083c88aab153c2a9855515da2bf4235830f049a0b622e2c8911116074c28482288b77227c2dd45c38aae1cca2e0c72f15e916fe50689f287a33cbc1e88f308b77229411445b7947e28da2d2c829147a28da2d1caef0ace18140a5875687f30fe410f458795e61b142c3811f0451164e2c287730891162e4768afc8b131c9c57a458795e614fc0aa86c48b0b1ddc3bd83c88b0736246c5877f15e9116e22d8b028b0326344c7821e8aff1a9c578457d90522bea2bdc613045115e6405891e8aef17545764575906e20ec10f4517812a2bba02ec51700ba2bca1dbc3b70772089a1a8c351069e085a2b1c4b915dd15864778afc82832bfc48f81411229157e3158b0e8a973cbc4ff8f308a93250c4a382288a8b1b7c5874543948e2bea2a0c129088114fe3618af28a7b08e41dc8129039a056a29dc5510b9d14e637986ef161d14de37886f7161d14d61148a0914062c3a248cf751eee12445458afc8a6724ec49a82288a631dbc587452f9402281c587452d92322bfa295c999132e087a294c83110a9149e69d8d508a4b159c3ab45238fe208a2290c91f170e2462076c0ed15dd147e3c68af88a33192c57a450791ee2bf227fc80b14ce10ea27ec335096d13ee48f8b89123913d6576814b028e1732270c3d71619137657981b3168a0f4a26dc9ed175e27c226cc44910ad135e326864289ab19b44f444d39ebe08fc7b04141828207d2268c33b08bd133e7978f31141a283c11440ef95de089407744cd81de2bba265c79d15f1132611487f111ed03a65778b2f01d1131e17f8b6105f5131673a8e8a89873bb411d8eee897b3e0425e44c196c6117225fc33b08ad10e657d8857112a112c21c447b88f63e2a25ec47b1f110b7e16f8afc897727e44fb8b0e897325e457f44b788d6117a25acaf10f3a12ba258c7610eb512be57886a702d61a92242c48515f512b6382864289572a84587446f955a11ba16fc2dd16ae0b7a253c7ad0da21b22251caf3083e0f4a24dcbc3146d125e36886d5161d124e79783bb1e6112467ba84731eed123e4488b7f111d1216431887110ad120e57d88551766214a23fc937161d11ee7c282411f0d114e2298aee88df19c43a8444d9182113222ccaef0b6e170430444538c062e2c3024447888e2bb2228c803043d10fe4ab843e889b22fc10f41b383662bca225c14b02ea08a2224c89711322c3a212c42515f5111e2e78b8b0b9905360a68228888b1a945784441870a2d5c1c3443f92c2259c57e82b505f907d60fa8228887722245d9888688732bc457d86a310ae05e41e443a5874a2bf221bc57715fd10b6578879d083110a622c8b02884b2094211c7eb10a9108657689570b32173a20ccaf109e62914352441384520f243fe888e80f301e42b08afc881f2bcc0a18417050d103648a81cf1235101e119870d0c96190a201c66f043d0fe6579866d0d850fc6119864b0c850f7648e8bb112350f5657f8927153a245a1e9c1ad15e50f3e3b883c8879b222c5d7888e879726744cf821e8793226c44a8228878f20f452c888687832bfc15c82b5122a2a8c58143af95f613c444d8858875b174c57643ab868a0ea623e8454873f24941cf43a7857e) (ReplayFast.packedGroup 6 0xcbc18f8d1489231b740e68626891b2624119866d0c9e12b2245cad50a3910d65698a9a846b2b4c32e416f846a05ba098c43502611226246848a88631294244434d894a10c212dc25b069909de12d8ca104ee178465c432f84b60cbc2698ca288db1244236470389221c0a37dc6fb0e051e467968f3c8f1b3cac79e47859e5a3cea3bfcf2b1e751dee7848f1a8eef3c2478c47739d960da23b7cea31d711d3e7508eb88e9b3a8c75b47499d423ada3a2ce751d191cee73b8e8a8e6f393473147319c9e398a397ce4f1cc91cb61ab8e38852736bc149472b9b620a4a394cd871b351c9e6c28d9a8e4b361c6ce47199ab235ba38acd5b1ae1002e0058d4886b3002c6a3434d99420cba12dc34d04b631da1a6cc7319190c567c68314865b3e347c84245848a34c216bc2451a5d002e122800b1a6509a616b8d16848b1c541968359069a09141348ce08e2b0b5c68d470d85ae346218acf8f062911ee7c1847a88db3dcc23647039ee211b233acf6d0ce912467a484908df73d1c24845d59e8a1752261cf430ba90da676e836886c73b6c1b144b99db2130c25c8ee68987130c77a46f99d261bde73e86f39cd61bc672a86219c7e17ce2f68e2a86af37ec1ab43559bf20d521a3cdf7068d17c66f983308bdb0d6c2f885f31be217b470045f38be6383a2f8c5f11c390a4e6e08292865336fc19442f19b7a0bc22fbcdb905c50d6e377835b0bee36dc3108dc68bef17dc6ea46ef9b421bae6c686e99aee1b0e6b086419a9e17fe69c85ef9a4a0d4e18f8d10865f32dc13b431f8bc217bc1a9832f19b232d418f45ef9a02340a2f0cc9f09a731cc644426d980e09b21b5cc0504d90c561b583150bde3e6218ac3151f410dae1b584d30bde3e5a269c3151f3d12462698f5d09223d4a269c4d31ecd17562ea8f5b09223d422eac4d31ec90da61b484b91dd50da62618ef886c70d8c25c8ee886c7130c77b435d86ba12e4772435d89863bca1abc35706ba17b4704435d8be6385a1abc5f11c490d561aa83570bda381a1abc5f31c290d562f88e22868f0d1c1aa85ed1c090d562f98e12868f17c4710433186620d1c2f68e02868f17cc70843318be2387a149c293066218846e743318bee3772194c369065218846e643298bee376a178c36305e218846e542f18bee3762171c35d05c618846e442e38bee375a16bc2d706ae091466e834685af3404683427784ee0d54198832919b509de6808d0484db0bc42f0826d05c609dc16b85fe8b7f25d457f45798ebe2bec3b187650ec208a42e585d48873052c21c41c795f60f24114885b038e22322a2c927124615141cf4481890215e2090c23302ce04f409045638ffe16fa2aac30f0c81151e118854d0a8d150639c873513d10c9e2a083270ac515064a48300867308cc19c81270241024615f855480e308c4048807f00e11346581846b09a1135e11984d687730ee42a0405780a62bcc02b8a630d8514ee57685950a750a8e1518af0853b001414e43ab87562c0a371c6dd039a32cc658861f0c32189c0858aec8ba32bb42e88b8307311b7e57a8731170a1cba0adc239077204e40db812902b503a607480ec881b103457f44a7894e2bca362c6c515e5117622e8b0288ab1154581445f88be2c0a36ac72d15e91b463958af48d971cc457a46c9800e1f5a363c6c715e51b063648af28d5b1ab457842d985b22bf235ec0010fc908fe11f8a768d6b090456044a9800a208a121c243095103160628aec8b9f173c57645cd8b9a2bb2359c5d115d9163611b858c8d6323d457e46ab923a2bfa354c91715fd1a9e48f8afe8d4b23c457e424980020922351c8f315f908ee11d89808d37217457d469990b62bea34bc23302410b6e16d8afc85bb0b7457e42e185c22bf234ac2390d311a4e11880708183030457640c7818e2bb201cc22b007106be0d78af28d2308e40ad443d847e10f20d5c1ab15e506560ca8af0831f063c57840678006019a0c5c18b15e106460c88af08327064c57846438466190a11ec00704791a3e3548af08d1b1a8c578468b8d562bc2344c85315f51a1e3528af08d0b215457d467390b22bea306c91b15fd182e48a8afe8c132a0c58146058e522bd2073c0e715dd03960728aee88af115c58146038c122bba1eec3dd15fd13e611885468967183457743c38c062bba1dec60b15dd0cae3028aee85e71e3457c4009801212ca135c3bd07862c32022c04515f613e457842458656091465d8cbd196632c406c82f3048a32ec06c8cb1196632f430c8c9d1942322c1358c6f048e31c2179caed01f6326c6508c8b04d631bc04e8c70848b19cc1798c9d193609141798c9b0d0e19cc342826b191a31cc17885e104da0b8c13b85ff05ae30145918c068d0f0bcc64d867315da321c645868504d509166428c8b048a09aa342cc6f012e31c2341cea50a663a9a0c6c18d15e11a06050809f042d19fe57687970aba0eb233ec31312a60bfa09bcaf3026e06dc0d9467b95de089402980e48cf334d436b8d36867f0cfc10b40eb81d62bba26fc22b1056144426f45ff8bfe3062179c2f3194911b62368f7a8ceb11b47bc467385e6329a136c26d188917862f08c548cbf06fc3738af28cb72bf43fb896311dd194e57a855b0c89193642b8afa8c8b2bd43b1872c8c832bf41898afb0fee23da31fcf5514ba3d5a31ecd890ece))) (q (ReplayFast.packedGroup 6 0x32cc30c8cb093ef1e9434349e784da0a441a98527094a19e469144e38a06138c12a49e38ea62e743a849df8b7e0c9c18280990f352776412882b043d276e24f8b0315962be24eac829146d273e3ca8af486b316fc4b684c680170a441ac89d51a4223dc4e7800a93ab0b5c00548f7923e34321b5cefb13363bf2148ccd519ae0dac1488af486d704ac578426d95f609b44958aed09ee0daa1dac3b511ee2bf247aced11d9e274447a8afa93a3259c57649cf84d20912409c81315f9272e20a83f6938719e468749bb839607b435549b3996603ec658495b92b627c24d8c1ed03961aa2444c88915e50fc610f852b0cde0fc24d7c055135126b65538ab308bd26ae578821f0c9622924d4c0410071269e088811b065526963258686878703f407183c29347180c08683c293432e0435948538ace214a4c9cafb115628e434d4815902a2bb24c8cafd0dee15742b0498b95de18442b386029303105c1fb497f95ea1d8432a85c092fb202c4fa497b95f6291c3264979849a25ba4bbca630a26221a0f0c64d03c21a124bac60502ea1b524b7c25d0491259e4b38afa8233047408c85cc88a72bbc2b9845292d7201410f495b83a627a2230c46308c122b657d83c9115a08a2475cafb079223aa4a7cafb079208a43f9869a928f26143044945954a1db2471c8e30d35250e57886cf0ca20a8c5bc86ac92831b3c114493f9e521e4443889379e6e3ce42498f1d1e4524d632b89c0839334d40e48d3692672bd43b1855b04ed11c623882428a4b3a0c74c8eae84ef2bd43688b910da9096e1e485c70a49036612d80d904ed24b601682d883f707ec587461b8c361122495c36b008a09b2376cd350dda34da48fcd35037e34da48ec11b0afd246e44d885492332bfc1cf852107ba20042b48228922f2bcc33389f102fe1b02290c52115fd245657886510dda1a2a477c8ef15e5227e44f868e92270cb418a48ed95e6099433888ec8dcb34d43728d369223357c6b3490f95e6199436081790eb5152657986650eb205e4360414f9d4a15247534147829e051c351490d8eae055c3a849098a0e05242b049078fd61af2482c27b04ea085a481c88b175a223247fc509111523f6325821e91f739ec74146dd9a6a1b7469b48f79bda09446f7483d907a2bfa47acecf06323b421dacded0dee37ba1d9c3b5076523ce3fb89c091e315ac11448ef8ce2296c13288ed82221b02469c75f11a523ae114860f0fe2238e5bc8698839f1fc40e785068edb1d843b6410f8aa6087a085ccb31962042c087822691bb190c10f48d982ee170246bc5810b49234e3b28b0e91973a7475948c98ae2087a2c3c0db01aa044c2c348c786422bba462c0590f7d097e12f824891830454084832a907b20f41cf860c917f021c58648bd879208a43fe8890907b2bfc5c4856b107922be18782fc915b1fcc33948a58d0e045c34548a19476290c587489f972215fa444ca5b04c9220678a887b9e4e3cda43bc3210a2921ce4058a5911210986130822690e31bec261847b0cea0cb425e831487670ecc586486d8226047419548658ec608a2430c30116b60bf242ac855175a216a42ccafb09e2216242eca450c99216e2858a631119216652288578c9a2e9c33948558a16298c44544ff8aa613e2206c51309fd053657f8aef0ae61834206814d0c05214e3b1875690a32bec1e482290fe6094a41fc7630ad61d5a417caef12e620ba41ecaff073e08a43fe86a6905f2bbc2b9851307851f865768afb09de19343f0811d170215da411c54f09f12086278864d023e15fa40fc4e504a9207633287610eb1206e0c081590eb120663fb88178d0a046434d44c995fa0e941cf855b0991205627786130aed204e1cf82290fe21ac2408c3ff05cd203e57e87f7152a1582404c56f09f1102620483f68ff32bb44b084f315da15743d285ce8fcb2bf4114839f0ab61ac23f1c6710ae62ab43a84473952e11cc57e47e1823a046435947df8c0a051c2e047dd95fa2a5432d47db8132026c10b47d984aa087a3ebc1db03b21e6a3b6c6690eb10656578818f168206523b4c3c90eda1da23eacaf314ce09923e9c4e904a91f460b182168f9f13ac12a47cd95da156430883ac896319a425847cb84520f243ff88908f93261c4c4821e8c1f183c57d47c795fa156c36a814f0d451f162b387630f831d6c5cd8756867f27ec4fe822884cf099c576433d867a0cfa3dfc0410136057c01c44fd89fa2c0a3dec1db03b2085a3d8c24d049104f609e869686970d2c1a482168317062c5a4818c8f4706dc0dd82268f3f167427c43198632258c57e479b84fe0a0410b476988921da41e446f990061af237bc7f915f51bce7868f248de33c34790435d9e023b541ae46ef9d563afa375ce7f1d351ba673f8e948d87395c736465d9c5a39022fbce2d1c8d17c62fb85f08c83363c6d146279b1e36a2310c4ad1af117fe6b18d788be7358c6bf44a5894a354218fc31f1a5917be6898d2c8bdb0c7c69345e19a26349a28ec35b0df23ab21adc35b0dee3a5a1adc35b0de63a021adc3310de239ba198c2e30c423962171c2e30be6390a171c51d05c60cc41ad8df48a3b17b471742e38a3a0b8c3778dba8a3b14743758da48a3b134c3748d9089a712b43618d7a895b12b43208d64895b12942ff8d52894b0d4c2f78d3c86a70c7c1a98d28863f) (q (ReplayFast.packedGroup 6 0x2cde7978f31141e2c92356c6ad16f21a2a59ac381025704ac57a4b1b81b6037c4094a7394e62bf2367c6cf15fa1b4c58d894095a700141144ab595fe0e7c569856b07b929ce53983a480fb01f455a45478aca151a599c6770c852cc63378642965f2b2c57c49a595da26945ba87cc965b2bb431884ef0b992cae314862f099d2a7e54f87650ea928a66da821d1b6509165148245164e34aa122c2451a852c9e69a8d371a462d3c6904b259e5e29ac7984b238b2e1f4a58fc49d163b0ad44574b1b8ab20e9230fc61f0c4a08a258cc24f06fd2c5e5788795149d1c2e3858af4962b16742cf821e8aa306f40dc8b0c89f3154427c4b13961e1d9454786d496232bfc3058bb90d512c2e2df896d060925464a8882d05f92c267438f371d3a3c9c759836314e92c1e68785ef15e234fc6a0891f160b34842f04b01942a2bea57bc321120a131a329c653081325d411443fb87f61022568caf30a262b42497ceaf1d6218e474886e888ff24bc23f480d901a2bfa56ec67114b627a256bc80b15fd230e4618afe95a72bfc1cf822910021a9a270c57509c126964d28aec95a32bcc3e18264952f051456b49a58ab218442bb472995de25cc22947258e521c946c48d8b1b022d4c6b941458d6605142e7477b93522bc41158039043e01144d2477795a62c0a1b4c3690ef50d1e1b4877685e30bc41a342d785ae350a514c2451a891dee514877a86af28a478b435586aa0ed41ab8e3a8f530d5471b47a786aa38d210ec7a715ea1ea410e8aec8f4f2bc43d38af494ff160456e434b80260d2a503c0cd152d25e60648a7e8f8f1f1c57a42b384ea0acc4bc48f992c223e24d7cad115e917b657c87b90bd9241e04989ae904b2094483499582ce281a0e7c1cf15f91e7e38385530f3d12de4ca8b03133612da13ec27d15f52a662398a988a1b20d4286424781a2091a55cc053157129ae1ed8a6a942b285457e4a0394062bca42bc85715f52bae382864b0c8517be38685ee95d32bbc03e80ea95cf29140f04ae592e62bba47cc55d0fee2a5447c44fb89f62bfa571c7f715f5251e58188b51546251a1b1cec706c52b86289853e95bf016401c4add843e19ac37f858e86970d2c4b74adb95fe22d4553860c95b313cc57d4ad783c208a22c7c64f0c851436286858e95ab2004477822895a7115c3498abe95a3191c3b086ca958f0e0c1c4812b0a861a1a560c247043d2afe1a08343042d29f657a8a7d0c092af61908306848f032405f86ff07e1027604e824715d92aee57780eb164a03b21b5c36b0eed2ae6049815f13512ade1a98a3b0a4e247c69042eb85d62bfc31c8afc956b2bbc0758b27099928ae75784b994563b0c25c49418da62502554c7110e1e087a552c17f04510bae75282eb1d4d040600e801b196632c4085810115da18645774a9b8f6a2bba54bc5810fde1af2545c61715f52a167288b5f1ca51bbe377835c9117144c44543c790160f1a541c0fb0c5a2bb2540c757172e1d52239c47315e9208e380857110450ab652c82ac818b03145764a7f86de13fa53ecb9d0b1120b64168afa94f735cc31e8d7d1b2527de57884f313ed29265768c8714912206514888094f33cdc2614779806a1e8a303caf30cce299c363460195ea1e9431d414d934624340a6426b8c02181a07cc0f701f209ac1ba461d9b3218746b98d7c89c31444273825487a33cbc79883d109c119666c487791b1504ae095865915e129ae1ec8227141a29aa53bceb31e6e3b1c793836314eb28a478a49b7936e1812539c5590451039e0728b3301cd29c657e82e116560b6a537c7b50ea1013e02780e884cf1e5c2ae85ce80f301e41334a6d8006089a535c003045129a640386bc94cb01345014a6195e606bc59281b08bd717ac57a4a5d95e204ac0c845eb8e1217aa01ac295006a03920f6c69b102e07b41144a579a6a34dc0e681d5044d15ee308857a94a703dc07c8b0c949f2bc432b8a3f0d0d12fe581846b097d292606c832f1366326a15bc2b7115d24fe2cf850f0f9d24ae5798139036e06ba2cdc09515da091c179409785e6166c04b8aec91eb25744b28b0e90e309444ee86bc8c7f18fc49f45ed8b220bca252c2911a422bb44958c870bda2bcc29389c3094909a61488d2315e62bc4687891f04d234ac69f47738c7e21c21b5c8f50ee50d761b588f506b912e647a84b88e1b0a4438645f1876a17c21a3c3b5068d0d561da83548e5b0ed439642d785220b5a523c29104d10c7e1368291063d0916148824485c70a441da826d05c51886148826d0c41134e148826d09a50d6e13683b505220d6a198c26d05220ed41988e6c948709b414885ec94770a4413684a486a70a441368352865f0a44136832e81b30a4413680d8895b0a4413684ad1afd1c6600587188e2b002c38a46fb8c7e1bea236c63f08d91c0e31f87028bab18fc2ea44c38c7e130a3bdc36b0ef51dde1b5877686c723d41b1436991ea3b341b44a2b86d63c12514c36b1e0d1bde2ca8597043d094637b825115f91df611383b7049e0e0a2c7c58f0fa51de63be87790451288e1fa8f3e94372bd437e8a198ec6033a063c229067e1ffc4f740c5818e2c840624907900a241a50ac6a5174e1a8a503c417027e0a1a4a3ca85128d280e0d58b4b036527fe2898a67110d01e603c8af490b715ac296458795e6298c2c3885a8c33) (ReplayFast.packedGroup 6 0x73c239871f0702049c1d386810456015401c84f717c5073e15a8af50aba1e5c4b089750c0a078c22585970b2a14ac5e9417d978e28d457d896107d60f9c1ef83e905ce2bcc57f8af50aba14343cb841b16060fb45ba880f066205f457a879716062d440ec81db08be17b4239846715de2f6419084ef17c2241c04a8a53042e03a4152824882fb115c0be8473039e25d45ec84ef17be2bbc1908be1159e14520bec3e916062dd457a855d0f2e0f9c1f5896115fe2db422b8aaf08e625d40f1856117b213bc0be8bdf15de0c84567851482fb15743cb89610b9e1084290809d17b905d65678af50f2e15743e988fd056a0afc4078b3502ea05f42398a8f15260e0409383a70fb626a402e890315920f3a0becaf5056a203c4ba86050f8e2f6409583c912360e044818af30886017409e8be882eb0f7c1f38af50aba1e5c4b082b5101e2cd415f83eb07da29640be896114b216444b98809088e1f3440a84e9117a087c0ab81750c8626620becaef17ca11cc5478a930e3e0e0409383a70d0208ac405817d17c613dc01c805d065210ec4b883ce82fb08ac4b08af3044a2d3c02984f702fa173c29d81b30dee14ac599490f95f625845f78829159e2bd43cb855d0dfa26dc5818bef15ea1bf42ae8797105225841f383df07d2296420b8af312361ecc5f8890f166a1d8c5fa8812936f26dc4058b350ec61d842e38903112225cc5778541056a204c48d84ef021a2bcc2ec85cd15721bdc11983a68a8325cc57785bf10160fac1f48a590a820bea5fac46b056a2fca5f7caf50aba2fba2a0c59b146215024dbcaf5152a26dc5f64bf387120e3422f4bf195ea1bf42ae8797152a181432786f7104615d43ec4bef95ea1bf43cb83e707be0fac1f683e905ce272c57987b3155a054c41f8ad514622b725f6caad13062fae40589f297d31efc1d343cf8b260f3c2244be592ea078c3e38bd9079213bc5aa890291fb2c0c1f383eb07d229645ba880b17ce11cc4ba87c717ca0f2447e851497cb25d40f187c717b20f242778be497cf2c0c22f8b5108ad2f965aa888c8fa715743cb896115fe2c0c1f383ed07d21c2c38288430dee08ac27487d309be173c2ec805d0a1e2bcc577813d044a025407d83a7099a03a44058b6d086e16fc5578b1097c7173c29d86f70a5619b43214be18b9e108404e82fa97bf16442bd85d897bb2bbc19082fa8a1b1e5c38288430dee143427487d30bb22bbc2e7805d17b703ec190809501d12f664ba83a497af11cc3024b3985fa2ce41824bd583c6112a333c66703022d9a5e9caef06420ad43cb809d0dee08cc33683a70c86241c02a871f007203a426484f70c661732432c76110c92f460958bcf88860e0246dc1270d2d14862c8857b0a42236c33f4bcd955a2b725e5c10d11192cd636a86df08e62cd25e3cbc715fd2f260958604978f20dc4018afb0fd628c435e4bc5932e209457d4bc38d020bea5e0c157030227ba5dec3a708ad2e8e1b78afe8fb3087c37b851117461f6245fc385117e022e1c0808b07090cc6581846308be02241c442e397320ae45bd82e30d862a141984bbb9b2a357c2ff45038a06207a5dbc62705e12ece2788228950b2a1471e4bb195fe3df45578f7e8573399c15c8e6715fe22e473442b995fa0ae473447159732355c38a461d9b0618725d7c557174a2ea25d5cacb16052ea61d68b7707312e9e04e8591118e131a46cc18111b1098e57d8263023a2ed434c48fd8b7e2242225c71d0cfe173c08a844a89cf139c47e4ba58c0a112c36a4ba389d22bea09ec12702792e7657e87f10b152e666a5870b1a992e5e581846b056a115a25fcb03093a0ad425f4b95817e14445c14b6d96062db422a47d194ea3c9a320ca45146d05960b287d08be319042f84b938a2222325c8c7ff11192d765bd867915e2295c0808ab686070c0c5ae8300971b0c8404a82fe97170c8404a8302970f2dec5778c9d13660d4a5c1c57512052e0616182fa96ff255c4b38304865f2dec1978a4896f731bc04e8c708e171c2c57c4b798f4e39222c5cafd12c215742c54b7588d60cec25f8b5108bd2dce187809506012dc624e84be96df20c441a821e96db2da422d48438e0a1c1c10f432f865e036430c8c9c9083210442185ce96cf27bc5d889f096cb059c0b483a686370c6c18582fe82c705940b183a68fc71f0c3f14b6391a604ac3654b6185e2364c6d34b098ce227d2204c64508110ca602e8055111900de16c803705c10bc651482f0852728a43928d830526365c3968dab0e6e0ca426287a70e9239241b58e5f0efe39cc58487728be328a42f84b5f94520ca2395ca290e552d66514829285c728a4171433194520cc25abc46b066a0e225aac6d50c0a1734086844a96a73c741ab8f270c7e1e4478887731e16152c79b4b4f8142014c01c4b4b95fe2acc156446588ca11a42a8488188d2090a1d8c14307611cee5818a89116a18220d4ce311c9606a43978e730e763a1c3a48e9d06d63acc3bf836311021dca488c64b14b923966cb861d0c7a244246fcafb0792183c27888568293052447288df03d92d1e57f8aad0ae22c425a2caf30cce1b64360490f921e2e242a44b439a6a1bd469b4b3f95fe1ff449284fa914f39444538e52954b2294552868a905f20bc3e18aee967b14444434b3b93d22eec4f546f19e663cd42a58f0b0de1)))) (q (q (ReplayFast.packedGroup 6 0x1ac5788439156e04bc20f83df07ce0fac1f683e913022bfc5568af50aba055c385817d00d62bc455b880b14d62c0c52c812b07020e142218541023a2c44432873d09cd04be53e84730d860e2401d8063025a04bc098843103be1b3c01981dc8d9f2bfc556845f0662121a273ca0d13d510e61ef83e707d2107c4058af50aba055c385817d00d62bc452c811d146a289421c871f15b21a1a21ccb0315ea1574385817d15e2181409586570702110c5ba8bd9116622dc27384390bb1055e0358af10d9e055c57a8aff048e1474270c0b909c11476556836f1046087c295851c8d9f0f9c53583e900d62bc457a855d156e2e5c0ab824715e6107c58183df14b22bfc407880b15de1dc41618af90dfa180459a86cf12c22bea3b8c3e707d22bc457a855d172e107c1f58a5908ae2ce4239896714fa194408e83a5116e15d457c88eb0dfa24ca367caff10162ab442d811d073e08a4358852d03ca1cf44f5438d8eea2c3a08ecaf109da24742ec8a27023a2f2a0abcaf50aba2c0c0358af107ce0f7c1f48ab710762e5c53e812b070a0e3422a82c315fe055c4b08afa82af01ac578841715e6105457a855d03c61a8c3678923124e21545788af315ea0a8c328858902ae1dc415488a10f762be242ac3a509da0b3c2ec8a27023a215242dcaff1252216a5a9c8b709c20dba4f3c71113cd2cf654e8b0e9617259c2df897316161fbc57780a1074d247657884ed123a1762599cacf15f12ade57a8a950cae29f2535cacf15f10b3e57886d309da15fa162c2c5059e2f9a524ca0d0951290e3a4836a93172e6c4c54a3b822a0eb2519c55d01972a54065495592ce255417e4a2990162f324f3c57109f116062c8859917b904ce09985970e0a160442185750df11fbe4b3895505fd1be63f786f88653157419449cb89ee25843fb8684936f2b2c57c498b81b6037c26d44b381be03742bd84b316fa262a26dc33f13e6136c3ff86690451244e55682ac921f215c277860e82eb05d4114446188ee1182483c10d0b9923f65028a0b161d023e047821e918f22345be8890901f203c57f483b88e60dc41c6838880d701ac57c481590162ab42958adc901f202c3ec41fb95fe2d1c5568add14662cf429541f983f207ea404cb0308c611d422f47438a5e12a233ac7430e7a27a21fdc5d50e0619d421083fb12251f6657f89730fa715cc5568b108de33c7479186f08f9b1c0c79984210baa244c3b9c67507f51d16581846308ee117238cc46308ce2c32361c473152a0e0228ec80715b901ae565806a876b2e645ae42b996f629220d4c2b9176206a21aecbb116a50a465cc8b7b156d09b615c8b7b173228a41ae83b504da0a4428e8ebe85270ae45d882928c7f2ec431f44a596f62e64252466797322dec4f3462197621dca293c2b90d85148615c8744898b0ae4262431f96f60c7a286cb7b17321882269cb7b1732134a1adc2b917322dec514835a89eb2dec52144bd96f62e6451d435396f60d4a06ccb7b01b112b65cc852688f72e645bd84ac88972e6438c400b9732002c6ac8d7088432ec423d43fb976212f21d4c2b91ce1073e5cc8d56832f2e646aa40bd857239ca035c06b15ea102c57981cf091a2bfc40580bd116622dc1d440bd817a165c2ca84210ded02f603581cf16062bd42ae80bd15f60ad419440bd87ce0fb41f483eb00d60fec2058af307be2bd43cb8aff032e15740be8acf15f620a448d8761155a02f441e444792c213dc2e744218aea281a1d4c5750fb10ca64b0880e839f021c1f383df070a2bd43cb855d02560f9c1ef840b010e2bcc1c484730c0a1c1c38285750fb2030c5d18997104a2bea0cbc06b15ea102c57987070e0a15d45e287d882eb1ffc3e58b7d111901ae581817505860f9c1ef83eb07d2296457f88b100d62fbc57a87970aba1bf40be87610ec62bec4b088290b8e240c0cb809d170216fc43941979052296405e88bd021a13bc2ec40bd8a820bcc20b83a8817725cc28488bc811f14ac33789e880d705d457f88b3116e22c45dc8b0305860f9c1ef83eb07da0fa452c8b7517ce11cc233846315ea1e5c2ae81cf065205f44ba860515f625842c58b9d1052108459c80bd013a1bdc5c0808f063a2c3403580bb09ee13d45aa841a817b258409587970896145405e80bb0616023c0cb818d0aa2192c2798af309be087a210c82915de25cc5ef884710e5106e1e4890280d7192c095806b12210ca657f817515ea22cc421883b0fa62bea152c9730a1e221a0e7cb0307d20f9c0ba82c317ce2bd42ae879708e62dd44588bb907be0fac1738af3039e0fac1f383df07d20b9c579817515ea1574459884315f6258441a850c839f05f43028afb12c22e740e7844b013a16444638b80839f145419085ed15dd01ae035818c82fb033c59a417595fe2f1c58183e707be0fac52c890f15fe2f1c58183e707be0fac1f68a59146a2bec4b0817515f6258451a8aff178e2c0c1f383df07d60fb41f48a5905ce272c20d8af315ea1e5c2ae850d02fa0ad44078b35039e0a943cb85ed15e50a965778321120e02541d3823303b2049c34b86f70702022c1c2867714620bcc23984670cce08bc3e38a5315d229ac5b341cf87be0f9c57a855d0f2e258415a880f166a0afc1f583e905ce2bcc1f689cb14b2073c2ae879712c216443e688151462199c40941cf95de) (q (ReplayFast.packedGroup 6 0x11162b384b287db35a41f643f1800a17721f6cd7314f635f45dd43e99b4e0bc21f3c77f14ea0f7e43d862087bb0f641ed8226871f260c2d243318792243a11ec4ef0c9908664c18a590b4907ee1cf88bd04520f245d687f10951063e10c818e83e719bc2c74087810e2b3c57c41eb962a087c28782548293265c41241338fee28f41c74087888a107c57d8829083a102c57c813300662bb41f383df07d60fa452c8aff10162bd40a48af915fe2bd45658445083e202c57d8829083a102c099803315da0f9c1ef83eb07da0fa452c808715e207cc4c1813d09ce10ec02e87bf074e14545f3833108ce13b45778095044a0c745298b0d0aa213340fd821903d608f20f9c445083e2bec52c83e907da0fac1f3803315da04cc57f880b010e2bc4293889b15f22bd45658829083a102c0f9882515fe202c41482a5082a210c10f815515fe202c4b9843b07ba02ea0f9caef012a089455c8b1f0a8216fc18e843b00ba0fc409e83a703f62f9c23381df08c6294c2a88b6d099a07cc0d943f191362bfc1e4839f07e2156c353848103b228541d385c88a832bbc55c8515027a0e9a293c829112222342df805d0a2a1efc09e83a682931bf43ec8aad15de216c04a8b1f0aaa15045778095155a202c52c85bf09ce0bfc0a48669092e2cec093838482930c44185823315de02544148a5907920524446805d0a4d150621d8873162201741e484370cd2125c3b68b3b071208bc23384630a8115564148af1148a1e542aa8af101c219443348aa513d515561e488910b7e19f446f454194a61332293c127011622fc529851d84460a520f5c1eb036513b640582a5082a14aa273c5bf12e6145457784e195720e9a0efc80b16962acc0ef41558c8e198c321408795f22bfc57a8445083e2bec20e840b026600cc57683e707be0fac1f683e914b213845778095163e28c452c8aff09c21e545228acb101620a44128ac5159205544128aef012a1e5457f880b0b7e0bfc28a867d06160c442738867010e19445e086df0f161f3c421415590e613b43288bc10dbe210c27581550d5d04f60ec813c8a0319443ca84af0d1613ac0bc88430dbd13b644d83f107921c2c2ad859302f9021e44d8aef0792185404385930e1605f2273caef012a19f4446864d00ba01140748b4f14a60e9c0ec874489c31e544058829054a231c20a852b104a2b145648843043e192c36f84cb8b0a0f3a245c48b0a01125e3348a0f13d505560bf815516cd0f761cf856907b9111657f8a31088911de5498a8f161d07ee57f880b14b207ea14fc3a705f5088614f8248810f2bfc1cf84c908e60dc454a8389011a11dc559808714a62c342968221086e03aa0a4ca3d152a1f742aa855316de05221f8c39f07e11116579880b179910e610f84158ade1e7a1f8c8bd0902156c1b88a14871f19544e0438b8cba149a13bc7eb14d1051e57a855b028e09da1adcaad15e62b5456e42cf925228520f1c7f5138104ce5818acb15f1039e0738aee80d70dd4074403b8aea0a92019c3e707be0fa40358af100660d6c58184cb15ea157457c859715fe0fc401d82c311660dbc421864b088618142398bf280770fc420b8af307d20fac019809d06b62c0c57c8aff00d62bc426583e707be04cc1c787b300760b3c369850b071500ee3858af50aba2bc431d817d15fe219459f81e306b200ec3618444871f01ac5788033013a0fa41f6835b1606132c57c83eb15fe0fc420a8133082e2bcc2ca8af50aba0f9c1ef883b0dfa1ecc53e817d00c604ac325838f0d2e1bdc2ba81e31006161c32943f180662be457f85950b2e2bd40358af108721c2c24b88b307e1125e1ef83e7006601ac57884cb08721c2c57a855d0886018c0be8af90b2a165c2958aff14b22ab41f888070cea27cc296860b140a248c4b88ac511a5114658182b516e911163858af50aba18141d2812b179e2552221caf5152a17a221cc3e900660d6c5818af915fe165c57a855d00d62bc426583e708720b0c459836f08ae210c3258bd6887300cc57c85950b2e14ac57a806b15e21bf41f8882515f509ce6c487671b1504ce57a855d152a195c099860483c71d7c3b28af10aba2cfc1ac8b0b12e225a40f188a115261c7c24b827287f72004273435b95962be2019c033058b2b2c57c42a395de25cc2b9860284db09b41ad8e910c721bba08ecf1d1e261bc4791811c83bf05644f941dd89da184c2e8415795962be2098caf109e62914257412f861e1fe457d412d886e2c42019c06b15e200cc3ce8af8823b3ce41fd406387120e142398bc880672bd40ab8a6b160601ac578812f15e600cc4b38ad9149e0fac1ef8af115b21c2c1f383e90bda2894577844517a22ce2019c06b15e20f7c1f38af50aba055c3858b0305462adc08e803308860e041c4812b0076018c096813103be077208ec12f15e62bfc57a806b15e20b140358af115ea157455b812f15e62bfc0ab870b16060f9c1ef83e914b210545f9847308d6181432584e116a62f64411845102390b1612384e10a390a8e035812f15e62bfc1ef83e702ae1c2c5358b0307d60fa45a885ed144a2bbc57a8af105460b3c1cf855d02fa2c0c16282c3056a2f6438f841915f50b1657a855d08be2ce423982c5160218143258b52825f04bc4b08afa825f0f7c1f383eb07da0fa44c0841d15fe2bd42ae81570e16) (ReplayFast.packedGroup 6 0x35a474780f50fe2175c12144818dfa12c21adc6fd0ac5077e392861d0e56226c44a86591d1e2b2c7b58b0304323c2c40586171e3a18e479f8ad91b3e36ac5af83550e6e077c4cd813d057639e46ae84c50be61d246c9836b1b4e0bc43d48e491cbe02f47438e9d1d660d8c53a8f270f2218841ad8f3683bf226c44a865915963dac58182191e1620a430b8f1d0c723cfc51b854310922114713848101ba077c2678b6d0526076c0ec86071cf11206581839f0fca1204580890e86b70d6c7974607957e0aea2b1caad09f62ad419187ab0ed912c65628ac9101620a455684b11442158c303876d0cd21eac30d45639206038c42b44b1905228dc48986690962244c3348829146e28e42a18aad101627cc5648ac515962c0c10c8873120625a428288d30c6e158c297863b0f1e04ac36f463790b608a230dc9eb14121122303c89511360e7c114883f0ab61eac50a8a8f0891164e05c81a915de2b2c581880b10522bcc48d8b950a22137c44a88990876212c42385bf054a1f945a2860708920c8c0bc817f153a29aa281ca5915fe2be457d81491016210c59a44b19136225442488450fc912a657782a51cf2089404a8ebb01d200d407a8e8f0ade1d241b5877f0c423cdc7938a7506c63acc74e8e87017a397c7248e270f4d0a9615a8b7283530524405882912e6231c15284150352221c44d88430a56055405d839f0ad2156c2c989210b1a2a7430d435b9e622714507814083530a9421c408b95fe2be45658b0315f605244058b0b15e2296414d82ab01162b3c4ed85150582088457986fd0f662cd4288826481170abc155829b15fe2be45658b0315f608640a4880b10522c2c78e8af114b23cfc55686fd166a08ac5678ac51592276c28a821b101e216c16083a715de2afc09380950636022c51081a88117296451b835b0a8610ac208808b0a3906a65818ebb1ed63c2c31c8d0f148e09140e787151ae62ab431e872703521bf455685030ae61ed453784b10eae18dc4e489d9073e12a20d4caef193a025406c8b5d1c4e2c1c73c81971ada36046cb872b0e5a3a3c6ae8d9f1ace36ac53d8b5f1b4e1e9c17881a9138e207c272811310ad14765778a530a3a2c32254c7f109522e8e45588a911a52e6638885710f6611ba2d2cdab1b4e2d7c2d2404f95de03d40274b4595e61eb45a246b594121ad241dc66f14dd0a665778321012a0b040ed807110c21454054829901d10886594883b027a24143df8ad9042e088428a435b95e61ecc1ad4771996632c43b8810a86b72ab41ad4b7b80aa0e9a5b4cacb16052d7615a830f10c12a6e04a8a9b05e52c2e57d8af915fe2bb458585950b2e14ac51d8b4096ab2bdc0ed82b515ee218403f82d10d2506b657685cd163606b2585cafb14b22be457f814910162bb44b08b0b09d2099c57a48fd91fa3cc2537c57314dd198e4fe866316cd095e12b824896a7240c439805d0b7e0392065c0cb15e92d063378912967f16fc4394b35955a023c590c57109fd2c065808b6c96172ab4585435d9ed60d72589c15f02ba085a2b7c56f1e5d28165028f309617279c0474b0183b62afa56ecd9f07d10d9e55687b306cd2b6616083a7157e04f256ac5710a5515962b284fe8f772bcc55687b30ce21eec4f14a939b262eda2afcf2f1e62282c79884cf165628142af435d9d3e0d7253ece8f05250d76759836306d20d7425c8eaf14db3a3c74c47f5873e0cfc3fa82288fd31fa4358426784ce2bb23eec6fd0fb9150674e8540857711ac15d8be6923b1a645da8688922f25a429746ff8cde28ea2c1c66f0dfe1d52293ceb30a4d00ee405803a86230c2c1888e2712390d6e48b835a871b36246c58583071929ae54786b4938f3cc426789c710b5293e1e8829287bf1dfc1ef4a3b96de09dc10f4a27957e2f9a47cc39f11f1243e581846b17ce243c1c049fb92521ac24aac4ad0be524761e881a8921f049c15d47bb8ae21eea45fcaad100e265c56e47f590021fd425448a1955a15cc3e183678ce2278a1afcaf106be0d9c0c9c19316420642134c269032d1c665838196875339741d443b387661c6243dc63d1b250b8e5798d23123e0b8a38cc719071121566598103196119d625686751a6d180e6598cb10c06042a1c4c38916820e0a233c7af05e5090e32c82928437101423383110436090a41dc343157e24143df48238fe2225434c47dd8f2e0bca3eccacb16051eee10f81050a7d0fe657981490a260fe231bc7c50eda08a231acaf50aba18d431b879f96262bd233acd0f0cea2bc22ebcf2f1e62133c1ed83d90bad1dd651c8b0e8ee3001430f4619990a2bb46878af115de326c30c82908e8b27ec3ff89f2827b057409e46e3844a0392109c21314d9031e07080db01be031a292c52509711b4e1ec8388831f06e40c742d380ba0b4a367cabf172d07ce37f81f28c770e145b4837e876b3214687863b095a00141da46979476173a2f4cd0f15e22bcc691891f0bd11a5672286128ceb12b414886e31a69194e6d58b5e8c8f34fc0cb463b990a2bb46878af1095a0a4436e85dc8923124469b46139cb60ea2301c2390c3d17a62f084ac8b4b1e9c17881a8866325841984585947a260c51b456f87ba3cc2273c3631d5e139a2b3c66913fa19543b086948aab1dbc2a0ceb306d6149e1b183e689db12b46b444e789720d72259c4ad0bfd))) (q (q (ReplayFast.packedGroup 6 0x1b6411447c38dfa219436f47bb8be621ea132c265043d1cce10e86fe8e5b07641d542658a221ecc132472b8dfa2194399472982f20e7a196c67112b50c5619683148e3719c4273471594ba1812063c98b018d1bfe57c86fd0f660bca37cc75b1712207236dca7b07d1187e659861f19611b6636c86db161d0f0e577857312e60f0c0f546cf95da258427482668cc32eb442d465b8aa6196a32ec55b0ad61632324cb6b08ad18ee57a87050f2e28ca31bc98d05fd189e06c832f193a321c30dc7970bd9164e06c85e08b0f39242c0ce5f05ad158e74786e88a8b0e9c17c44e1812a138417e40cb95ea1c140654521931e1c3c32486610c850ea630983a9114e197432c85f08a3b2bbc28987c30e51141671384b08a0710dc1b344e7955a202c59d44df9d3e3aca26bc9030212215a0e8cd3503a234da258c5f70c2e184a124c2490fb512a65c286b0892316544f34447892234d2222c2bf12dd108657e871b17a90fe62228aee82ab2664382815486ab1cac1aa43ed96b20d521edc72b0e590f565ac872c865b108419640bd817a14821e7c0bd1d110b5e05e8e86839f0b5c0e74245848a073a1adcdad16bd065e6a0819686970e2456343378d9e2c0a15dc2bb16050cc61988afa866702742c04147828e2bf2194c9530b7e258c4b0830115da0254572431b916a0b0c5b843118fba2be20eec1dd15d90bfe45986f885e316645d342d5888e2bb215ccb7516050ace0708b1a855f11f45a540c38186281a14cc0b912f10a0e008834a819b0334068887084c70ccc0b083ff130108864168282827b0d0c09e421b892a086a0f9c98903e5077e1948afc83532ea45764115822a098a0a4c3370565048e415893e820b265457940b78e1e262433784d6811704ac16a406795ea2c2c52c8aff15f22bec0458acf16d202dc0918105101610ec2df859f15de276c1528e79106a240c44a889b113a185c71e8d0f148e091438a81cf0b2e0ae458381971ada32745788c8713660a446b485851e163aec78e86391e7e2b2c32c8f6b1b3e3a3c1458e270526175c021c04301ea06ec0268066816f022c57c81230b3e2bc45858a59159e2da405b810513b60a64110878904c902de0458af902462c2c52c8afb15fe052457a8b0b14b22bfc57c8afb01162b3c04e8b690c72048c4ed8af1106a161410d8d0f148e09140e7859705722c1c0cb8d6d0b3e32746438aef13660a446b4861d07da36b45af8e270f4e1c54392872b06aa3c2c06180bf1e3a3cfc56587bb1ed6367c6d382f1016d052657a8105101610ec2df859f15de2b3c5b486fd13b60a9425841258e9a0dac0ef412395ea2bfc57d83f915e22bfc5858af915f62da4045809d159e0abc0a482191e162b2c4ed87891b3e2b1456481a9193a036458381971a1e291c12281cf1ada1c541ad8e3d15de26cc7b587830f16202c41486171d763c7431c8f3f024616540928c87052235a417f85bf10e60f543558e8f113622541e789290cb2133c71382931cf223a436a42ff9c7a291c1228715039e35b43928b59193a2bbc4d982911ad218746d58b5f06aa1cdc7b58ebb1e3a18e479f82a51cf21314747874906d60c4448f822505fe069c25442ff9a4611ec43d831b1c92397c05e8e8705fd0c4675d8e3d148e091438a81cf1ada1c945ac89b3052235a430e8dab16be0d5439b82a51cf2131431c8e8f0e920dac78e8f3f15e6161c1ed831b1c92397c05e8e871d3a3acc1b18a751e4e1e443108f3706222f321fcc52b09022d021edcd2115e60a446b4887b08f62ab469a8d370dba14b432f854486b7202c52c829904422ab4132808f11062d1a0d4c09d14b216740d483f905360aac11082c105f50c6e3d482f11b3e369a188cf31099e2714494852c85ff3a74759836314ea3c9c3c886211e6e3cbc79883d907b60dd457480e9009a15ba157caf515fe2ab46b98a5915f22bec0458acf013a2da45858f1d0c72343c5238245039e1c545788f3f159618f437e8f6b0e4e0d6c5778c9d1366036458381971ada36046cb872b1052202c10c81491e16023c0648595024a2e643dd8c870146348c2f4891f0a1a0fb43138dad05e22d7c3d48355158a2b244ed8789043620fc4f18757079202dc439890312d2234c51c8a37139207ec088823e816f3aec14d82ab055e10ac2088b5d06360bfc73c8e8f0a3a02dc18844818a5628ea1adcaad0b3a29bc29586fe8117022c57a428b95e61444121c7b31111077e7418e9f1d661bac273408b95fe202c57d882915f22c2c6878a47048a073c38a8af114b2022c71e8acf158a2b244ed8ebb0352327406c8b07032e35b4281822b0b26090c2df8873110e226c44c85110bd235a40ef835a8487296457f8af915f62c2c0458acf158a2b244ed850303522bbc5658b031e3a0a942408acb16062b3c4ed8a59158a2b240d48aef054a39e42c9822b1a1e291c12281cf193a036458381971ada025475d8e3d1ed6086478588290c2e18e438a8af11e7e2b646cf828b1c4e090c44d88950cb2141444d88950cb239e46878a47048a073c64e80d9160e065c6b686170e2a213442284df0fca17a406e8d69099e29f2282ca3713362f9c23984c91aba03746b384cf1d1e0a4a121ce270172343c5238245039e327406c8b07032e35b45778e3d1052185c31c87151e7e240c5ca805d0a0a038c2f480e90d32) (ReplayFast.packedGroup 6 0x2bb43ce8279157e28d4512805915de0c8404e87ef10222bec27984190d0a1fac28c86f6828f09e4577832115ea02545b2805b0dfa051c117826b052a0e9c0568b4e82a32bfc55681dd13d219a446f414784f22d944088afb15de0c8404a867d056a0b0c02d8af5081e05440a3847303da20fc2b587630eb627920f6caef012a11f4074845d015a07645a783a683bb2bfc556885a82a32bec1e4869b10b2148a091c27900b22bbc55f832105f602742d18af50ff22bea02ccacb00b101b657d87f915e9016619d8279157e2bec522881103ba2bd43ca8279157e204457f8afb148a0d9451a8a3102a201b415f8b650a72016411584eb074e1a1c0ec85a480db2afc1b28a35158a28c4564815115fe2bd420a879504f2204457d8a450a2a16fc036870511d21e2c5598a3b09d6138c257891880db114457f8afb15ea263416782790a2a16fc20a879510222914036840f0246105404e859f10c20c4c0f6412385e608bc3dc85d312c6256417e824915f613ac3e784e310ae17d4091424984ee28ec29b8233054209222e9cafb03da138c26441dd95da1e742c8896109e607744d284af045228d40f045a58256048229cc7eb14d114de57f84150f2a28ec4d58aeb0c96246433b868b153a14dc501440f95ea194434581790dbd054657a827915f629140a88b6515fe0afc37e87b50f2a103c02c859f05e5054657a86fd04f22bec52285a30a2a16fc0a8440f95f61fac40186bc877b19443e141ed95f607b426487eb13550d9657a83bd14622bfc55f8279102222cc1618afb148a2bd43ca836515fe15cc57a86fd157e2bec13c85150b7e1e5404e8b1510c22bac32583130dbe22943e1873f0fe226c451a86b8877b2bb42c887f915f50d9637e87b505e50cae1de8b8f065509f64b084f3090507060e1822680db01b45658b0282cf248c1cf84f10a7105360e08b0c824726ec114411f87b61692036c279067612740364091844a103a039c6df0d162294394406d959e094457d8a4500da2bec4b084f3146a1a12036caed15fe047c5188aed00e6168c577800115f62bfc57a806d0c96048c21c406d80e614542df85a315de01b40008afb10222bfc57a8795083e2294343868b09d6210c36f818702f20e7c0b387df0c0a08a4048821f0c86053413e880115f609445a88acb145a28d45628ac908be0d94572875312b2212c3a1427d84fa2b2c17c427d95961ff20a6c00115ea210c03985a315de1cfc0a6411f823e2bbc57a85d30c9609f4518877a84fb2bd42e9864b14622bec57f825104fa22cc4188276823f2bec4088af50f2a09442d18b8d06420a9416183130e42194425484f10afe047c344472185862bd43ca88a50e4112a6264839f09511c8657a86fd0f861b7c07082b30e4213223bdcafb15fe0b0c3ca86fd0f6a1dec2cf82f28ef7105451d45d395f6204457f8af50f2a1a1c27585d305862d9402c8831146209da2e9ca3115f62bd43ca88110d0e13ac4528aff04a21bf43e186df0ef6037c0708aff0ae614542df82330c861f6c39f886113622c441898a350ba51dee13e836f10621fea02cc2c3082a10e411983a70fb601643bd47fb8ff61af221cc36f087109f658a87950dfa15cc54d829910c2087c189827c8ffb2bfc1288455156624644668a2d146a2b14564875390022bec35c899303de22a459e89f282cf01cc2d18aef15fe2bd42398a89131a117c559814c80cb05a40b3405f80be019453046b991c62bea306c6770d720a1a29cc5390afd182e3a987551741168e13c887683471c2c179415195fe15cc556860b0f6a243441d81a31569053613c849d0676204428a83210b7e2bfc2b98b1114de1ed44868afb04a229140a68b0102a2183443e87fd0b4608a2306c8c1134e1a3a0d1cafb09e221b44d1885703462c520a6c60d15f62bfc0a6890d013a0e7c43084f110da0c4c3444b0195f6048c1b74ae980ba1f3a572c47d076109be3da826e80fb2bbc079807c940b28147974ae386422f0a0b3c167042d2b1e57d84f3148a2dbc34242b180b60c8444e82b08f7735746b387bb15e92afe24f8acb160526764ce8824957b2bbc0798ae886b7364c1ad49ef93e62e6c4f7483b955a20ea2c3c7a70b0d29f624582d294d7259c59c8aee8d9f2bb42cb86ce94bb164418843c395de1ed41e14a338f561d624c7c98f15e9281e27786b293ff2bb46438b8693f72ee42c549f19cbe02f2043c5f10c7a2bd2033c08700cd143657a850d0c7a17c24f3cae30d09256e3fb885e91db2bcc33888ed0ea2256c3ac438b9c7a185c1c5495b8276256a4ecc6f706210c2e185831d060113a657d896109d2120a4e3cd6714f5271657d88290661111613a844492b727c44ad881b045119d65778c9b0ce926563068bad0a59189e3138af88a831d242a048e98e161c2422a48c7918e2bd2013c3c911d1008e011802701d1263e2ae879702f926362398a8917cd1be63d986fd0df1262e44d89031313042434c440d92e610324bcca95059d25d6405897313fd24262888b228a0f202c57f42cf8ab60b3a0f6c90903da141a2a6c9290a9a28524b7c3c90f9614241e6493f812a2af2487c7a91c9101c60ed807091d3142c44648c78aba1e5c4ba46f98cca1d8437c426584ca2bca453c3c9117a142c4814871891a087a40fcb890eb51f762ac89fa8db32bcc33888ed0d82)) (q (ReplayFast.packedGroup 6 0x260c4f64ad795e6016c579813f084e0a1a55acb0308fa11522a2c54516052ace556808f882a023a558c7ef1d4d108e4b0842294a72b8457949f78056089a3acc55703510fc65788a4d0cae27da1e2c1010dda0fc40e041c5838a2c321dfc4f30d0d0d9657a879506c903e607c83bf078a294a369c21f13ba242232cc7b515f10f7623583dd0896110409482268897093c36943a98cae1a1a0b4ce450c260ea4729409195e605a4029809084df2bbc4b9826e82771d6409d875084fb18445518b6c842709f457d411f9ace112c39282930ef6047c6c48d8b0cb2084c53d4aaf95e22ecc44f465d90ca0e7c32e82289537265c13b49218ad624a449041758f8a1db412d817494bb2ab440589ea83632bcc0d88b29036500ee01d852b0aeb29642ba8a36938f2bd46ae89c694af19ac3d988650b911d1652c8744932b265457f489f95e2250444f4a3b8d06000c1304a23907e0f2247cc36f11f124c641f88bc87730ee449849e794a2297c469441d85022ae2205c40b083a2c324f2caf50aae286a4ecc89b0799274634c812b0b5e1b2a4e7c66f16621c7c3ac48ff913623fa451cafb12a6279a09bcaf302be089402981368ffb0ad424e85d083df2c0c235833503dd18867418e9f0ede0dac3bf87fd0c410ea630983a9114639424ddc3c9067e19a44fa49b18972158e2b18eb08cc32bfc2b58929154e22d43308ada935720dc31b46499606192422d499d866a24c611383b71261262e59586e293030164578407795da0dd403b822692f3153c0d4487d95f621f434d42b99606127415c466782c2260230fc66705222bc2308caaf15fd156606f80dd1366187c57744878b2215644b0861106ff13cc3ce85d88097017c025837e839f073c69a8245148e343c6868b4d1a6d10a6558848685932bb402282c885972bb402282ca828f051c57844218e3e108205fc0bf0851048e0918af0895312a457e468986de28ea25ec3210b7e2b5c21d406580ca1a2223dc4bd08f524e65658af88e43035c390440f881e2bc2150c2a115e123164ec8af8804f035c01347c38f862bd245dc98b15f522ce04e8a9a82672a5409940b992da24e201dc0b9007517e619d899b14b619022f5c9cf0bd5085610a85f881230244579441982b21062137c26f15dd186e30d8af8904322dc590472d8e5a2c0a3eec7dd15f915362a68afc903f25e457e4565916e1592260cacf15f109de4598276885f296421744559606130422a42bd857a20822e4c81f0eb10186117806086570cac577449184f62312222c8bb13390d261a48444882b22dc24843c3916e1052193c1c9064d09861308ea48037007c00d81c080f70f0c10f404780f600a4023418b83162bc2257c4af0b9114162828afa934f2bd442185d10c09269611c86829347094424149938f362c7a4b1c33b10210cf619e8810896b2bc452284f30969192e5788a450c951bd637a857e8a472bc43ca8afb03920c3c57688e309e61bdc291864c927f0c341848550927316fc4b98517060524c61278388923321341e48849028923f61ee8b19044d098675382eb04c123a62f281a891cb138c15646458c8a2bd2471caf10c97192c4fb48af95de0c8402d803487e73cfc1f98a23115d0f8679f83e307c222ba20dca63083522ae57e830f00ea0b62454cafb079220a411e885090fb2ddc33946458aae191241ac835164500ee52c803a870709341c141cb8396079434d487b94ba2be2015c1b100560a1a43bc4e303572d240d5486d93360cec52c89d490b72bfc556856b1621216648180e310ad212e1878b8a8c131c245438608904301d403845eb80f217aa40dcabf15f1206646986fd0f811ff679b8f2714ea0d8c3fdca6d1d690d961b28af48ba311cc5438be6873317441cc86b300f2072416c44d59332296c26a47ef926224e458747d3895e2a9c22a447b88f60fa2291c145079101de03b80c4885319b446e41ef88522c0a0e5c1cb03de27b2147c52311520a3a3e7caf50daa2e8c204477b9ace360c472471b94ce1c6a36bc6d703862bca3b5c82d1066131a3adc09d05f51d4e4b18afa8d3f04ac10e80450d3e063223dc32f0e1a34ac3238d6908f621ec57a418f831e2bc23a1c4c306251cfe187893e821f193c087472993ba0bfa390c0db09de2f7a371c8fd1e5d1af6577807f0dc5064e0c98af08d730c9418e85508d13085c3cd8b4e8c872bbc64e89b309e9183657689610a7517e63b587688bc716fc21b85e315de025407d8aba8717389c1c543138e061dcc55f831483930c4c4e841c19a6a34dc52b8af10cf22bcc0e481c080c310dc2fc80e48097012c0308a608ba71e5c57a45a590522964238c80b12e6221a202c40508e114e613c82f081872dbc061821e8a6f1eac364452391a622ac147442988fa10a228cc4f30afd14064b38b3889030dbc24044d995f620a426c44e3845e1832257cab315fd11761d38ae2801308b400444198302207c40d42fd8fb60bf21b2c55308850b3e3768b4304510a864108afa849313ac42b41ed8f560c8a02cc05915962c0a0b3ca890991054640c8afa80b32b3c02c4147924e059a091c50115e901b63e98afe80b32b2c19d806d024609e455f8a2d146228d41618a2515fe01645778321012a2bec33e815100b2048c5778279157e2e3451a8a2515fe051c3ca8af482a3202c0a8406d80da) (ReplayFast.packedGroup 6 0x2b6c002837501e2017444440978126321c1978719109617a457d840d15fd024e57c87b50b221c2c57a879705e5015e5338ad0803b015c6878af1003a2bb4642832f0e32212c57c85e90f66367c1f48093003a321419787190e162bb442585e90c362bd2049cc9d076a187c2f08cb302022154690815f15ea2b743cb831100021bdc2d380970bba0014113815b00df079c4e34025865e178200ec025190e0cbc38c884b0bd22bc44d98d0f0522327400e857d00de25cc57f406f92ee141a012caf500ae2bc4687870b01f2057c012802915e6348457c806f093e189c2f08797163a1c6437f8aff15fa212c2d685b90b6a12b436e86e50126197207cc01d01f2036464e865910f503e638c884b01f217a406b80d50a1615f457d841b15fd03e602b803f160a0004006870b0e3217a457c87b3093e1e5c179857d1b3e2cbc46285ad0b7216d42d983e915fe025c07c80b30cb903e657e82bb138d025e38589ae812715f4059401d8e162bd400e87190c4e09a200ecd9f07d2015c57889c7012e024c00e8acf15f1007604a8af50e16015c3138d9f07d2271c0fb81db1096024c01f800d1a1e2bc4190890515f6007419081db08fa00fc0af805b084e089407987bd01e2125424c825d01f20ec200ecd210bc212b469a86dd0dca05c40b9801d03462bf422782c30cfa2bfc26481c70951068e24f8514812f2bcc02d8427028608940d5401d856a0072049caf51b3e0fa457c8d0f0e162bb46428797065e1c6442589c70bd207dc30d8c9d076a1784690805b044a1ecc04b832101c901be5678af880af2bd402b832f190e036464e870b00de2be42c8883281030a3c067406f80ae0cbc643879715f1015e0068d0f15e21c644258af90bd2020469085e1095a2bd410a8c9d076a26cc252806f0126015c567882d15f21b9457a8c9d109626cc252849f0f6634d469b81d703a21b7456583110b5a16e42da821b03460ad4152830b10120c9458641a395fa02cc32e8afe80af127c37286dd159e024c4d4822b0f662c7457f8afd0aba0e7c18880570b5a16e4335865d0dee0dbc3f4406f8e322be442585e91a1e020469085e115ea085464e83b51366129400a8add00de09d424f87b3074e0ccc188406f8e322b7457c884b0bd2343c0408d210bc212b457a8215193a0ed44d984a515e2005452c800d00dd02ce4118afa80df34d469b865f0dc2075c0e886e50dba2b3c1d38afb04b22bec3d980010f2e01bc56582390166068a11ccacf012a1e5c385821b157e2b14564830b07660c9423c82a508be2bf4239855d0471096657f821b093e025428a830b163a16fc1928b0d15fa02bc3308808847310243cf893d1739085638c8af9109617a404087b314a619c20e3c2510d8506d644c8897042a14c43b44015801e005456e40818e3202046cf89c707d1069e2e98afa833b09fc1408adc81ef12bc32240f3920a124414f40d39052229a059c5970b2a29fa057c8291179020638c884b15e2247c25685e915f229640068d0f0e16050c1128af503ee253c3cb861b193a2b3c0e3870b0e322bd442585e9129e186c0fb822515e229640068095047202040d384cd015e02cc0ce8194810308940fb870b15ea186c07380950b7e25d440685a9063a0c94112814303b2076c07980f701a602bc0da81bd0f460964040806515f60e3c10d83b28b5303bc02e857d110d08e63858af50c360394075819b016602bc0ca41c7990a187c6598cb1020218b431987b30622127c2cb85950b5216ac2d3859b038e2be457a87970e161ecc2cd861b03ee08940d380e5020221540f38239000a056c11342398e162be457a8aff1966040442a8cb10c661ecc18885a70f2e127c59781d90bba2e944d78473118a2f9c4018239074d071e0e380d315fe06d43d180050bba21943388aad0a561b2c0bb897c838f2bd4188822503b21c2c072877900ba016c3de83a700021d6c462882d135e071a11cc70b15f22bd457f85bf084e105c319862d0f2e08ac57d8829087622f444886bf047222641798227158a2b242ca863511ae006457e49758e162bd4112861b012a25d402e84bd15f525d626680f501e60edc57240e780b60c84073494f8e32212c578891f095a17a46878aed190e2e1c5788aed0982127c4a781db03b224144168aff12e9253e0ec8ab9074e2bec57f851510520c844ba45d3879208f44a74049856a13f2006cb23001a01245788b2915e609a442585e901b2326c1978c851572241464e8af9190e2bfc57d85910e1616942fe85d305e52ca619a899b14522bfa591c341160b1c2c56e8af50e32189c1344add96462b723bccc9d0cf60364582419983321de2591c7bd138d2c86695864695cf367c3294a7b83b629ec56e484b8f76367c1f4401f8f6e234a00ec9051095006600e801f003211ac4ce49ed85f616fc190806d15dd27ae4f68bbf13d52a5e57d84f315cd20ce57c87b505e504c657d883315e22bec5228130942f36046cb4a139426285c5874519948a146234ace3d0c2e1a52098caed15f6255c279813105422a5a529ca6314a52c6e2ae85d88af715ec3ac4b0994b62c2258cc33f13dd2c56414896e93b314244ec47598f2e1d62033c25100cd2c2e10f87ed10f90efe1df8af0960f2b2c5814b0182262242570c79713c92b6e11488650ad61d72486c7b50ae624324fec66913fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab457843b584f22e321d9caef064209da1d8c929026a26521c7c449161e2954448437b906e29a21bac109120d0d86579822f0cee21da194c13d120905961ff816507ed015602a80e885ff0a9457e42f99022260216ec5bf05490a7e21b866f0ea109de577805b0d79033611883cb1016087c2268277019a22aa148c91d15f50a0e24a830d0601095608088550c46177211fc1c9129a0c0211cc46b0032112c4f7421d8dd624ba107caf314ce099202bc05715e506de69181cf001609a46b68725190e0cbc2f48d690c3a194c1aa8737017a397c72487a90f760fa20d2ce7b0dd6158a0c9c98705fe069441241919602221a0c6c55b0ec624a42c6411595f613bc08a85cc82ef2bb4279814482671bf43da87c482532bec5b7885c8197219c35340c195f6226c26b407795f61fdc1f183f507de0a0413f8a25146a128457a8077043a030403b8af5025201dc57d83e307ea28c45128a35019504a6576879715f1030642b869b10fa1d4c576804515f22b2c3ca8b0315e206341bd81270f361f6c1d380c1005a115a065c897041e2bd454a87f715f22b243c781290ab61c8c06583c882532bfc31b8af5041e2a545648b9f0f1e1e0c12e84490caa193c34f83c90aca087c12a886310ce15ac5508b108197284c4e0407795ea01dc57c86fc80ef032c57a8a9515f61b542218af100ee2be4087cac9158a132a065caf5152a2bec518855b021e2be45648ac50196132c1e485c102ee04ca065c4a1146a28b451280cb021e2bd454a8afb0fee28c403b829f126a2bc2087caf50e2e2be457a827915f628c45128a2d146a2b245628aff0c6e210c0c8885880ef2bd40878af500ee156c2a98a35144a2bec25080cb160628c4516829f02660a4457f407787ea28d45128afb0fee21f457682810942032c57c8ac910ae011434d895f12b22bd454a83e307de28b403b8b0315ea2a54095860506f6049c3858bbc80ef01dc579810f0daa110c38a87b311a61b9c362823f02122844204410f946a289413c8a2d15fe18dc42c823881972b2c57c407780ee2b2c57c407795ea2a5457d87f7146228945168a3509422be45648ac501960fd457a827915f60f8c5128a2d146a195432b8129037606dc03b855b07922bfc31b8859021d01de57a864f15f628d45168a2514622be45648ac5032625843a9827900ee2bd432a8afb0792286a03bc857050601dc084890315fd01de57c827915fe2bd43278655152a2bec3fb863710b20e7c21c836f0d4a2bbc04a8077000a1022065c9c10322032c57a829f0e0a0a0a065c0cb050618120c8caf51136132c0c8429f95ea156c2a98b03152a236457f829195f61fdc34d885704f20a0431b890310b2042410f80af04660e9c194428395f609e43838aff10b21a220c9caf515f61fdc40b869b112a132c0c88af50caa08a42ad8a1a83232bd454a87f70b1227042ad833e82532bec0c981290321097e579855102c2298212ecaf50da218143cc84ca84b3230c58142578f2e15745ef424b930616da11cc84315f1089e0e4896113be2bb210acaa30c1107c63858713172d07b6416827915f60f244398afe83cf0b7416d81c904a21a620ebc53315fd07460da8a330891071e4d0857683571c2c30d8af483472bc452684eb0d0d067e16188b508ad065657d8961152d062e0d5828682e70944342417195e6348433c8b2082d728f43f685288253272c576410b95ea2a444bf40f983922182058c7bd05f102b62e487b703d902967858493126e1bcc3e6406f89ca1932036c9a504c1006e5588ea4802b1cbc3988a851c91003657a801b1936036438c884b0bd22be430c8d0f15e203e464386750bc234840b5849102d6006c64d80d90e32005456e8013120a006c64d80d90e322b7403682bf0036326c06c8719109618646878af115f217a407c8c87052232c4056800c80db343c578884b15f217a430c80f9190e0a440b5806d1962130424f8861014a0032036c01b1936036438c82bf15b9003600d8c9b01b21c6442585e915f22bc430c806d0e6605ac687800d01f2321c33a85e11a420a440808aef0e1601bc12b82830216180c3d18aff025206543388a5b0fc62ab40cf81e707f61a42036c16b0036326c06c8d0f0e32212c2f48af1001a2be400a861901f2321c33a85e11a420a446588cb315de02742d085df09222b741d3827502e20c3c05680b115fa01bc12f806c82e3127c430406f82022bc4125810b0f4604a40ca818b033e0d846cf869100de0fa20b5cafb0036326c06c8719109617a45778d0f15e22be430c80f9190e0a440b5882f15fd05ae4148a630a2632cc2ac87b90e1616742ed859f0bbe10ec44583c90b8e19943ae86cd02d6274c46e880315fd03e657787b910f500766ae877a8037006c64e80d90e32212c2f4801d1a1e05c4687801d0036327406c871915f2212c578891f095a17a457a87b30ce203e20b8cd210bc20ed457a8c9d109626cc2528af90f660a2c1888595102a2bfa07cc9ff0622165c2ca852b12262bfa079c82910162a6c55940f1882a120204bc321012a03ca049c1f103ee039200dcaf101262bb4643832f0e32005457a8d5d1ace29ec04b84c1012a0c8400d849f01e5006e0498c87065e1c64576809715ea212c2f48d0f1a421784256801b0dba1b9457f86710642025457c87b90e161f8c55681f103ee) (q (ReplayFast.packedGroup 6 0xad40538afb10ea21bc15540a795fa2bc42798797148a193443e846b12ce10fc1288b3905b22bbc03c80a711d10aae5788a450bb5068643a886f110a2bc427984b5148a126c51b8acf0556068433942ab90da21d402e82ab10ea21bc42b42ab95fa0ad429186c505560a6c18246c5845e0ad45cb852310c200c43da8aef1672241401f86c48e33243c38c86da85f309e417c44bb92ba12ea399c7db16b91cc636780f086530ecc19444f989020dbc27c472f960611ac513472995fa15743cb8481046605541d381ad09ee2d3a38ec71d09b91c8e35c83008e3b1e8c34088ae8e3335746b3471386661c4a004c479064a002238bc2b515fe266c1a1833512261a04334874717360c0452c880b0b7e06440eb427396c209ca38ace310d951c4e28085ce8e23263436a470f931a2f9c2358bd8878b13b41e285648e1b0e8414347018bca2bba37ac50f08711bce08881090afd07167528ea700da0ba417281c483af075c354468d8222042434645fd993a17f464d46f1935610e2373c6cb1c4e38c2310caf10cae10b2092cf1d1cf638f472286130c4204947978f310716283c50685dd0a191b9613181050f351b464228a368d9716b430f41f192c207c2361cf2f1e6228143618a0b11e91b1601e8286884b2bec21288e30ded188673d86208d871b8c26785570c560dfa1dfc3bf15e11abe3a5874716750efe32b83be8d5b043408481f08d4f3cfc30b821911063c2c71e836b16f214fe3bf85810a7d151e5418546803f219439c8735003e28044f544a3821a281a1d1c16109450e761ce83a303151a965658f6a8ceb25c44b488188c631edc3d58476814b02943784579893a11422a6cb2b099e18c4371453f9d3a29dc3a1441988f211d458642e1900a064216dc2e114e20b6c576807912ce1e5c2e742d79c4e2bec2fb84b105ae18820b3c16715f90bfe08081c084131e5c4bc41ff8932357c3bd41f18f2e2c6a0f2caad15f60a3c432880113d60794500887d0af20bfc576418588d62f9a0c0c3b3027a025a08bca2f1442193207ec05d0a7d01ee0ff820501c901be5678acb158a2b2455f8a29144201bc37e8af480df2bec45f8a29133626640f88afd1016296c3388a5d10521ecc581807b05860774037880b155a19c42b88b470eba14b443488830302215c3668117073d01be29585110d9a05fc1e4806f10ae256407e84e505e608a40c2852e80f72bec45f8a29133626640f88afd1016296c3388a5d155a1ecc581841917ce11cc57a807b0462154c45b85710a0e153450a875d013a08244928923030227b455783290db101ee514899b15ea2bec45f899903e22bf452d867114ba20a43d9807b0a56083c19085110d9e016c366809502fe03e4407806f01d22a0c0c6441993322bec41487e31732106409d8aef0a561b4c0378aed012a03e20f8cb03056a11ac0f88be70fc62e6457786d3064219d234fcae115e9147e04e851e8d232cc410f468f937226f434d434b84a20d2a344c5cd026a2a02328caed1506155c2e643af95ea2bec5228933075e08a443286510dbe1e5457c46798f36098a33acb7315d9199657f830f017213ec41e888f11c22622330caf10f2a250a007c00f0f7a04822bdc57b15d9197e08486728cb30cec1ff81bb07b9087610e81a485fb127417e465580b2124457844478aee12cc08084468c6f299c5c94635874e251c57f46278eae2a041b087548c47367c32940bd93e2186405e44678b221e4c2334171832e05c4687461f8b020b5c30cca851c8918262bb85f0809f2bbc190804e8c071d5c271860a877f2bc452683be89ef13dc57d406f95f60f24037860e865f266c19a8b40832f0cbc3238197164e00920c5c18b15e517fe57a8b610c7917ce57a89ab1086087c32786de867f29644ed8acb16da2bfc308847d17d5078e20787df04520cfc0f144f189e21bd22f7c64711ee03622f4c4b311ee15da2f0ca4d11e514fe02d853e87532bc452683a889d72bfc4b98b10875313ac1d445df949a195c27881110d1d176e57d84f312ae19322e9cd7d06b516e6394821e81b303643238197164e164a2dbcafd03bf1fdc54a89fb03bd16d664e844b190d0fb62c485a10e4a12641f6431f895a0c7a16bce6105ad0f3e73083ce817b398405e45b39cbe0f3a00ac7a9002916b63d48e4a8b571e9c00a45a98f4e392a0e7c1cf1ad9002e0e7800a848b09146b545a1848a35b22c4c245001515f630f85f28aef187c2ff45658c3e35a2197c32f0bdd135e197870c81b303642f744c1949a135a210c0dd0981089e4a4822683371c742104115822a2bb20ccc19b03310996388870f04c903463828a56817f034405f43ef92ba0fba1d8c3b115fd0dee4cb837a81cf039c5774563959e2be2211c42315f5151e3ac8aec804f0354013413f82ba04fa299c8b70a8d14c65658af8831b15ac0c6416b82d62bea0e3c1c715d914a64188a9a8a2720ac48445078e022082058cb0315b202c226bc657067e1fdc54a89c084af258457884b509e6095a269c371099113064a086510d5d0ea6578879507510fb632983ec895b036438644a5868a199a24ccd730c7a285a24acaef193a26cc18f444f95f2112e3da887a867322d457f413f827e0ce2043c4d3010d0e2e1c58afa888710dc308899488372bc457d8aed02ee12d454b822887df225c315823a87d3) (ReplayFast.packedGroup 6 0x290451c834306823c2c41482b51ed6185c117879700ba057c589802d15922bfc4058a4114722c0c15a822f00ba1ef45b6827d067e0abc0ac80510f5e17ec2fa85090d5211fc0fa402d9ae61b6c3da87ab155a0cbc489801515de006c3a38681005a0a6c22e402d9c7a243c4f8811704420a141a68431005a023421780ab085100b65b6802f005a03942df82ef16221c5c16f40cb8c7a1ed43d58aad065e244c577801b0cee1d1c34081b30376032c71e81771c4e0a4c73d873105ba2c42065c29b15c50226577868106522b8a028c82915de1a0415e807f01ca0ecc48c8b3e806b1afc0148b03066a266c57f805d06c2244a00fcacb16060ad42358be70f6a2bbc3db87ab08be18445cb8afb105200a457f86bf045e0174028839b011a2b3c562801f0cee02245658b03056a11ac5f38f6b172e117c30880510736023400f86690e6a1d1c5678ebb158a3c7452c8aff10161afc69185fd095a34ac2f781cf0932002c3928ae706aa1ed457787b70f563c2c57d88291e7e00a430b8e8f045e1e5c02e815d02be032c71e8737006a28844e481d71e621a0c7138b7913e21d241b583df14ea0d8c7598e9d0b0239ec4b080f301c604ba01aca5915fe202c577846b10520ad402e8a3713e6150c51c803515fe202c577846b046e155c23f83dd0d52163408185bf12d20a5458786811416049201ac3c9034221cc001810d09de16fc1ee8b73006a059c1cc4089836606f40e8808d10de0c84153829b060a131c3d8893f0d020224093838902de11020e8c42f086612242148241011211241c48873016625a43ba416f8a8602ca0b3c24d0d0104961268388822f3aec79f82b516720c3c7138c850e6238c473d861f0249007e5628acf14b22bfc40587b515de1edc3d5846b15f620a415a80290f2e27ac4898a21022e074457d8029105211ac3db8aff101629644f5811712261ed457787ab056a08bc3cb805d02ba057c06581d7003e08c42b88b1302ce1d5200fc52b01c605bc00f852f11e2182a0e8c1d10d7e08bc02e886f06420a9c14d80b3060a131c3d883890d020f5c01e893f036507460eb81a10ec615ac30541a194b208a448b80ae822f282424b81d101660e22065caef056a027c15387b108b9014652c8aff10161afc69185fd095a34ac2f781cf15962c0c15a846b17ce12640058725172e2b9c1aa87b515de1edc3d5845f0c223c2c57d88291e7e3dac01486171d1e08bc3cb805d03160d8401e83a11e3a244c5678ac514423aec08b809f1c7a1cdc7138b7913e2075c02886bf00ba0d8457f8913101627ac52c87b70f562bec41480cb046215c458981670c4d032e29580e302de007c29786270ad614d2028c05107a609842eb874906d60f7c53a83631d663a742c08e7b01e613a442c88e711aa032a08bcacf1d762bfc4898a21158a265c4cc8f1d101627ac41482b50c2e3a3c3cb8b3912ce0c3c71384a30e6216ac73d84c50342244c510805d10de0c8408b81e501c6232431341a19c7a2de40d041d7821a044c2778191016616fc5b9839882cf093443283fb0711027e5778321120a027c0b341a18b023a743b781a1105215c410480a3153e157c0fc86830d4e21ca0d0c52b01c61364504812e82ef175c2b781910b7e00d2059c25110f900a657d8af10f2e00a452286f280532bfc0148afb016612d432581a081672bfc0148afb15fa2bc4279822f00ba1fe40f885e515de025407d84cd086e0a6425a839f148a08bc2f2805d15de025407d82950b7e133421b802915f62bf44b0855d15e213cc3cb88e313ba02cc109848502ee1aaa0d0c59715fa258437b819586de1fac254417791a22e92014c029058a2c0a0b7c95d112e19320b6c4170e19059e01780e4825f2bfc405864d0d0a219c1e482510ad6216c0eb82da814f2124193889080530ad40148afb15e22bfc35f805d085a1884095833b159613443da8aef159e1e240538a31025e059c59c40a795f600a431082b51596134456787b515de0cec3cb8af1085a04ac25a882915fe1afc02e8a3102ce029c59c83c912ce0c3c0bb41678c2208bc1f583f507c60a1c271844107260ab2014c1a115e22bec57f8797096a29143798167032a1e2415a8afb08d62bc4522886d0f2e2bfc59986f3096a20a4279822f00ba00a44b087f903e20e7c2f28aef054a025407d85bf099a10dc565845f0c22110c58888d510c6217a014c2b515f611ac5788a4510da1e5c57f8b33096a1bcc34181a11d1e1afc69185fd095a34ac2f7805d058a3dac5cb8be708be18847858ebb1cf6185c71e8d23039e1264005872515ce0d5439b84c50e920dac3da8aef0f6e0ad42358af1148a21b43cb84f30afe060c216812b096a20a479f822f14b228dc56289970d86367c29187191672160474e8eb306c629d41ef8f1d07360e841ca8287070600fc014822102da05bc144419595962c0a0b3cafd12c2059c5818aff096a1e5c5788a450de62bf44b08ac50aba13cc2bf81830c9620a4117805d032a0b0c1598813099212a412b8a8f0fd61bdc0f882ab12c21e74243851702ed0aae1d8862d04220a5422485bf10e506565788a4510da2bfc25a87970de62bf44b0839f0aba20a4279842510ae183c0ca848503e2219c09a86a9095e2e920b3cafd116a059a0d0c1a115962c0a0d0c87510de2bec57886bf034209e402c8afd0a72))) (q (q (ReplayFast.packedGroup 6 0x2e57e8afb00160864045870b0e1212fa045c00b15fa2bec4148a59130628f415a8aff10160864004833b08d62b2c22f8be70c221db441f89f3079226d443e40898e161c245cb400b80161bf2034c0df0af5012e46985c88077017433b86bb1405002e0458afb0f2e002457e8aff159e002c01d882914b2202c30b8e3d1e163aec7478e7b1e3a017415a846b06762b2c7b58be7097e13446b986110c7a20fc3b680bb07922bbc64e8873095a16fc71385890e4e022404e85970eb60c0c141852b07ea0f8c1f58309055a2f346ae86771a46367c12281af050e34ac1ea849900d208b42f7873715ce0f440ce84c50dce38c474e8e450ede184c1b58e830efe1fec74c836314ea3c9c79b83130baa3ccc7918f1109723abc7528a3b058e012a045cb2f160502263cb82f2807714e4179400b959e3a3c57f8afd15f6002401d891f14b220a40d0800b01122bfc57e8acf007600243cb82b508d60bcc2cb8acb0a562f9c1978aff155a1e5c0048afb15fe0bcc37b80010b2232742568a59105228dc5228d0f01b216846cf8a411472162457782250d4a027471e880b0c2e247c79f8f0b1d763a3c73d8f1d00ba27a40ae89f30d76348c2c984ed0c3a194c045800305c205dc2df896912e204941c68e27026e28ec149408b9cf62bec30b8e3d0f2e002457f82f30b2232742568d0f01b2168448f86bb1a46164c276861d0b121c941aa8737098a2b2c35285971d1e3c7434182d30e92146c21a823501161d040de85c3040e2a620decaff0d06296475d8e8f015e133c71386a680172ab441f876d001602ec0de8997133223120decc9d095a1624556876d107e0f2441488730b7e2bbc71e863d15fa0ad452c880b0c2e3cfc7858ebb1cf63c7451b8bcd148a28e45208d2304d2343c33a8593039e10dc48084ed1d4e04f404e86a505060c045a98d9f0612088c1168e27149d04f63cb82f280170024005899713322312005c00915f62bf4414813d1c4e0a6c5ad8aff155a1db441f863d1ae60ad452c880b123e3cfc7858ebb1d1e39ec78e879700ba28dc5e68913148a348c13486771a1e002c0e7818b0e4e12641ed82f3013a16443528b5d10c20a0c5778c9d1b3e32141848223045a164c32983d109da16ac36d84c50dce38c474e85ad05ae1dbc286836b196604340b741a195962c0a0b7cf1d0d06133c293413d8f2e0bc4179408982de2bf457f8acf007604f415a80090f2e068413a80890b220bca0d0cafd00121e5c17882f282df2b2c581403b95f600243cb8af10c9612d45228b6f0de62b2c58182b500762c0c23582b515e229144368be680772ab441f822902de00ec52c857515de02bc4cb859b0b7e148c180416f856a1e5c46282f30fce027407c8ac682cf044c11e40ff81fe2aea0aec80b14b227cc0ac82ac825f159447b84ec8243049c090412d89222b62092c13d0d7a085a08bc70b05e50416288887082071adc34540cb84f212744b1405184222cf2004c787001100b657786810766085a004cabf001100a603184410109007e31d88c711f10026081802915fe002457d801f07fe1afc117879700ba0cec02884170dca062c1608acb15fa077c2ae802d072e032c22f405180122bec57e8a5900a1032e03180ab88e60212028caff01e6165c028408595fa258412889fb1321007e0428103066a02ac161800915fe2bec3da8aef15fa10544b0855d045e1e5c02e880b003e2ab40ee87890d5a204c0aa80a309021cc421b80e31166032c266410395962c0a065c0fb03e102ae0048aff15f6021435f802915962bf44b0855d045e1e5c02e87890d5a00b422f847317b210245dc8b9c805b0e841cd818a803f08bc014805d0d7e02140a1818b15fe002457d8afd03be04f44b0855d0f2e2b2c29483910f121ab400f82c1057e0b0c1d38b1317b208ac016847305ee0bd41c482510952055437a84f9011b10dc33d408580122bf457d878900a3296457f880b045e01743da8aad01e62bbc07186cf012a07c407d8295099a16fc096402d80ba1efc16a83ad169e1c0200fcb0314b22bf44b0855d131a1c3c5dc88b70b162e745d285d901c6213c29589d4801300a435f822f00ba2b2c58182b5003e05840288417020a0d1426e87b515de00242b1808d04fe1e6c340802d005e1334072808508ca117c0b6408d882e2c0c00481bd03720d1415a84a516721004184841908ca117a028caff0f6e1eac0288afb0f2e2794556880b147a29645f689fd11522b1425d40518052007c0b08acb16060ad435f822f00ba12fc19d83ff09a21ed45778051082e1b9426e880908f2062c018802f127e0e4c07284410d7205ec202405180522b2c00f856316060cec52c8aff10160ffc02887b515de1edc3d58afb10520ad423589ad0d7e08bc3cb805d158a1e245188a2503ae0ab44f786770cd2068450182370cb1014613c82e6806b027c571401f95f6007c10c402d96060ad422a845708ea11a449f8722803f1e247858afb10523cfc5658b03056a3dac014891f0c2e3a3c57f86bf1a4617f42568d2b0bde073c005822f00ba007c4cd886d066a0d041a18a451472290478e8d0f1016296456785931d7613b45648d9f006a032c565801f15f62c0c436899b066a2b3c5648d9f006a1afc69185fd095a34ac2f781cf0052247c5228d0f0b2613b430e800b0e4a194c1aa8aff1016) (ReplayFast.packedGroup 6 0xad42988a2d0222184426840c781862bfc576809715e21e54567807300762c5c071805d15de02dc07c8af11356031c56040f995fa2c741fa8102818f1c2c1b240c395f6086204bc0970196086457d409780762bb402e80c303b6076404b850f16fa2bec10c80f9035e04140ec8aed15f6086407c83a703b606bc2e888290e162bfc56486f110e6193c0aa80c70791041657e8acb0575031e2ad825c812f2b3c01d80c303b2076c3858aed00ba2bbc04a8aff15f628f410c882913261e6c07c81af15fa138431a85d113561fdc0e482530906038c08780c7012e1234082836f0cb5031e3ca83650be5030e52c898300761c2c576805d03e6030c57e8acf15f60864414816102062bbc284850f16fa1ed409980c712de05d44a286110091040e4148219061e0ad452c8983054a2ce457f85bf07d6202c5568873032205444dd40c383e600ec3858afb147a20a43fb80c314b2260c57f810310162ab424088591376219c42d401d8b42007457341138be20e2a088c90d126104261b18f6b07cd031e06388650f6a1bf409987c1163215b44b5410395fe2ab440588b70ae22d1c0ee80a310ce1fd205bcaf10f2a195c51f88a5020602dc343403b80762bea05bc0e314fa0b22053c33701322d7201dc03b043101ce37e88b28077017408880b70076044c08481bf0a1207445768aef0fee03e404a8aff10162b6452c88290182029c34c403b95fe04440c981cf00e62bb408880b7159e05a4405805d01f20cec56c821b04fa118452c8829167619dc35d803b0326202c2878b7d07861bd43e4866312de15a4275403b95de089404a803b03160c2c0dc840a839f2bc43ca86570346210c1b28af10cae1e540d18843149a2a543e481e2837f01640658af082d301640658af0816f02dc57f41078f92130205bc11100e62bb402e80b7022604240e9810703a22bb437e816101f20cec40587f714b220a427388910cee236c31a8227117502de6438aed00e61c6c6918111032607943218c9d15de077c37e8a9503ae06fc05b86391cf2185c71e8c8709ae1c6c6918d2b0bde168457689b3025e18742c48d730c7a1c9c31183550e6e13146cf86db121e16043a6891f1d762ab43fb8a950a963c740fa8f6b1052389c6ae8e31096617c40b4838b1d0608743758e9f09723ad41b1836906ae1dfc793811d04da260c3a283af1a1d02de57887950cae02dc0d181cf043d07e62ea831315963daa0fac80b0672261440f8a591631079637e883b0de906fe02c81bf15e1075e556880b0dfa2a544a988b112da132404580a30d5e221443581d683bf2ab440587f7056a0c3c05c81df01ae044c084850915de04940eb8b39105a1994467869883bf0cec18782b501722ab44058b97063629644c2892109b5075e4138872837f058455686fd00ba107c43781bf02a21fd2083c10902261fdc51e80c3052207cc2948107063210e41da8aee837f022c2b3822f037e0e8a0e9c839147a228a0e8c5df15e1054637e856b0ec6180a088cafd159612fa086c78f0f561d7c36440c38226197a039caff147a2bb437e833502a22a543fb8acb172e01cc16082c3103e260c061805d027e0e9c07c821881872bc43ca86570bc21bcc459868b03462a940bf892503a612a408884fb018616fc119867d0f3604320e7c553022224943954073866a2bfc0a88a950dfa28f43e9898300e60544565864906e6086403b84a480e72bc43ca86570bc20d9449986f311b22adc2e08073034616e42c7873d132a23344284151866a2bf45658b968223154c45b8a14821b28f441483c9146e294452f887910fe13ec4918927073e0434088810912b6257c2e588d30f1e14da092c2790e7d03e614087be812f054434282d309160b2a014cafb024a165c2ca852b01f200a40f985b915fd00a657f8afb1052296400583350dfa04942cb85950a562b2c07c855d00121e5c02e80f1155a14a440581550cde1a444fa812b0776073c014859701e20554405882914b21644577809d044a07dc049809716a616fc0e84029907e273c19885430051073e41483350aba2e5c0e7883f139e0cc4042854300c5074642d83c8839f25842ae847d062e0dc42648991022613bc4bd8062824b1bf4004879705e503e657f81d10b222bbc04e8afd056a2bec4148acb0b32073c00486fd155a20fc045800b0f2e0cd423584fd072a202c52c83c903be296404e85990b222bbc0058335056a2b2c27e8395073611e42358457101220a42cb85950a561bf4004805d0a720bc45ae886101f2086451b828d06120c3409285430aa20e1c21e812703ae10620efc8910b7e25a44b8832716e604940ef8a3d034d077e1c4825101661a642a18a39148216bc5b1838683af088c04f41d180121bf43cb82f2839f2bf415a800b08fa2b2c27e413d96062a8c39d400b827a2bfc57d800b0b2e296407941bd95b22db204bc591013a2bfc577822506420a542c8809d0b320ecc57783210b2a165c4b084810466192c5aa8097120a0ccc5c082bf16261ca209ec0090dfa04f20d7c3510f361efa0d0cbdb15dd06765818985089a08520bbc13b0451059e4aa85fe826f255c07c41258f2e2bc425a8a4509e62a5c0b3886504521f042ab81350b99002e55f800a81770a0420e8b4f014213dc21f85ce8017002c2ca870700121e5c179400b80162eaa045caad0ed9)) (q (ReplayFast.packedGroup 6 0x135c2c48aad0dfa18f400780891c4e185c71e891f15963dac5648ac51cf63aec7858d73047a179c1188727045e1eac6918aef092a367c00d86430c8e0f5405c84ed1d1e168439b8e310c3a088c26286cb0d2a1d2474e8e8306d63acc74c83631d5e29d425c8f110c7e3cfc1f983e106761344518816d044d02264ed8afd15e21e540398b5d15f62bc45228d0d148e16243ca8acb1ed62b2456289db001e2bf423582b5061e39ec75d8f0b15fe20a443681850112117c6b986110c7a22cc3938b1d060216fc71383c710e63a3c02e8029047a2264643822f0f6a1eac3d985fd170e065c6cf8aef003600741ea89b303ca16ac0978e9d098a1b6c3b78eb31c620dac1b1869514ea3a0c74c8eaf09723c4431f8f3f07e628c41f5816d11c9031e18f8646801f003c10c8afa818b057c5a740b9923e13b46cf86da814f343c13480d9032e1ecc0538c9c8153164c2da8024814f21ec643407796ba026c05340758b7e25b4152407195f6389c0eb400f801e1274071404b91fe22f2007c00f0676038a007c00f045a2bec0258aef15fe202c52c803b0472038a01dc9730875003e57d804b15de2bfc57887950cae068c0078a95078601644b987c9101617842dc83f115d603e44e6843a801f038c57e8af1007606142f58aff159a2614543830f15f61e5432b81a3149a012c57782b508d608e416c8251049a0df44e0800f05fa1ccc416879b08e203344e684068097038c19d803b15f6012c11c8071083a048452c83a7097a2b3c28a4071809600ec20e8225012a2bfc13c823902421e6c1d3807f00e20f1c2df8973017202a4075404b95f6012c57f819315e2195c3ca81a310862934063404b95fe2bf403a820715f6038c18782b5024a012c05c880b14b2221a03ac0e300ea00ec57e8acb056a0d1420e8095156a1cb43eb8acf056d01d60718af10cae1e5457e86fd00760c3c57f82b5068a04943fe87df0b8202e457d8829149a05e2025c82d104e2ce201dc04b00ee012c5778acf094203141878aff155a1bf40258aef121a20ec3da857302662b3c250880b12e60f0401d8aff00962bbc4b98aad0dfa2434537813313c22c5457d403b840e114c137809d0b3e25440ce8afb00ea00ea03bcafd101e2bba025caff159e128437e81eb128e012c13c85a30caa0164160833d15e1012e25086fd15fe07ac4a38239012a2ab457d87f7032601dc02581eb0dfa2bfc4a384a1047207b457d87ab0f1207cc2838a2d158a2fb45c189f903a1012e045883f047a1fd441486fd15f608f440583cd111a16fc4b8896914aa19f4025407780ee07aa025cafb0d361a6410684e51032012c2b8840283db2bfc0f584a10dfa251c11c880b012a2bec3fb81ed15fe2bec4c184a10f1207cc28385b9075201dc13141ed847a090437e8aad107e022c57d823d0fea1fdc41681ed120625c44b48a5513c2012c525895f102d090612085bf0cfa094a120cb47079a07cc4ee423d955a022c51141eb83d6038a0f6caad011620fc0f641eb959e128457e830f076a025457f82b5163a08e405c83c6818b038c18787b504f22bfc15a8b1d060a027422580f904e101d6577826f0b3a02744b9857306561ed437e885304b6104c44788c10c4a200c0f580c5046601d44c9403b95f62bc452686570f2a2bfc11e868d007613cc456423d914a104a11cc0290075012e37e804a846b255c0d341c39b3e1b6a0bcc3bf07d222940bc80f9082504e609c81c314c108c655686fd0f6a15cc099890d0b762062090c1d9024108b606580e284572c0c2bc8afd093a0cec1408ad90e21089e4058a59155a244c0ae823913de19dc1e48237107e1e8c1ee822f009a06ca111cd730c7a174a110c595053100b613a827b005906f60de8b02843b262c315854c842b240c44c889b101610ec04586750ad605a204bcf0b1ed62c0c7428e9f1d660d8c53a81591e2212e404b8eae830b2c0c15a81848203040442a899c82072bb4277810280bf017c4fb41758f6a05d2108cf0b07b616ac5bc84c514860842109c35b0c7904c65768599026108467858a8b0ade14fa104c6f706fd081e00580f883eb1ffc44a829c818f229406341e59c4e2bec71e86170b0d078e0e385f083bf054437e879511be035406f855b0ec61f0c0be86a11345075e718869483a710dc40c41d18f6e11220e7c4f715bd030e3768b43018501a6576859101ba01a20e3c3530bd1070652d832c837f16cc30c83ce835f32cc3198cb082d30f245c8822882b3127c31f41518f2a035c07083bc82231d9c0ad4107911a27cc4f48159123104162a78712820718cc0e340f98076038e5658b02818f2a543ca865706ca1f7c08340c395a6070205bc4ed1b3e1b6a04bce8f1d31019671385050bee0f3a022c08b00c2028a01dc09715e200ec022805915fa1e545768acf00e62d72022c03b012e2bc443a8885049500ee04b8af1147e1e5401d870b018603e40228b7d0a622b145648a35145a28c457d80c708a22bf2022c0f90076030c0ec81db15da025c5788b17008a038c51f87950cae22943858aef016e20a456787d700ca025415f8b1f00020d3c59c89a715fa103c30a40f995f60862063caf10cae2a5420786df0bc21f7c26585c48187025c5788a3f0f2a195c452803b0e162bfc06180c716fa1ed457d882901f22bc458b80e3078626ac56040f995fa) (ReplayFast.packedGroup 6 0x1da026caff1016296441480150a522bc424f804d0c9615744b080290dee0dfc41a88870bc6210c27c404d801e2bbc04a8061002a2bfc5658af1148a20a424f8e8f01323c7464e84ad1a1a03642d089b3190e159430e85890e4a21b40c28e7914b2185c71e8f6b0c723aec7858d5d0afa084c1aa8737098a1d241b580c103ca3a74759836314ea3c9c3c88d9f009901de522886d1052127c52c8aef044a025457f86fd00ee038c10288b916a6263449983c8809b389c7478f1d15fe202c57782250c72003c78582731c621a547418e991d5e12e478889371e460c4c2ea8f33099e175c07a804d052a16fc42d4099802a2bfc0308af1148a14a4091847d00ef29144368829093e1e5452c8aff048e01dc1e4885906de038a03bc55b01be0354577809515fe1bf4204865d06e203ec0fb807681131074131827f016101866b98c9d095a162431e872715de26cc57f80150c723aec0078f0b13b62b2c7b580991cf2389c030808915e2343c065849101b23cfc2d0849907b602941d38e8f0466367c0568653190e27fc2d580b9098a38c438a87491d3a0dac759836314ea056478884b91d5e3a6474185050be235740e340a58112018457880cb1e7e2bbc1908aff013239e45658f6b13b6025400a86391d7621846cf8d5d1d1e003c7858d73193a12b42c4863d0e4e389c68780d90b4212641ed86530b5613143a4836b15e2247c57789b315fe359c0e18e310e2a3a74759836314ea056478884b91d5e3a6474185050be2071c2598c870b2602d469185031575022657780611c4e2bfc04c8e7915963dac4ed8d73193a12b42c4863d0e4e26cc00a86391d76003c7858247015a321c24a85ef0b4212641ed86230b561314747874906d602945b78b991a4613d40978d7d01110296577800f1e1639e46b98c9d095a162431e87271c4e091c0568c87092a17bc2d0849907b6188c2d584c515fe18e4747874906d62b2c7b58ac9158a26cc0668a450a522ab437e8b990bce029456040cd9a4613d40978d7d011102961478248808b2ab4022408980b23cfc7138aff0c7a35cc64e86391e1635742f48a931c621c5474e8eb306c629d40ac8f1109723abc74c8e830a0a367c2f840619aba003c7858ebb019a3a3c57f80150c72026473c8e3d0c2e35cc64e84ad0b1218f43938e2715de025445c80611a1e03642d0849907b61cdc262874906d62bc415f82c115963dac4ed89b31ace088c0e181e51c623a7434a8eb31d060d8c74c8a751d5e12e4788863f1e5224dc79f879103f2107405282171b3e1bbc11986e9015a0e2c64381e280c302242df88290a522ab437e80e30116028c3c4857100c22ba456040e39052296452280c1101607742948aad07920e7c29688590ae22b02066cd5d13b62bfc00a80890b7e14540078f0b1d76026473c8e3d0c2e35cc64e84ad0b1218f43938e2701c6343c06c85a109320f6c39b84c50c723a3c3a4836b019a29645658f6b15922bbc4d98d670446070c0f28e311d3a1a547598e8306c63a6453a8eaf09723c4431f8f29126e3cfc3c881f9014a1bbc6cf86e9071617c40e38c87158a2bfc2ae80cb1052127437e879700520f1c10a890312d21eac44c879e81c7003c7858ebb013239e471e86171ae6327425685890c7a1c9c713801513b6091c0568c87092a17bc2d0849907b61cdc2628aff0c722bbc31181e50e9a0dac4148a59148a030443680cd15963dac04a89b31d1e022474e83271d660d8c53a80e31a4613d405c8e310d2a3a0c74c8eaf09723c4431f8f3f07fe077a071c3670df215ac47540cd9b3e003c7858ebb15fe005431c80991cf232742568d0d01b2168424c865303ca389c57789b313b62bc412380ad190e159436d8e310d2a3a0c74f8eb306c629d471e86171ae6162431e872707b61cdc262874d06d62b2c7b58e8f1d323abc25c8f111e5224dc3c881f9014a1bbc6ae86e9038e044a056caff005220d40784089901620a45568ac9158a1bf4044409b87fe1e6c333409995922b144ed86fd15de025400a8aff061e0ad45ae82a512a216fc556880b011321cc588885b021e08f444b889907921d1c05687ab0c621ad41c7407795de03bc55d805d097901d615a830f15fe01d401483c7167101ce4b989d90dfa2ab40ba401b95e21e5441489430f66246c531883f015d005600d8089123e2b2c7b589db15fa0ad473d8ebb001e3c2c57f8491019601dc5ae8f3f0e16025404c8d9f00e62bbc64d872f0f2a1e5c3c088a1026612b46b98d0f014e0034643808b1a4618f42b98e270b260fb400e80151c621f0438a84c50ece357425985f10a0a3a0c74f87fb0ede0d8c1a38a7502b23c4425c81a505c632cc65887710c4a056c0b7401b95f62b2c4ed8afd056a0c3c57f801b155a1bf452c80950132026c577872f026624344b98b1480372c74180801b0b7e00a41e3401b990e135c2c48aff155a003c0448e270c2e20a44058a591c7a247c56589db15fa11ac15a830f1cf63aec18085bf10e6064444e801b05722f9c6cf8f3f13360cd44368bcd02ba291469186830792343c05381b7015208dc2ac85a109da1c9430e865303ca1d340668d9f0ca62bf415a846b17ce0cd478e82b91e7e3dac73d8ebb00863a3c10840cd993611ec71886951d060d7200dcaff1052276c57e830f056a0c042df88731132171c58e83c700ba)))) (q (q (ReplayFast.packedGroup 6 0xb0c4c68b9c831f2bf43828195108505d65768afb097e2bf44b08af50aba0cec23e831706e20acc539889b0a16298c48140d195fa0e7c0ba836f033e03440c0c473173905e64058afd0d9e2bb44b0855d0f2e29640aa8529120610ec1b7848110861bdc29d84ff108e2404358413f82aa03c2042caed097e2bf43678a5901e5018e57684bf15fa105457a86fd15f61b3c4b0855d0b6e0cec3cb808707fe098c09f8281074e115c23980850c8a018c1e483310776287c0fd8375120505de74780c882eb2bf42ae896105661be4068841509521fac369408795f62bc4279864b148a021c10f405588fa0cd402483710d9e2bb43cb89610aba0c5c2b087eb10861b54463860517b2066c2778721013a1bdc0d68aef04660c8402a854482e311dc351416f88d60b443bb40ef95f62bc42798a9701dd05b657685570ec61a220afca970bb9040e57786fd052a01142a381030451056637589b0815b29b405640a99d1e02a20a8cb13169d053628081a6825f0ff4097400787a2001c37141478b52187a09cc5910f6a0fe2092c31d024904ce10f8aa90cd61722098caed15e21e7409840899e1602a41b58f1d1d060222097c30d1101021e57d8831084500a65768afb085a2bc4014869d093e0ad43b580870542106a096c245014902fe5658af881133a6404484df017d0496184830681eb3c7478581bf015203241b5808881830c8434084c6817338cc282871501e9022678e8ea505d618e447d8088816b2914289852b0029026678880b9016a026418a854b0181047e25989c3023d048e2a4817682432bcc514828b0a55047e6428aed09661b742bb844701be1772036c855035e01b205ac0b50a95047657686e3043a25743594113954e299c4058671079627d2087c4d702e1012e4b9804a82132bc43d28028817f0d8c3e8874d14560dac788878d1e463ce405f40f9919617c41b185050a4a0332058c0b1032d036625982ff0bd1023604680d881eb232c74183631d3228ac06640ef948a227a066cf0b0199039e53180d281c7109c495400f959e003a027c915009d02ee1a58672816323dc59040899e163a64056836301621f44788878d1456026475383151276022459b8a788007071400180ba817f026405f40d981120c52066cf11016103263a488cb06d6042205fc0bf0629030653c8088817f130c04440b19e1602c449b84c301120c54236878d016a124c78e404f809e08a205dcea51d4e098417482e5029902e61ab8f28816b29d43c240b194ea3ca2056ce9f1d6902a674e874e814f162439340a58b121c9204ccf6b0df502367b5870281133dac3b940878392276c4a58300810714ac348407d81c2108203bc707044101d609c8af280c302a457c404980922c0a02cc0d90789013e2788af0809b032405f4043814e2be2020c46715f1003e0078acb160500a628c8af0802b29644ea400f801e203c00a400f95f62bbc04a801515fe0184112852900520c8402d82950342003c2ae8961016a0104194812d17150106578864b0411003e0308aef012a00a4007849f0301003e6438829193a12b42c484950bde16843928aef0052389c4d98d0d0aca18741ed801500c208940738437001e025403e804f0642276c5ae8e7914b22bc45228059146e2b244ed8ac51c4e2bfc5658f6b0a52367c32985ab098a2bc402c8f3f0f2a34342b78e8f15fe18e475d8f0b1aba048c2be814704e601044cd89d7076e109c4ca8ae5052e2e02020c7151e3a1502014c49f00c201346cf800f15fe202c52c8617105238f400a8acb1ed614a45778225193a12b404a86391c4e01043cb855d158a010c5818aff0af22bf456289610aba032c414849d005220d419d83ff02c21e5c52c880b0a52240c21d8843113622544b884cb04560fdc0198251010a26341618ad90fca02ec0aa86f6808701d40148f3f1cf220d425e8903110e210c55e8895113622744b880430996175c03b8aff0a52210c52c8a4509e627544cc852b0dee026411040779a1e03642d080f3066a01dc36a8543146e2bfc4cd852b131a08840468ad880ef1e5c36f812b0aba1b542398d5d1d763c2c4c7838701060edc7478f1d023d0106577800f00c201347138d9f0436247c30b8e3d002a2bfc5658f6b193a12b42c48095136618e475d8f0b190e12542f785a10e4a0f5439b8041067615e40b0841d011239e456c8e8f1e3a13145f3874908c60dac6ae877b1ace194c0f28e9d1d660d8c53a8f270f22021c00a815100c2005403b40879a1e27fc0b38e310d2a3a0c74c8eaf09723c4408e89371e461bbc18986e90baa0e2c79980871e5e3cc469183d906be1ae40cc40998bc607c2020cc87001e0184026801515fe2b2c31c8f0b1e7e026468789ff015a150c6ae86171c7a367c7138c9d095a162424a85ef0b421c941ea873715de26cc68785650c3a194c5bc89f10436247c7b580951d76059c0528e311cf21a5415a8b1d054a061415e872f037e0c2c7478325066a011c0208e9d1e3a063c1e88554815b026479f800f00c201346cf891f14b220a400a8aff15963dac31c8f0b146e266c0c28e791aba029675d86171c7a389c64e84ad0b1212542f785a10e4a0f5439b8aef1366343c2b2861d0ca62de44f881e50e9a0dac0b38e310d2a3a0c74f8eb306c629d40ac8f1109723abc7478e98813300540a8801500c2) (q (ReplayFast.packedGroup 6 0x2404247407995da111430686d280cf2b2c5814063990a2bb402c84ed193a01a4167403b95fe098c005880b14b200ea011c02315ea2be457d806315fe2bb424f8acb172e2bf4367813e80c7008c4cd833515fe19a4489405585aa0312027c33b15da255c3cb8afd0aba1b3c3fc867f11621a5c5788813031e12a41ff814b04a205f2021c1e10289008e57c8acb0086013c01184bf15fa2bd457c8aff0325010e02a804f0086008c57f849f146a05d202ac04315f62be457a8023097e2bf43678aed12c2157457f833b0f2e127c13c805500ce127c57c8023067612fc57e82f915f62bd457f827915da25842ae87970f120ccc16182c1057e018c5768afd15f6258425482510066059404340678ff21a5c578818f030201e416182c1057e12a4033816480f32634016406395da13bc1ba85cd02360de2027c04315f62be457a8023097e2bf457689610aba2bfc3cb849f00f22bec24f8af9004612fc57e804315da258457a8aff0f2e1e2c2c88aef009e018a03cc697033a018e57f8084809f2bcc25f8afd067611f41d5819d062e050c0488417037a0dc45b287c701b629845788a45009d010e57d8af515f2008c57f84bf15fa1b3c57689610aba0cec3cb849f00c61ecc068850b09de173408d804280c72bec57c8af5004612fc57e86cf15da25842ae8aff06761e5c24f8af305f2018c01184bf15ea2bcc57d849f15f20cec57e82f90dfa2bb457f878900f22be401184bf15fe1e240b84079801628d40b7406384ce1a5c0d48181029604d4414807900460cec57d849f15f212fc57e82f91052018c57f407980162ab44058a590b0622341b788470fb9010e3388a670d9900b657680d501be2eba011caf515f2127c57d8acb008601e415a8b9703de2bfc4cd83410686008c03c8af91596010c15a81ef093e2e5c1a1834115fe2b3c0168af515da113a016caef018200b4579806e804720a400a8a591016012c5778681020e2bfc0258aef10162bb43cb800b044a223421d84bd109a21241e483590ca2008c075807f066d041e5798bcc809701a4025407995f22bb457a8797093e2bec57e855d12c21b3c57f8529108601e44cc852b13361bdc2998697030101e603c8af915fe2bd45768afd15f61b3c5a080f082072bb42c88aef0642027457e896104ee0ca4112805b06662e0414a82bf074e06b458981ce80f3010c57c8acb093e2bfc5768afb15fa258457a855d0f2e01540ce80d506ea046441489c5143a240a021caf915962bd424f8afb03122bd431e8c8509ae35cc0538af9159e3aec5658f3f15da1e5c24f8e2715f6367c22783d515de053c5cb846b056a266c19a83410686116c78e86810c2220a40818afb029e0ad424f8af515da113c5778af915962e5c1a183410d0220a4235845b0c220cd44cd86fd0f122bfc0d7800b02de04dc03c8aed15ea127c57c8acb029e2e5c19a86fd056a11ac22d861113361e240d7891f15fe20fc2cb8afb089e20a464e863d190a135c6b980a71c4e367c1ea8acf1d762b245628f3f0d0608a454b81c11a1e010c69185a100c2126427686530db616ac71885ad017a023c73d8715020e169c2d78cb303c23a3c2868a3d0a0a0222083c6fd056a11ac22d8611107e2e5c19a84cf15f620a478e8ebb0f2e041c0d08afb0d1e0a3c06741a19e163a3c0644107972e0ad4235845b0c2220fc19a84cf15f620a478e8ebb03463c2c74780c882070c4437f822f15e6348c57f891f001202c408388350b420c8409b805b0932040c32980db01be2a5c0478e8f0b561a0c2678d0f1cf6018426284ed0db61c540648f0b14b216120c4caf1148a021c57e886d172d021e57d8aed15e213cc3cb89610d9e14ec043416f94b208f4405888c80f32bec57684ef15f22bd437e82b5093e2b2c235845b0c222e5c19a899b0f1206bc57f859715de0d0c1a0868110522b245628acf06420bc457b805b10c209ec03c846b08b61844078829f02dd01e60cf80790d2610dc4f187c10cde1d7c14786f7052219340f38807031228e43f7852c833f2bec57684ef0f2e046459685cd0c9a18cc51c81d301d9023e4008afb0a5203c4047866f143a072c4f5414f95ea2be45768afb15fa1b3c0a78aff082a14aa0a7cafb15f22bd457e86cf15da25842ae8e790c7a321426b8d73014e389c6cf83d5159e3aec5648ac515963cfc3cb849f029e2bec57c8af515fa1b3c576878915fe05c45a080f0829f1bfc3fc867f0d2e2bcc6918d0f0086053c57f891f00c216842db84ed09323c2c11186db0b561c54262819f1e3a087474780c8833f2bf457d8335030204d43b18aad0b0603c20b8cafb15da2bd457e89610aba2be437e8ac9158a1e5c24f833503420b0c0cf80d509de2cb42e6862f02e228e44e241a1866a2bb457d8afd12c22bd42ae8af90dfa2b245628acb0f2e127c414864908e6191436a81810eca1d7c14784ef165a0684587417195fa0c8c0b8419f95fa15744b082b30302219432e83a5026a0ddc1b8418195fa0e7c4b0855d102608a40c0819e820f0cd4414886d14b2202c08341af95e6296c47641a583aa073447e4145828a1f8411441a395f628f43f981e110fa16bc3e741a19472215a0cecafd066a11f418b84d2833715ac3b18a8083330c9c0774195955a19c43d98ada83272bec53386cf15da03ca0c8cafd073e25842ae88130452) (ReplayFast.packedGroup 6 0x545768af90026166475d8afb15fe2bd417885b71e16000431c8d9f1c4e35cc64284d70c7a029c1ea802300062bcc69180b1003a16ac73c84c51d1e1d241b58333057e0b0458980cb1e7e113c577805b123e327420a8acb0d9e038c294813f15820954687800d0a1a02e200ac0f10a562d02009caf515da113c5778af300b62bfc57c8001082a2bec367879700461c2c179822f0026027c119848080272bb457d802315ea000457c86cf15fe000c3cb870b05e62bcc00487b70f5608bc2278aef082a005c57d8af30196016c20a8ac50f2e157438584270a560e7440582b1002a20a452c8a390026224a00bc0f10a562d02009c9690f3d004657d8af50d9e2bb43cb855d12c2008c38587f7022a2a5400f40038fb22be2000c001157e2be2000cafd00462be400080030262004c15a801715de02fc01481db03b21cbc4828011018100a60118afd15f2000c0098001056a2bb457a8afb15e213cc3cb870b0f66147c09b882901de17e407b816c802f008c0d58aec80272be45658b0280072bf401180030026005c0ed81d90ac62bdc05082b5136e1cba00bc01300062be4046800115da2bd43cb8f3f1cf62bf4011870b1c4e2bec64284d71ae618f43d98acf014e3aec2cd8321056a367c597861b0dfe131c3b5813707aa2b145648c9d0b2a165c13d82751aba091424c86530b56131457f86f900523c2c235806f066a005c747874906d600d457a86f9190a135c6ae82450932194c713891f006238c438a846b1e162bd437c8d73190a135c31e80a71c4e0f5412284990ca616ac2628aed159e0ad475d8f3f00461c2c57d8335135a005c747874906d6232c1b180cd14b6179c2958a2b0ece190474c815b1a1e3a0c0808609096100d6690810f00822b7408f8e310e2a03e2018c023190a2bb40068add152e1774063402995f628f453f87ed02d621f42d7808080272be45658b0280072be40008aed15ea1e5c011870b0bda2bba000cafd15ea008c576856301b60ad400081db03b22414162872f00220304577844e80032bb40008afb15ea2be45788109148a13cc25a864b15fe2bf406d82b50f2e008c385800315de0c84009809d0b2a08fc414812905422a5c10182290aae2b1456487890b9a20fc314862b0955004e5768af515f6023457c80010c423c2c2b18ebb1cf6389c64284d715e6348c05885a1014a07fc1ed802301b62b9c2d584c515fa343457880250006327402c8aef1b3e1b6c38a80a906d638c41908acb0c7a35cc08484f3096a0ad43cb8f3f0e160bcc117800903061edc5628029106a00c40098f1d023a1dfc0428f370fa20d8c0568e83096217c401a8905007a00fc6ae81b10aee1b5c12a403595f6291457684f315ea1e5c5bf80611062010a009c1490d0200fc56b400395ea113c576400181b6158c57c8afd004603ac00081db03b22bdc0508acb0c0d00065768afb15f2023457a8af315fe03ac190805b190a135c69180b10b4202947138d9f07aa247c57e80db056a158c75d8f3f1cf6008c3858d7303fe18f42278ae7193a16ac2628013006a000404e82f1047e2b2c414804504f609d40628add1aba38c438a84b30be21414747808880032be45768af515e6008c22780eb00b61e5c38582f3045e000404f803d0536062a000c08d15f22b1406d80eb00262bec5768af515e6002c41a803515961e5c011870b05e61edc1178f0b1e3a39ec64284d71a4602c42d080a51c4e367c1ea81ff15ce16ac262844f193a35cc57f8321123e2bf415a85631d763cfc59c84c7061a00c4050800300023a3c0308d0f001a38c438a8089096201b4286400385da2bcc02d8ebb15c62c4c56e803d0e2a062c0d98411085606e400183d102ed01865768af50f2e2bec2798105158100d6046821915f5004e73d8c8509ae2bcc69180b10b4202947138d9f07aa008c06d81ff15ce16ac2628af515da02342278c9d0c7a35cc57d8af915fe03ac1908afd056a158c75d8f3f0e16004c785801908d6052419a803506220274178823f105209ec56e8d5d008238c438a80d9015217c41b585051d0602b41b18b2f019a3a3c74c8a2b0116005a01ac14915e6016c15a822f01aa00fc01a40138046036c5768af915ea2bfc57e856301d6113c009822f06221a7c19082b50f2e1c2c2cd823f012214843b088c5019e16bc0b5404195ea2bb42278c9d00461c2c642806109ea03146878cb30b4e1802009caf3084e016c385818b007a027c0608013008103ae5768af515de113a06dcaf915962c0a06acaf315de016c117826b00321c7200bc2eb15f628ec341801709de0ee41db854302e60e22036ccb300da0874064409981320332068c52f161103166428aed004a13d40af8d0e81232bec51e88a8811b023424e808d15fa02445768af90a722bec57884f315ea1e5c09884b5148a28d415a82790086113c535409195da2be40468afd093a14e404880cb15e502465768af515f21e5c011870b05e61eca046c06715f102162618abf0119010648282f101222bec51e8aef010a1ed42b98973008220cc5558aa105461e842de845909b10246060824d0691021657d8829147a2bbc09c87b50ae625cc419890d08b2069a03fca5913dd008e0118b0315962be203ccb0315fa1114576855d1512258428987090f2e202c09e88b5133e0f2c2b08a150dee01e403b8841108e))) (q (q (ReplayFast.packedGroup 6 0x202c5568b990bce08f45648195091e14ac562875f12d20342001c00115f6000c4148f3f15da2be401482b515ea18f464284d71ae6029c57f879700461c2c7138af31a4602c42d081ff003a0f6c2d5801315e234343108131010e12d452280251e163aec73d886d08d607944d680150032037c41f80630012367c36d8071002100662358afb10da117c27986171c4e38f45bc89f1079202ec059864d12ce00dc0618b25016e3a3c7188071072a03d200acacb15f1004e57a8af3004600a40008afb000620a457f8af90e162bb400980150032002441a801b10162ab452c80a302aa007a00dcaf900062bec5768af515e6008c0008aff00523cfc64284d70c7a348c058801d1c4e35cc05385a103fe0f6c2d58013002a006400488350f6a3274785891f0c2e38f45bc89f11052006c75d8aad14b2240c44d88950b8e0f2434185dd0ad613d42c180b701e238c40388e7b037e3a0c05480ad06d60d8c0668a2b1d1e3a6200fc903087615c4485821f0a561b441bd401b959e2be200cc46b15e62bec41482b50f2e1c2c11e816f10e6002c2df897112d20cd427e83950712094405983110a8628e4520809d047e110446989d0802b2b2c57c401395f60864001caf915da2bec0008aff005212740018af50046004c414870b093a0cec15a846b135a066c3cb851d0f66166c57d81990035004e57d882915f22bb457d800115fe00a424e80030f662bd4011870b1016299c5cc823d111a005457a8aff15da2bec0008af90052127400183670f66008c385823d1016123c48086f914ce009c0ca81f5056a144c5cc8aad0bce1d7c4b8896907fe004c268839516ae2894059401580160482009cac30a5e044a001cafb1052000a008cd5d15fe2ab4000880b15f6185c7138af50c7a321426b8d73014e02c42d081ff07b6008c00e85ab1c7a2de44f88aed15f21e5c38580df00d220fc32285dd193a1eac3db85e9002a17c41e6888d071625a452a8e8508ee39ec00f400395f62bb40098af109e62bcc001801115f22bd40058029067611ac57f8aad0002202c15a80230e16296421684b502de1694481843b02560f241178aef0b8e16fc11b85570ad6182c33b801907d60f8c2208381049e0fd402f401995da2bd457c879715f62dfc5f0401395e6000c0088aed15f22bd4005802915fe000457d802314b220a4039890315de1c2c11e822f0b8e2bcc0058aad106a00641ff833b155a202c11b856b0c1619dc00983dd146201fa00cc3c902ba2b5405140159aba000457d8899112a225c30b8e2715ea18f464284d71ae6029c05885a103fe0f6c011801d0b5638f45bc89f115da2be43cb870b0792177432284f50bd211dc2f88e7b07163a0c00f401195da2be457a800b00022bfc5768af915f6296441484e7120619a434f83c880072bec4148afb00462bd40008af915fe00a457682b512720cec40484d1074211e41ca8003002211ac3858afb15e213cc57984170f2e296421684b5148a01cc095810901762bbc220823d07920f94117823700ea00ac3be401195e6105c19d83ff04c6058452c80191052110413f8073024e2bbc04d868114c200bc3d1817b025e097c35c80fe80072bcc5768afb15f22bfc0148023068a000441482b508d626b457a87970e1628f400a8011005a0bcc001897f02a626f42d785b1090500b63cb801515f61eac3db8009106a00b41e481a710fa240c4b2895d137e26f44f385c0800716445778afb056a1e5c38583c9034e000c43e89670b6209443f686f70466193c3cd836d125900b63cb8afb0ec225fc0858521019e2a342a784491615000e001814c8053019c57c401f815a0d8c054834702b2026200ac5571431004e57981bb14c9000e57d8827046900060008af50006021c57c40038006127c0018af515f22bb40118013002a2bfc57d80010a522be457a8acb0006008c00981db15da076448287970aba2bcc00f8aed15ea113a00fcaef003e241457682f100aa181a00fc0170b321bdc0aa8102802f008c0ed8aed15ea1e5c2ae8afb05aa005c0a887bc802f2bd4576855d15f625843cb869700461c2c1a082bf131a231c0168190802b1c2c30d8aef0642076c0ec89050f2e1ecc37f859b06662dec049401395da2bec57c8aff00022bd456280030d9e1e5c2ae896100461c2c227841515de0c8400986f90f662b3c2cd8ac9002a20b413c827b00de00442948a5b01e214ac0418671026603f451b82330e3e0a3c0cf8543074e10241cf88610fe220045248b9d059a2d5a00acaf900262bd4576844f15de1e5c011870b0f66166c37f8acf0642000c1788b8115fe2bb457d800112c22bd42ae82b315f22bbc3cb80230e161ecc2cd86f90642296c1b38671032a03f421b84ef035a03b2009caed15f62be457f8af5089e2bbc1908001082a2b14367855d12c2008c3858af300b6004c04e8015105a005c5768af90026166475d800115fe000c0118afb002a09d413d80111e1618e464284d715ea18f45798d230162007456e8e271c6216b46cf8d73014e0f542d580bd105a2584020891f1aba12cc2f880650e9a0dac28280cb1e7e113c577805b193a105456586cf0e16025c294813f01e22b04119866f1a1e027c171822f04aa04442e44017955a03c429582330cde027c11785c91592023c0cf8864802b2bb457c8af515f62bfc00084150d9e) (ReplayFast.packedGroup 6 0x2be407d800b15fa14a42888843159220a448d8ac514c6001457f800b15fa0632002c0af03f608a40028969140214bc3d6867111a62ab408684a70eba2bc421b857101ca04840f481fd0a7900560068af90031001e57f8afb10522be40068af30df2001a004cafb1132225c00a844908ee0c8c004400780162be40068af315f61ecc003401d95f2003457987b30db1002e57c8b0715f600345798aff081a2bbc40d800d15e62bec005401b8f6604ca008c81b00220074577801b15fa2bec0058af480232bcc0068af480172be43d98a630002025423582b500161bf45b98b5d15fe16fc008899b066a28a2008c011135a207441f80d2803b015c0068af480372c1c57c401984862bca00bcaff124e2a844ca401589962bea009c2c304b1003e0078b6c80232f9c007cacb15f10036000800f15f1002e5678af880132a7435a400795fa1bf45338671155a202c1b385c9047a066c013875f0eca123c56d81fb12d225c44858a0108ee172c264400595de08a40b4800500ba01aa001c8830fa9000657c8abf000e037406b8aff15da2bd457c879715f6000430b8e3d0046389c64284d70026367c6ae812d07aa1cdc267800b1e7e08642b18ebb00122b2c0088d0f001a065c7188071003a2de44f880031d1e03d2001cafb0046000c009800715da2bd457c800915962bfc2898b5100922bf409f400980462bfc001801316a2001c579800915962be2004c009056a012425b815d1559002657c8af5000e05540008afb10522bfc576879700462bf40bc852900121bdc08b400b80022bfc0018023002607640038aed15ea2be43cb870b15f6055c005840d0cc22bbc19d81850fae2bf42ae88c7131a0afc1d381630d0220a40aa81790a52017437b82d50071002e5798aed15f6008c57a800115f22bfc00180070026055c0ec81db105212d419d81850cf2002c0bc401395f22b2c581401189e6291403e400795f22afc0038e7915f6000430b8e3d00462be457a801315fe01e46cf8e27190a135c6ae812d07aa1cdc262824515da16dc7858afd0c7200445658acf1d7600542ca80b51a1e00340cb8e3100e21dec57381471d061d3426f836b06c6006200ac01515da001c57e8aff15f200040088acf1d762bec0098acb1e7e39e430b8e3d00462bd403c8d9f1c4e321426b8d5d025a0f5439b84c5048a16dc3fc8d0f001a065c71880710ef62b9c0a38e8f01110056576800715fe2be4000880b0026299c57d8829004e008c0018af500f21c2c19a819101be0652008c00300462bec57c8af50002004c57f800700f2076457e8aed0aba25842068aef14ce202c3cb87d700220054277850b004e1a5c30685cd097a02744ee811b0c660bec074866d0d8e014c1d3401595f62bfc5768af5000e0004011800315f2004c03c870b0676064406f819480232bec57f8aed15ea001c57c80010026004403c400780022bfc57d8013081a2bbc5338af915da202c00186171c7a2bd4011870b1c4e321426b80151e7e0864565882912362b247858b0308d62d440ed81d9056a367c5678d5d093e2b14122812d0092061430384b707aa3c742fc886d01421cdc5788d0f001a150c51c81971c6201c43bd8ae71c8a2de41e789f1002e39ec1cf801b0cda013426a8b6702562a740128789000e011c0108911003e06943708237161e25a406940079d7620a448d8683081a2bbc5338b39098e0d64092830d1d1e0c9406983ef000e0322012c00115fe202c5768afb15f2008c001801315962c0c5a88af5093e012400d84d5030a21b451c8ac510521e5c08b89190f5a21cc4b48050803f0aa400586cc80372bfc57d80171cf614a40008013081a2bbc5768af90006008c5658b0303b6076457a849f0c0e02840c2886d1052299c289879709021bdc03b8117123210dc1178b52802f2bec00086171c7a008c0018af9002600545658b031b3e389c64284d71aba04b41ea8737048a08644148aff093e06142fc8d0f032e1dec5738b7913e200340388e311c8a0f3c5a88049159e3aec79f8e8f0111005600a849d056a008c0018b5102ae134200acaf915962c0a009caff15da2bd457c8afb0002185c71e8e27190a135c5798d230162168405280131b3e35741ea8d670ef61cdc5738b7913e2005457e8e790b6e258431c81e51e161d3400d8af5002a2be457e808700262c0c57d8aff15da2bd400a833b0046000c57c800115fa1f5c24e896103b2076c579803b14b2058433c83ff15de002c41483f7002e12f456789030066027444d889504a22e043f2401b905229640438acf0096247c75d8c9d06d603140b380711d06137c1b18abf00332bb457e8aff15f22b3c75d8afb15ea3cfc2db8639019a28ac7478e98802b2bec0008af30046000c0098aff15f22bd4576882914b2012c577801515f2004c581802300062d4455f8048802b002c25e8abf15de2c0c0ec81db0c0e0284029809280272b2c57c40118b32013a001cafb10522bfc5768af5000616dc57c8afd082a1b3c01480230e16004c5568a5901e214a429580f3065e19bc0418a3712fa04ac2a1801080272bd457c800315fa021c57d8aff15da16dc20a86cf0052008c385833b07fe2ab452c80f10a5214ac079866f010625f4095801187760e14055838680072be455f800115f620a457f8af915ea008c3858aed00061be428987b31236)) (q (ReplayFast.packedGroup 3 0x1743d988ef05160004008880f15de025457f880b155a19c452d8afb0a522bd4002800306422d1c049807b0a56083c007897d02aa004c0a0400795f22bfc008880f15f61ecc477801114b619c43608aad05162e64295897d02fe0e7c100801900ba00045778095159220a4294826500362b14237813b0246082c0c381b5086e14bc2e5896904761f2c07d832101d9001657f8af915f6002c57e8ac5001a2bcc4148a6310162b2400280dd01c205545a2800910e618dc4b4848106de00742b88016800b002c57d8afd15fe0034579880b000a16fc073885a800b000457f8afb001a2bcc2068aef000e025400a805d01d2) (ReplayFast.packedGroup 0 0x22bcc0068af4800300040068af48003206c0038af90032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000008000008004000000000000000020084010000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000008000008004000000000000000020084010000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000008000008004000000000000000020084010000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 76, 86, 91, 101, 170, 183, 207, 231, 235, 251] 0x800088000008000008004000000000000000020084010000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

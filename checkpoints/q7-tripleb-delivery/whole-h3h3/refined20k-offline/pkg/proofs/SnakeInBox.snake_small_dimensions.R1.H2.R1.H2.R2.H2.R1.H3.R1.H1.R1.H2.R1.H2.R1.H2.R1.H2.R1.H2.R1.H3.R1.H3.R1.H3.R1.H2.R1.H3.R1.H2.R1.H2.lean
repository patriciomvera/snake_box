import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39471865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0x15224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023fc78881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19a3144684d)) (.fork (leaf 0xee1d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1aa2644a893) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xea1942a845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c71867)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3544a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12222408809)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644a889) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1f636c5d89b)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1aa34c62855)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x6704e)) (.fork (leaf 0x1822c457891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3446784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a453889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4c839) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x121892))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239c728a9)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1be35c63857)) (.fork (leaf 0x16224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec3986b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1a233c668cb)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a433849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239462865)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c69853)) (.fork (leaf 0x15623c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x7)) (.fork (leaf 0x1622bc568a9) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe618c29833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d234464889)) (.fork (leaf 0x1da1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c69897)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2e45a895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x17627c4e89b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec578ab)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61bc3584b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3646a855)) (.fork (leaf 0x10f18d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c456891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x110619268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1da344668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c54869)) (.fork (leaf 0x1c62cc51883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x12e25449883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2cc4b837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233464851)) (.fork (leaf 0x2022043c861) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422744d895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xb0d5a2b2)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a433865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0x1922a444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023e478881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa25449815) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1c22844f891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15e27c4780f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1cc33857) (leaf 0x12789e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1181f5)) (.fork (leaf 0x17a2c4568ab) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22844c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1de39c578a7)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde1b435863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7506a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16629451883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1941a825)) (.fork (leaf 0x1ee2e45b897) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a433829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1be2844f88f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235469895)) (.fork (leaf 0x19a2444688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5602c)) (.fork (leaf 0x1622bc56831) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c6388f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x10e195) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45b839) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc35867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1c22844e891) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee35c698c7)) (.fork (leaf 0x11218f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2944a835) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43b859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2c45688d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1762744d88b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ba354668c5)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14227c4e891) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3746a895)) (.fork (leaf 0x15e27c4888f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11620c05803)) (.fork (leaf 0x1161b1) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ea1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3446688d)) (.fork (leaf 0x1021c434851) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16625c49883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2dc4b837) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e234466851)) (.fork (leaf 0x18622c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x110a1f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ba2844e895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb2d5e2ba)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea394718a5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023f478881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1cc31833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23646a899)) (.fork (leaf 0x1aa2744a893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b232463889)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4c821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x15222414809)) (.fork (leaf 0x1762dc598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc39857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1762bc5582b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ea3945a8a5)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca33462845)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17e27c4b81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea35469855)) (.fork (leaf 0x19a2b44888d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x72064)) (.fork (leaf 0x1622bc48831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1de3446784f)) (.fork (leaf 0xf21d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1de1bc35867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14e29451883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c4b857)) (.fork (leaf 0x14224446889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c234467851)) (.fork (leaf 0x104a07) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023846e8d9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea39462865)) (.fork (leaf 0x14227c4b88f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b2354698c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x4e01c)) (.fork (leaf 0x1622bc56891) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1b23542c855)) (.fork (leaf 0x1822e45b8a9) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10316d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x105145) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744c821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be3646b857)) (.fork (leaf 0x10d18f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x13683c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x17e2ec5b8b3)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c638a7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba35462895)) (.fork (leaf 0x15e2444788b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c456831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x10d197) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da374688cd)) (.fork (leaf 0x1021c436869) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x1a625449883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2dc53897) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c234466851)) (.fork (leaf 0x12622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ce39471863)) (.fork (leaf 0x1ba2744d895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xb1d5c2b6)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21a433829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x13623445883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23646a899)) (.fork (leaf 0x1aa2744c895) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232462889)) (.fork (leaf 0x1da1b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2b4558a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e2744d893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1622bc568ab)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac3184b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235462895)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c456891) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63d479873)) (.fork (leaf 0x1722c454889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a899) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3346584d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x122814))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23a473869)) (.fork (leaf 0x15629c51883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xde19c17827)) (.fork (leaf 0x16e2cc53897) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1d239c728e3)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32462845)) (.fork (leaf 0xf21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17e2844f81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12589a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc53827) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f636c698cb)) (.fork (leaf 0x117195) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844e821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae34c63857)) (.fork (leaf 0x12223c46889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc59897) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2b45288d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x116a2b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3946a8c5)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c71867)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3544a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21dc39867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822f45d89d) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a23344684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123816))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x18628c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0x104151) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422744681d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11a804)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea394718c5)) (.fork (leaf 0x17a2744a81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0x19224444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3746684d)) (.fork (leaf 0xea1cc31853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13e23c4580f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1762bc5588b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1da394568a5)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21a432829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e25c4781f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea35469895)) (.fork (leaf 0x19a2744888d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6a054)) (.fork (leaf 0x1e22c457891) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a453889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b839) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1ac3382f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239c72869)) (.fork (leaf 0x10e1a1) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1a224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c234467891)) (.fork (leaf 0x102a03) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b627c4d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be36c678cb)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a433829) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39452865)) (.fork (leaf 0x14227c4d897) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c69893)) (.fork (leaf 0x19623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x87)) (.fork (leaf 0x1822c4578ad) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc31833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722dc5a839) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d236464889)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x120890))) (.fork (.fork (leaf 0x103145) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c22844e899) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c69857)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xba1540e815)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0xee19c2b837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2b45588d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1722dc5a8b3)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd618c2582b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3a473867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b23544a855)) (.fork (leaf 0x13e2444788b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b448831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ea1d439835) (leaf 0x12689c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16625449883) (leaf 0x131832))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc59837) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c234466891)) (.fork (leaf 0x2022043c841) (leaf 0x129822))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1de2c45788f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ce394718a3)) (.fork (leaf 0x17a2744d895) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb155b2b4)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c698c3)) (.fork (leaf 0x11e23445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023c460881)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1cc29833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235464859)) (.fork (leaf 0x16a2744c895) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de39c53867)) (.fork (leaf 0x14227c48821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e27c4780f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762dc59833) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22e44c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ee39c5b8a7)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x10e1c5)) (.fork (leaf 0xda1ac3182b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x79072)) (.fork (leaf 0x1622b454831) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e32c6384f)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d22a452889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d454839) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3346588d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c629451883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16228448889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc4b837) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x202384688a1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63cc6d8d3)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14227c4781f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba354698c5)) (.fork (leaf 0x15a2744688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5702e)) (.fork (leaf 0x1822c4578a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12581a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x115195) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227448821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae34c63897)) (.fork (leaf 0x11718f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xbe15c0f817)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1a233c66851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1da394668c5)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c718a7)) (.fork (leaf 0x1822844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e27c4888f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d432835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446684d)) (.fork (leaf 0x1021c428831) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d239464869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c64859)) (.fork (leaf 0x1a625c49883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x20230440841)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233448851)) (.fork (leaf 0x18624c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x2023f47d8dd)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422744a81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb355f2bc)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea39471865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0x19226444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f460881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61dc39833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23646a859)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee19c2b847)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43584d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10e1f5)) (.fork (leaf 0x1622b4558a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722844c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17e2dc578a7)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca35462845)) (.fork (leaf 0x104169) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x73066)) (.fork (leaf 0x1822c4568a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622a452889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a23346584d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1e23a473869)) (.fork (leaf 0x15629451883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc53897) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e234467891)) (.fork (leaf 0x1021f43a86d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023846e8d1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1378be))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a433849) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ca31452865)) (.fork (leaf 0x17e2844f88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x15a2444688b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4f01e)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be344678c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e334658c3)) (.fork (leaf 0x10616d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10c145) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1822844e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c4b857)) (.fork (leaf 0x11018f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xea1541a815)) (.fork (leaf 0x1722d44a835) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b62744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1f63cc5d8b3)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4e899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba35462855)) (.fork (leaf 0x19e2444788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6388f)) (.fork (leaf 0xea1942a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x111197) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec598ab) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021c436851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b859)) (.fork (leaf 0x13625c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e234466891)) (.fork (leaf 0x14622c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10ea1b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639471863)) (.fork (leaf 0x17a2844e895) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xb255d2b8)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 0 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x19623445883) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61cc29833) (leaf 0x124898))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb215c2a853)) (.fork (leaf 0x1722dc5a899) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43584d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc39857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6789f)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17a2ec568ab)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3a473867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c456831) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10218428821) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d44c839) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1de1bc3582f) (leaf 0x122894))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d239c64869)) (.fork (leaf 0x1c62ac51883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2cc53837) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x2022043c871) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1ee3cc738e3)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21e434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x6604c)) (.fork (leaf 0x1622bc54831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1de39c6786f)) (.fork (leaf 0x15229c52889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f636c6589b)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45b899) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844e821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ae34c4b857)) (.fork (leaf 0x14224447889) (leaf 0x130830))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722dc59837) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1da2f45688d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1181df)) (.fork (leaf 0x1762744d81b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1de39c678c7)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce33c63847)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee39c718c7)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa3144a855)) (.fork (leaf 0x15e27c4788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d459893) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21dc39857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b45582b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b22644b889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14227c4e89b)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xee1d439863) (leaf 0x123896))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f23646b859)) (.fork (leaf 0x16a2644a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x13224444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e29c4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394718c5)) (.fork (leaf 0x17a2844e81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb4561234)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe7e3058b14871b25ac1c64395869625241c6c96f046d0e063078b1486c30a1c1174357878a2c9c1dc83d5164a2b041ab4359822604541194357903e297c50e4353892a0d36186830b045d0d2e591894503d625221a3c307060a08ba16cc2d305b208ca19ecfad1f790ac61588e0c86730ac4705433385623822197c2b11c0d0c6e1588e0484df09bc694431784de349a189c26f1a490c461378d22861f09bc690427184e2346a17ec2711a310bee1388d1685ef09c468a42f584e2344a13ac27519fd0bce13a8cfc85db09d467d42eb84ea33e2174c27519ed0b960058cee85c70a7464b42e1853a325216fc29d19250b7614e8c90859f09dc63a427d84fa3192166c27d18c50a3e1478c5685570a3c62a4273988e0aac1398c3885970aac61a42c99626154a051cb1101450b1e1ce8104858b2c6c3868bb30e150afe347870a857b191c3248b3685772c9440d8a5f143d0ae640d8a5f10a90ade1258587120e15f215ac109162d0ace70f8e21107d0ac670080011c050abe3c5878d0f1e1e4411b88f311ee2cda150c19116350a56041807884f72c643748ba90dcd09e66368c6f0123164c0488b2284eb33cc1268cf484e3343c688815f8d362c6c0af869d164d09be68e82531a3d09b62ef8b1c81ef337c66e8cb116ca32ca078ccc701e23322005c00b19b2331c664826900160a6c14e8cd901ee321c64b8ca900160a7413b8cd901ee336c65f8cc1196232cc6528c95055e3212134cc9b16c6327207bccc9198e31f45ae8c7e80170ac407b829d19320a6c645829518f609f4635826f04da09c413a827904d2002c7dd8fb917f5002e0058c0884d309a460b427984f2308213ac275185d09c61388c3e84db09b4627426f84f6317207bc29d053609dc13e828f195a32bc64d8c9d192e321c6448c7d18fe31dc6328c5701ee09cc1378c37187230cc61380f5184903de6238c41188603dc15042b1853a0a6c13b8cc3198a32c465982ad1952325c64482af98ea31b45aa8c6e855b32cc6588c9b16c23272155c2ab1846091461242ab84de309a150c61f162d0a766468251191d0a6e13b829518f109de14d829d04ee09cc1378c491896310c61b8c391866309c0798c24853b0a3c62c429b84fa319a14ac295051e09ec62d429584fa31a2147cc510006314a13ecc5f0496318213dc26d04ee3132136c27104da30f2138c27504e230b213ac27904ea307a13cc27904f63ee47db8bf884f7002c603427984d2305213bc26d04e630ea136c27104da30aa138c27504e2307213ac27504ee3edc7da8bf684ef002c602427584d2304a139c26d04de30a2136c27104da306a138c27104e63ed47d98bf484e7002c601427184d23042137c26d183209bc1388fb11f5e2fc2138c00b17fd09be1348c0c84db09b41378fb31f622fca137c00b180109b660782699622302a005cb0d17f900260048ba70015099e0048ba5001509760048ba30015095e0048ba1001509560048b970015001e0048b7b001500160028b47000d094e0028b45000d09460028b43000d000e0028b41000d00060008b3f000509360008b3d0005092e0008b3b000509160008b39000508de5898b0f166508ce5888b0d166108c65878b13165d08be5868b11165908b60058b0b001108ae0058b09001108a60058b070011089e0058b05001108960058b030011088e0058b010011086657e800a842f2b8c00542119552002a107c9e5001507d6428800683e7213c00341f1909a001a0f5c84b000d0776424800683b7211c00341d99086001a0e5c841000d071e4038002838b200c00141c18ffe000a0dec7fd0005064e3fa800a831f1fcc005418d8fde002a0c5c6b1000d06263578006830f1ab400341858d56001a0c1c6a9000d0606353800682ff1a9400341778d46001a0bac6a1000d05ce34f800682e319c4001416f8cde000a0b6c669000505ae2e5800682d3172400341678b8e001a0b2c5c5000d058e2e1800682c31704003415b8b7a001a0aac5bb000d054e2dc8006829f15ec001414d8af2000a0a5c577000504fe2ba8002827b15cc001413b8ae2000a09cc56f000d04de2b68006826b15ac00341338ad2001a098c567000d04a62b180068223158400340ff8abe001a07dc55d000d03e6288800281eb143400140f38a16000a06dc0070a12001206bc0070a0e0012069c0070a0a0012064c0070a060012063c0070a020012061c00709fe001205ac00309fa0002059c00309f60002058c00309f20002057c00309ee0002056c00309ea0002055c4eb001102a626c8008814f0ea4004409d84ee001204ac2750009024e139800480ff09b4002407d8466000203dc231000101de117800080eb08ac004407384520022038c177000901be0b9800480d705c4002406982de0012033c16d000901960b3800480c705940024061827e000202fc13b0001017609b800080b702cc002404d80ea0002023c073000101160388000806f01a4002403580ca0012019c063000900c60308004805f00d4000402d80660002015c031000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xea426b81610c12177458e44d79632105458e4109804e00ec2758029007a00fc00182450212135c58a8b191656079c08184f3163626cc27c84e5099e2c6459581e71366040c0c284f3030605cc0e08b1c89f32c5458b83a3163a1aec42c84150bba13e2281cb1d0d6e1ee227ecb29078a118423d44f7929a2c8a278c83d153a107219bc3b5066d133e27b8b2883832c9c58c8b2b03ce11e43ed86bb09ea2c8c26785a9046207044098a9f09e1133e59583010f0e1dfc3a584cf09a113e64d0813f037a08c227bc3c508c611ea26bcb15165626cc58c81e7163a1f0c26b41c5962a21642e9888b0c1218dc1d441bd837a071444444d790b210542ee84d689e31264592441f883e2cd226cca5117be29520c1c1831631130633d867289332ca421b8b99087511ee21b8b2888573da412b8f6a83cb26cc2784109806600f401d8031007e009c0148023004a09140f28b1b02122c6458a800308562c5458d810913b226cc278442b9656079c4d98b2b162a276458e85d109ea2c8c18484cd08ad0796012803b162a2c6458d81e5004600c40198109007e26cc215446f8772127a22bc4f51646136c59543098612115642c89a087fb3b141b88ec687573ce479d8a6f14e208da0f2c7c31639042658b8215021d040e3e18b1c80670eac0138031004a008c01d803f014200cc0818b19007a00a412281e50066009401180310206042401d8b1d01422c5404f89cf08a9079623781e716522cac1fe845703c911be1ea8b1c88af1f9c3f482b4886b0c0424c44338602126a084cb1716b204221eacb1513662c643e186b709e613621d5c03b163200fc21a41e788662ca20f2cb270d320eaa050c0a10b622c5a0efce991d5d066e77f82551e01059e7c584c080672ca42758b2b09c2008c0148103163613ac5958b19007a00ec0188033007e009c0128003048a10cc27c8503163a2c645958433162a26cc3e1834f02c221644458167075213cc3da8b19165610cc3e184f30d7605cc0c288591116273c27a8b230ba216c423c819b0202115c23d88a308de040458c87c30b622cac58d81df03ce07940cb846309ee13f41ea84fa88df1dfc3c38301099e1d2c27f84fc83372c6c0cd83d716da11bc0e08231027e2682281cb1513662c6458b8109014208745ac8b1d0f86177442c860911160584469823709e605cc0b387b70f0d13fe1e2849489f72e4424e44138772125a0b3c88b11a6059c20941c1964e20e40e083d889eb2c643e18479081620642c6858509e913e621a8b1889ef06140b983d889eb08c411b86bb09e513c62e9885917d62682275caf1163911d623a8f94898311d47c9434589822c8a081c103068a2cac2708b2889c7297452d8b36868b040c5798b1c866f12ac24f410380762c5427185b102060cdc1a2445f893e2dd424a43d994a62c9a0f8c1f103ea221a1a7cb150f86174430441cb8396076444343458fce13c219bc4e313a60cdc594424f849e13d219bc345069e13e45958337078a12545ba849e866f000c01e845f066e0d1427c8b2b007e00a401d8b151366009c58c843308f213ec275834f09ee08dc27181030b620f6427e8b1c87b32c9c001803d08be0cdc1a284f9165600fc011802900762c544d98027163210cc23c84fb09d60d3c27b823709c6040c019819b07b213fc58e45018f1a1e1a27ecb2716321f0c3f28173030a115c23d84fd14a622b4451888a89ff057c59385b116321f0c0c284fd14a611ec3ed845689fb2cac1ea849516ea127a27bcb2b0b1a2c8c25884f7093d13ee40d881d10322c9459184ab064513e65788b1c89ef0c8c1dc84f5904a2c92279cb190dca06043714185830a2c620c1c18703061b820b9c173163113c64ec854708ad13962728b1489df17342be41858312061437044eb963200ec01f84151639139e340823689cb26cc2298b1c89c72d6c58b44db896206b424d44d98bba216426bc609111605841d444d38e8219ca268c4b10935131e59584cb082111b656d846c89830c945c08326884b059421244b98d6e1f4c389870a896b1c4c38b8b36894b3ce42048f3a890b3dfc25c8f8088ff233c5d988cc88f72264454888a88f322245f0888688ef25f459b44759f1e09747c84435886a2c5222bc457162d05ce0b981750dc1115658b854708a911b634c877c88cf1a5c593445f80762c540488b19007e105458e445991ae2a0c44544578c522efc3154455962e1f7c2e88628885710ac58a4453962a1f0c2e8860688a3175c3034435963a1f0c202419b83362c6a219ca8915222c941dc843882cf059c0c18236885f1c0c5e68704885b235446b8b3687572c9c56a8a9d0efa1d3c3a683ab046220e4526442b8c0e2efc3024427907e2c9a1f4cb190dc62f3437043e787ce2e041f443fd95220ff45cd843888232cac0d68410884b07ac11b441d918e2f844624415962a1f0c20243fd95122a441fe8b2488272c64370888b030e0ea21cac39516451046256849c881f1b4436d82c4829305243438b24881b1264595440b90ae101e4088888880b2c544d985dd0c0d0ff61d9843c850b0a14140822e87f308dc1d4883111990fc658d815d08c60a821b0c28906c10fb60ae83fa87b70dbc1b5823287b32a7454f83d7832a2c6a1d7c7a507510eb64648bdf11990eae4fc89fb04610ea646c88d3046d0e9629288d91119) (ReplayFast.packedGroup 6 0x1e206fc0df162903a60748b1481c3038458a40e381c62c52073c0e7162917ee1228038832f065c58d427f800a09fa1f5c3eb16490f961f28b248803100459343ff87fe2c9a23ec25708f901b6001806c887f10fc594443988722ca221ec43d165110ee21d8b288bf30934339444188822ca22fbca1f164917d65108b248be71b9c58c45f18dc22c622efc6e91631173e3718b188b9b288c59245cb94322c92083c107162d04160828b16892f125c59545c98c5e2c5a2e3c24b0af916e63198b168a5718a458b44ed8c622c5a176c7b916390b7e3168b1680130024276428f8a562c62134c2ed04d2339c6748cdf19ba03dc16f826919ce03dc66e8cdf19d218fc6648ccd196e0a3c64d826d19390b7e58a811b162e331c6668cb7051e326c2f58c9c84d316e416f8cc9198e09a416f8cc70b9216e42e3828f1972327c16e856f04f20b341558595059630c45a58c328b930b7c66385b9162a32cc65b85c7051d09a66588cb704d20a3a2e3cc9b017a327201fcec5007e3b1a2e2c28b051a08ba2e1cb1b02f2055c15045c1962e085402881048b7f357c38c8d608b7b273c42c88cc877b0ef4117410b82162c5a28ac24510b6151428a42bf96361c4415f45958b2a311216fc2df19a107060e08f848b7707047c145b985be334a13cc27918e115be2b78c808b6b1c1458d42db9cea0b6c73b45b19b561e4c6d645a59d8a25c4763459f91222a2458c459d9bce08746f2459b9b7236ac5bc8dac8b3339d446d8e768b2f261c59b454b962a03845af80de88cb2a7c2328b2688070994201405980b2152c58b455f88c610da22fc3a90abe08da0ccc199163510de21f8b89086d0dfe5928249096e0f8a172cb1501d22d2407242e1964a092425583e2859f147c444421d963a0b3c10e87e116350b3e3f28b16855b16bc314429d88be2caa14dcb1b0d32115a13bc37f12e22c8a13acb250772112c1f14271848a14520a4c149163109be1ad8eb2821f1a443c6878081e3241c481823081db2c5c15a8b5b021d02fe1b683691669002e2cb859904de09c413e8d0d04ea0b84167800b04ee0a6c14e8cef19ba33c464d82ad01da327464d8cdf19ba31b463780bf0be22c52076cc75191203c464e8c9b19be337463e8c7f01da184c58b40f1992e321464a8cab197e03c466a42cf859e329417280f719750b8617280f705c232fc66b800b19e116662bb8d368b2f34e46a442f38aee34d213ec2f30b2e0b7c66b827d05c233022cbcced05be33446638cc919d6337c5b38cdc85bf09f465e8cbb055a0a3e1398ca084fb09cc1678ca684e70b7c2cb859904fa0a3c2ca82728b3309e463945978ade320a2cac595162e31042a58c428b2b310402c8c42800f37cc0038df48b2738b40028e2e8b1338ec4328e3c8af715ec58b8ef507463bca2bdcef313b23bd2259cb1909662c947aa8a8d1ead12ce7aa844d1ead07060e08f8109663dfa0e0cb2503823e042578f7e8383070459545799f3a099c7cf42e39f4a00247d342e1859e32ac171856f0536321a167c2e10af209e416745798ade321213ccc6d04f22c540478c6e8aef2c646958b1d0d7e34b2159ce2105662c9c1358e1e8aeb022c0438b23135a2c522b9c6990fb21e122b8c04b07ad081e6d582071b5915be63e80a118fd15b666e8cdf0cb6195411b419596460bfc11e83288323146c30340659636064403281948ad7149c4d984788ad308dc2b3c251046515964d9852710ba22222b1c25f051608d22b0c5210dd5157e40c88908abb1e3c3c683a888373ce420d8f3a8ab7173c28d851482eb2c6c3838175027208da2abcb25143e2f7451045538a9e1e9c216455192862c8a0bacb1b08ae05d4383454f8f521eb41d4454d85f20bbc119454996361f9c34984568a873b1476383fd131e2c8a257c4af0a7312cc592449b89362caa29ac6e5163114c635f8b1c89672acc2598b2a8a5f2c5c316850f0a5b18e411b4529888e113c59a45198c1a2c5202cc54d00b22c6a289c3d307a208ba288cb2312922f744a5450f962e18b40aa86288a1b2514591450b94362c9227ac6570cb22cda272ca6114ba296c52f82370ca2194c59b44e19e72298c79d438d871a0d7c26bc98b132208da242cbc11341075e0e98b5103ad11362268b2888af1c0c58d43d5965210fc5c58438869f270c4e68b368613161430341038e5e1cd459b403382062cac01984e11651071642e82308207040c01941c19efe3e042428ab5164506163cd8795166d04261d482371016223a081caf3163900fe4c0897b046d00f65b5819680771e7c59b4033963200f401d8031007e009c0148023004a00cc084810d09ae2cac0f384e502060f5458e41038052009c26b8b2b1636133c0128029004e00ec01f803d004600c40198109021a135c001824516322cac0f38b15020613940e2817313660614279818303822c6459581e7162a13944d989cf09ea0d3c5918bbf06122c7426684568383070458e41c5962a26cc0e245098752222a283cd651af107de6d581f71b590d3e1a78b1c89eb13d458e44d7804a008c0848031006604344e784d68a0b168c3c144f9976218ca26bc025004600c40198109021a00ec58a81e4821b043458b4109963200f401d8b15007e009c01484eb1656079c081810909ae13cc35b8b1c89af2c6459581e7162a040c4d988591116))) (q (q (ReplayFast.packedGroup 6 0x133414e466387521e6c331472d9656133426d4725955e2cac25781ad09351c7e58d8a9d05351c6628e82708e1b1b0c36082308e171b4458d87098d8a10e2383cb1509ca1b84290860889b3136459346df8dbe1b742ab4175918a23240ec81748e0b133c58d47038d7a1aec11846ff8a3e09c237dc1590c051be6591858715821bca37bcb251582208431146f58d761302379cb231042191a378c5e9162a26b42c686370f860e7a280c6910a011bbe11b83a91066233a376cb250b9a17d440d8683046d1bae4f889f304611ba640986248dcf2c643df853105d91b962d1878f0dc71e1c5e587828da720442be41a393e21b4a0cec19d03460f6a370ca5f14c208da048c09116290f5e5ab8326807b2c6c01e83d68da720542be46d188722dc422043bd87760ef2364c23d0c190cde19b8b2a8d8f2cac25881b10935136e26d8b2a8d7f2cac25681af092d1ad6120860c8d670f3c1e6822e8d63023419046af808205ec2fd46ad872226ec59146ab97562c5414789b513520384354c08d1645198e2168795075119267678ed107fa3ae474e8ea68c8f2c8c4d4850c8c7b3c6c796432f9e1e3bac197463b9d923b62319cea31d7518c67518eb48c5f39ec7484007800e39922dbce4f1cc916267278e6a86370c6c2c4459d9b6237122cacdb11b95164e1878d9a8af3361c6cd45779b0e368217cc2f91af115be69f8d56850b0a146a845699a7e354217bc2f70c923ada17bc2f70c8e3a9217bc2cd0c7a3a4a166c2b30b3a39f2159c0070b26399a003c2b3059a0bdc0038e1685670acc72842cd8ad20b3431d8ddc8ad3134c3198dc689a712cc3188db289670c3c3178d9c861f0c3c2ca8d88861f0be42bc8d7a85f30ba42bb8d6685d30a141878d52852b092c009834705290a1617a82e91a8100e6007800d048a014c142803885df0be447088eb05de15a2215c6c113e6093434a867d09a50e9e57085b685e72bdc33140a5874e0292139c27305e50aae1398ccd055615bc67242f584e60bd42598cce838310ac0e0464d8c9a0702353cf371e8d1a9679a8f468d473cdc7a246a19e6a3d1234fcf151e4d1a7678a8f248d373b8c19c46879d863b5233acec11da919ce7618ed28ce33b04769466f9d323ac2336ce711d0d19ae7398e868cd339cc74446678626396a158cdd1056119966e982b08cbf36a46de465d9b4e36f218bcda91b7d0bf66c08d928017002c6b842f3999a0bd2139c2f304e6328a179cc9f19710b8e7cb82e285973e5c7cd426984d2356a005c2690016357213ec2cb1a8509a632e82f3062e0bf4134827d1a1519761658d468c9f0b2c6a242e39f320b8a23acf8d08e907067bd81c08b773ddc2dd442b9ea610aa326cf5108550f2e7a783ca8af73d341e543399de20ce2199ceef0665066e776819b0af63be20cdc19b1e09192675086479d1e18f673c859d9cc6164e1598e4c8627387418943119c360c4217dce1905f5162670a82f68567001c2c485931c260acc71145938b2638c22c4c5891c7d0ac66f182b085d7378417542dd9bbe0b7218dcddb0599001e31d831b000e37642ce8de8800f001c6fb463b9b8618ce6d786319b3218be6c285959aee15e66b185779a9e0c3e1748d3c85eb338c15542e98ade15dc18782f51a0a338417445778aee34ba2b7cccb0967327c65a4279986609e219ecc3104f10b8e19e82e30af23e8a171c2e31f550cf619e84b30af23e82259c2e31f5110ae2158f6709663d72215c42b1ee10f2e1e58f6509663d6a1e5c42b1edd0ce619c857b1df90ce60cd8f0886670ccc2bd8efa8667066c783432f865e15ec77b432f83363c0a189c313065e0acc715432f8b2638e2189c5891c8d0c461888313056638a2189c5931c6d0c462c48e4485f70bec18882b31c4d0c462c98e3485f7162472142f785ee0bec1598e2485f7164c71942f78b123902158c2b105ee16746f842f7800e37fa175c33905d616746f742eb800e37f216ec33305ba16746f642dd800e37ea166c32f059a16746f542cd800e37e2165c2cb062609a468482fa859715dc69942ab85560c4417b82eb1a0d0aae2bb8d3084f30b742b78279059a0aac1658594877f0f2c59383bf13ea2c922cbcf5f08ca3d821d1c9d907462c5a1a9cb2b09920d4a0a0c24d02f2055c0a045819d8a3b1c2a185968afb000443088391011158e12585810af901e6125808100f1100e59384c90805158600085628ab72c6438a85608133092c05c809900f111be59584ab08dd13d6122855a8983093426044e594b6297427a84e4846b000411f83b704690c2658a85d5061113be12584ee843f087410f42b9800a0ae221bc43716510ade2f68743056d182658a8609176e0e021f3c3e7164912e625c8b1a816f094405b462d8e0e2c6a24ec49d1655125624a8b2a893f127c59543fb87f62c9a315c709163518a63858b1a8c4f1bac58c432186422c8a312c0011011095e12b8aaa8c4728745924621949e2c9a30fca57164d097612e8ae88c3b001442a461b949a2c9a274ca55164d099e13384e881cb039458a46078c0e2c52302c6051629184e3048b148c1f251c59140a38142028a306c001046916ce0508b130b65182e4a48b2287c70f8c5924603849a050218fc31f16450c8e1918b22864b0c94591432986522c8a1d8c25507610c9e1938b228bff094c35945fd8496) (ReplayFast.packedGroup 6 0x41a37dc1790df524ae4da89a9064924a6591832916a60c8a15ac0570569249e3ed877c9237246c5924925813e0d8a048c7c10b22181a047c08f0121247642680030465246e3118bc30b99245e0018377046524560ac83fa922705140e84911800608da486c83b0c4923fe0878236825b2c54096820901bd13c64e384f083332c6c0cb8b4d033123ee42e86e891f308340e848f780d20d6247ac9b513520c8220acb150a4e10522f5c3250652021411e822e817b02f42f58b168b5739fc2cc41f3912204cc0f9823687af178c2d5419585fe08f41eb81948a5b18dc29644ed962e0b7c5dc84ec80d3074403481d491e7045c08c8b3488272cac255841286ff2c94225837e8d8f2cac47983d30d8e144a479cb2b0962127424f81af068d1b1e1a386c687230e442428858913703dc17a884b198d21162f286bd0a821bfa18fcb23108a0c7a440cb23011a226c25b8845971e0c82406cb2306021fce25883208fe3094c11b47b79646211430747ad95e22c7219ec7ad067a20323d6cb25067a3ccc35388810f591ab619e86ad0fe23a1474b8e7f0f6d1a6e19e87f28c9f0cf43d645978d5a1a6a197c7f10d5a0cba0cdc6ad0335134e2cb864e86371fbc18d42fb8fde0bea13cc59704f2134c6e543118fde0c42333c7ef0ccd09f62cb827c84d3165c13442b38b2e1fbc13c82b2800f09e42cb87ef000d164e2cb82790b2512ce2cb827909650bde13c87ef0b2e0bda166c2790b2e1fbc1668e90850b09e42cb828491d309e42cb84d31b890be62cb827905f10ba62cb827905d10bd62cb827905e903de2cb827901ed0c3e2cb8279061e368217ec00b05f9193619e864c83830cf40e043cb867a0f2a2bdc33d0af51a7e3f8869e8d3b1fc434e43338d5a0cca19cc6ad1dca0ce2473c7f11e2123963f88f12904717542ec8230849f208c1278b22917b0ecc593455b9632156c29087151179109e59382370dc220cc1ec426b84d6109a471c46302b20a82463cb190c4e22f65e1853485df39d41778e76915b2ca4235817b08f522a62a38a9d11890de66d582051b590dce1b983791669226e591808d096e0c7a44accdf0c7e3372282cb231d3e0ff428248819e823d0c2708f2b1e5d21ce3e685ce90df3ce44268f3a85af09e42cb82e90a0e0be42df8d4c85ab0b5416b8b3481c72c540718b5101cd21b6299851704e121ae16d8e691c92394a397cd5f0e5e2c62433c77f17a61df242ac7db0e8e09ca429ca6308322c9a005c5971a72214c00547f196523c2c1df8f0c8b2f34040a48d02867b165c594427984f20a3c19e47ef8fde2c8c3f846ad9dd23b9c35689bf1629214e13e826890a3178c2d485c6909f2c9c132846107f5012602480330bf50cde59584c9066d213653e8a7b046d200e1c2838f16691ce6401873904651d363a68b249097337c08d8cdc83b7076c27447f780a22c5c4e741f5964a206c44881f50b95179e2f185e704611fae59187ea81ab26a43fb40cd81aa0334190484995ae2b7c24f4847936a268207ac0f501e614aa3d1c5a30f4521165db84f683bb07cc0ee860e8a5f2c5c11b853b0a5d210e58b86370b461722277c5a909dd21065458830907f2c64544868507d120c62268b24905b0904414482b91160774444482984c21832217c42f1635190e41c823083b7076c30d46418c86190459b482796361c4434682c48fd30ea43f447b79d2a3ab475e87b6904b0ea411b881b1121207656a87428fcb1f944484817888a2cd240ac711046d203679986a70f5a3d047a184a51e523cba0d4cd5f03523582405cdab0f3a36b2404c5bf1a9a15a2282cea71d723b2a155c3a90aba1412139c5a90ef903de13980f70555201e7298e68900b357c3958d6081cb3ce453e8f3a8063039401880e090072c8c044836f06890df6762837d1d8d200658c867f0e56177a3ffcf1d1e5d1e863d082368fdb2c6c14d86990fd91ff66c18d8a830f2c6c3468785030e18a23fdcdab0f4236b226bcec509ae3b1a305c16b02c6182a0bbc78302ee1df23fcc4f702ca14323fbc82302651fd629d88c88fe72c9c79584a50d423cc47a087ac8fe3383c1278e108d5b3b9c3568ee88fdf383c4118e108fdb044431447b78d0e192434d8edf0d3a0ccc3db47d58f161f523f5c819112207cc27b47e9846e117c40c87e5975a223a3f1c547162d1d0e3c68742825f337c66e812b825604bc11947e18bf208c23ebc53116311f563c88b368f973af476747c788c211023dcc3a9046e20c446741318b9e04c42ef43a595120e923dbc6a11e261eb43d9cf210f5f3cc47a0427784ee08ca3d6c64d0af611d42dd82cb02ce0b8a3d5c78f046d1ea66c58d9e8f4f1ccc2f846d18da22ca23d2c88b17b222323d1c78f0f051e7e28f82308f331e3c2d387828f2700041184779962a148c44586ed026e2ed428c47778a4a222c09c85348ee31a343c687848317062c0bf87848ed72084099c889026622423b4c4b1092d1d9e5918821158214323b2c527151222222d5c5ab0b8d14e658a89b90a4e2c542c887cd0c0d116e22d8445088112ee25d85388ec72c8c2c786f28ddb04dc099861283c72c9437086ec83c307840f182a08ec31efc281475f88ca10ea3aec8170af91d5e09a85f08e9f08c438682708e9b1a0c53e85ca8e871a443c247399646091c1b583288e6f207c2e547319656)) (q (ReplayFast.packedGroup 6 0x10ea1fdc231129a18920a0c14502810bd651b82f507f528de64d80bd193910ce266843294631c8c7364551964626e42c88550945f12ac1dc841316ee127a511c4cd060212c42068b9f09b528861dc869c943f1d2c58e460f964615445f3860e85eb0bd407b88951991245659189a909ed0bc659386b304ca2452090c12105e20ec250ecb23049222023f8c37713161fc23cac2dd1b6a37222a6ce750a9a39da1aec7950bfd0bae1ae8b8f06bd0b763f782dc85631fbc18b8da5056236e43338dcd0cda0bac0ef87230ce239b44d58e830d423a5c4ef864e86371fbc18d4a1b8fde0baa332c7ef0cc928663f782b085671fbc15940078fde001a166c7ef05990c9e591823307b6090c19347f18fe208ca1dec3bd0896110a353cf29164e0c4c798833d0d4e3c743278f1909c23d020bac9cf02e907b61a6840c83d307b40f482a0941f21044158527163107964e781e4941b2c544dc85270c0d01e60d8830d013601e23fec5a51d651e966dc859b0b621ff2233c4c908cd117e1d4845f0a4a1e92429c41710a608ca1dfc3bf16510f9658d853d07c92826420844b0aad24be4978bed13f11cce6af87331ac123ae73a88eb1ced281678b8f1c930b1adc58c491d90a624722efc131130a177a133c4a904cd24be497892d0b9527ee4318545118927e6497892d0a15186e593861b17da18824fbc9a910b212123b0c73b163a1f645e0876088133ce479d8a710811189e3138bad0bbd27d60a483e293db26a44f5496b8f761f1459b47158a7a1c543164395872a2c8a49bc005046d247620b891c8e6f052439b4395926e0e523dbcb2312d61eda4f5c9c708a90b9658a811305c9195e34b85f887db2c9c23883ec8ca3194432b83aa8fdf375c1068dd484d31fbc13489e91aa909a61348d6c93d3357c6b08d4d16e6352a181ce8d1d160c0c4848b2288133ce42048f3a93cf176438c49e5964a1a1441087cf8b962fb428547098e122c72325c135046d1916322864b046d074e3e7847a80eb074403a81d28d572234355889093c7150411847c7935226d4495809d06410fb659384cb07d91da659583470ed1188e1e287c6852b244414a45e5964a188c5ed85f48bc317842f2823093c316142e349df9d563d0475e8f311d9e18ac49d49dd95ba132430d49db902203c431249d9833625d67658ecd0b4a3acc318494f963214844a7447792ea11da4ebcb190e221a042ef496d8606241459147b7903e1eda4a7c111118d069e4098764833f067c0d383da91cb36ac1008dac8d3f2c8c1938b5706511a7659584ad12ad197e55c825c862f197c18b8dab1b5a368c5bc8d9682c3184c0b08606883b1b941d683a90cc61a443c28a3f14721072136c26d1649165e2cb869e86730ce434f42fb86721a7216ec2dd05f51fbe1348d6e8d3f239434f431391ca3c8a188c3110fde0c4c72e48e386223962391c3111cad0cce77083328e430ff459184d70e461c842c047cf88ca2ca2106cb19041a1f3c58a482f905e25b245ecb15022a244407346b58b8a08bc1de86b48d6326e44a744b7964612dc358482d96522a9454e88bd08811d760bc88e2876f0edc416470b93e21d72382c6b70a621c1237dc70b16511b4e48186d28d5f0a243574295801a0a521e3c28b078d0c161e6830487af243c1eb454d91c2153447587f08a2b147c28a4409884610221ddc3bb05fe09042b043c987921bea2bfc73f0afe16842e349d38e8219e435d85f88347240c0d144af92aa12bc556849a8e5f1cbc6b0456f89a615ba4e8cb2b0a26125a4a7c591129d272640b8438938b148c44749c18a2618324a7c8211582253a4dec83d164d26ee1e28b26936f21944d489a093632ca41b08829889610e21e3c3c7105118ae76f8332889b151c22b405580aa17ea1f2c7150c5509b61f283eb029211342e740bd817a09b458a49af90421d92085cb1702162d3408649ab8b2e1a724d3c4e1164d0b9658a808705c9268e43088631311239e765819b91ce3b6c0cd499f94ea3cea4c7cd5f020635824c6cd5f0356358228ccb15073e2ea428c48158e2a20524c4c7470e8a08c24c2c189046d260600f801d19be3374097811d162a225458b4971894a0eac593496f9cea236c73b496d8dd6203c3124969825208da31dce75171a39da197c63b065d259658b839d00ae04324b1c90906022c8a4b0c3011645071642f81c492af2cac24b8b93093923264e785471191255657a8b1c91372c5c4e7852a8cab046c32a8b1490e7175c2c1873f12951ece6cb85b11b3e36d2200cb190a4e21ca1ffcb2708c60ffc5c3893487f72c54659889a870f15ec47287b285ab0b541c3409387f6024c20045b596361a3c54e85b517a218aa4a9cb1b0e221a34314494d9216243c118494b921e16b42e34305860a08f41408828902f112440b459b9b76166c6cb8d9e8d6b097c17f86b492932c543e6841e8d73151435c89478a3609c24a2c80b0ff608da28ac6b90a29107e58a89b30a4e184a01bcf391e76106c20f4035806a00dc06f45fd813617f2488c0b9017608ba204c40908422c9c1198a6f1221250e7678f411dbe3cc4199893b91ca3c82354c9a90d5224aa1ccc24304650e1e223852911e60e1c1cc83b092732df419249378b1a08da49acb2708c6100220bc41714c62c9a499c5ef0bda08c2123cb23048e24a2498c10516be) (ReplayFast.packedGroup 6 0xfbc24a4b39973a125a599c0f70ad12cc67368b2f9d0629620eac4b1011a07524ecc63313b12cb67658f3103360c4a590c9c713ed2b765938adb107a186a1bdcd831b1615dc1bd4a95956e2af41a74a559d7e3b3a2eac58913f2166218dcd83096616740b6831a840f175454a41fd9b5636b410381fc93b73ce448e8f3a85e3004c00782f08b7316e458b42958026005414a482f90ba02d44ed4665816202cc41743118cca0c4250cca190621199e332866688eb286433342cb88ea0b2a337ca550cdd2b2652a8eac94b32954755426984d2296250dcdcf1435295e6b58a5689ab135456e8b2685ab113c16a4ac595922caa21ac43516552a6654c8b148bb7176c58a4a2f945e2caa511ca23165510ce2198b2a925f24bc59246238c462ca2507c44b141d06560ca8b2285a7241c1694039817600e23d5c7ab164508161028b1480f302e403c47618ec22c72422c85b10891d763ae8b1a8deb1d144f986970de916ee2dd850494d71884535842c88db1d1c2d687d908d9249e535825c8c8b1a5c493412f99be3374322812e91c3238479d49278b5e249a474c4ad092d1f2658a84e50dc21634102425984b2183218dc8e906351ef63e487bd09c5299e5628f3893bf299c79d42dd8ce21c8c4d58e6d0d423a0c3278a5513bd09e613c82dc8123024458a473d8d2e1cf43c04b1f8956255a589c6711d7a26ac767862b16233ca45938b251e2e138456347af8d421eba587c5070aed2c3629f84569617207c30e4a659d022992584c5b11b691ac63d58b950d612c1e66f812319b92c1640c88d3111d049e66e8125824a049a581c6e50e8608da2b3c59915c1108e79c8f3b0756108c21085668c8b00143224b01959e10b2498c931162d099e1338b169263027c10a893095ff036c06480d7084d23ae1898f308593016416446a79cea39dc47586a68b5729942d54a519cd227e21bdca5103ee36d21bacec51d8e0dd41bd8b3495bf397c2cc8ade95fb094c1194afb9b9a286a429cf3910a63cea57ccd6914ad10d6258843485a7161c16949f99cfe2992428c5a10ac50af615e86e08ecf06bc0d8822e8eb30e8c242473f964a20844d4876715821d644fc891485a71cfc428427f85a609fa08fc213023e041a277c74709dd2b165628f3a95ef1a4453086830f1a17fa579c5071b1911363ef844c8fe3141c2bc462f9d8a3b1c1be87f08b73168c2dc454d8b6e153431749919caa39a23f8c9910fe12bb67348ae99d722b9e73f8a651d4d2b9637083d895c70804002894495c33acc6d187a51b9a286c3918d9f1b6a19ac7368dc91d060b7452a8e530cde2b7e73486ac94a336346cb87b31b3e294256bceb911cd2b4e6e482dc959b141c6c68d9e824f049c59a45c1813e1702565c25f0c192b2625f84a709352b1e350893b0f5f1ebc3274ac58842108c1194ac38a46222a55acb1b0fb2209a38ac715163516ee7548eb912ea16ec7654ab3812e042a556c05101761aba2a7c5e104620ebe2a082708727153c1d74381870208ba01cc0410071099e04f893082e3082c1c98266800f001c0b8862f05b70b6c7244aab8b6e18ba554c81f14492a9e4988b16954b05143014a998a4218e43044a4994922a62551c6930bf12a862968608952b1d1c54a4a9f869e2682421cbcb10852a6e4e789a09533210c2974a958b5a2782548c3a911251eae2c887aa80b7016c1194a8b86fa08cc1bbcec506ee3b1a421c0c901ae29a2297c8430a5d29d63fc83a8922f3b14763837d122e135a524c0c701a629a2277c58509dd1ede592881f14910e563db83948b73035c069852d0b722ec442142019b5608046d64a69964e1b8430f84d910661a4411b4a4b8d22136251bc251046d182e34b84c086970d2c3058236940b001c31748e194ce29b459b45db8bb6147430348cb91962ec446748df94de08da353c8e1046d1a6e47e89c7134116ee1fe8e9c8ac31e3c3c687d511be08da1c0c34d0ac1059e2dd8166867b0e04353430387020c4c19e869b14090ac6181838105611fbe1c0833c8d5b0c0c1c086ac85af292c51b82d68c9f0e04327462f860618ba13cca37149609e2337c3030cdd077e18181de800f28dc52580068b2728dc5258592896728dc52584b285ef0c0c5258a370fde0bda142ca37050923a651b8a4b11d10be651b8a4b05f10ba651b82e881ef28dc07b45079496141a187ca4b146e0c3a17eca4b05f9002e525800b1b02365223ac38108e9059e1c0816694cb0c0c74a4a59949635fa52bca4b1af929561818e968f5726e43b344f989f217222a9c5411189128e59584a3097e127a1d7c553075e10b2166cb2b093e2ddc24b42b38f1a1eaa0b8ca4b060628dc159862f0b360b320b6c1f71b2d04f65918b25104205b411880f1027a1bca0b6c16d02e2142a529cb2b053a06bc1a64a519b6e360c2bc41fd83fa2cd22cac59505b9293e4e789f687370e6c0044a4d8b5221821eec3dd07be0c820bac50f02e918ee41089148b37397c31d438187022c9c7c38add1f110e067c384d51f11067e6d2859a833b06740cf80be840b0e7c5d58380840308141008232949735cc6ba874b8e962c7250fca1f0d39218e49d8f3090c32184431823094932c9452f85cc8b3b167418d46b98bb6218c35c4a438c620cba51fcb2514be246a50ec38b143928e651b8b171992212c17446259082)))) (q (q (ReplayFast.packedGroup 6 0x15aa133cb1700ae085413342d59e9215ea03ecb25049a2c5c12782d507a601f42e289a9133601e458a407d85aa0f141df824d162e093c03e8355168222aa457c6f5046122ae2ee89ad0f862c9c59286f512362bac5778707116a268445788ab171122d659388bf116a2e2248dcb25034617743e1890701e2221c43087030a36253c1384887935a2c94078851b02c2181c3708923123504d62908609026a231a383c70709ca163428c435580fa093458b82d5162a2ab403c851280fb0b541e28b27077e2c941278a8915320d5412782d5164a2a241e9807d049a2c5c02b8911135201e4117817b0bf60a3c23c4355962a1f0c4dc8527110e0c242ee8bb302c21bb433d82bb046d0b56592824f05aa0d544d4899a86ab0b54592846b06aa1104152435588d62e6412789b90a4e11e216acaf1053a2c94127846b05aa2194141831d1512132406a8b270dea2e8a16acb15049a2c5c578829d164a015c23584bf098a0e7403c899f155a2d2403b8355067608bc553817904260b542214bab8efe2f543c04b49873a015c23582d1052e11024cfc46b1732093c4d48b9100ee236e168885911b6224230cc99f1e71093657a846b15e2093458a8619169201ec1dc869d061a0c745c84b49895a0ee42e887c315ea125c18e87db1755186657a824d0c32093c58a8b25135a266c484807b09de0c345c883bf078a144c59382450dea08c42be4a99964a1a0453085f68c332c941268b15049e26b44cd8af50c31266e43282830ec918661268af1176a2c9c30c83bf139e093c58a8b25135a1bd454c891b175a13bc2e889a110c118662358af1049a2ed45938b250fb62a6458a85d10f86093c5d58b49123627c423d853105da262428d8609176e266c30c4bb79312146c59289ad0dea1d1c2e88bb7133a153a5dbc9a11345186630c84f4976b0f14264829c975b2c544d680f112462eb25d9c1c50ec92ebe43087030462146c2a74bad8a36114a5d5cba90a6211ea5d4c74b05d92e9e4368230973b2a245d14915898a2cd2427cb270992213a47cc14911f109365ce824d049e0ee41e28b27164a1bd407882450a2606c44cc8914974b2c9454486f517472f9c48380f1038a0b3a126cb9d17ce2bc41278ba310ca0a0c146824d063a2bd434e424d964a2a24444851f01e2093437a8b2715ea2cfa5d1cb9d15e2093c2358ba3174a2bd422082a4974b2c945f3890915122bd44ce829d1112132428f8b270dea03c25d1c46b174a2dfc5d14ba595e22e744848be7095a2e843ed824f08d62bd45758aef133a0a7450f8441099213544208b271112224428f80f10d2e1e143be85a30cc52e8e57a8440974306b4266840c922b0f1459383b9164a068c37a87db15de2bac1e983bf0bd2144c1a6824b00f2218438182310a9e150407a84ed0a1e0af448d86df095e0bb426a876d09b121365928ac10d0a2a2428542bd94b6297415e439b898a0e6a18ec1af0362171206ac0d51352093c18e89570d3a12ec59289150de61fe45b186810b9624bc4268402973b273c4fb4b9b841a1f0c070431d863a0c5424b4aa58d02172a404c9a9038a26820b8c44f02e107b62b78af91012295a0a0c1ad095a05040f642ad8fb60ab20f6c4cd03d90bc60bc81af02b22a9204acb2709920bc203fc07f012a0b425ccca8d08812e5e556822e84cf2c5c1ce8266972b14c423d4b9188d622b45c7847a93bf277c79c4a99962a17743e186f115321b822efcb2501a6036c34085df0b950ef611f83bd171f05e41174b8d877211025c5cdb514352cb675c8b2c9713187c5e583d88c8b2b6c3224b318e462cc22ecce6d0bb12e1e063868316992de64a289710acd18e658a85230c72184a2ecceb316f1147658a85d90a392dde17a8b76970b1f443c24b6d9d7239545b64b83962e1f6c29745db962a26e42ed4b6190b21cec5b0446588ca2ca251ccb15196628e22a8cbe50aa12e06741866e96fb3a743184b7b8b3a16c418d45938636164c2d8859c96f339242cc8e531d0619bc56f4b778ade2be24adc95b10cd159e72f8d971c92159a5b9c82111112dbe4108892940328044444a4d877226c244dcb1b164e1a643f6818b8efa062c3c245db8bb603c22b0ce5f0b322aaa0c5c15b0315152646e856082eb2c6c3ec8b170bd2151c2a48a4d02e913a606184d683b716b44b3418b89d2076c0c582368fc71f8c44d4aed9ca62bb25b6ce6915cd2dae4a280030401250e3508ea70c9e3afc4a14b69935a2a6a5b3c5a90a55049e0938cde96cb151c28749e78a8a279a5b1c7f903e613da5b0c9cf0fb61b941d486ef0a760eb25afcecb06652d76405856c82eb2c6c58b87df139e05d2586cb1b0fbe2c325adc8e31cd92d667668332813306d404c45fd87a6144c1a685fc969f2d3c58d4b5789c62cdc53f85f68fc31c343f04787977a1e1a492c30112491ef658a87bd0f912d560ef8a591625249626689249537174c54d4b5389762abc4ab4b4f8e1a08c42a287d905352d3639d82b30eb52d2e593829d09aa1a6430d4b4989762abc24b42e3848a144a165c2cb05c52b76593869915b92d1e556834c90872c9c4218afe968b1a3c3104b438fb20bb25a0c079155a144a526cb17149a226a268c30109a12cfe2648a5306a52cf63ea8ad10f052cee72987b38f662b4a38ec71b0e3a2cda28ecb151372147404843ef87e6) (q (ReplayFast.packedGroup 6 0x9ea367cab7157a2cda366c6cd0d9e181a5c7c81505892dfe43c83a910ea058217bc2f7065d09de763837d04ed12de5918249096d2dce11e832095472c6c3498aa30daa18a233ccb190cf210025aec24f0fc90e7e3e08613073e148c2c586e09693022c131c36f064908d613182348a5714ac08d86349237246c58c455b96321f0c35b855a96832ca40bc83d3086d2c86594844b07721b424e0c9c1045d0266041809896130efc21b432796460e2c021832695d32bd458e4adf8faa1cec3714add9e823cc449d862b151b0ff47674831951a20c2559c841087125fe3628b1c92ef25dc4bf8b36921b204c4864aa18b262d742ce4a91964e2a7430d430f861e2b4a1b1c3a3138e0d8a526c379034128fe047808d082928ce766819a941b1b2411749bd88c626f2018c03107b5279658a838b0082152a3f0c24f063d15d658b8911045e01440764399936a2c8c1ed8939065215d41cc44e3966e138c53c8402852b026c14a46958d2a1f82476c079172d2136482884d165522864aa8af10599170e58d846b00ae170a22fc85908bd0abe45088ed055d24e6591893906451e966c58da50f4927165938a9d15b926be11885e70dfd044e1b78097022602da4cfc249065501ce02c854700e50c3e17a84d31aaa2be46c6830f161205b24cdcf2914663caa15ecb170dc20af429d82de92cb117421d45d99cbe238c2ec494f91b2271249ac1550dc524be58b8113156523864708f38923f3acc56f48f9962e3324425828491ef2c544dc830891df1f443c287978f2e198a46dcb290766118c21f46f99c921582374c963120a132424f45959646241c37c41a990721ba20d0cd5f1ac22c642df8b1b03520682031c06300ce0662283c3db12510dee5268b2884f332cc58a8b171992212c18d416d85ea134c6aa8af90ad2141c1bd8d83096609e40b68594918f149446348b591ca04ba241c483164922863ea88ef055d221e5448b7290db1614506484d921224145d0470791fa2c82039c0730541032e10e80ca8de302ec2fd45df964a207c51f452d8a5a14622a7c1ad1b2d146e0ef867082e313740b843578026005c1ab450b8ece1da2004c21b001113de258808d07160d1c195435787a62e42040cb250d0229842ab407795e22cac03b83c5164e0ee459286f5010221941418a89135220845d1889110be2282040caf1165601dc1dc8b25151221645788b2b00ee0ee459283c5164e0efc5e08aef15d602044c98357162e015c27b8b41162a1f0c38388b489ef0ee459283d307a21bf45b98b15051e01e4488851301aa17ea1abc9cf0103020424289a881032bc4595807707722c941e28b270dea0efc5e08903120e03c438182450a26146c03c8b1710da020442687bf0d0a2b041ab891f1699020603b8af116560ee459283c5164e1bd407882450a26241c4818703077e2f04436850b00f22bc403b8b2b07720f14593890712061c0c5e08b2511ee01dc5788b2b07722c941e28b270dea03c412285130102241c4818703178221b41df83d10ece13dc2d186e109ce155c25d88f88a37241c481870301e22f9c5928b150f8604d428d8887123e181a285c6f1175a139a27bc7db01ea153a1c0cb2510422e9203bcaf116562bd403b89350d3a2c945788b2b15ea11ac4d4882115120e044328283051a0c744ab8b530962236c37a8ba3101213dc3798681125d0e065928a89104226a42858af116562f0457a807708d62e54456847b02f20e0459f824b03622c9c5a986f50bbe071447b8b1700f22c5420a85270b1a2a4249ac1b1063a06bc456838091b7236c59548f78fb60bb44228989034520265d18b628a172c945448b2515e22cac57a846b13522084404886505060a3418e8b7316a61b742e5850b17da236a404c7c3162a2c945788b2b17822bd403b846b115a11ec0bc8381167e092c03c8b27162e1bd440480f11089202640489ce91b72c9c04a8b3e8b8708542e148ab902a1c3a42fc865135212123dbcb15141a149c20f858d09e614d4415864a8e7f1d9c47446fd937226ba241cac10905124658a85d10f8613cc24845f58d2e274a273cb250dc217d43db84e680e701cc0cb4491962a1f0c5504483964a2a244f243f19372149c23c407780ee2bc4595415d964e057449a41a1834208ca1dec19b15d23b2a167c85f059d0d5603581ce869308cc16c804f05a10c565e086e6849b08541f842038a6212620ffcb150b22105203dc5e900f50346420844080f71cec3ed86e680ef2bc403d83b900ee0c7457a869c80ef01ec25683b915e211ac03b8b7f047e2bd44ab844302f61d9a03bc0d1049a2c5c03d8af113722bd41ce84ad0772015c4ab81b100ed034603d83b915e2034418e8af50d3903461268b1700f62c5457a80d081ab05ec5c740d180f20e741dc805708d6034455683bc81a326a403bc24f08d611045c8884100ee236a065c15f0dfa0a8203ec20303fe08ca03dcaf108d62c9403e8909061a01ec4328283051a0c742898a8915ea035203dcaf500fa093458b824f0196034458a807b077e0f14455407b80fa0c3403d8b9081a30c3403d8b411721032e592824f15120d54235824f049a2c5c02b807d164a2a241ce89a911b60d2403f830d062a242403d899f077e0f4c24884830a261cfc488817b0bf6259406880cb11ed01f657a807c923734e40f64355962a) (ReplayFast.packedGroup 6 0x112c235844291ef2c6435d86788817149c2e7430f962a2c643e1852711ee26e41f8840b10321c0c187482990522ca2489c4ad1225246654485ca91df028404f87df962e1f7c2f487e28faf01f43eb807d03f216d23ebc5b503f608ca39cc7d708f5143e59184ab0e71098e591808904c50b7e5ed888a826f143c16f8137046d225e3428656911f2f3c2f8424d963605ec028824c90f728745914403964e11841e2840290f308fc56544ff899213fa0adc78502b61df2438cb170bd2273c287483f8a3e221a41bcb2908962e323facb190a4e20fa0c7c0ad038a063a278ca711689014e02c805300a213c458d47bd96c21f6c3a147b99652171423d47b7900a28dc0d0471b97122c9a1fdc231106e0fea38cc84108ca10fa37fc79907511b4e42083d48d17253448046778f321ee2327c4d517d211ba30fcbdb111d16d622e8469166914de46c83ac8a2f1a64455403180620c92248c8d90fe909c628b853704e10fa65788b1c87b33a9c1c0cebf0d0e26ac3508add0c9d07b61fe8eca83271a443c0418f8d7a1bfa0c0cb2b1672126a091c9b90a4e2a245b7411d86c22c82015caf5162a17740f688d711aa2bbc578802b1212240c483811d053a13540918a1f16321f0c5478415083e1c0c5bf82ed1232248c0c2818d124e10b2091c1ed005621ec1c08b18823b00ac0f68af116560ee443d8381163100ae58a85dd1372235446c8aef15e22cac42c848515d6227444b868b00560ee41e28b250f7a0f645e5861e80571a2c58a8aeb10b226e424281ed00561a2c3698859162a26e4242889f0bba02b438c402b80561f0c58c402b8da621e443888d511b2216458a85dd13722dfc184861304620474369889f15de2bc4595869d0f6e1d2c1f48a5300562c6c2da818109210476592811d031e19dc0c98ab702451a2e42c8b151372121444f85dd03da1a2c05680b10e311a2e58a868b0f862c6238cc7190e062c62345c3bf10b22c544dc8485113e2bac2ee887911ae23545778af116562dfc18486eb164a1a743db874b07d20614529802b163616d42b9871b160107b658a868b03da149c58c43e9912e227434884d5099223bc53541ed962a07b43e18b1883db07b458c8b150bba23dc5788b2b077221641f48b2b0e062bd400087670d391ede5788b2b099a2bd420846fb8ca22382345cb25034614d658a8b190a4e14d2325c4d50992186a29ac859162a177458c87c311ee1c0c1f4cb151372058427985350752192c13ac819112507b658a85dd13722bc4595885903da2c941dc84ad07d22ee40a48289089609d412788930d1605841d48af50df613ca345c7c316310fa658a8af1165600ac58d8b190f860fa20f6c245162a26e441081ed11ee177442c81a302c2224c11883a90cee195e58c87030b9d07b658a87c31631063e0d18b150bba26e447b8161172e08c2091caef135d04760d18b150bba29fc54289b911ee1014304816116fe08c437086770d162e5c2ff8ab71246063c1a784848057216458c802b10422bd4594817b001e003458a89b90f862a2444388f711260d841bd8bb5099e2c9c04083a90b1a1012015caf5165205ec7a4800f001a32c417a84d304d2002c58a89b9164a3c641dc837b1c9222b472f85991566219476b8af10e0e17747ba80911b061a746c781ad1b820c5c6cb84751b4619b45dc8841176e279c5938f2902c2246c594817b162a2c941228af5001e00341bd83b9156621945dc884113ce23dc5db8b2715e21a743a584ad049e20441f18b190462195c58c8d3904fa09a40058cb105ea07b46c88317162a1f0c47b83bf1dae1c1c0ff84050bba360c2c686091b161e943db8a8910622c9478c8af115ea3dd4594807702f63d244dc87c3001e003421c837b11b61a74015802f1c923ca46e081ad0cce2de410e87db162e03b408e865b0246299c571856696f32ea43818811111e253c4698b788f6f2c645948b150f8623dc4dc800f001a1edc1b08af51769195e0a487030cad246e447894f11a625141d58db915f617645698db51b3e246c6c54bbb8fb2140a5dccb1513722c643db87c306112ace59483b9162a26e455984790816206458c87c311ee1c0c27985350bba192e30481610c9522b6594828d11592ede5948463078a10fa5cbc3a90dc22e5a5dacb2902f6003c122800d099e0dec59386eb16491ede58a85dd16321f0c20587030f6d2e86594891580ee2c620dac4bf122906ce0d981b50b890b5e16b8b1891d323a45954b9190b61c6231bc5d10b1a26e431b874f8a4e1f0c308453f846214fc3a74b5784d234e413e480990122c8a3dbc7b7163126be5ab8b248d2b07144d74491815e1a52187c491163104d609a8b188283050459542f985f20c3a3bbc77716311cfe39f8b2a970f2e445944b4981b62e1a59fcb3f16551e5e5a48b22844b08943cb424d849a2c6a0d4c9f10351279e3e18b18920327c4486435786ae2ca21e7cba116550ab61568b1685e30f3c17846c38d86279a268c4d1165518ee31d8b2289f72cac27d849481330c1c04c41138112044a3c3c7870f09081e4808206905f02c4417427784ee3b120f6c1ed16312eb60458938974b006c00c81a0803b008400e81a097472c8c121836b0d3d17062e08b16973310b41a783ac972f19dc2f24b958d0217fa5b9cb731645094e06a84ce807f094c01f427b8d02))) (q (q (ReplayFast.packedGroup 6 0x2e721f9c3f314821d2c5238bf90efa1f743c08b1b07de27bc1df8b7913de2cac26483bf0602255414e4b79964625545948b2b0992294c0bd8bb7086e2de4420882113522bac01d889097f327bc0d68b2a8e23271c487896687e71d2c4f78b2b148e29040d68bc687df25541f78b2908c62c6c5238a4113de2cac58e874b0fb22fe21f7cb2908c62c6c1f989ef148e27cc51e89f117da0efc1f784fb093a2c8c25d8909163a261449987d908ae0b1458c853d0a8a1c44375866b0e8e172a2ffc79d0bfd2fe60d6877c8b972c6c2b18237103e140c36a840f0b9527862eb89e097ef365c3f84bc78fb21df21aeca610e4e0d7250bc5271366222a509ca13142e11e25dfc76709e121364828b2b095a2132215c42b177103de07b8af914ae27a45994b7797e6355452b8bad1a762cca2a8c55116452d5e58c8d390b7e2dda2a8c821158215443d54ab385fa2aca50cc56f0aee0c5c5428a18969f1e3c5df4a599d0a2962564ce85159119be742866e91c73a0c564466991c619a25a4c8e31cdd1c8e391866895a71c8c7374a1b9b6e286a532cdb715a528866d18dba910b2d5c6c7457996ae3642005cb57001509a61348d8e8aef09a46c8456f84d2002a16bc2d70aed145e16b857889a70b5c6c642f585ea15ba1e6c2f509a503de07b856e845b1adc28b4227879a2c8a111c227044608b421688590fc921e605a8b4888870a0c22145e18e8e1d145a7411d823a2ca21fdc86107f514fe2f0853e826b04d458a414382f2050a42dcbc71635215e5328b268cd719ac5954205840a2c5227cc28110f113c65108b2a881b13c4593418f815e063a13fc4f9162d096e2068b2a8453096c13f4225845208920d4c85703511b0e42d86c29107221444185ce97eb2174480c90b1201225e58c87bf112d2ace18b8ab294332bec50c4ab3956628625f9c0f709a52fc6591838b04860c7a5f7c2d3135a03c44308a9a950b365c2d88a7685ff0bfc5424beb96ae360c0058d8f062d17ce2f98b18896712cc5bd4be9829211c2313c62716310f9658d8a9d07c921fe2168b371526233a434c86910fe121215fcb1b153a1c5415f823697cf1f4456f41d780e2075a123cb2306d6091a10dc2130436205a4bac88d1116093c47a46338c6625d228bca9d0fb2145a5f2c8050e661fa25f0cb1b153a2d3a0a8c42d069e233a0a1c14302a20f4c3014bdf93961212283cb230602141a5eeceb30a092f6e06480c30fb21a644554bd997820bb2571c46508c2233a0f6ce9f164618cc0f645d98bb22bd458e4a7b877e10da4b6cb150a4e0582372c73b0fb61b9220bcf391e7629ec20b87b71631137659584dd066d258e4b1896d1655299634c8a90894312c44aa83c5094116de4fc8a650b3616da034c08d00d1287650e8b22911f16743f1cba50e662b8a25bcb23071612da1f6cb23143a1d9a130cb2704c20fb22f1cb170bc616a43f145f3911e17ca5ebc81b0c3a262c1b88b2297ab204c1184b8580762e142164bd39e2e3c7457a87ee88ab273c22a49bb82be1a64427c9bb109d024658a85dd01211bde592867d0ded2f465928a8901012f1e38a8bc707c9195e58c80b1015a2a2428f8656930f3b144c38ec6946f2cac57a81ad146e0f1459443cf895a0f3a50ec38b14392f3e58c87c316392eb658d8d4b0b7e2e5a559c7a515f511ce5598b26889b113458d440d89362e7c20643cd87b62eb4119439b89aa126a1a9c473073509de00b801116560f341a9403f807e09da335c4ad076a1272334c6690cd6166c7364bcd8dc21bac38d4bcb959e2e622a7cdb90a9e368a5e4c4d50ae51b062a38a9d0d822d243864239964608e45da4bc5978a22b44ea80150ecd2d264e7883910c223124eacb2908d61ee22b4c2f50ad118d62d789d50c690f8e12783e28cc71f042c88ac1169100ee46b88d5044a00ec3314bc5801e005c3b34bc389aa0a72405c9b310b2202a5dfc78d0aba2efa405c80b0ff60ea45dfcac310492ef6322894c97732c8c07887aa976b008400d85071645167e592881b14be173216fc2df0b3d13964a68a70873f13941cf4afd93022c1c57e856c972f355457c4b67962e17845b38230971b03c44fb4b899b822bea2e6c5cd16491f3e143860c84ff008400d827e88e31f3c5924095964e11c404a469b935a1a6a53bcda31b7129ce5398a77166d2e0e5838ae294a3397c2cc8a50866f2cac180833693db02f447e89ec96f3219426748ab8d6e22aa5b9c6f516312d864198b828f6f1ccc3db4b5596460c042588938935f392439189ae968b0d843644b39935a2c7e2c8861095bb13543a144ef920e13ba565c4d5160526be78b8e5f0b3239b433689ae85b30b641684ab38dc21c6a13fc3db048609fa27fc4ff1655217e5958b2909fe242442f4a8f9656132427d4a8584be1b2253fc4fb092a2c8c48489f68a6f14ec29b42058f8208121cacb530729217e42f84fc94e326cc4f5440b88162c620bbc7db0b5e05da535cb1b00ae2c6c0ac84710541299e58c85270be128de59584cb09f5096611c82588e571cac58c468b846207143454a1d964602342588b728b9b17345e285f693cf144c5788b2a935f3a0c5aa44538a4e114a493cb2307b624e216ec1df05b9101e4dc8406840b162c102492388ca10fa48dcb190e0610065448685080121de58f8b2a90eb21dc43a85ce8887) (ReplayFast.packedGroup 6 0x9943348b1d11be2c9459384a51e56231c78c8e5f0b322d6c5c0891911b6395448f8b1d0e0d247e7a48f751dae247a48cc3b9095a1ba452748fb90822164225842d142d23c658e8af50bba2c6446f8b2502f62c6c278874b0fb2158a46fcaf11639236e58c85bf1b8234e43b082788987271c1c844bd898612f459a48c7963a2bc4595488d96322a244eb8815118e08da42fc3a313ed20ee2d28eb31d711fce04687f28bab0ca44948323162a023c4df87c10c0d162672485890baa29641ec4837950a360c3d247839ca62b4a3bec7c1163d1956118894d107623ea221c91916490d961dc844286bf0d7c5c983648c0b2c5432a858b0c091cde35b8ab48d8b210446d450992da1422323ce550b1118ce484890509290d5631981ec80e301c41aa45a182fa25fc58d456392fa2c722a9cdc115f5144679c8a791e7512761668497093e1d2c5e4449b85ea2eb469d446d96661fc2230cd390a2d11066a58b76881b2cbc52c83f78b3639a21fac90512c613fa065c78301962eaa1f0cb191512102a1dbcb2b035a13c20b1cb2301e214420a9c15302c62eaa1b1cb270c42103446f42f585ea2be452b89e90ad10d2e25d8ab109350c6611b86e1155109de2ce81a10fe10996587879514ca085e0fb8bf683bb34e407b414d9a72145a0a5c955163a052c5238a3d13e227bc1df814d0dd609145948b2b167e004c00b825306c505366e089f113e62c7449983191b06052c1328e5f0aa63b5c13b8f49165227bc7ba8b2b148a291c5208a3d077e053409d814f07c22c6c6a583b7110a06b423688550ae616843ec8eb3199213245bb829d0f4a2acc1808b8916463a7410b89851752061c3f68b191a721f0c35384d7046e16fc58a8cb304f219b4425816d1caa077c5ad8e690ce22cbc4fc8ebd1d4e192475c862b1d960ce40cd831317a6281c41b834b03ba264c4cb8ae2842f2c8c0a78859042d0ede58d827713e227cc58e8933165227bc5238a3d077e13c45478957164612ec4c28b19163605342d087d9057e140c314881f081e1b542384319876e0c640a589ef077e25541f0c24b10bd0ede58d876116310c664f989f106321bac0a589ef077e25541228b291656133c0bc8b3e86332f8458e414b92aa052c59189ef16560efc26483010539052e4f78b2b077e052c26489550539052e4f78b2b099227bc594814b05120efc4aa8a5313de0efc59482770296291c144828706320edc3758955093a2cac1a6838d163608640a68bed163a1f642d083f7086e0fd430183e116322c7458d86b70a060afc207873687ef2c7458d8b2b0d8a2c6417682c5081e205436a8bbf0ef90ede4f78b2b1652052c144834d12aa02b44f78b2b13e627c458e8be1071b2ca42318b4086c702b458d870d0ac50c664f989f112662c72175cb1b033a06620a5c86504ee27bc59589a905d61324180814b107e2c62175c86512aa0baa0a5c0a113de27cc1df86eb01e2052c4d0895506c60c6424f42eb93de2cac26483bf05d6258c14e42eb93de2cac4d48277148e290410b86eb107e2c6210cca5316a5085e41089a9077e05340a5813b134214443238219042e2af45a989fd035a22445c28b1c84cb09dc59489ef165627cc1df895505d62c8c1328821071a0bac5918b2904ca0a0c4d48865107e2c621c6c6eb01e204ec323831d16a509961758b2312aa2ca4230855304ee27bc5958a45148e27cc51e89f117da0efc39c8b19163a01dc58d87d912a6115c3f6805917c202842d0823709920e74132838d103e187447882d085d70bac4f78955077e2a3a175c27713de2cac050855305d616b437582450b4e2554594846113e60efc44686c70ece12c418e8b1d07ee122c18283b70c1a11041278b191082071451f84710a3e25d434083a8911b2c644fe8a0304ee27bc59580a10aa60bac2d686eb048a27cc4f88b1d12661d9c182818f038a147c44688a692fb1f0c28142eb89920e7413282ea8aa72c5c2a986eb0b5209da42fcb2b09922ca4129830b0539154e4aa8552904f0c0426487670941154e58b89cf162e25f458e85530d7a2c622a9ca3d13e629142a983bf13de005c5958a47163a2ca441389fb00262c3406a831d151e217c59149fb802e004c59482530e722c322a9c0ad10c2154a4bec9ef077e091459f489796322a2444b482788c6118458d89cf13f5064641187c3032110d659584c90869202625d84708efb207c23845cb84ba25f44bc82368997132c0d684a087e71f343fa4277963a255413b43ef8ad21fc213bc27710b227bc59584c907e627cc5f683bf151e127453f84bb13260fbc4f783f31656132433543ef96322c8c4108a89154a202213bc9ef1656132413b83f313e227cc49983ef1652291c51e8bed077e255427f8a8f086e1274307896316461b1425d8b190ac61bac33583e50bc21f6441385cb0589158e2a287d908ad09de42c83f3163627bc5958b2912aa09dc27f830d01aa158a307cb29165609dc27f8437061a03522b1cb9d164627cc1f989f1126627bc5958a47077e13245fc8b190ac60efc1f78955086d158e3be882113522a243f282cf11ae1bac4c4856307521a041ae8955152a19ac238416b82c605ac3074bf9965613244aa8a7e973b0fcc4f78b2b077e132421a48978a3e225a163c057058d15262a482b296f3013408247dd904226a4448477d9042)) (q (ReplayFast.packedGroup 6 0xc44518872317022cbc33982ed13562bac07c816f09ca3acc75e8ecf0c5624ec3d78f391e76289c5148a2b14da05443c5878487ab2c8c5928f19079e365c2d88cc917e615bc32e809b0e762ca43738ed70b320ff474f8f29164e1f0402c8b191a7217d407b8f49020e15dc72f8a8515e23dd40228b891c920c44518872317022cbc6e082ed0a0619cc07c8d4d135613945998eb31d7a3b3c315893b067a1ebc0cd8f391e762f742108a6f13f21edc33f8e68879f2bd4591830115e21cb21b2c5a101d90d2e59281e30b3e2b2c1a54125964a1b943e08b1901da149c544868501f203ec37081250bee167c40982b3081a246a1a9cb2701360d941dc83cf103a1bf2094c2b3046e1b8c2c581550e9d049634287c1077e1bac53d847b0b0621943b2882b14062d32083cb17073a26cc04d86e708d62c8c1808b270f8201642558365077212641ea8865163221042228449141e149c09488890566093c37185d501420da41b6821b06a62a9c0838125083d1dde2db8ea68e032b6c3a146fd95ba11ba33fcaf316751816232846b119d16ce48581a88af32174485890c825304a4561439f95d62bbc4d985dd073d157e06380d303c50f3e59489b308d60f5424c88411632219450b8a0f12d10b8606985b30a0107be348878880bb34e42694045962e2c8c1808b250772112c2098b21094610dc170805d079e01140f7821307060e242da440d8b521b8a1f0c9f915910f665ad886a870320142b6426f9ca609ba1a0cd5f1ac206ac093411195e62c3a07dc11101f617c2149c4c9076a127a137cb49081909b637588130bed03064dc877c8137026c42c40b996463a7c1ec409b81362bc4595409b8fb63d2459480b916460c0474f8d3904fa2c642ee87011a9a08743e0805919922ccc07b857915ea2bbc57587b515e237047ba89b30a4e03040768b251e320ee4255846f145e104c19b8a8514322e245938f290fa208ec724872303be09bc0bd81790136397c2cc826d05263b5c2af426f96461f043da80ed164a12ac59483b9163226cc57a805904da09bc45383e107a909be2ee8b1915de2bac4d98af515e22c8c3e087b501da2c9419b8b2716520c0451787d10526166474f8d3904fa370466480f71432392439181df1e5211bc1dc8f190a4e3dd410e8e5f14622cbc76b83fd0ce6397c2cc8e49162e3d244d583810f5e3a9c49d89f90c5639a47678e531d7a1ecc759826f15e6271c1a88805020e2a9c302834081372c5c1ce86b501362de22afce9f14622cbc2af461789e614222afcb2307fa19cc255830113561ebc49d862b1d9e1d9c75e82411d660d0c2ea43e19082285a1a0c5090e321bba149c8e10756162c329874e84db1ddc088894f1082189c12789f484772c8414981ee81db09b458c404596522c8c18084ab08de104c08e804d008a03b449c41c39652230c45d846b16121c6a0c6c8c311761c6a082cb29078a157a076c3350682041205cc7db07c217744d684b916321c043e080591b822bd457587b50c2e177458c8539162e0874293802d01da2bc47ba8b29017202ec289807715de3b5c4f689ad0b221d3c0c685991a9a002c69c8cc901ee15e418b8b331cbe3d2433f817901aa0d3408e8e490dfa11d41db84ad09e22cfc14e8d9703862c9c794823a8cff08742c889ad16322ca403b8b170a4e17743a78539005a03b405c80bb15e23dd42898aef1dae27b40c685991a9a002c69c8cc901ee15e418b8b331cbe3d2433f8b290eba2cfa33fcb271e5219fc5948829050e064233fce490dfa11d41db84ad09e206446cb8a53038608ea30bc26d16490f865788b2a84db1a141f0423b89aa08ec55d842d11f60f8a11dcb0505661bf478c84591c9216c42c887c1169a19fc3f4865302d22cdc470825d15c229b4579826d04761eda1f1c3e30fc9184659585dd135a024459483b9057d02464b189a0805b26b42ee87c1005a024225cc0ff01f61df224eca89142d10c659584c9078a127a202c75f173e10f21e7c43106c2011420940cf835a288a060c9b30bba087402c808f080a184406080cf0c2e03b20f7cb23049212ac19041c9839207ba15fc3cf165506465df8b2a815f02bc058819082370ee41e28ae5164900b608d8b38804f237c4638b25163a05ec2d08af515e22bac5e082bf163a2f045788af5164a231c0bd8b1b1632168425c88c711be05ec01680270b42127225ccb150f860c04209874b16850afe42c8b2313520ee458e8b1b16320afc5918b19076e12e215fc7d90d322ad415f82c507522064445840f0db2224a25ccb1b153a0ee458e87d90d320b1425c8a1f0e2e056c26a8acf053a0d3c48489f6911712b45d489568cb319444b8865911c1127658c8b25111626d41c5849c91172c6c58e87d911e22c9224ecb1d17822bbc5758af115ea21641808b1b0fb21a6416284ab0772104c24e8ba90076103c36c888a90d72cbc4358a58923f16fc579891e91e32c745788bc115ea0ee458c8a3f17362ea443b48df964a23c459188df164e2c7457a8336923f16fc6e0876112f907de0fb879491e32c7457a8b1902f6231c5928b1d11e2247a4becd8304c90d561aa819a923f2c9c1dc84ad0dd226a442c8b1b0fb226ec2428919917e230421748f19b8234e413e8b1902f62eb42bb8b1b0b7e352c4788cb30ad22bcc0cf8afb00160c5c18887611b06) (ReplayFast.packedGroup 6 0x15565798dc10f6510961dc846f124613543de42e19dae2bc41704357852a06b41ab43a79e922ca47ba846f135d0d5e14a8059084a155458c87bf0d0a2a2407d83a715e22ca41e288ad063a0d5c1e28b3e874f2c9c69c8b29163201dc65983cd19922c540ee8577150a15bc18b8b89062239243918e9f03be2c5c164826f0f7e1a1432b86f515e215e45918a890e960e9c0bc817b062a0d1c10e839d154e12c4023835b13ce127a1d3cadb165211ac3a583a70afe0efc1dc8655057616b447f457f965211ac18e847a8af33dd45918f4916523acc1fe8ebd0ce63b3c76b862b06722c441dc83bb115a1d9a2acc3371e2d15565948425162a0a5458b8aad17420fb2212c2950e962c5458c87bf0d0a15544e3855916462a2442c8579164e1bd441e8adb120224cc32b80fb129a08c418083910b5a1c444a5810f06e2023c2128325068a20222bcc55915e22ca41e28b2309920c0414e43ed964606bc1a383ec8abf0dc449c45598e0e155672f8cb3079a33240ee8577150a15bc18b8b8906222c5c7a48eb31a7215545918e9f07fa15642aa8b2306022c5458b829516522ab41f645599c9216643918a3117022cbc3388ebd05923b3c7298e6913f21414199833915e23b5c250455596321a143df8b29052a2b042aa8b19052a15645948b17162a2ab4594838d078a2bc459f4559964e06bc0d8811d0905155654488590cae26a441080fb0fca226446988a3113e2d345ba85870b1e15541e286e913ed15565e68b268a73260c30e44eb8df218c226dc89f171912e65918e9f07fa290a250cf7516462f740cd8313067a0cdc5e944738aee153c5c4446d9e723cec30c886f14f2190220fc1df04de19cc4d5894282ef05dc33b440d8c563dd456343f58b0e1d6a1eac84305661f6c39d86e50dc611cc2d48642879f2bdc11b4353803a04ba14ac29516510bce03b8b18852b0a541798b2703460d4c2ca8b19112e22ba1a9c2f3052a2c9c57883010826120c58c4295852a2c8c18084cd15e2136a1a5cb190f7e20043958a990d7617c44a68868852b32cc1e6856f0b62365c32e8ed71d3e2c8c1798b27162a016458c8d390f7e2a2434286f505ea03ec32b8f490aee2a141a98eb307fa0c041ea83bf07720f441e9834b1e2e2c5c664829512220b242a9851306221abc3348e4903be09bc3388ebd13560f3a1a9c73b15e216cc499830106a50f5657883010962125a1e7cecf0c562c445788f74874f1cec2d3878f01950d4e56d84130962125c1df85790b3e19541028237129604ec0874205929a08121a5c6e50e761f6c1a542f396520bcc4d4882108c60f1458c8a8910b20fd44fb889f11222bc430742f396522c8c18084c909410b2665982f5162a212c2698dc10f6505ae32085c8820f2c6469c880508d9026e39d804502d62ca41e285dd0136041c18a84cf176e219426485dd15e221044d68b19142e227c048829c82d72c8c180804509922ca41e284eb0539041e3738104808b177402240f989aa056a022caf5008a2bc45954045964e05ac07c86e50a8201144dc84b917de0bcc42c816b01f201144dc8b2701361cec59486e7097216441dc83a716322ec439d874f0592041a179cb250dc20d4a164c6150a0103e602280f9164e120c58c40f9813605ac39d8045137212e459380f901a6035c0948b1881f32c9c02289b909720eac04d816b0e762ca41d38af11eea21643838ed719922fcc58b8f490b62164479487c1163234e429c85270e9e03dc01685771b82140c1768a191a9a03e435d8b3305922e342aa889f13860bcc09186611e321cbc579856716422ab41438190874f2454594416b95ea05ac5788b2a82d72ca402289b90972164459387c115e20e9c2a08bb1171a1d041db8b2506a62084560867d02d50e9e1d38b29008a26e442c805912620e8c4d0890712062bc41db891b16490e9e022885915e22bbc4dc84b9164e1f0428e83a717622bac5c68611164a1f241a943a7808a26e45788b2909722c9c58b83b70a3a1c1c57785910f822c9457587c906a6176c5c68bb90d620e8c4924353964a27cc37b416b8eb6033c0b586e0808b01142758b2a808b177402242e19eea02e2092c73b024908162bf823082df056c11b41258f1e24d410241078e7604a406b8a0f12461bba022caf510b226cc1e7873b164e026c59486e7008a041c2a08bb10a7604941df86eb0b521b8c2ae82b31066181421b843f10822d3a092c107079e26cc593873b0a821b9429d816f008a026c37382e1164e1cec04d846502490b864218473056620e437185a9046217d458c410781362c9c5918301079e2bc4022816f10b226cc39d87c1163203b43fa852715121a1437a80f914ce03ec16484e50ab20e9c17083bf020e0a72170ca8910b226cc39d859f02521d0c280855f05c21ca43938acf157e053c54f416f808a026c1e78b2916460c040b78b26808b026c1e7873b16521b9c578885913662c8c1808b27164a01141dc846f0a761b9426a835316061ef4507892282df21644d9873b0f822c642938a890d0a2bc407d846f020f13543a181291036234c449404587aa2c8c5928f19079e365c2d88cc917e615bc32e809b0e762ca4373885913662bbc76b859906020ff474f8f29164e1f0402c8b191a72149c57880f71e92041c0228f75082611bc2bb854f1712397c724845909aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1745958061162e2ab459082870321028e35d8b8c81132c5c4258cc902990176595805d164e2c64594808900ba255459584cd16520ee420840898906033c591405d964e2c64595805d018204a402e87db0e762c9c59480a316462cac58c895507ae13543a180c10556131403083011e92166472f83fd1d3e1b9469c827d0ade16c47248f291eea37043b0807b084a273c42c80891a9a21041d68a171aaa14ec23d8cb315f225c478c85690aee0ac2094cb2515121a1439d87db12aa1b944e78aef10b22bac23d83ad083a236446b83a903c60d7455c8b9881830184595805d0fb62c6439d895501462c8c3df8bd90d761af403d8b2701822c94544868510b20c0437284b1011a04a41df82bb02aa2c9c46c88a507a905564ba85250d960f3a094cb2b178a255a060cb2b1652255403d846b16460ee443b831d0931028e5958b19165201744aa8b2709060ee442287db0e761efc2f48bd913520b4c4e788590d7608c404888110fca23644698bc3160501760948b25199234e458c806112aa2c5c0608b230ec235345998dc11c9216c46cb827d0ade197423a80f70aee2a1457d87231d3e077c595884b1eea3b5c42c8f49014609bc3d98af300ba2e9400e8cb30962141c4d985328253332469c8b1900c225540608b230ec235345998dc11c9216c46cb827d0ade197423a80f70aee2a1457d87231d3e077c75983fd0ce22cac1808b2907720f5c26281291cbe16645188b2f1d7a3b3c0448af3057e394c528850506660ce47a48ed70941022659183010956091c5d2801d01120e3c287412981822c8c595895516520eec1dc88ad032103065958b2916322c9c2418077162e25544d48dc11c9216c46cb8d3904fa15bc32e8475199203dc2bb8a8515f61c8c030884b0e763ca47ba876110b235345778aeb17823d241fa8f191dae0cf46af8d61174a2014399872f17ca1cd421180d70f1e176416484f100f206bc0228527018200b40948b99031e055410e8acf056e1cf43c98574867b2ccc5938483165201dc42c85991c9216c46cb827d0ade197423a80f70aee2a1457d87231cbe28c45c08f291eea3acc57987b30ace394c1798f391e76277c52889ab14da0d5c315833d033616ec37c8511074d14ce12787648113216459183011abe2e9400e87b70342067428388d3011224ac5ae43f58e761efc3428a8915821bd40d1876b107e1f74118854907e9144665980450a4e03043288b988a03394c52844fd95ea2eda240c6190a220d3a004c3a1001111ee04d80a485632bcc15843f7813602921ebcb2b060211ba1d3c593076e365a15fc2bf0f650e7e34788aa85bb095c3ea426d9e921282030caf100c22ca457a8b2716322cac1e284c903fe2c8c180829c80c301845788b2a80c337041d38b1900c22c9458a895501361bd420a8583164a1a1458a85dd1512063c1cf826d046108ee1188703128d06a60c781a904610186658806107ee2ca458a895501362bc411d86f507ae2c841448287032108ee65883cd0aee25545788b29060228bc5428afb14320cdc79483fd1eea2bac5778e5f162a17747598f191dae105404785910b163a7c7a48b151292166411d86590cda392416e43f7964607fa1aec69106b90ac67598ed705610e9e1d38af116550e9e1d38b2516522c543e0836516320e9c59286f5162a255404d83d7165211ac141807708762c8c20a82a50552023c258831e87af2c542ee84151366063c2c18bd517650e9e5788b19165201dc59183bb07720c044aa8413115a1d9a163c2c7162d0d9e4b187aa86bf201439985a686af3acc32482c31d790bce75986750ce23af41fe8e9d04dd0b0e47183f715910a462a1898705210b0666f865b19b90a5672f8e531cd21c8c51881df1e2e3acc356859885231c7439042639cbe2d6c07d42218fb62d9a10fce551cd216aa0e1c599140904066d6879d1b55031e06180c70d4d03ee5978598814b017c5788b2a80bf0a540d6805e81473c5c75983fd1625018669c82f480bf0d5c3ed82950e9601ec14883a7164e017c2d786450dc6028c2998b2908d61d2c5e283bf00c2195412583d70b8a1d443a9862501f5028e14a83a7164e1d2c1ab805f165201ec148846b15b61f6c5818073063a2ca2039c47b0c4a12641df859e80bf0d5c29d82f306ae0e9c59386e5052201ec3ed8295162a2c9c3708b2306022ca4235874b00b222c446188a7117615042a381c30e360efc37588ad08f61b4c12585a905160b0c160822f0dc6140402f82b3104a01cc1508bd7136a0d9c1af84c50902040410f82630146029411042f396520bcc14843a786ae2ca403d829505220c7427e429186ae1f6c14a874b0a7615045d88579164e2bbc14885af177a2b6c41e86e312ce2c0c3c5879112e62164575887e85230d5c2a08579164e2c6437a857f0a7616c465983cd1a720bd42bb82950a9e15bc6cb865d08e60c4403d8b151d660e9c59386f50afe2c542ca8b270afe2c8c1c5830100f6161c14887f2874f3b5c59183fd06023a7c29d8af11eea2c9c37286e10fb63d24594874b074e26bc26a8481084a1ef458183df116e228c5eb89288b4f24dc0d0459596460e2c18082a50fe5161e5938b290ebe1b441df83d48aff0b4c0d182308af30a541ab8bb1165201ec2f48579099e2ca41e28b750dd226da2bccb23078a13241808af10539) (q (ReplayFast.packedGroup 6 0x16cc41e89eb0352081413389a510ea16b4388810f11a208dc108897917ce2cda0c4c34b046d032e0058adb0e76015c594846b16322a2434287bf021e032c43382af0f221d540af819901361b8411b8835103601cc15c8a2510ca0a0c0f9820f1476040c16e409b963214943d3409596522bc45958155163201dc5918b1715ea2c9c1e288ad012a02662e18099013502560c4815516322bc45958095165201dc5918af515e22cac593870505160f14456850a83131cec5e08b190f7e0bb458b8af116562bd458c87bf01da2ca4544868502aa2c9c2e78077051e002c4e383c5115a015c591821d0eba07b40058b191652055403b8b23162e2bc45958b27078a2bd445687bf01da1f4402b821d0eba06fc1a38d3904fa332407b8577150a32cc2a98a890d0a04c41648627033639247298b491d3e15bc18b83110cd2077c795846b15de2bac4ca81e3132a365c42c873b16322ca40aa80771d3e2c8c6a68af11eea2bd45778f49151234e45758ed70016209443788050f1a1a240c481cd13a6162478b864f14161e043f289510cbe10b20dfcb190f7e2a2434285cf051e03b44e38af515e2195c4a68391037d07b61c881be83c7216459583c50f1e078c46b88d5085a11dc56884e30cbd078e5958347078a224412783c70a1506fe046854b037e1da20cdcb2b16520f14456807716460e34182850a82ab066c42c800b138e2bc45958af515de2f0458c87bf0d0a195c575873b0fb616bc0f18adb0dea16cc41e853707ee08140aa81ef07f1078e0cd87db00f62c645788b2b0e7616c400587071d3e2c8c42c89c70b32397c6a68af515de2f0469c827d0ade1efc342865715122bac5938261020a365c724865d052a1aec272894d1b8232cc05289eb08ea0bd42b48635134a19b42bb81df150a2bec01681e308da07b45288e530f662bcc402898f03ea0fe214ac7db0e762f0458c87bf05d907d656887a283db2bd45788b271e562c8c7a482e1066e3c5a0f1cb190a4a1d5a0cdc8590016271c57a8bc116321efc34286570e76066c56d86f50b6620f4272894d040a08c405289eb0b5a23342ae887507521ed40f7419b80161c1c5918d4d15e22c9c51b873b1a7209f42b78cc901ee15dc18b8b171096002c3838e9f164621644e385991cbe2bc47ba8af515de2f047a48b190f7e1a1432b8aeb1dae365c542819b164e002c42c89c715e22cac57a8bc116522c6454486850f7e041429883650b9e220c052887d13d62574466419b9c92199c33681df03c61aec3da84e5129a370465980a513d62bec26989a5005a1ecc7298a511d4e3afc54686870c56165c181819b03da15840e688050e66263c0fa83f884c328dc59341f595a21e620f1ce9f0b32397c69c827d0ade332407b8577062e2a14333866d03be365c7958b27162e2c8c7ba8f4916322a2434280ed026232cc164855304c6394c5288ea71d7e2a34343862b0b2e0c0c0cd81ed0ac207345d28417007e156420f41cd962e212c6648dc10b25026e59386b304c208ba049c4bd0125017e0058b17139607344aa809b00bd073658b85e90559057637d86530cb102e62cc8e5f14622e047958b25094a3c647ba8e5314a20b0c05c85a5083e0cdc74e406180c22582094c44508ba10fa060c44b1082030202ec83311a60ae2016ce491cbe1664598400b95e201740168b2316522cac18084cb001500b60168b2900162cac02e83c512aa018439840a181aa0412030c909149d00b60308b17165200b4556805d0016255459583c50e620e341a6402d96322ca402e800b10b22cac4d483c509921efc016800b165201744aa8b2b078a131a016cb2509061a145608887151220840ae81f50a4a1d345a6858f0fd1002e016800b12aa01740508b2a805b002c4aa8b29165601741e284c900c22c5c5568b3f14a600b44ab40a180f60412016c1cd0791002e4aa85b11b2e2ca45958b191eea01846e08e4902520c0476b8b231d3a1d844d4896300ee35344fb800b17c6273c32e8cc908ea2fcc0ee8577150a2bec0f18eb3165604a41808e9d16322ca459180770b32397c6e08e490b62365c3b08d4d0016197423a866d03be01744b189f7139e33245f981dd0aee2a1457d8a31165e3af433a8061162e212c4e68be313520c3418580d51dae25547ba86c51e9234e414a89f7139e2c5c5f183a30bba026c293802d080e23dc0c78231056e028408582f112210a5665982c91ca629441ab8ea70c563ae414a85bb1d961be41be837703420e9a14ac33903360c4c18187ef1e3a3c6457583f483c72c942418ac1151220843b58f2b0ec62d8c43782b11e921ecc14a412992aa2ca4595805d078a132414e40c19352117a02ecb2900ba2cac16980cf164501765958b19164e030415f812903c62c6439d82bf0fb617a45758aef0f7e2f6435e8b2b12aa03045928b27165201ec23d86f50dca01742358a8914f6273c15e8b670b9a204a0f1cb2905a62c8c4aa806100ba2ab40f18b2a85a72c6459380c1164a0afc37a87db0e761efc5ec86bd0afd0afe594805d1656018458b8aad12aa0afc59181e380f2078a15fcb19164e030424142b1900a198c57982ab996623e20f1cb2b0a260c0425886c713a21d9c0d782870d9208f419d84f682ab0e4c2de40c192aa030402e8b2908962cac1dc873b0fb60c5421c828705120642060c9551652) (ReplayFast.packedGroup 6 0xf541e284c9053a0c0474e8cb1079a360c13482c90f4a07bc6c5821f1b2e367c6a58d390ad22c6c58c85bf042e0c4414081df0fe22c543e183c90ab617741f7818709e23c5c16b83f11e56258c76b8e5f1b8205dc48f89a316b6098c5b48083162e332416941878e96061a10fc3a716560f542648b29078a2c541e38f1716360b5c1e483ef07e23cac14e8f4915d60c0474e89ad1dae17746c18cb10592362c1e682690f4a07bc6a58b191a72156c2df87c302fa15a4587821709ae0c4414081df16560c0474e8eb3163605dc48f89a30ede098c04882c5055e1c4c24040839d6608444d58f491caa087c1ab8ea70c563ae44318315056207b426b808301ca3d021f8cb150bba2c6c54e81a30bc2061a1f7c7d916350f5658d87d9164e1c7c2a283c9162a177416b81a313120f520c3c563163105be0c3816e87b303c442843d596362c542b18b18879f177434d43c9874e2c5458d8b2915ea17745928b2b07721f6450f856316310f1e59581ad15ea13c21d3caf11639085e5c5821714350e4e01d8784870f070c3184365963234e42df83ee86bb087c753434b96362a7434c842e85830b045c14275875209d411b40c995420324169433390422a241f842d796522c7458d8b150bba0b5c3a587d90ac62c6216bcb1d15ea2c6c1a58b27153a2c5458e8b2306662cac25882d7019e255c26883bf09aa1f6434c89dd107217842ad818a86972c745918333165612c41808af508610cf641c898903150cce5788b1c84773c7c11d4317964e27bc54e8b170fce2b5452441c39cbe070a18ac22b0d4a138479543138ada145a182ca0b14010bfe25289a685af2ca416b874b05fe2c7457a830389e22c9217fc2d70e922c7217ec02706f50b864738a3306fa153431842dd96361a6454e85470fce10ba16bcb1b16322c5458e87c30d6e1f640bb42d39b0616745c184b285930f3424d42c39d3a00b215cc4d70f950ac633988e713563c743528f2f1e860b0a156c9cf0ba614ba14acec7055d086e594844712c9046652e8a5b02320af205cce5f146216645c08b27164a129478c8f2b0172026a0b5cd3905e904662d1816a822f179c5d3409b96b6394c1798e69135627e43508357052900f6005803d11fa271c4fb405f8956267a01ecb1915e22ca404d805f165600f459187bf0e761f6c180811902ed026e02f8b2b007a2c9459483b9164612ac04d83011141026e5958b25164612ac1808b2b12aa002c2d787db0e76216442289cb164a0ee4424809b056214dc41e8aef177a2c0c5498aeb12ce25cc56f405f96562c8c180873b00be2ca401e87bf022e08740bb811996562c941dc846b16462bd4209831d0e71045e0058b1700be015c594803d164a2c8c57a846f162e0e741ad8aa681072bd47a482ac80bf2ca402f80cf1645017e5958b2306022bd401e8b2516562ca4591846f001612ac02f8241068624a202fc03d16562ca459283b90d7e2ca4595803d164a0ee402f812900162c8c209846f162e244408c8083008e0d0c1a884bf098a0d1408581171005046658b8911007a2cac59482b9164a2c8c02f846f045e014401e8b250772216439d800b138e20f458b8351097e0d6c553810b043a0464039821b1246233a02fcb2b007a2c945918b29077205e40bd82c9002a017a164cb2b007a2c945918b2908de12ac00580d504820d0c49442c383da0ab215fc16705950ae659582b906022c8a15cc03d164a2cac59184ab15ea0ac2063ceb9018e2b9a15bcd3901ed0ac6592819b164d0abe33887cb13561032156c2ad05950a560f6862b052a0b2a156c57b02cd0a561c3816685271a9411584a51e51088e78e82228503397c336859884cf24f449f87e484c318f479f425386261a8a11dc3131e6508ae49d86a2844724ec79942199d7e3b42108cebd0ce9083e75e8ed0840b15bc32e41f585fa19720f7c56f062d07b67ba864c83833dd40e041679eea059a0f4c08f0b8d078e5788b2a806300c4591411b877e046a0f0c465080907365578218837f094c59441a997762c720cdc293165506663f98b22815b02b444b418f8456088a059c0b310f106265788b1c82fb1cdc58d40af815e2c52067c0cf165505de5ec8b1c82ab241c4f041438d020d72098c1af0285032e06582d6821f168453d410385020bfa07ec5ef031d03b61ec826281970bd426940a5904608ea04dc49102ed02660ef8672812b3924280407395b61c0437f405f8a162caa01ecb190ec200f458c8b2902aa01dc591846b15e22cac57a8aef17821efc342865715d6002c39d805f00f61f6c2d7805700e61bd45fa82050462252c0658301099a0784258825a80e7002c01e85af0fb62ca403d8b1915e22cac02f873b1396055403b8b2315ea2bbc5e087bf0d0a195c5448aeb164e01cc1e284cf115a219414582ed0d7625345ef8847134a26cc052852b012a1cec03b8b2308d6002c04c815903321cd459e810281330a2c59583c50a1502562f9828f0a16038c07e8a6a80e72c9c1268098807b055458b8057165211ac57a8aef17822c643df86850cae2a24575800b0e76025437a8bf5040a08c4125894b0b5a03b40be87b50196170c10a803d03d217144ea809b154e080c03983bf07460622076c155012a2bd458c87bf01da029454486850262189c32b800b0dea253456d873b15de2f0457589c710b2))) (q (q (ReplayFast.packedGroup 6 0x1142ee8859138e29c41d6855d00e61ed45c884e512be1cf2068c0d1066e2c740928b24812b025459383c501a20c04264829c81a32bc458e4095963a2bc4595407b80f6035c0d68cb102122c7400582c9079a15dc58d8b190b7e352c69c856915e6067c5c480470b32397c72481ef0cce19b45188b810aaa0bcc58a82671e32394c04a835705f6255476b8af103fe18ac136407b96562bc458e404d86fa239a023cb2912aa2c64084876106360d9c0848b15163a17744d983b901ae1d2c58d846b00160344432828b036605cc21f86e701aa01ec10e804d008e0b1a0b9cb151632149c08487c101ae1d2c4208a0f05821de4159817309e61ed43c340d1962a2c6429389b302121f04132820301a213cc33c81c505810d9e58e8b25024b2c5458c852702121f044d9812504ca246a18dcb2b15e22c720c1ceb307fa1f2a084c109030600aa187c31d08d610ec246843c82132ca459180d706362c741b38b2715d62bbc0158b151632049442c80d706362cac58e81ad00562c5458c8109093a0c3c567814308590d9e5958301163a2dd457a843086372bc458e430f962a177442c89b30056149c3e18a890a110c0e75984b882132c542ee8b1915120422174c69309810abe472859c81af035c5958af116390a5602e8b6a824b2a24409856481af255458e80d715e22ca41dc869c81af035c5928b15163a0a54092855112aa2bc418084b1092d049606b8b15164a2ca414a8551024a1a0c1df83c5164e29842f28301095e13540d3429581ae04945928683163a255458a800b16362bc459482af164e298417482950bca0efc2588956852b0c044aa84bb095e10cc26a873b0fb21dc2092cb1d024a2ca4578895509e1049606b8b1d024a0a5458a8b25164e2fd4439891a858320ac1604295964a2c5406b81250aa2255458e8af116520f14547412581ae2c740058af1164a2c6c58a895516520abc59382e9019e035c58e800b15e22c9458d8b1512aa2ca41578b2705d22f0409283bf0962255a092cb2700162c6c3ec81250d322c9458a89b30f82216454e8295084d0ba658a8b230a3a10aa166c699153a1c3a160c1610ef208da157c3c509fe2a3c1b34295962a148c3bc86ed0c3d099e1f98b1884cb2c542c184508443100458c41f185fe3c5a0f2c3fd14a9071e1108b16837b1e743d041a7964e29845254193939e2e3206bc9551652035c01581831646064c1e284348327035c5938b15163a17744d9802b16322a2459184b109a210cc26a8859034e04220c1cb1516320cca084cb1513662164084415d9b0634e46cb85171632223c18d40d795e22c72015c0d7165605740d881af164a00ac15789550239057606b8b1d16522bd418140d795e22c7204dccb101ad00ae1578b25013600ac0ae8b19163a2cac1da8183163a2bd419b418396460c3c4188b2908c60bc44aa843f02f62cfa0aec02b03ca2c5205cc7d90d860ba2015cb290306057458e809b0b3239241578b2519620f346c182d304d22c6469c807705ea397c3d286670cda0f1c6e08d9705820b5c7a48af510b23b5c03b8b2516560bc41d98e49162a2cfc05c817b00561b1450b418395e22c7206bc0cb1302035a0aec09b03062c945918955066d035e6c18cb11a720bd46c58b1904ca057406b835e83072bc458e415d9b0632c469c82f51b162c6458a80cb0702099209fc5d10fb616e209dc2410ecd042658a8b190f86149c30381090a121c0c348818302762eaa084cb151632149c30b409b96522c544d98859013607945958955164a12b454d89630ba60ee41668497053a135458c8b1d0fb61d2c5938b150a4e0e543e1896d027e18e45d485310e0606f40e381090e321a440c5409b963a3d245948aeb074e255465883cd1b060b4c7248dc108ea2c5457785dd1366216476b8f29164e0abc78c8b2504d22c6469c8527082a1f0c17a86130f4a057457d8723013600ac1e7807704ce1f947598e9d125a077c0168294813732c41e68d8305a639246e0847504d234e417a87a515f61c8c5928b1d15d62c9c58a8aef16321f0c2ee89b30a4e184c0ae8415074e2cac59483b91e92255425688591dae3ca42cc82af1e322c8c74f830103be28bc209846f1b2e1d2c26a82d701362c5458c8527165226cc42c846b063a034439c86168137397c04d8a7112be0d0c0f887e508f22dfc01d8192874f2bc458e4313999232c418942e98462262434987868197360c69c82f51b162c6406582e90f2a0de46c182650f2a1fec1af439588a62c521b2ceb90b322b9a045cb230602022c1b7832286270f346c18269056e1e92160cd83199203dc6c58d971b3e32c41e682690f4a2c5c58a8b8b14360b0428b42d79b06332407b8d8b1b3e2c5c65882d70f2a29940028201160e145a113c301044d0b5e07b8d8b19622c546cf879514ca040418942af92aa0aba169c26903dd07c6127808f127e0c8a0e5c1cb03e21882157cb1b16322ca459282af16560ee458a8b1d0f86177450f81a885632c542eb886c855f2bc458e42779a960d9458d418787fa061c591421f9b060df41bb818704ed03266c18cb10ad21fc40648b14830f0404472891681072c7457a8b1b1632020c0be82d707922c542ad86b70f8627143ec83a716562ca41e28b2b0bba13245d4863309f626b41ca40839636020c35b8b1881072bd41d38b2b1652) (ReplayFast.packedGroup 6 0x2c79483bf034e0ff418084b11d3e01141cc8927044e023c11482e901ad018e5948429164612c4022851301fe0214109807516aa018c0ce857107b5049e658816b024d050e03d8b1510ae20e405c4135808a026c03d8b29023e025410d80071646048426884c5060212c4658815f0d3205ac093842905d62d5404289d100a20a8410981b501df0e5c1c1832905460a5c2fd80ef0761049e003809b1652047c58e807b164a04846e08cb1079a002c6c182690f4a2bec59180cf1b2e1ea4022821b09a2131476b83c51e520efc1fe83011d3e138478b8eb303c210ec421846b0106146c4d586a103da0b2c0b3821110c618ac3e582630f2a251400180f282432bc458e411f800e2c8c258895715e22c7207fcb23060212c45948045088e14a405f8397070604845d183b281e72c8c10081fd07062e8a04dc07b000e2c8c1b3830109622c945948b1b16322c7457886b7019e10c44ab83bf16361f6434c8a9d1522226c41c85e081031f2c76b82be800f2c544d68b25165201ec02281a303122c742ee8007077e0f441e983c516321bd43e180ff01020d9c079824b0b0a241c3a3885102aa0d843708a6901aa13640f0877514121b34176408180f6001c1df8b29078a2c6459281a3163a1bd407f8081162a02e46a683b519923ca40c48ba11b8232c41e6800b1b0609a457884e11e2e3acc74e8d3905ea1e940418afb0ad2026c13181c30f960bec35081ed0596059c10888631dae18aa079c07b164a068c37a80ff162a1f0c2ee89ad014a08c407980af02c2250413d4081964a135c0a181a701022b645438a810b01035e7598cb1079a360c1348d3905ea1e940418afb199215a404d8263038601ec59284e11e2e1f2c17d86a103da0b2c0b3821110c63b5c31540b98f86177435c89890351001e0228189163a2e846e08cb1079a002c6c1826900f62c9457881a3012a138478b8eb31652255c25884a709523a7458c83b50dea332407f8007061a0c2c76b80d5020a10dc794845d08d2049c15b87a501062bec0658263038626ac35081ed0596059c10888630c561f2c762862f06ea0cc4196804b023d001e03d8b2503462c7458c86f501fe2bc44ab84b102c60ed46648e9d0952129c5a981891742370465883cd0016360c16980951d662ca427f8731092a3ca46cb84d5098a0c4c57d80d71a720b5c13181c304f6001c6a68a9d0269001e69c8d971cbe360c03d8b2509c23c5c7598cb1162a02e41798eb904320bec35081ed0596059c108886316be2d647628ec706fa061c1bb863113160d7c003427b964a177c0d3823681ff2c543e185dd135a1484184860901fe02920b4c98907b208c209acb15135a01ec0d185dd026a058c35c8b4b0d6e1bac07888330b0a14344ff827a82c72c542ee89ad0b1a02bc28c816902c504d658a87c30a4204d4184870283132c9458a8b1d0bba01ec0d18b1b153a17843ec85631631025659483bd16462c5c58a8b1d0312033c2588957077e370465883cd112a331c15b85770736002c6c187a515f60c042188ab307fa3a7c5928eb3062e16646a680950cd2146c0ae8f2907fa01ec59284e11e2e3acc0ff8b2f0f960bec35081ed0596059c10888631dae18aa1decb1716322c9458e83b580f6068c58a86f509de2eba1d9c5eb0262089a1cdcb1700f62c6416e4317962e1f9c58a85d300f6273c54e8317073629221d6c6e1102a2e52003cafd000d0e9e315839590c608421c6c7cb041e087c5b6438783060afe4d5862b057d07c60f88f18857f218c11582be8703239c5198187070d0bbe0ce806c83ef0bbc1de4111822207dc5fb8a6484bb1e6c12e436789aa2b5426842c18f9607942d282c085ab167416a42e19d3a0b821aec90b0cc90d5e0d98598858f397c4c882c68683191c3bb431b87820c2c27c42e9962a174c29642e185d2034c17042f39cbe0d72174ce9d1646239c27482e19cbe0b8216cc4a51e521ffa15fc21104ca0afa16ac8e70c8e1ddc75c42c787c2166209fc13f0b310b0674f8ae6833f0ff40cf427b9632205413d823685671ffc13642ad9e7a099a10bc111042d03264c480c885170c042184235861608d2026c9db009a1ffa0e0cf43038109b67a182d484cf3d0c1e542659e820702108cf4105a9080e78f8f2e83ff39545a441ed9e9207b20efcb810421070e0ef821083672e04338419f8cde19ca0b9c5b71d5104fe4fc8ea8800f001c0e1411982322c5a094c2ad162d04960948b28821304fc58b40ad816202b206bc3110501020e559828080f71eb458e808300f62ca406b8b19162a1f0c3ec86b712aa2c9c1e281770e962a3a06bcb1b164e2ca4231807b008a0f144aa8437071a05ec59f4083963a2c544aa807b0bba2c9c26480d716361f6459483c516462bc44d6829d12122c643e185030ec2268c04184851376246206bcb2912aa2c9c022807b020a2c740bd838d078a13241a68af10539034645f845681930ba411840b99b2e34e465880c906820572052c861014902566588cc7019501ee5958af1163901ce1ce805705060b62023cb150f9a149c4d98264808b011406b81ad163a2bc4595404580f62c74022870716450116594807b163a011c0848b1515ea011436187d90bba21644e3887314e2139448586930172157423f895912b5011602381091636035c03d8b1d0e962c5404a8adb01a2)) (q (ReplayFast.packedGroup 6 0x41e0c181068367166472f8e491d6628c40d981df07fa0b0a0b2c4bb09621bcc0b2863a85db2c8c1a38a1c85d71a643f385a30efd027604e8198810f2c5c6b08d5f034a263400e8ba503420d6449783a1010d0ba63018be907fd0b6e59184b106020c92043c087162e24bc1b98097072e02dc03e8b3485b300f46c18cc703ba1ea403a8a6485af1d2c0d442d396d61e520e3c6f5038d0b2e12283e913a10a1e47385a5050d0afe3cf853e85632b9c2cc42af8a8e08b2156c6e1102a08dc34785fe854718dc659406f965e166201ec03d008d019e033806e85432bc458e40f381ee2c6c6a585bf01e50a5e13487a514ee29345cb42898462179c1d742879b063acc1c0406f80de073a142ccc7162e360c0888795050a09ce08088b484db04043fd87e881f72a2446c80fa84ab28cc04d8b7c846b29d43f242179b062fcc13484410f4a352c58d8b191a7216fc599821684532bc458e41d785ea1ea45668d8303ae15a2102c20503de16c46c1826884431adc58c41e9962e212c66480cb05f2075e01e8d4a824f098c13782831c9102ae14881270b0102a675988e71466087c275406b80d6075a015c047005500f601e8b1c814f02a405580a6831301ec0038adb107a2c8c58a85dd008a243c3a385ad03d2157c3884187877223a2052c07b162a1bd4052404796321d845748b1d030e2c6c58e804716522bc40228b21050e0a240c84047964a2c74023418795e22caa0aac86302a902b65978ae70311011e58c8b1504421aec58c800700f6011c05640e5964a3c5c072818682073c5c5928e5f04c61f2c315880715ce3ae44738223062a07b408181528437084416c826c833f255457884f08313067c0f28188809b025475c862b10c61a940f6815302ce0844026826c824f0b1454b8126843303b42cd8b2e82ab09943ff8154842709940aac2ad02a9078658e803d16321d8458d41a784de201c3e58ae70c563ae40d341618f9618ac79581e110c63ce40b0420f964e3cac252818682c30c540b041f7965210dc21d82890a25069e47381a683c33cac59387cb0c56218c35281ed02a6059c108826d1e7603943ff841903ed050e0c18142834f0ce4475825302c106264d5862b030f1a84431816183da05820b1c9c711fa12120b0c21102ab059c0a9cae90595050e4038106826b26441a082db15cd049e148868d0c5a14f426b4121866632ca053c0a71669047e4d48454820f3acc74e820f06c9040e0b3821104da138479587fe81ff0a1c11a40fb8a4a2dba068c8c101a1031e74e8b230f96083c06384d681e72ccc08840ef962e273c5b240d78fce09ca056c0ad0d15026e75983fd15ad00de4708255006d025652a883b043101d66638d391666041c6638b170fe20d4c0a6407383ba0bd46648b691965019674e838d1645001e0038b2b15e22c72031ce5f16b60d5a005c21104da07c43ff400792aa2ca4003800b00c613c45788b1c80c701140d881af0239002e58c80451652001c22583b9162a2c6c005874b036206bc1b08b1d0e1217743e18b4280172ca400384f115e22c72003c06516460ff474f8cb1079a001c58e80630016360c1348b150bba06b46cb8dc1165201140d8874b00f62c942708f171d662c643e181a91a9a05ac41b8ab30f522bec03983d1078a124c06a8f291dae34e42b480810cd2146c4d586a103da0b2c0b3821110c618ac3e58263061e28fc154807481031e543f1811080eb0a944064073800e2c640328b2300c62ca402281af03620d840398af1163901ce039806516460ff47598e9f000e370465883cd163a018c0058d8304d206b458a85dd0e961f0c0d48d4d02d62acc41b8afb008a0c046cb87a9165206bc0d883610da2111c2278d390ad22dd424f84c500ea1e540888ba501e501d6334851b05163ca403d8b2509c23c5c131808080e7040c5c34065800e2c7403d8b25162a2ca40d881a316321bd43e180650a26091411882b080cb001c58e8063164a2c64594807b034601140d781b106c21b44418853480c72c540038b1d0bba1d2c58d87d90ac62c62003c09b00f6001c59183fd1d3e2c942708f171d6632c41e68b29008a047c1e983c5163a3ca40058d8304d2018c14183611dae02146e08b5506e20dac0b587a501062bec28d89ab0d422bc406781ed1b2e0b2c3d481670422218c31587cb04c61e545b5805c80c732c41e6809b1652047c1e88095163a002c6c1826900f62c6459283c51e52001c591836707fa3a7c2708f171d66011476b8121019e13446cb8dc1028635340b587a515662bec0318b7101aa34e4042856916aa0dbc1b5833b034204443f886690a3626ac35081ed0596059c10888630c561f2c13180fb00e60abc0ff4063800e026c594811f163a2c6403d8b250242370465883cd0016360c1348b2306ce0f140a18d4d02d61e9457d80451dae3ca41fe830109623a7c2708f171d66018c2278389087634e45d1879708d615a40d08e5f01060444076851b070d018e022809b00f62c645928b29023e025458e821b000e2c8c1b383c50242050c26884c506022b1400584b1026a049c214806300a201d40328213036a02fc0774075964a01ec0038b2306ce2c64594811f078a2c7409083bf09b2297c53180cf00ea000c3708153082901d6592807b000e2c8c1b38b191652047c1e2809b163a04840a18d4d1b82) (ReplayFast.packedGroup 6 0x2ca46e08e49077202d476b80b913122ba45778aeb196605dc1db83cd0f76365c13481f514ee11d457d866d036607642a38cc9056e1ea43ca82cd1cbe39245188599100e0f840a1862b16520edc1dc8eb310b226a407586990fb22a74069815b09ae1354567829d079610b40488e9d13860d3c15984b51506266c12b42cd87560b3478c8a890dea136c3ee42cd9dae37040238d83079a09a453b8afb008a151c58b884b19920adc3d487951cbe39245188599100e0f840a1862b059a088c170813e859b151c76b85991cbe37047248cc917e6011c6c1826903de11d43368ae9056e0e04108847303da06cc4d5829283b32c7435b87d90a2a02d44c481770f7626a4574885901d61a6454e8b2901b60b343f4871703b107de0c28b2483e70f3c58e41858a2a21644d48b1d01d61a640d1882115121bd43ee81f7031e05a446988d503e62bbc5758185075907de42c81a31512017437a87dd02d2136c11640b5963a1adc3ec8b29077226a428a8ae9070e05dc3dd88590d3202d44088b8d031e1f94469889f045a07661dc8859163a0e1c1db817702b61f145778bca81d72a7417540e1963a2ca403b8eb31b8226a47248ed710b205f41f2826d09ae0b5202ccd8302220762020c0e107da0104591808d071606c40b88b75155a05ec3578b1700b21fdc18784ed01d60b6c18f820906d20db44aa85b503ee0a92070c3ed00822c8c046838b163a1d2c58d87d9178206a40708563163106a610681a9163101a6258806885c311842ce42a39d662a2c3e5409984de026212acd3904fa2c640ee816b172e095466440c79d66060c063425585460d7a0e1c1c30ffa0262101c2f5179e32ca09fceb30df204fc75c825482af2bec176409f8f9618ac1ca4051835a273c58b82150406014403c809f0207144c0ab40e59636352c46d40c39dae3a741318e5f028618ac78b8eb3038626ac59282f31d72030c79584e10456099417086f913b1030e1318e5f028618ac78b8eb3038626ac59280e5009a030c26b8599020507a658c85bf1e2e3b5c0238d8319660f341348dc11a720bd4041851b13561e9457d8b151cbe07a413187cb0c5608ac13288e71d722b9c179880711b639245568d4a84cb3c5c111821104c90bee31582fb072b3ca45938b251e2e13841ca42ed9d66397c131814303860bb2159c80715ce3ae4473859711d6069c35281f1056607b2160c3e105810cb672f82c713220b0217ecf19164a2c9c79584a507290a8635082a084cf3a7c59183fd0131098669c8b1905ea15a41964213956616643364207901632ca101c3a3139e24c2095cb1b0fb2254c3f68169046d016e4da83450f8e016a06fc12b0c02037a0b1c163000d07263ed8ba883232c9c26483c5053905e65948b25075e06440d782fc80e72ca45938ed709920f1414e89631a960c045918073008e360c4428dc115661e9457d8669163a1c1c7598e9d04c6070c4d58e5f1512293c4d48b1b0d6e16fc0be885b09ae05844c882790bba1f0c29382d704ea2d4c3fc40a181422ca20abc4cd06ee0dbc1a6817902ae072430141db95b6076a0b1cb1d162a26b40b1802b00f6081c5b9886082a7080c109815303e2098413343a79cbe39240d9814305db26ac17643958d420e52176c6a105d90e561ca81ec865b1ea404043099d7202a2037c3e100de201c74f80771cbd0bb61d381ec84a7094c150c21103d9089e4d4832c81cf2c5405d80e683832c8c2588226802f004400b82ec82a707040a9426584ca054a0f6c1ed02a502ae0558b1a84530a841148308850b05ac14240c98d6e0322144c861051102e605c8b1c82d324cc0b44141877208a40a043f188b62ca21f7c9f30c150fa627e81e286a71ba41a942c18582060a1e1c3c304521afa09ac13505e50f6645c88bb08ad0bae29e8bda837b06f417541678d0229f422140f39a7203ca0a9c16702a50f5e58d803d17d50f5658d803d1b0622120b3c22902cd061e114818682ab08a40aa43cf95e22caa17cc22905f10a861508b2a81cb08a407242138452084a0b0c22902c10136114804c841f08a410741038452040a0d3c229034d02b611480ac838308a40e041ed845207b2132c22904c90a2e114828a878f08a41e343cb84520f5a067c229019d0f261148430833708a40cd43b784520eda0c8c22903210f0611484dc84b708a412d433784520cda1dec2290cd50ed61148a7e830308a40c043b3845213fa1d7c22909e10e86114873e873f08a4268439b84522d2a1cbc229167d0e3611484a2871308a452943878452287a1c1c2290ed10e06114869c86fb08a44e843778452255a1bac2290d8d0dce114841286df08a4398429d84520a721b5c22908dd0d96114849e86a724145954187830e2caa06dc0d301b60e7a196c9b5136600c2195c91d0dc2100a04ec09d064901fe2e2892f009208cc03f850681cf0d64119803301cd0ca6544832883971b640e543298a4a11e218ccb1b0d321adc3ec8a9d02fa216c20782c50daa0c62054c8e70b4a02a20f0c37105b5011e0f08046837f21940df431786760caa18acb190f86102a189cb8f16350c3e2f48b1c856312b442441d9900e0ac209bcb170a8e273c46488c503b204da184c4d5053a01e428942f996362a743a585e109e2068c59240eb81d618fc07042c399920ada0efc24f176904860b581211631)))) (q (q (q (ReplayFast.packedGroup 6 0x6cc4d58a311a9a00dc3a58ae917822bac57783cb09aa025c0538cc9016e017a086c3a71e522ba419b40e9964e2ba419b40cd9652033c2f4895515de0f2c57584d5014d02de5948047019e365c6c187a91b82020469c8b3280bf3acc2cc8e5f1c92201c196805e814f21644d487db023e211407889210d2e0e4c3f2409782d607746598cc9179e028a038c3d51a9a360c3d28a7706f2095202fc13f03b100de5948b2507722ba41c04027806e2c9402381af1225005658e8b29002a0a34013802500ee2c6c35b805313522c943ec8ae91636033c4dd8301077212b41b581e7070e0a2c26a8177164e074c3f6816f039618a200acb29164a0ee41a386b5002a2ba41d0405395d22c9459483b906fe0514124802b071602340298b2516520034013837a80a70d1c1d0837500be0cec3e74025963a2f04012403182ba0d52012c031019a0c0405387c315d22c9401584ad048e06bc0d6874b16520ee41b58337071a0094262835b06a20d0c59389b500e224a41208767012e2c5c02983591222043204bc245177a27aa018c047019a06b46cb81af03622c9459483b90602370405387c319660f346c1826903de00ac25b8e4908ea3a7c78c8ed71d660ff4574836b066e0e342628b271e5201c40188025071e0e1405f809712de106c336851b13561a840f6821110c618ac0c18b2f14622bec3d28d390405025e59283371e520ff47598cb3079a011c6c1826903de11d474f81fd14ee2bec391851b012e1e543d48d390405025e76b83fd1d6609bc0c181f48063011c6c18cb3079a09a401582c30f4a2e2458b884b19922c9419b8f2916520dac26283b9071a12b412381af1b8212dc046803706b200c41fe8eb31d3e0f340238d8304d207bc72484750e46146c5948b251dae0eec0658e5f005a16640c181f280631d9c4888027006203a41c28033005208cc1ed8439012e02dc0fd8816817f397c16e802f915a1ad2012cb2516520ee41c6836b098a01c4015808d006e12b444082db0a1e00c412083690ece009c012802f025a2722038cb2516520ee40158047011a00dc256814700e2073c1f381f90892111405f40cd964a2ca41808ae9030d029e0538301164a2ca45748186814f2ba45928b2907720b5c58d80cd014e06bc0d888ad0d6903360d781b100562c9408e848f096d029e72f8599008e0b5c1eb8d4d035a365c6e08b291d3e00ac0468b25095a3c6476b8e4908ea19b41808247014e21143ed81c915d22bac57786bb066e0f2c5938f29018a033457d802d04ce26ac35081ed0422218c3158183129a0d0c2618344814f2c940158047095a0c0412385991cbe370416b83d71c9211d43368d4d035a365c74f8f191b063b5c6648bf303ba0a5c3d48afb005a099c4d580a706022164594802b011a2c9425689c7024a1af435d894d12aa12141e583431255049658b83010e962ca459284ad005605dc574821d066e0f2c593835106860d6c553892900a604ea053c1830c56034c04d8ae7100e029c04040cd9b060a5c69c827c818b273c42c853709aa06b43a58f391e76277c4b88a6d02b6168c5168a350dc6232c1128150814f34e45994037964a12b45948ae9019a04940158b1d03ee2c945748b19041a2f0416b8b1b16520ee45a88209041607940158dc1008e360c69c827d04d207dc0db8dab035a365c53b8afb163a06bc0d88b2515d22c641068bc105ae2c6c08e8e49014e397c518859903de0c443918d4d15de2bac3a58b290412082c2568f191dae0314383830106d60f2408984d5098a3ca412a87a90f2a01bc1d38f3b006e10243e8815b175228d451584670d7a20bc0b440c580562c740fb8b2515d22c641068bc105ae2c6c59483b916a2082410582231992072418085a106d60e3406242239e323b5c01580471a7209f46c1826903de37040fb81b71b5606b46cb8a7715f60c4458e81af03622c945748b19041a2f0416b8b1b023a392439180a71d3e00b413389ab0b32397c6a684ad01ee2ccc3d48081100e2b9c04a862b01a60d5437c859d0602044c3f882470341079658b89cf108a072418086bb0b420dac1c68b8d018904961458b26819b2c7402381f7035e06c45928ae9163208345e082d71636047405385991cbe34e413e8d8304d207bc6e081b71b5606b46cb8a7715f60c4472487231a9a3c6476b8b231d3a086c383802d13563acc0518cc901ee2ccc3d4808100ca201c3158ae70612034a051c9cf108a028c0e440c5824a131405fc803017d029e0158b1903ee083458e8bc105ae2c6c57481af03621d2c5928b2907722d44104820b095a0c744ea8077115a2e1c1f885a116460d1c1ba8241039205dc0cc8323019a2c5c10e80c5014e0ad20b9ce490c8e0d040b98e9f00ee1be204ac09503ca2c8a10cce490f06086c74f821904cd086e59480770e0e06ca0fbcae9164a2ca41dc838082bb05747248aab0b3102fe59180bf05b507d631582b30b31076631580d2807b34e417a8b190ad2076401e85b116361e542df8acc83b3360c13040759b2e360c03a81d882a71a940a941f38c560aca06bc513045e0a7400084d51312035c11840f987720e1c07c829c81e703cc58c41d9998e2c5c2ce827302b9034e78c8b2504460a4c10d81ec8193068c37580c8816b2c740f9870703ee14544d48047163a03ac42c826d0fb2360c2cc8e5f0d6e) (ReplayFast.packedGroup 6 0x98c74e804d164e011c0d68699163a1f645e08d971b8206bc0d88a9d1cbe00542708f2915d23acc76b89a90b3221644fb80650c560ce435081ed042223ac02f811d04420a6c3148ba91632227c36c86db16dd017e02381ad1b2e370472f8ed71c922bb405440279e2e26ac0138394809b2c642648ae9009a2ca41e2829d06022c8c58e805f00ee0054544896302962a7405180730992018458b804d1652001c57483c5053a0c2c58e83011646017c03b8a9d014600540d186b71782052c3a581af0ece0b5c18e8911048a08343d887c31546188c4dd818505ca05a422582c50656029a039c3bd06ee2d4c273816480bf0134594800700c22c5c2648ae9078a0a741858b1d0d6e2bbc5e08301164600540a58079153a068c02f80a1014601cc3a5876705ae09143d887bb15461a640b4812b058a1b8418c881f10661c5c36788dd0a7101ce2648061162e0134594800715d20f1414e830b163a2a7403c83011782017c05080a315d213241de804d16520f1414e8301164600540a58b530bbe001c0308b1700f20c2c58e89631782017c05081a300e60be437a885117c1028e35b87d90e2901ce0be823680bf02d4591404d808e360c0308cc917e609a42648ae91d66005476b8f2b165202dc1e28e5f053a2c746e0896306022f045758aef16463a7402682d70f761f0c65982c30f4a020c57d8073002a011c0038061162e01e479580b71b82360c6648bf304d22c745e0804d05ae1f0c65982c30f4a2bec04187bb0f6206b46cb84c915d22ca41e2829d06023a7459186b715de2bac1858e5f0b7e212c7598ed70142352c05580cb1a72039402f80630f9604d44c8862b1d720ce4143816111d607c415040739c9206cc41089a90b3227dc0c784810b02028c0d3404d8992011c5748f2b16520f1414e83011d3a2c8c00a800700c22c5c03c80b7163a2bbc575830b12c637042df8d8319922fcc1348eb31dae0ef41bb8b531e2e03040508d4b08821e940418afb1a7203cc13181c310420ed40b289ab009a0bcc13c885900e6227409140739b8200540238d831a7203cc03940c196460a744b18015104226a41da88591512059411a87e51386227c3f58681113a110c539817f0fa622aa05bc4c915d22ca41e2884f053a057c4b1830116462c7435b80770fb203444fb406189922ba459483c5053a2c7403040a78daa1b6c2ab40a3800e2c5c4258cc9008e032a038ca9d162e17a42a380db026d017e6a58d39042e05b4076405388e217dc1df8b52806f06f415640278c561664032401596322ca45748015164a0ebc0d88027063605e2013cb25075e06c400a81af06c2009c58d8b1d076e1f6435b844b077212b4015882d10b605d40bc8011061608fc07f860d045206441f5826b0d3203e41b14027964a00545748025875e2c840d881af06c1005658e8b251652005457483b6802b014c01b8cb3079a011c6c1826903de39245928b291b8211d41dc8027002a3a742568f191dae365c02f8e5f0b3219b405187db12aa01840cf83c906ca2bac5778025164e3ca406280708147014c75980151d3a017c2cc80271c92397c4038ae71d7200dc65983cd008e360c13481ef1b8211d43368d971e323b5c16187a515f600b40d98143135618ac0698dc116463a740238ed7015234e451c407194ee055a02fc01516462ca403b8d4b006e32cc69c8569004e3a747248dc1008e360c1e6826905921e9457d826f1b2e014c7598ed700be18ac3e58107043e191a02fc01516462ca403b80371966011c6c18d9704ee3c6476b83cd04d207bc7248b251b8211d416487a515f61c8c74e802704de070c4d58b1b13761adc029820f01c2034a029c01516461c1a01bc5dd0f862c94594805f164a2ca46e08e49002a2c8c01b8cc917e6011c6c1826903de11d42ee87c3004e3a7478c8ed700ee397c2cc8707078e201c3368eb31b2e2b9c75c8053004a0b5c53b8d4d15f6086c01689ab028618ac06980a91a722cca02fcb1b05ae25541d74053964a2ba41d740378bba1f0c0298b28804f00545918b25004e00dc65985d3163a2ca43e180538146067a01bcb25006e2ca457483b6806f365c013801516462c942568b1d165217a41dc8dc1007a35346a5807715d202d408f8353164d009e5948b250772009c5748380804f37040238d83035a365c012879505861ea2012cb250772216400a8b23135212b46d581010ff606e406083a907c500560158b25008e009458e8dc100a600dc3a5805f0d6e1f640bb87c31966005459484ad12aa03341458b26802b2c5c66480151096032a00ac02b011a009c00a8e5f00a639244038b1d004a017c0388bc1016901c676b802500a62c740158047011a009c00a87071d6616647248e5f006e360c02f86b70e962ca406787d902ee1f0c65983cd04d20b0c3d28b8914620b043158f191b82365c10284750cda06cc4d582fc80bf2c940748d4d006e1d2c0298b1d004a2c940668cc900be077405b405f8056011c0468027002a397c0298e490b32009458e87071dae3c646e083d708ea19b45928b29019e365c0388afb14622c6c037810d1992017c6a68b29008e033c6cb8dc1164a360c79c8f3b084229bc3db8b6b0b3a1fc469c8b3280bf009458e80530056011c0468027002a3c6476b8e5f0b32370472483d708ea19b43838b251652033c6cb807115f6)) (q (ReplayFast.packedGroup 6 0x158c00381a9004e2ca44dd86b7000602341808065005e39241f689e500be03bc189402f80ca3a7c01783fd06022c745e0874b035a1f642b18cb31b2e37042df8036805f011c6c18003110a2c745e0874b035a1f642b18cb305921e945c48d97009a2c9c59481af036216fc7948ae900ca011c6c18d4b110a370465982c9156609843348d390ad20ee41fe801509c2001c7598ed71d3e21ec28d8e4904de1f2c31583390d4207b410888eb01360d0402c80bf01c9000e0138b2915d22c7403b8b23000606c40d78041077200ba020cdc1008239245948b1d1782009c03b8b23019e1f64001874b0ac632cc6cb83fd06023a7c2df80379e2e011c6c183cd04d207bc23a804d000e3acc76b8d3916ae075c3d28b890e46146c4d583950c561f2c13780608007370400a804d164e001c5748b2900822c7401380771646033c37a89bb1b2e0ff4180808d09623a7c35b8bc11c9216fc1d78003041a06a43a38037196626cc5d980dd0fc100de0238d831a7209f413481ef08ea3c5c02680071d66005476b8b5703ae1e9457d87230a3626ac1ca862b0f9609bc3ca87fb00be2232001c04d164e2ca40238027000e2ba40208b1d00ee2c8c258837707a60f441df80cf06ce0ebc00a86f513760c040468a8903aa074403481490576015c4888b1710aa00dc0e2800300e20f6c4954057802a0104544804d164e011c0138b29000e2ba458e8077164612c41bb83bf075e02340e88149057601a40ea80cf06ce1bd44dd8301044e015c42a81c500e1015e1e983d116460234258846b162e01e402b839d0bfa035403f40718dea2a2442a8037057e204c0994041963a01045918301004e01345938b291376001c02f801708d62ba45e087d9168223b458b80ef055d017e0268b27153a2ba400a805f15fd0106594802700ee2c72013c041002a001c58e88ef16321adc5e0804d164e2ca40678b230346009c54e8ae9030a1f6437a809f106601c4050834b0a8a04aa038c7d900e2178c430409f802a001c0208b1d178201345938b29019e2c8c58c818511de2bbc575802715d2215c3bd8773159e1f7c03c809f00c5028603c809f955a0854081406381d6005437a87d90d321adc0d18a9d069618a45f08545096a241c428812b11ba260c3708b0a8083009c0268b27153a2ba400a86990082068c41c8b230c960e7a020c047000e010458b8dc11b0633245f982691632018c58c804d164e00540038041162e01e458e80eb0fb22f0434c8027153a2ca4574809f163201345938b1d17822ba45948027075e00542588b23034612ec58e80eb0dea1f6435b88590a2a2a244d4813d104205a40bb84710d021b7413a409f86ee0efc2898245155a02d4591839f06ce0cf43254063975a1e9457d8b1d15de05f4575804d164e1a643ec8a9d0d6e18a4390808310962ba45948027075e3c5c72f8eb31dae02e465980cb16b6018c07289ab00e70b1c04f4041963a01345938a9d0a8e02cc3f38699163200545758aef0d6e1bd438787170e26216434a8b99159e2152013cb1900821664724802716460ff41808e9f009a2c9c02381ad0d322c743ec8bc11b2e37040d781b10e96397c594801509c23ca45748eb31b063b5c37a85630a2a32cc1e6826903de11d4336851b00e6004406b82c30f4a1ea45c48061034d01ce58e81ad0fb2010442c804d164e01c400a8a891782145416b87bb01d61bd40138b230602001c046874b03521a645778aeb035e2dd454e8767122201cc0508b1d0fb221640268b2700e200545e082d70f761d2c2b18599004e2c8c1fe8e9f15de2bac54e8b2909c22ba475984d5159e0f2c21688c903d1028630d815b0ae62f1c419822d0076053c459897510d21aaa039c859164e005411886eb1026062c58086aa8083009c0268b270d322c743ec8bc1035e2ca400380151632010400b86f505ae1adc4888b170bc62a742a380b30e1e1b641444027804e2c64032c301000e023458e8bc10e9606a43ec81af036201345938b29002a0614075856306c2019413580730fb2005412289e50bc60322039c513141901961808007011a2c745e0874b0352013459386990fb206c454e8b2915d200541cd8513023627940774061809a2c9c34c8dc1163a2a74574801516321e5407581010ff62514213805f90660efc1cd4027809a2c9c00a81a3163a2f0469c805f004e241c03981b1035e01345938b2900ca0d840308b17163a2f0469c805f004e258c54e801515d2001c556851307361b4413582a5138101ce5f086f5163101960268b27163a2f0405a8b1880c30134593801503462c745e08d3900be009c483870d133a266474e80471b0609f413487a5171206b46cb87a91b82020c34c87d915de2bac0d781b1153a397c2708f2915d23acc76b8547119222a4226870f106604e414889450a361e5413187cb0c560ce41ca811d1c9216640d3405f963a1f6407b82f5199232cc10184ef0d822ea2013cd39009a2c9c02381ad0d322c743ec8bc11b2e37040d7874b153a2ca45748007002a360c3d480271632247c3ca8a65030a03ac2b181010ff623944a28cb3147204bc21388330a2e0b741df839b168e331a013c0471b0634e413e82690f4a2e246e08083004e0134593801503462c745e0811f147202e458c40279d3a098c0e18047035a365c6e08e5f009a3acc76b80271d3a) (ReplayFast.packedGroup 6 0x4c0068eb300023c5c76b8aeb15de002c00a8b2703462c743818b17139e17a4000839f070613541df87db02321bd426c8231051203d436f876d02ed002e74e800b049600540d88b1d16520c341d98b2703461c0c0018d4d000e01e458b89cf1b82000458d87db0dea08c443081170512150427a80f510e232cc16c8d9706de1334392877b077e09ec593400b84c6070c4d589a910b203ec42283950dd618ac5e882b8800300040228b2900062c6c57480248003011c01481ad1b2e360c0018d4d1a7209f40058059164606bc1a384ad0002091c3b38241011606845cb87a91b820a5c57d8eb31d3e003c01185991cbe0f5c72484750cda0ff428d892906e2005417f8ed715d20cdc5938f2900ba0b4c0d34001801601645918029035e0d1c2568767048224a4046802311ea06640008859163200545448b1d16520ee4261890f0e0600c458e8b190052002c0d78b290772005437a8b2715d20e5a018c9330462147c13882cf15d22bac5778975142611645088a150562235401d86570f7625ac4bb825d0b9500a6005805916520ee4591802915d20e0a014c02900b20c04591402995d20f0a011c05910f5003e005805916520ee45918ae9001e004c0d88382801f0164591830100b22ca40058b2315d20f0c35a400b96520ee40018b1b001a003c0bd800b08d6017a005c05916522c8c06780290b32397c00183d7002a370472484750cda2c645448045163a004400782451a72016474f83d51a9a2c6c0238d831dae365c0198b171992212c48881dd16661e943d48afb010200b410c880715ce025431583390046258c031890b121e253438180270cf63cac18a80310015008e58e8b190052000c58d85991cbe0f5c6e08e4908ea19b40238d831a9a34e40198cc9166607746cb87a901020f543d28afb04323b5c02c8e9f005a201c57380950c560ce4591806500c2005458e8b190052000c58d85991cbe0f5c6e08e4908ea19b40238d831a9a34e40198cc9166607746cb87a901020f543d28afb04323b5c02c8e9f005a201c57380950c560ce4007804500222c5c488884b10b22c8c51f8023095a271c2618485013a0c844d9824f196622f407183a502ba080402d803f06aa007417b804c80cb026c02b8ae9066d00c6659803080c72c640018b1b0b32397c1eb8e4908ea19b40238d831a9a34e46648b3303ba1ea404083d50f4a2bec10c8ed700b23a7c016880715ce02543158339002a2a240228b29164612b404d824700ae01341e08303010e1be43f8827910161672030c05906022c8a019cd970052166472f800307ae370472484750cda011458e805916522c6c0bd8b191d3e2c8c1ea8d4d008e360c76b85e900c200a458e80591646370459482450772258c5748373053a1d2c26489631b2e166472f800307ae392423a866d1632005454480451a7209f402c8e9f16460bfc02384ad1a9a360c76b8b271e522ef4019406188aa26cc659816b007a1e944038afb15ce00b410c80950c560ce418089cf00b22c8c1c885e91652255422a8b19147e0ee425680031636005476b86a9053a0f741f480570686026a019c3fd048e3acc14b851b15f6069c1308cb31016149c0314029801a2ca40018b1b02f6003c1dc8ae91361008e5948003163605ec007800d0772008c57489b0804700cc02c8b2900062c6c0bd800f001a0ee459184ad008a0a3c032805916520ee40238b23008a2c74147808d1632005454480230066000c58d817b048a12b442c8029136a0e3c1c280d909860b7c44483051426242c487894d142217cc38180611652000c58d846508c626f438d40618e8a009c2fc8b2702be1a240cb83a900ce06940d58251012608ca014cb290772011401480031636018457486d080cb0c04123820100c611ac02f406380b22c8c1fe8e9f1d66000c1eb8e491652370423a8d4d1a7209f40238d83019e365c1808045095a091c14b8afb0e46146c0468b19002a2a2476b8e5f005a166442c818312ea18ac19c88d30f6e2e5c3d48795100e2b9c04d805715d20cda030c05916460234256801507be0c7a02fcae90f7101660b18b19163a2ca41dc8059162e000c58d88591352017c42681410eb202ec2e0405f80062c6c1ea80471b06370402c8cc903ba2c74594807701061e9457d805f04363b5c00a8333162e212c65980cb1cbe39243838599146201bc0a1862b0672201c7598859135203ec13683b9095a365c044859d0df204fc02b804d05e22ba40cd839705160d4c05d8e9d10be18c41978ec50c5e0cc408a810a80bf2ca40018b1b15d2009202ccb29095a00541dc89cf163a01643a58955149e240c4838353164e2c64422870307de2e3202ccae9075d015e794800a809b005411d81531e561384129403785562c52017c34304b5000e58e8003005e2c8c383402f800600544e284b115d20a2c5944027802a1bd4345400b91d61a9400581ec80072c6400187d91639000e0178003004e01345948ae9002a00dc591839f163a135435b89bb07b2215a01bcb1d000601345938b2915d20be4013804d164e2ca44dd86b715de2bac5e080368083005459384e11e52011c76b828501da1f2c31583390d4207b403a8211026a2cb2017c02f16462c743ec8027009a2c9c59489bb0d6e2bbc5758bc10e9600de001801507b2215c5678062805f2c745e0874b0fb2))) (q (q (ReplayFast.packedGroup 6 0x774041851b13562ca40678d97000a2fcc14b8afb000e2c6c16c8263030618ac1ca401f81360552008c01b00162c8c003808d09620c0419283691652000c58d846b009e0c7400f801104be26cc096895506ea0cd416882e7006a082c0da401f9652006c18e80031636013c0d880070ece035412280490de202f400f8b29063a06c40018b1b090e12245c3401f92aa2c5c4e78b1d0fb62ca40058b2309620c04003808d101a0054145829d164e0efc5778b1915d6265408c870b031a071a00dc0151652011c0058b2309620c0412d84c9164e001c046832506e2033c6cb83fd000a3a7c0008f1700060f5c1ea8d831dae370400d8b2900162c8c258830104b6001c0468325098a00143cb880d00062c6c0b88017033a007c476813104660c9c1ac804b00da0a6200fc015163a2ca40058b2309620c0412d84c9164e2c6437a8dc1000e0234406824f0f2e001458b8cc70bd21f6c4e7800f064e007c0018d4d00162c8c5948047019e365c6c1800517e60a5c57d83d503ba2acc0038171011a12c4180832506760cd4264836906da1e5c0d083fd1d663a7c0008f1716363b5c1048d390b6a2ccc08886690a3626ac1ca862b0306098c0938348803f037c13f84ed0b52150411886eb132a15f200dce491366017423a8cb316d605ac53b87a915f61e54391826f0132060c4d580138c560e52007c00300162c8c594804709620c0412d84c5000e02341928b1b02e206741b4836d101a01a40358209036a14a42da847d053100166e08b1900060f5c0058b23001e001c180804709622ed41218e4908ea023404e89b5049e2ca40678d9707fa3acc00a801f0036214c2cc800500423a7c0008f1707aa360c76b8a89065215ac4a28cb314ee05ac57d87a90e461e5428d826f13560a8c315822b04ca026c57388071cbe2ba41ca8b29078a002c59184b100062c6c45681810ece0c7412c400f9632002c5918013011a003c58e84b11652008c00583011645008e04e84c3121e2ba4422802705162c9a009c00f163201ec0228b150042006c0058b2309622c7400a86f506020624430801312160e6454d401380162c8c2588b1d00f60c040c480150dea278c052802a801f003c58c800b16460c0400a8b1d00f6271c37a80450042006c0058b230962062443083990016005458e807b0dea0114010801b164612c4242894d015e023c493400f8026003c011800b1646023466484b117e2005400f801b10a6000478b8ed70016011c6c1800307aa35340ee8ab30f4a2bec1408e9f1632365c3d48d391666020472f8b5b0b322c8c72488070159004e58b800b164602342588b2900062c6c00a8b19002605ec1468039017601541478a89004a002c1808b22804b1f1c0ef84788027002c59183011632002c591808d09622c7400a809d136a0e2c261890f15122ed4009824f164e0b3c01340239e522ca40058b2309622ba4145401380162c8c2588b29104e0c0411c400f80162c8c0678b288017002c58e870680172ba458e8b2900062c6c0058077163100365948513000e12c40468301071600c41ba400b801e005458e8b19001a2c9c0d1800b1cbe37040038eb31652000478b800307aa2c6c0238d831dae26a442c8a8901f600943d2808300462bec5ad8029162e2ab428986f5002624cc07e851f16de227c44c88a301220a74325869109ae0d5c4d583950c561f2c1318e9d096202341c580308027005458e800d164e2c64003800b001e00a458b86f50026365c594800316362ab42898dc1008e360c1ea80250f4a2bec72f802316b6020c42c89a901f62a2441081a3000205a43708033000e2c5c4258cc9002a21644d480fb1512397c75980011e2e000c6a680471b063b5c34084d704ea0d5c29386d7135632cc69c8d61072a02245bd862b058e2644063403388e2014c0e6848b163a2ca40058007001e000c58d8b19001a2c9c0148b17155a144c023829d098a12fc00a86f5171a270c1d18aef15d6004c6cb8cc91b82360c1ea80250f4a2bec72f802316b6020c0b88eb300023c5c6a68ed7156e2d4c4c781af0ece0d843688d39088e0a94154829f166623cc3e787f106763b141d8835703fa26ac2ce807280630ddc0d7876706c208f418b86c88053005458e8a4f108a1bd40784025802a21644d480fb1512208458e800102d607746598cc90ba6149c31b809704ea1b8434080528047005442c8b19135203ec544800d164e370458e80031a9a011c6c186f50026365c3d48795010204043fd82750a4e147c0c980368027002c0038b1d1652000c58d81ad00a213345c682e30769003e00a8b1d1632003459384e11e52397c6e080071652000c1ea8b1b008e360c09089a910b2084c07d87a504da20fc57d800f0f2a1bd43d48b8d00a2365a007ce5f1c9228c42cc8b1d1652000478b800316363b5c03783a6801b2c7459483c509920a744b18a4f0016000c58d8b29078a132414e830b037e0354180896308c62c646e08015001a011c6c1800307aa353466481dd0f4a2bec0418b1b162e001c4258b2900020054556824d1c920ccc6cb89a901f632cc01b87a9029a09b4040859d018500361a68389039a05645a08b290002000c58d801513522084544823502ce0ba2005cb191b82011c6c1800307aa001c03c8cc703ba1e9457d8083002a06c458e8b29061a0ecc5938b170496) (ReplayFast.packedGroup 6 0x253407e851f151228fc487830109c212c474f88610b3225d44538e5f100e02b47948ae9051500260058b230602001c2588b29002e06c40428008802f001c00a8b1d1632004437a8013129a09140058b23060212c45948513002e001c0098b19163a005400886f5129a002c591808f011a2654057401796aa0cfc1a1825b035e2d143b3401380162c8c1808015163a2c6400886f5000e12c459480170032005c58e85ed002500664e38861090a26d416d869f011a02143858045046206544aa82450ece0b2a00bcb1d1632004400389c700162c8c1b8883d03b60d0c594802712aa09141ba401380162c8c1808b19000e12c458e8a3f125627aa008cb271652002c59184b10021003e594800b164612c4574828a801b2c64006800f164e2ca40058b2309622ba4145400f800e004c487800b1646003c046800516d6001c58e801500ba130c0f04013802a2c7437a8005000e2dac00980b113e2203c1fd4013802a2c7437a800516d6003c118800b164602340058b230602004c00a805c8027001c0058b23096225ec0f58939064a26d4167400f800e002c59184b11652011400781b1060e021412d83431271003e0228015163a2ca40028b1900f61bd45b58dab000e002c59184b1060206244308ae9001e08c412282cb06ea06ec1a18938801f001c1ae8014801b005458c8a88801300bc5aa4007800a011c0058b231652000c6a68d83019e365c0048cc717e60a5c0038dc115f5001e0078b2900162c8c02384b115d20a2c00183d7000e00341c58e491a9a033c6cb8d83000a00246638bf3052e199c1fe8eb31d3e000478b8ed70e4609bc28d818305f5003e6e0804700162c8c58c8b29019e365c6c180031a9a002466381dd0f52020469c8b328013002c5918b291b82001400481a115d2005458c8a8909620a2c009400995d2002c5918007001a0e1459480050226000c58d838f00321f5c004807d09620a2c69c800e8013000c58d84c50011004e00183d700162c8c003800d0716392423a8b29008e033c6cb83fd1d66001474f80011e2e353400a8d831dae34e413e8297172e2bec3d487230a3626ac1ca862b030609bc3ca820704c1003e0008f171dae002c59183fd1d663a7c00183d7000e00341c58e4916522c6c6e084751a9a011c0678d971b06001413e829715f61c8c28d89ab070a0e3c1bc811303f62cd44c68b970f521e5413781830c560e52006c00b1646001c0468301000a12c4594800316361e5c4068325003605c400b82a70532003c4768aad00f204c4006823306b2137c02582ee801f002c5918047000e0234406801b053239d40018b1b165235340678d971b0600140078cb3079a0a5c6e08afb07aa05ac55983fd1d663a7c0008f171dae0b64334851b1356004c3158183165e01d40ff401380162c8c2588b290002004a00dc0031a9a002c5918b29008e033c6cb8d83000a003c65983cd052e370457d8e9f1dae392400d826f030618ac0008f171dae002c59183fd1d663a7c0238d8300060f546a6800f196605ac6e08ab31652033c6cb8005079a0a5c57d8e490e46146c4d5839500162c8c59484b115d20a2a00dc00b16462ca402380cf1b2e360c0018d4d001e32cc6e0826080270e54008c9550515003e007801100162c8c003808d101a093c00a88590eca2c62007c00b164612c4594800f15d20a2a007c0031636002c5918b29000e006c3a5800f198e2ab403c8ae90019003e0058b23000e02342588301064a2ca412d833b066a37041b88797000a000c58d8013001e11ac14183488037006c0018b1b00162c8c5948007155a01e4574800c8037000c58d800b164612c458e8b2906022c646e08b270f861774003808d064a0dc4406824f0002005458b8cc70fb625540bb8aeb15de004c2358a89021e04244e78a99057a04a45b0861d114a210a009c0031a9a002c5918b29008e033c6cb8d83000a2fcc14b8afb03ba1ea459383fd1d663a7c0008f1707aa005476b80830a3626ac1ca862b0306098c3ca8294802326cc00183d700162c8c5948047019e365c1ea801111ca29dc00d8dc115f60c440d781b1000a12c4180879703420ff40038eb31d3e000478b8d4d1636360c76b8cb302d61ea43ca86690a3626ac009801711da03544aa8105072a0104315859b03062cbc03a81fe8027000478b8ed700162c8c1fe8eb31d3e37045948047019e365c00183d50022239453b8afb07ae0c446c18cb302d61ea43ca86690a3626ac2588e4915d209bc1458183002500466e08005008e002c59184b106021e5c0d08b1d1652033c6cb8007011a3a7c0008f1700060f5c6a68b1b002a360c76b823300220a3c0218b191a723924544827d10b226cc23a8975052e32cc4698afb007a15a45b58723043209bc3f889ab0306167431581730136015c574828a80232ca40058b230962001418087970466004400f89550515007e003800500162c8c25883010f2e166400d808d0042005459384e11e52397c00d8dc100162c8c0238007011a12c4180832506e22ca40678d9707fa3acc0028e9f00023c5c00183d71b063b5c00b8e491366017423a8cb316d619b41e6816b08e6146c3d4802d13561e540c186a1100e18ac573801e80431d9c01089b301cd00866e08021196626ca010c0011e2e3b5c0058b2307fa3acc74f800307aa011c6c18d4d198e)) (q (ReplayFast.packedGroup 2 0x4003800b16462c745948015008e360c0678d970f522c640b581dd1966332466385dd0f86003c5748079164e1bd4272800b164612c458e8b29048a1af40e4837c8003000478b8ed7163a003400183d500162c8c59480cf1b2e28845c583d7062200247248723163237043ca8783000e005400886f50026) (ReplayFast.packedGroup 1 0x163a078c003800300020014023800b1a9a360c0048b290016033c59140099b2e1ea469c827d172e2e9400e81c0800f002c5918301008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004000800a000008000000000000000000000048000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004000800a000008000000000000000000000048000000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004000800a000008000000000000000000000048000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 87, 90, 183, 205, 207, 219, 234, 251] 0x80004000800a000008000000000000000000000048000000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

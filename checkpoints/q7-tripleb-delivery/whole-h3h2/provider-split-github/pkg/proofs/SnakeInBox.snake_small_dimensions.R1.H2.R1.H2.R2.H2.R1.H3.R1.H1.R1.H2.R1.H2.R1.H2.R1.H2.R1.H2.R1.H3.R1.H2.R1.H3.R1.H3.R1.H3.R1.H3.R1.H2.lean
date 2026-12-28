import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ca1a432825) (leaf 0x1428d4))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xd9dac248)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0xde1ac1782b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ae0e264)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3ec798db)) (.fork (leaf 0xda1ac3284d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf1ddc256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbbd702de)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x125643274)) (leaf 0x1be3746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f63d4798e3)) (.fork (leaf 0xe21a432849) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe45c1380)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3945a8a5)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13683c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x12620c09803)) (.fork (leaf 0x1e61ec39853) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xff5f73ec)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xcad8e240)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x133e604be)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239454869)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x144858))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xdfdb824c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xde1ac33863)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x110e1a268)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x4e01c)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12e82c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc357f2fc)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12c651278)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf61bc3582b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xea5cd252)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb2d5e2ba)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1388c0)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x13e25c0f817)) (.fork (leaf 0xf21dc33857) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1318b2)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd259d338)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1408d0)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1438d6))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xdcdb2362)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xee19c2b847)) (.fork (leaf 0xf61cc3585b) (leaf 0x2b5))) (.fork (.fork (leaf 0xb615429843) (leaf 0x10de14266)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x10ea1b)) (.fork (leaf 0xe21bc3582f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x9611421803) (leaf 0xf5de4258)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xbfd782ee)) (leaf 0x10e195)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x128649276)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e638c69873)) (.fork (leaf 0x102169) (leaf 0x1478de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe75c7250)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8d3)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x13783e)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x13a2340e80d)) (.fork (leaf 0xfa1d439865) (leaf 0x151872))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1025fd3f8)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xced96242)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x136e664ca)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 26 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 19 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 9 1 0 (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e23bc738cf)) (.fork (leaf 0xd219c32829) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xe25bd24e)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3545a895)) (leaf 0x2022043e879)) (.fork (.fork (leaf 0xb215422815) (leaf 0x113e2026a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x73066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xae12423843) (leaf 0xfcdf225c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xc758723e)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13065927a)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb6d66234)) (leaf 0x11718f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12163b272)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x14227c1081f)) (.fork (leaf 0xee19c2b837) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x132834)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd5da4346)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13be704de)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 64 [62, 60, 128] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 6 1 5 (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdbdb035e)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x20230440841)) (.fork (leaf 0xfa1ec3583b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10ce12266)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0xda1ac2682d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf3de0258)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbdd742e6)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x126e46274)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1d21e434865) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe65c5250)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba354668c5)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11762744c)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1322240c809)) (.fork (leaf 0x1e61cc29833) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x130830)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x121892)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x134e624c2)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 26 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da394668ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe0dba24c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023f44087d)) (leaf 0x1021fc3785f)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x111e1c436)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x5a034)) (.fork (leaf 0x10116f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef3dc)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x11f80e)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13d84a)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61ac2582b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x10813d) (leaf 0x12a8a4)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb4d62234)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11f637270)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13a26c0e81b)) (.fork (leaf 0xee1cc33837) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x106605262)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd45a1246)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13ae6e4da)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 63 [64, 55, 47] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 3 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23a473869)) (.fork (leaf 0xce18c23827) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12689c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb215c2a853)) (.fork (leaf 0xf61ac2d83b) (leaf 0x2bd))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1348b8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x5)) (.fork (leaf 0xde1ac3382f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf7de825a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x11e80c)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12a64d276)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf61b43582b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x129822)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb0d5a2b2)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x11b62f26e)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xba1540e815)) (.fork (leaf 0x1ea1e43a865) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1035ff3fc)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd0d9a244)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xce19431843) (leaf 0x137e684ce)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 20 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [60, 50, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1181ef)) (.fork (leaf 0xf21a433849) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe35bf37c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c4f89b)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x114e2226a)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1e61d439833) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfe5f525e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x120810)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x132e5e27c)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23dc798e7)) (.fork (leaf 0xe21b435865) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12b8a6)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb8d6a236)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12363f272)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0xde19c17827)) (.fork (leaf 0x1021e43a839) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd7da8248)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x13e675282)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 4 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdb5af24a)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1622b41882d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15787e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1338b6)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da1b435865) (leaf 0x14b866))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12c828)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbcd722e2)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x125e44274)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf21a432849) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1288a0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc5a8b3)) (leaf 0x15224444809)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x116e2626c)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x18620c21803)) (.fork (leaf 0x1e61cc31853) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xffdf83ee)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xcbd9031e)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1346614c0)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 3 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x148689288))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xe05b924c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023c440871)) (leaf 0x1021fc3d85f)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11161b268)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x5602c)) (.fork (leaf 0x1de1bc3382f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfadee25c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc4581300)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12d653278)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xf61ac3182b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xeb5cf252)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11a804)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11e635270)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x4207c0e81b)) (.fork (leaf 0xf21dc2b837) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x105e04262)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x123816)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13a66d4d8)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 63 [64, 61, 47] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23a473869)) (.fork (leaf 0xd219c23827) (leaf 0x145683286))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdd5b3364)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xf61ac2d84b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x2b9))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10e615428)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1bc35867) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12d8aa)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc0d7a2f2)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12964b276)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xde1b43584b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe7dc8250)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c728e3)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11a62d26e)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0xbe13c0f80f)) (.fork (leaf 0xea1cc32855) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd613425843) (leaf 0x102dfe3fa)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x122814)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1376674cc)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de39c6786f)) (.fork (leaf 0xe21a433849) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xe2dbe37a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c4e89b)) (leaf 0x2022043c841)) (.fork (.fork (leaf 0xba15422815) (leaf 0x11462126a)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x610a212422843084)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12f82e)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xc7d8830e)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13165b27a)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3945a875)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb7d68236)) (leaf 0x16224447889)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12263d272)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15a29416825)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x10960b264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x124818)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1418d2)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 64 [60, 32, 128] (by decide))⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 6 6 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c728c9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0xdc5b1360)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xea1942a845)) (.fork (leaf 0xfe1ec3585b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x10d613266)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0xda1942682d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xf4de2258)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11d88a)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13b846)) (leaf 0x1be36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d21a432829) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe6dc6250)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de39c678c7)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x11862926c)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19222424809)) (.fork (leaf 0xf21d439865) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x101dfc260)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xcdd94242)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x13666527e)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 26 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 19 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21a433865) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x12781e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3345688d)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1358ba)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x6a054)) (.fork (leaf 0x1021c437869) (leaf 0x168eca592))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfbdf03de)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc658523e)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12f65727a)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xed5d3254)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb5d64234)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x139842)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x13e26c0f81b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x107607262)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd55a3246)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13b66f4dc)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 10 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d239c54869)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x146685286))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdf5b724c)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd219c32863)) (.fork (leaf 0x1f61ec3583b) (leaf 0x63e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x110619268)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf8dea25a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc2d7e23c)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13c8c8)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xde1ac3184b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xe95cb252)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb1d5c2b6)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11c63126e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea1d432855) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x103e003fe)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd1d9c244)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1386694d0)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 5 3 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 30 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 38 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1d21a433849) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe3dc037e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17a2d4568a5)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11562326a)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xee1cc31833) (leaf 0x14f86e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xfedf63ea)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xc9d8c240)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13365f4bc)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21b43582d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf0dda256)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb9d6c236)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13a8c4)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1021e42c839) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10a60d264)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xd8daa248)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13f677282)) (leaf 0x1ee3bc738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 2 6 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee39c63867)) (.fork (leaf 0xda19422825) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12581a)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xf61ac1d82b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ae0e41a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xda1ac3282d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf25dd256)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbc5712e0)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x125643484)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d21c434865) (leaf 0x14685c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x128820)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17a2ec568ab)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1368bc)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14620c11803)) (.fork (leaf 0x1e61ec39833) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xffdf825e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcb58f240)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13466127c)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 37 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1448d8))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xdfdb836e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xf61cc35863)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x110e1a432)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x4f01e)) (.fork (leaf 0xde19c2782f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12e8ac)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc3d802fe)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12ce52278)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac3184b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xeadce252)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb355f2bc)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11de34270)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xee15c1b817)) (.fork (leaf 0xf21dc33837) (leaf 0x153876))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x105603262)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd2d9e33a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13a66d280)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 13 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23a4738c9)) (.fork (leaf 0xde1a433847) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xdd5b324a)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xda1ac2684b)) (.fork (leaf 0xf61cc3583b) (leaf 0x2b7))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10de14426)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x110a1f)) (.fork (leaf 0xe21bc3382f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x12d82a)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc05792f0)) (leaf 0x10f195)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x128e4a276)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e638c59873)) (.fork (leaf 0xf61bc3686b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe75c738c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63cc6d8d3)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1378be)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xfa1d439855) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x102dfe260)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xcf597242)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13766727e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d21a433865) (leaf 0x14585a))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xe2dbe24e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x14227c4e89b)) (leaf 0x2022043c871)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x113e2043e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2102202402803004)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14e86c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfcdf23e2)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc758730c)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x130e5a27a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14a864))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xee5d53a8)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11b806)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x121e3c272)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xda19416825)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15587a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x108e0a264)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd65a5348)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x141852)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 64 [60, 56, 128] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23a4738e5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x720dc19827) (leaf 0xdc5b124a)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xba15426845)) (.fork (leaf 0xfe1ec3986b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10ce12422)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfa1b43282d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xf45e1258)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x11d80a)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x126e4648a)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d21a432849) (leaf 0x15069928c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe65c5388)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da394668c5)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x117e2826c)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x15222414809)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1308b0)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xcd593242)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x13f84e)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 12 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 26 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 33 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3946686d)) (.fork (leaf 0xe21a433865) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe0dba372)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023fc4087f)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13583a)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x5d03a)) (.fork (leaf 0x108a0f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfbdf025c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11f88e)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13d8ca)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x159eac292))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xecdd2254)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb5563234)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11fe38270)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0xee1cc2b837) (leaf 0x154878))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x106e06262)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd4da2246)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13b66f280)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 28 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 4 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce19c31847) (leaf 0x145e84506))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdedb624c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x20238440861)) (.fork (leaf 0x1f61ec3585b) (leaf 0x2bf))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x10fe18268)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x85)) (.fork (leaf 0x1de1bc35867) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf85e925a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x11e88c)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61bc35863) (leaf 0x148860))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1298a2)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb155b2b4)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11be3026e)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x13a2540e815)) (.fork (leaf 0xfa1d432855) (leaf 0x152874))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x103e00260)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd159b244)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13866927e)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21a433829) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe3dc024e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f636c5d89b)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x114e22442)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e61ec3b873) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfedf625e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x120890)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13365f27c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xe21b43584d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf05d9256)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb956b236)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13a844)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x620bc1682b)) (.fork (leaf 0x1021e434859) (leaf 0x185703604))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x109e0c416)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd85a9248)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x13ee76282)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdbdb024a)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x7e0ec1b833)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x10c611266)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3ec798db)) (.fork (leaf 0xfa1b43582d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12c8a8)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbd5732e4)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x126645274)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21a432829) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe5dc4250)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc5d8b3)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11762726c)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x12222408809)) (.fork (leaf 0x1e61cc31833) (leaf 0x150870))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1005f93f0)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x121812)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x134e6227c)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 26 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe05b9370)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023e440879)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11161b434)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x5702e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfb5ef25c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc4d82302)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12de54278)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xd618c2582b) (leaf 0x149862))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x12a824)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb4561234)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11ee36270)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xee1cc33857) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x105e04406)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x123896)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13ae6e280)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x145683504))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12681c)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f61ec3983b) (leaf 0x2bb))) (.fork (.fork (leaf 0xe615429843) (leaf 0x134838)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023fc778bf)) (.fork (leaf 0xde1ac3384f) (leaf 0x14c868))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xf75e725a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc157b2f4)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x129e4c276)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61b43584b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe7dc838e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3cc738e3)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11ae2e26e)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xde13c1780f)) (.fork (leaf 0xf21d432855) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1035ff260)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x122894)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x137e6827e)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0xe21a433829) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xe35bf24e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x17e2ec4f89b)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x114621440)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2402803004003004)) (.fork (leaf 0x1e61d439863) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12f8ae)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xc8589310)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13e84c)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12b826)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb8569236)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x122e3e272)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1021e43a869) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x10960b414)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x124898)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13de74282)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239c728a9)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xdcdb224a)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xbe15c27847)) (.fork (leaf 0xfe1ec3583b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10d613424)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f636c5d87b)) (.fork (leaf 0xe21bc3584f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xf55e3258)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xbf57723a)) (leaf 0x3283504e09812a24842014)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13b8c6)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x14785e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe6dc638a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c668cb)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x118e2a26c)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x7a0b40e80d)) (.fork (leaf 0xf21d439855) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1025fd260)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xce595242)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x136e6627e)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 26 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 4 3 (by decide))⟩,(low h 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 8 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3345686d)) (.fork (leaf 0xd219c32849) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x12789e)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be33c4f88f)) (leaf 0x2022043f879)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11361f26a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x72064)) (.fork (leaf 0x1021c434851) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xfc5f13e0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xc6d8623e)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12fe5827a)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xeddd4254)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb6565234)) (leaf 0x11218f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1398c2)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1422741081d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10760740c)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd5da4246)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13be70280)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 64 [63, 60, 128] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 6 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 6 1 2 (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 10 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239464869)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x146685508))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xda1ac32863)) (leaf 0x102a03)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x110619430)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x87)) (.fork (leaf 0xde1ac2782f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf95eb25a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc357f23c)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12be50278)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61bc3584b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xe9dcc252)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xb255d2b8)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x138840)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xbe15c0f817)) (.fork (leaf 0xf21dc39837) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x131832)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd1d9c336)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd619431843) (leaf 0x140850)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(conC h 0 (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d21a433829) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe45c124e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da394568a5)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x115623444)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x11620c05803)) (.fork (leaf 0x1e61dc39863) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xff5f725e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xca58d240)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x133e6027c)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x112a23)) (.fork (leaf 0xfa1b435865) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf15db256)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xba56d236)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x124e42274)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xda1ac1682b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd95ab248)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x142854)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 2 7 (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14de2118911084914d63a087b90f3514ce3a482f089ff0d4427f424f915609ec1274531849e22aa297c5ad114114ae17b84d10d5a1c32294c07d0b1a22b2293c8a702de12641e844b185b612c2292c07700f221ac456452382de107228fc6410a0721ac42b44fd86da0da417944fb906a13e60ed88a689ef2204432882d1129138e431887909b9138632a84d089bf1c244a6870c89bb21744a9885889b31f4c3ea82f089a31c6438982f6899b157438c86fa89671db425943298f461e7445e4327864e0ca416c44b38ede0bda258c2d505b101e603c8648895f046408d82f2895b13ac046821489570c9419182d8862f0c6418b82d886030bfc18082f28953343468e43d387a62de2253c3d316ed12161e98b7488f30f4c5b9446787a62dc21abc357152111961ab8a8e88c30d5c546445b86ae2a2a22cc35715110df61be8a8288ab0df4540445386fa29fa228c37d14f9113e1be8a7a87030e04532444d8702298a225c38114c111261c08a5e888b0e0452e444380162952220c39f13fd10b61cf89fc882f0e7c4fd4413873e27e2207c23113b90e1e1c389cc881b0e1c4e54389871226fa1d4c38913790dce4d783a906e62682205c3a91339102644d858e880f227c2b544059146023c201c3c502150c7e18f82d887c7043c45143d7971a1aec5c743d396da00045b743d183ae229a016c8a3021600b408843cf80ee01c21e6c30906d20ac41b143a593aa275c1cbc58b11510e0652c832b14b50df653b8a7902e305c4453437794ce23d4534437195262a541acc1a5114d0d5e5428345150d031e2d780c7115504165228a43142e23bc50c40fb945a03ec517400b801628fc5168a2f06aa002c1bc839f147e04144f789ff141e002c1cf8231147e04145208a25144e285c50c8a0b13fa0f344f6435591da280a082ca2f145a279447089e680170f3c082839f14020de44f9839713c60e1c4e9835906ae0dc41bb837d06aa002c68d8d1912c5002e005897086ab0d544bf437d86fa26221bbc377132d0dc61b889a686af0d5c4db435987022712082c39f06f208c41c383891426285450189ff13de27c44f289e713be27344df810506e60d644cf89a11336263c11a898c820b26bc4d489ab020a0e921e7c39f06f208c45148a2b142e28641e58a0f13fe27c41e6c9dd13aa236c4eb43cb9432285c4748a0287530ea44c5831113190ea61ac898e874b1734451439f93ea0cb44fb437984620e5c4f04231873e0e941bc837306b226c44d989ab133e26844cd898f046226321d2c38913810e7e1c389ce872f0e5c1c4838113850e5e1c389d0871326e400189ba870f271c18a89c887030d5c1bc89b486af0dc41ab89a486e30ddc1b8899486ef0df41bb898686fb0df41c08d191a2e25821c0c00b12dd0df61aa897c86f30d5c1b989a286af0dc41ab899286e30ddc1b8898486ef0ddc1bc8d171a2a257a1bcc00b12d90dde1aa897a86e70d5c1ac899086af0dc41ab898286e30dc41b98d151a2625721b9c00b12d50dc61aa897886b30d5c4c0835906e23444687895886e3002c4b3435986aa25d21abc35706b2344c688895a86b3002c4b4435792ee0d5644e8972801722644b24009801224ac0054353801224a400543518012249c005434d8012249400543498012246c0054007801224240054005800a23340034345800a232c003432d800a23240034003800a231c003400180022314001432b8002230c0014315800223040014311800222fc00142f7913e226c45c42f3913a226445b42f19136227c45a42d99132227445942cb912e002a164c83b00150b1e3648006858b1b1c00342c38d8a001a160c6c1000d0afe34b8002855f1a4c005429b8c2e001a14cc615000d0a5e3098006852b184400342938bd6000a148c5a1000d0a3e2cf8006851b1674003428b8b36001a144c599000d0a1e2c0800284e715ec00342718af2001a134c577000d099e2ba800684b715cc003423f8aaa000a11bc551000508d62a78002846315340014213800e152c00241d1800e152400241cd800e151c00241bd800e151400241bb800e150c00241b38006150400041af800614fc0004195800614f40004185800614ec0004183800614dc0004181801214d4005417f801214cc005417d801214c4005417b801214bc00541798a5600220bbc529001105d6291800882e713f4004416b89f200220b0c3d10011057e1e5800882bb0b24002415b858a00120aac2c30009053e1608004829b0afc002414b853600020a4c2990001051e14b8000828b0a5400041438526000209dc291000104d6147800082670a240044125830a0012091c183000904260c0800481c305f400240a382f60012050c1790009027e0bb8004813b05d4002409b82e6001204cc14f0001025e0a58000812b051c000409381460012037c0a1000901b604f800480d70274002406781360012032c0990009018e04b800480c30254002405f8126001202ec0650009016e031800480b3017c002405780b60012016c059000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x44a052c32d0149107620e88b08c9b1934454464b8c9622a2314c62911490ce619c88ac8d87000434c4671900a22c2290c3530a4103be07788a08b93172445046498eb622b214ec001053918c63ae88ac8c4f0cac0a84337866e22b219dc33b11590cf619e88ac86830d04456433f867e22b2312c31500e103ce07988a081d703ac45040ed81da2282078c0f1114100be188802e83bb077445342cd800a0b3220fc41f1161109621288b08847108c45841d983b2229a0e4c1c91149070e0e188a480d3000c03441c5838a22920e3c1c7114917be19585ee8c431894452461f8c3e22922e7c6271149158e31088a48a5b0d4c44a444b8ce222aa21cc6491151043608688a28217042c451424b849622aa126c24d115510d62e788a2801300242964389886a10e445d40418082158c452435588960d545268a4f148a290c082863106aa29340828a43148a293c2e888a3145e28cc50e8389018e280a318c8a10242228c5168a33143a0e2420bc5bf14050d563188417145e28b41aa8417145a1b1431886c30712287c502841301220dc420683a90d26102c4cc88d113351b1620b8a2d0c62228450c8a1d0d860e221aaca17143a0d541c446c3815e280a360c36109fa0dac1b381f503f222ea0e0c1c111490b7616e82e305b10d5e45884f1116205bc1ab40bf818602fc16c46bf914e067c0b483d08d7b229c0b181e503c11aee451827f009a042a356c7bd0d9a1c32354c3e105b11a5e004850f0a59044608888a28d2b11cc48a84708d271a4c4d64417882e28da30ec61d19c11a2e30e8cde8c63105c51c437186e22762048c09113d1182e047827f0429172e45686a70f6a1d62181cbdf06062f822e3cc210ee2308a2b4c00505e5126e5a9827916a1110e5938b051619103e5ef871b17c103a645080eb11ca03a21f1c835093622c21e5c16f08490e9627880870429015602a856911450e7e1f5838189320de21bec4d10c620bda0efc1df114d0de6239891308d50a16278821484f309e41bc8285114d0de634588a284f309e445543779156095c12343578946182a118c8a910d217d432440fb8e6e1ccc17840f791460f8c46f8114819b0dac1b388ba80170ddc34a835706fa0e1c53a8381081e0e94005823106f20e7c52a8a4314ae280c1e580f71406291452189d513ae03342e388a081ef27744f880fb1406291452189e513ce03dc2e588a281f727fc4f689fd1422289407d8a3a874b0e945058443020a2882207c443020a103c5128a3d0016295a34ac19b153d0dde5598ab10d2a2a841bb8aa28d2b0e1c538845508ca11360cd8a9c870f113434a8417147a0e1c2078a268d2b294c20b8a37145a28bc5288a4511e2290a20bc387144628841e5838986e6281a1c3c373074a28321b9c4170d2a1a5c1c383890d260dca34bc37113b51a5604889ea8d271a4c45189a90ad226aa349c9a900aa26aa003cb5f000e2d8233ecb9b000a2e7232fcba90db22eaa32dc65b114631441e48c4e8cb7313c3e08c508caf32d44158cb28c3b33743028cda888333f41a98cfe885b34140048d06881f0e94508844101220de44f743a5885a0e941b8840e874b02444f6437193aa22a44eb83a50a5222820cdca9303362a4c1b888ab0c3a2a520cdc8a503362a521ebcb8f07ae22c415e8b8c8cab22a443486478bfa192231bc8a70932176c27e816503ca077a2edc8a703d2011c27c409193ca02444f341db948629142f085db05ed075e45381d7013a076a319c2b705ba0a72318c6a10dfd18be3d887ad117918ae45485fd115221a4342864e8c47193c45446178bfa193a30ac72305ed184e30786570a8518463ab88ac8c1f196c32f84d0863f2c5c58c866311510c6e18d831e8c1b0d6c0aa83608c170aec20e4609914a065c24481c28c0f188c452435986b21874455460590ea22a22ffc16d0429015602a88a68bdb10bc21882f28bd702c405a82d88bd30fc41f782d88bcf11f424388ba8bcb1ca439582f68bc722b435387a10e6a219c2efc7591159177626a83dd0995176664b88111931175e49d879a884f22c415a842f0843109c47c842082cf059c1148216845f2c5c1178b188b9b178c2f288bc8b5f18c431b88bc8a671d2c29945a190fa149c458459f8da20bc227dcce309ea3392250c8a709f612842cec8f703b9166e5678ae48227044c45145998ec222b22cbc3e70b1f1264235458d91420a3c14585c8848f091c455458b914e078447c84f88b03228c13d81148aff18642a9c5f30bdd0d36235891f08dd0166663834d199100c64838246804f228c13b8114804b154c0188059004a009c45088a70b4a15f21b7cc2106de308a2bec8a304fe04522bdc5a51145043e45188dd021d15e65fe8c0c8aef316c1a48c5c8ae7339c2b9455380b200c401388a1004a154c2d288a311ba043a2bac5ad11550d461a88cf08ae70d4467745518aa222b22b7c80b101222f22a9c5530062169445045558aaa22922b5c4d71175155614c82950c3d154e46f88a28aa30cf4486833e8a9f229c24f84f88a9b325c2198c988a971bdc4a786f486a333ac1a88cec8a93191c32282f08a8f1b3429a45459156080c12241e183c2229a2a1c7150e2e22f22a0c6bb116114fe58b8225163114f6383894f0e0914ee452861f0df20a5c26845398d4e219c3ee4249849222aa122c2451155)) (q (ReplayFast.packedGroup 6 0x1c9c226857308c910ae21588b090db2be458648658c6a187a431c4991079214e41488a48ec7161c3b144938bee10e2215c42b09261092427c7dd052a1f92424c8ab048a23f412548438d4e09ce37b82730dfd210645686a710e6177a41ec1a308d519c6305883b02e219c241dc4f102de182a419c8ad0b0e13da392c4390516188a2e5c80508110d5e26f8356816f22b443985ca816702cc05b82d88cc70f8c23746158c2a197433087248c2b196433086630cba185445e47258e4a0bda418c3e3093e1c12417c087042e01b403580f08433086447b821a905b08241038780839322940e188f30391209645682ab06d20d020a0c18d0b1d04fe0a0813f117520763ec88a69037064c16c4819877a02b41cc44a58c3618641784357916205bc27883570e1a1c2415e84a50839205e456858510e613da3d7c0bf0f5d154e30c855289ef22b435384f6902b0bdc26886af0e1d10263f287e30d4617ec17b42c38fc60b0c3ee407d915a01f420447c98f8e1f2417848138d3a1b0a405c4810fb11fa634d869883eb1f1c3f441ef83de07d427e480783fe0542402c80d101e0bda3fdc3ed07ce21a442b47f9896e1fe203ec07d072f0e5c450421f843a238c10f459d914e167427c47f98c0a215a3f4c69f0d311f66236890108e91aa61ef86a88faf0a9414e47d5806602dc0c5802e8fa30ae414e47cb8412081c16c47c3854e0a723e0c1e503d213f23ddc1690c4d1ed60f281e905e51ec606287af877a0e623cec4d509951bce37886f30fb91e4613a825703120942210c42111611c7601a81a7005d1ad635986b5116212641f5871c8f1b0ebc3da88ac8f030b9417382d88efb1f343e782f08e7f1f34358c6b10d851a0e6158c2d06de30545ff8c0489ef22b43d085de86a71e9c1a9868309ed03ce45080f311b203b2390c48105a211c238ec8b109e205b420e471798ee3232230cc6b188e118238acc2518691c466018c168e0f300c609469197c62fda347cbbb179d126e5dd8bd488cf119c24d467d963a2cc232fcb1d166d195e57a8b088c3b2bd458743cf879e2b92058c0b1158111665538ac0889302c455d440b954e2aea1ebc0070cfa2f92003c0070cbe2f42003c3d7081611240038b8287af0f5c5de440b88b2102c3908b4888b3113c38e8b32889f113c38b8b1e889f113c38a8b0a889f113c3888af6889f0f3c3838ae6879f0c5c22c8ad0862f02c42278abc83370c540098317079d02c6222819b155101c618a80b100ee0804038457f86561f3c322857e8ae31a442b8459191261a3a254c8910b210dce1b9873e86e30dcc51983710cae292a222c373088a12a451a405980b21872394c0590e511c8e39187288ef332546524777992632923bacc9519451dce6498ca28ee331c4641476d98e232023b5cc3f09091da660e8c308ecf307c6174761983a30ba3afcbfd181d1d765ed8bee8eb72f745f7475997ba2fc23abc45b178d0f4e59e83d28ea32cfc1e9474f962a2ca23a6caed1601002e0058adc8e87002c56d473f946611121b9c73f06e6282239fca05143d10b667a842c88cb33cc216445599ea33e2226ccf319f10d561aa8ac487530d54561400b86aa002c563438787522aaa1aac73f089a119422a8355070e29ca39fc3a9155d1cae1d48aac885b33dc216435199d20d4230eccd90c391ca666b861c8d173354345472799a61a2a02cccb100b11c8e65780588d2732b4349465b99561a4a253cca9094d1216626848488f3312c23c4577989215dc32d8c548aef15dc630467d979a197e1eb8bb888b72e2422d4453970e114a228cb8508a1126e5c0844887af001c24d865f16fe0f5c5c8465f8cfa2e7a24dc65f17590f4e5a783d288272d34209440d96961032233cb470815001e3908467000e2d1424d8b54800f001c5b14721965e1c7658d8717960e1c56579871195c61c1e56684599572113e0cd8aa4888b29241b8419b8cae066c22c844f14d6291c222419b83362a5a32bca310953281450d409193360242220c999012110b6254842d0882340a216c42d1a1512a625486570882340232bc42d1a11016602c8cc50cae32ea02cc059199d1a4e3498cc30cae32e2349c0591999129e2538cc10cae32da253c05919951216242865b18b112162bb8c6488f311e432d8c5688f315dc631446188c2196c62944618aee317a22dc45b08c20f5c5cc44618cfa2e9a22dc65f1769114e229845b07ae2e5a22dc67d1749114e32f8bb288a3114422983d71729114e33e8ba288a3197c5d84449889211441eb8b9288a319f45d044498cbe2eba1e9c3d30892126c5ae4449800e2daa209c4a70826126c5ad4413800e2da2206c485081a126c5ac440d800e2d9a205c4790816126c5ab440b800e2d921d4c3a908c20d5453784528753066c54d437186e2116c228844914d90dc60cd8a988123104c0488371081a0ea420586928c03180445443ed87da22c43e54703997a0f8c65f47018f9e17d432085ee87931f041e488a282a30cac0cf816902a11a6600086d50d661a621bbc8ab032e0dda319c0010c650f6e19583db02ae054237ac315014e022403845538656154a36ec315011a01c236bc31500ee0c34038468d84f21a32364c8690f9a215a363c36112220d8a08ac8a300b6015c08a46c586ca237c1af465192721e6a327c8a90ca224c4327410f821e) (q (ReplayFast.packedGroup 6 0x13ac2ee424d849a239c12249bb856e0c243e149b9818200ba3e8c3e90fa126de15282ee936b0b642f5802e93670f243de802c8bff13c42ff49b1962e197458c49af914a095c0e149ad81161892053c0a701520b62485c3c118f9209e15d86c48cf3127c1e8452d8cf2209c296433d92160cf24d5c8b1093210724d4c8b1093210924d3c43d102222c2472c5c30b820bc2155c8ad05560d02086c10b11ca04324d2c7ab0f420cf24d1c5c31155268615e86c4921f0d84487835e868322b41a088d90675267e15582f2933b05a410a499b811e0d82294c8670f8a24fa1cbc529072d0706452848903812666410800305e5265e31e886b10c1262e4c588a6927f1f7c49f87e4838300fc0e049958a2622ac25d84c30b76228c4ca860b114d26560b488a6932721ac21c4991808e0bca4c7c04712012636434886092131f3448441dd914e077446981de92131b44409467786b211c22e2c2f10efa2422076c6770b8a18c4076497f92fe22a24c5c047131309fc1e849878b76228a33dc7c510fa2182318c5ad0b7618c445040ed914219d433d88a5007203b24c2c6010389260e33a867b03852606047810c92ff18f432a497d8b8614ca4bdc975005a183417940af815e16fc4514979881e2f9a4bbc4e909ea2172162c6ff04e60b1417b497591460464042811080cf03ac03380ec92e70c1c05c83b9121925c608e811f117524ee18482b90fad1b5e04686d690eb14742898856875f0e841d786cd0bad1ede0828445024228b219bc8ad066e246419c43858f560f241c2879a8ed724ec225472b8efa204a381c70319221de44af88748aef1c0c43a45618f6e1daa230c5610f6e1182253c703094d119e3db85768883110439544519172119a227c8b908a102462208091089e2cda229c8b908a51d5e45c8756875311041d4438788820e1a058c091088202c21aac44106a9001e22088b90122001a1ebc091088222e41eb8bf68893024422084488ee30244220844f16610f3e2208091079d0c5e2208091062d1116220809108890416220809102091d36005874c8e471c0c39140598e060162394c7030e511a4e38186928cb71c0c32d476d8ac21dc2276c5610ed911e63db8478890b1edc6208484892b158463643c18ac231ba141c4ed092a0f04141850d001125be16c831b03430ae41ad419d833a068416c496d82de08724b5c8ad05e21cf434d85de92d306ac0d682d892cf11c44818474906b110c5788af88cbb198432e82f68a8320d423542bd857a1502077c0f1119e03ba361c6b30d851cf639d873d05e123ae43388ea8c0f2294314893f0c0d24060ec890103c101163d280448a5314a44544551915a0e842a845d1948a174452148db915a30041b788da92cb13c40b7821692c71f1440287e292c322ac0d182750499257e64f8ca10bb2321c64546a58d4a0bda4aec6810ac5256e0488441156e0f3a490c489032e11b4490846e92b322ac12b81970a61253e244818d08e125364538275129305bc0ef493d8c7a081449cc2750a6124c61818bd3176e2efa474c703192223a43bc87290cb624ae1a889298e4e15cc49349258d961b3c17848d5902210fc45847438cea22a2005c4410e86235455a88b7124a002a46ac3a9001522de0f68aa08ac3319c1f68c688883299c3008a688123024446a88a10ac211023dbcc45188622dc3db88a0924f33ec2164925870e0d5245fc8ab015609ec45f41cf915606844528257039e22fa48fc8b10576125c20e491d84be226c21c477f915a161c3bf86109043208440f82f682c30e9c1d688ba82bf05840af8360904b232c41282f292370ad41b486c4824329140908a42922701343de88a2921b0e841cc49098d3a1f7247ec5b50b720bc20e7c8a5081200cc0e781c891f3037c06c8338881300cc01742c785ee102435182c70dfd01162c485de804b0094022802e91ef22a40de81cd0bf6102414d86228d0f126423b467f8cfe1a1c2a142c18df20b0437b48f5914e014445384a302de06841e8449391521a042494037806e00ba479c8ab04ae065c12448f184f6228a477c41d084a0ad409182f291db134417b86a30dfd23ae3e28858913b227437f408189d2132a039c08100e521fe455827510fd23a664f8ca10a9a321464541fb959207ec565443191620594218853691c32adc20548df89ae13fa46ec4db0a41236e602864b982a309a1b9c8a90c9624f4326437189a21c3a082c373020a0dc2200c4010849226e12b889b115123562208041012123465df8bd28c5b2b243168aca919b325c4108c98919722b403d836d0aa107b656481ed15950dee610837b1845232645282f30f6a00e40e448c798f2322a462c44d08c918c608d88a2852309ec124428b85220a2c318428d8b320a342ef46c38d361b0a461c1ff04020b62136c26d0491230604180a4917f22ac12b8189049122e65bd86ab16f922de621878d188922d635387e691672c5c32e8b18915f097412a88ba913f0f241de84df0aca228a44ec92d0df9203e2fd880f0fb5226e2fe88a48bef095c452825f0c2e22a209ec8a904be095c31185f7114904de5228a43026e04f417948998bde0bc244bc2950c45225660c8c2a80e701cc3124893985630ea448c8ab04f621fe0d182448fab01443ea454584ee1512138c56304e2173a43bcc8f193d21d6391865b06a2) (ReplayFast.packedGroup 6 0x2bc224859b116e0f3a32fc65f081929563de89f882bb21a44ed406f85720d7a02ec06f00ba05721e1c3c30011277e3538a30912f1cd44ef44438e2a2f2a0f8cb13088507be0f781f101990a6e14d889694a7055c3dd4a5195be08145704a4f89121f6241acb05162220d2526c90b191d206e0cc881a8cfb19f42284071811a0c340384a4b915609dc063884894930b642f584ab0db9291e3838460927f203449f436586c6238c1b2463f9156146431f4a41962e08a458c4a3f84ae24f251ec277032e095c055851304a1251e1028947115614744734a3b915614644734a03905611ba3dbc4eb0c1518fe45580c510fd111605788a3145a174418b4417815e11143db40af9406105c05788a28b9f2bec58685ce840b081431f88aa93eb023c4fa4a3988f22f5a51bc2d9011a0d6a31dc6390c760bc251ac5eb06ed111622281050ba228ba519c601038128c645687a10b3128ae244846e933f267c27e82f30bda0b32514c2bd0e15289e2068b211669289618482d8944704241794097812e085248cc35b12320d7242fc85f10a9288646d895c93d713f448d8361010a0bca022c04511590f6e0b683da881b27ac206445193d61142209c9eb08251d464f5875087a727ac1e9400793d6001a1ebc9eb07ad00b645183bd060e023c363802d09f90e461c6839106b5217e4a2885e943f22b417984fd05520cfa50ec1ff0bfd0ac6158829c94370d841af83c9057a1c3a384c05500a2244c384412b876e04ac08b4a15990a22c42338c8f0ef215dc2ec8c9e8edb22a42c4876c942722ac13a82448187030c026802e899f133c26988b89423134c2904a0f9156144c4734739914200e4079430f861e1ce44564a0d92720b0c14d82f694170f54504c48308e110a60b78428940f0d94032835a89e7139c279885c940b21ac398885894030b7c24f834c93ff17c44c245038e6a140a4fec88b0e82215246ac9a711aa0bca4b0c65d1151239e455896111ce21fa4fdcac90c6a2b2a459c8b31151173e5918af10cad086e46a821a853309c414c85ce93f31e8436685d6918b27ac64288b10c3a2c8459a840d177e2f4c5f38bf9180a3054613895d08ce323c3bc86570cfa114434786910e0e118463d8c8b1942196c02c8351118a15cc34584a719361762496c8670cf5191632288e48c5318a449685ce933322a42c286430871086e4d38998813f09dc10d809f042927de44585490cf527d613b821493e722c40b789aa93e3190432182f08bcb2f7c2f28be093df229c13a81a30a4d27b604783bd06b527ae5a1826516810d561aa8ab7157d27a65fa8bf3061e1ce44564955915221a421c48998efa22622eac5fd0d4e174e3ed89550fb90a4e2e985d505ed0a1e143829305e105560a68155067d148e45884e90a45271e053819a92731f7c4a587e28c7f18fc45448bd8b6616dc17848b983d6079c45d486f91460ef4016476d915221ac340864113ad1d3e5518459114a2b4c56a81ed156a102a352c8ab0172095c018c8ab006209222a2c5451155171e6138c290b8e30443834529861e1cd445641f990ce20144b185290bf21a92064c3e907d603220f8c1f103f213f2344c74f160a2c42342c8690fb915be45488690e4913b645581a3127112162b788bd10de1f7a1e0c4850781113e24284ec881b103422743a987522b5a1aac35515b10f061e0876c88cf0f0463f445b88ce309461c445388a622e422d8bc8892b114c5e2447988a62f0a233c4670929032e61e84788193032406545a7815e169c45145bf815e16fc45142658d0a22a4344826511411a164528685115116f605785bd114523be47788b0918306f44e3402180422302395c8a10236029c07841af835e1caa4ddc2dd05b21aa44dd49978e6a265a3b5c76b1155227e31e86c88d871b2c361425f84ae097c44d85628e8b0ee444f473f8e8a1cfa3f4c8670f8a215a399c7330fd11c7616d871c87b30f6415c87c290170b5c40543cb916213a41e5419b801a066a4e2c04d138924ee16a83e9127524263a489088c670f7c18482a70c65093612688aa9203240445349e78c7217c430c85ee83eb1ccc0fa4459888211624f2c8a3010604424f1c32b05b1278643e885e93bf21ac42d49dd87d20fac16c49db8c7a215a4cbc88b132d27662ad86fc93af17c421c49d58e6221f447549d38d0219524e8c87d09b9273e2eb82490b6202ec45049cd8962120423649cb987611e24e4c051005d032e06582d8938f20142fd87de91a717d42f743bf877e0e62063c0bd01820b62057c0af018e2282089c8a30222234c08945618ac213b24e2c0a90316102241cc5d9116115c62b8883892bf309c4aec495186e119a494cac90b5e2b2a0fecac903fa2b2a493c49911610a6614c82f6824f008400f8a45148604dc09388a10ba2228a48bcc7318f232443bc872306a2249c2b9872711d3257c32d4893912611e238bcbdf0e362f8238acbdf122e2f82230c71508c11b4e63d8c9111d21de463987230e2e0d44650865b1251167e369859e8cf3229c0d186788a2f145c44788aa81df03bc450415d82ba0bca488c8a50abe2572211c8b10932108c48889a88f6f228450c87b6926b24d43cd404590d601124e1c22f0a7e22ea460c4af1181109620e815b084927062fc87dc835b06b400682db006a26d24dfc11d023e0e2425749bd8616)))) (q (q (ReplayFast.packedGroup 6 0x24c0a182f308da297c1108487019a20ca1b8c6cd0f421ee435c876306e112f63d086cd14220fc41f786a7147a27e41e487bd09d6228c454827f138a029c43985e9095608244cd81870dae1dfa05bc31d07de0fc405986cd077a271440c89e9121a17a405b883301160e5c17b84d10c4a1bf425e825b145229d254cc8730f421a9c4198763066616ec451481589a22a6440a4a5f831a11b452f882b0906203c2684a998aca137a404c82310121f9254bc2d7149d2a5614380ca951f228445388a5031a05d42a24a5f831a11b45278a5e86670c4c1d0881908ba13ac18983a1077a20644cd882d0666132a1dfc0ad077d1a9645581970d492a1624a8bd6835f222c0d746f584121bd2508c8ab032e095c2df80308edf098c50847638ede1d8a2e6ca450b9a290a52fc82b0dfd266e275899a919f0bc43e485f50fb911962e188ce889b11342324293948a0a4c5214a5b820a102a524cbd7125b2fac42046b78112189209fca45027e290a322ca85193d06be49686450da21adc0d74175914a29244588a5b115221cc28887a10a2622ac28083e308be05d42df85bb1146297c24f88a694bf07d436689f911ca0e343dc88a70656124413f89c5095613ac0478111030e0d844b8836b1065296e28988ab0b5a2282524c499114d28f63dc89f8938f306c6154779811e044a3afcc97043632623abc467122e323c2a68c9f0ef2297a3a8c013002a271a0d6c011001e06b2229c75108a50f4e1e9845288ab0f4c3ab435186a21152226c3510899189e313875e9437189c60548418c4e30221d4c3a910810d561aa884088272cec20946af95aa1aba02ec7bd00b927de4618a48919f1d044fb428b851622b23e8c90f1435193632688ac8bbf177c456472f8fa222b234fc72f0d3d15162df85449183080c51e47f994b622c2343c1cd1181008600f8020835f06140d7461387aa0634241868687cb0fb43fc417787ca05da2e3c613115914de29b88b087b30c241ec42878b8e236a034c23f050d00e601c811b03d2011c0344451919e114205bc3a1016d29e65228a43151e04da529c8a3077a023c52986bb0f95294e45183bd0d63228c13f808f0d621eda3b8c77108a1087610a8063043928c6590865e881b2c142e74091812210324b7c5a90b560bc230ec7611832158461589cb0aef32144588c730bb215da2cdc59b0c39233e57887708ae7242c63c8c8f1916327c64d865b0ae5010e451897512f603dc179808b00860b62325c64b0195001e50c800687fb22941fb83fd038b071c46781c48e9f1d3c357492f97d224ba273c4e7063a228c4f682b9077a023c3db8207041202fc35d896e9043081441d477b914e2adc0f680068d430aec410468b948a04b4521467f948a290c53c81368ae7016425383510d1611542b9842c8c9b1a843bd8a30830f228c047817900aa0d6c4bd82bd068a13443854131830e294a097ca43025e04c2270c8a909c219fc3264a938056230a53dca7b11452a4603b89ac951f00141494a8d821a228a0bcc17911452a2e58b8b1906f708a41bd4177830e05da544c3bd13350436047827f0219298658b8b19136208b4114856883cf323c3bc85d914c1070e0f381c2950f119c647440780aa101a542cc8f0196242a541c2bd123129de55188a5114e2adc0f68a7692f325e44974a8197a629f253ac3bd14e929fe59c8412946f325c46a8c988343139c16c84ab03410f6e56986ae832306441ed431b863628da53ecbe7125d190e435864310ad26be01f89ae94f709fc2024a79868a0a4a53bc40b0b350e361e4838d0bad0bfe3d08650859b0bfc1664a7581160d6a539c59b15f529c62cd865694df1a2c2b94a6d97822f4a462cbe7125e30122efc8670bbd224e60c8893118929ae00281da94d330544af4a67966a1032532c2f306020b32531c08f013d298664f8a5f8cb624aa503c9f10a0504c609888ba92b7023c35d4877856e0a72410ca07060115de3b9890b10ee15da3e8c6a710ce0a3238ecc9710423262307c3230fa1171e6038c150b8e256c61341c384c2070a1aec04d01521c720bbc20714a5053e30784e0821f228c047810f01ee05dc4b8410f9146043c0a7810c82f3023c086414f82f225c202ec8a307921ee408884af00ba053c1ae46918d1e1a42145c8a90b0e0a2c1b94a51821a228a4edc86b13b5191e45488730c8d285658b822d163127a618e83a3103115162d685a50a8a228a358c1d502151a7e34f86b08c271624309437b845a0bca1bac37b05e630841ba8c22925b1cc449645df8d4e177a2bdc32d05ed150e2a182f684d701342bd42539156094c135824884db22ac129826c92b70dbc5ff47278e4e15ca27dc4fb1429231627d89e911891b4e27d86d2922f13ec48b470389f61c0a057ca51015e256a2bbc4fb0aed1a464f48690812302bc52880908ebf27a43af457993d215e2058c0af0161112605784488ee302bc5288770879f02bc52883ce862f02bc18b4105815e04122cdca510b351d36528874c801729440058aed16050d4627d83508ae713ec2b9492f93d22fe2420ca5115d51abe5288ae88c4f27a45fd46138f6621022a1c6af102a24bc38544e18c2613842a143d782ae189a003ca5113d202bc003869108860f5a495c4fb0e5224aa410c8d5065a208252ec8d5083d296e27889f294b317d43424a5794a2) (ReplayFast.packedGroup 6 0x28f41c68b1481af022c3a840298a2622ac2d685170a2612ec25a84c1114e0d2c232845f08ae22b40c688ab0c7a026c26188a106821f044ca80d7108a0d1c19c839700ee0b6418880290a66260c4ff843881af229c0c686d901ae0d0445685bb1146029c1a788a70f82063403b82d9005616721a7c339070a2c521a3c8a1115a22ac46c83471142029c4d682d9005616721a3c5bb1145035e4538341115a1f043a087b9069e0d1c2dd83af0b7e044c451833911f212bc06b8adb0395119645684650b5a22aa232c8a106d20d021a5c513069615d4450434b915a229c28988ab013613042618995066a16ec4514335814e271454882d881db265416c409b81da026c458860f0136248c25d814313e6229a04dc5130a16140425d84b509822c7445480ed11560cd40a1845708be11a404d83c90f7a1ee41ad808f1145026e45680010b5a22841a0834b10a2229c0f788a10b76239445181dd02e2279c0e2809b09fa09fc2ed434b8b5a22841a088a7115a07bc2e0863d0b760ebc45183390b8623940ee839709b205c44f381c50c0217bc3328954866b248c28984b509822c7407684c3097622ac14e83350b7e16b42dd88a106820d0c58d433586960d042d688a0826b21a433d40ed8a2622a458e88ad098212d425d85110a02142c4918517134a22a458e88ad054e21a409a86ab0a2622ac31e8001098212ec28889230a2e0e5c19883351652228403d8b2f0d8a11942e185c105e22c9c1188b2101da2352597c513115616ec45149a591562ccc09a88ab134a170459788aa966716ec45140218042088c11588ba8cf71d0433d4b31905611c2597c32f054e04ec35580010b8616b42df88e50efa22842fa8685105603bc08e88a7031a0334248847096531ea42a385a50d8a228a46ec8a7031a127c46e49a58d8a26942a34b278b8623942e0877d0bea1f7a590c421114d2c7e24c894e963b144439a84c10976130c28988ab0b5a22843d08ac514aa1b341c685bf1637229c58ac8a3011e09fc56e897a85371c9414d82f6962722a443989990ef92706453849f00a62702245c22d00410cf61d6848a833b06744e4433b915a0cf419d4a998882229c55b8abf15312c3e00f8019010a13f41b042b986120ae43624b0b86da021408c80a49613105c2208abf07b61032583c3eb07d202ca0e1c1c311492c0e45882b907d21fe2580c82b0a712bde64f88138cb6204a57ac18d090610b2579c88b0e6a215a1dfc3a1077d2bbe45381df084a1ed2576ca1908a12bae64287f5190d2ba624c83e70d292b9e0c6849108fb11f42374925892211ba1bec9250d3d0a563ee87e5052a0df2572c14111612b8e1f4814093b31c644ec4ae1881a104a56fcb050ee107160e288a481870b643c080c2954b228c5178121089124ae1ea849908e5205e5db864c90271ca44958727111e113239bc8ad0e6e205a359c6b3102526ae1f389aa83f72b2456588a703f62a92050c1250142085a56ec1630c152b6e04d80a303b9183627a808f0c190c3e18783070ca127f643e89fc95b313f41a04ad7840a284a56ac36107921c1204ec09d0212085a46ec1e900961672245c48b11b91b5636a88e48eaf321c3ab88b095a71cd455746f790521bda568c4a514512b3e45087b30abe172206ec86701b92ac60d18ab0850b05bc14240dd8efa215a054c0dd01512b363d0859f0ca12b1e34d889c958b1cb451e40a9815200ba561c7c511612b062bc8760957b058c1794647831a078e3da81e28b0b16143234abb894a09c24e0c27f0d7d0b1635388670dee0b142ac877d1381175643985d4957320a42fe8538956718f444585028bab20a42ea4ab18a3211ba1e1c4ef07852abe31e8aad90d6284249bc4f1155910d649b8434955b0aec214454b8f66157c2a54aab905217cc3e78538955309fc2d049a9916205bc4d44477834611da553ca4905b2014429344778a3211da552c1f305e5282e0c68a0a953f16ec0bc852e941309fc29349d7831a282231cc63913ad29260d38a488247028409181dc953b19d44544a9b84fe085254cc8e1151f22dc1ed41799146014c13f817894eb329c32d4a5f82ca26a2515c18d1455233e43988ce842b13a40b7821492db13a44b648e188b22384357417991460f140bc4a5386b211aa2b9cc11050e1a0c4ae80cb0ae51f6e0e682130bf20a643ed4a49833e0b62514c63d0cea26ba3a2c7190e891f4e3e986c29423216c4ab885693cb228c08c89e493d3228c05688a304fe023c1de897a935f24dc22540bf914602fc529499b88f22922464c88b112d224e00d8019003a2322419cbeb0c4d1dfe4d788a48def1a9c37b464d9796103c34844bd9796103c3ae8bd717d6189c3b08561097910b617283df08d90d461a8842c8a87015441844bd9082224a1b8c6cb0d9e233a097c12f14890cce5828090863b1a1c26841d5857a1ae44f6417589a2150a05bc175114a229c54781d5142222a43bf83e3093e117425e86a7093222c443983ed07ba1a1c1b8831d09d61e84199808f077a02dc32683608eff16ec45141d5951e229c366849911621e843538175114a22a44398a1103aa2a6452f838b072a20b42dd86b083ab22943d086cd142221cc24c88b1093a12440c686a7147a27e41e487bd09d6228c13f808f02f2013402381d50c16085c103820909560b644cd835b0c1a)) (q (ReplayFast.packedGroup 6 0x282a20eca2911550e4e1d6876e871f0f8c41b438b90ba254442b4319863212ea1b0c07b16150cf6131833c869f10d445142e185c21f52107c73b0fa5006600e801903f50526011801f03f5044e0a181490839042e4ad88a281331de4451402d914e0e4c1ca82e505ce032c453838b071e222c2f18205105a22a40168211041e05bc0b188b10216229c1ca85bb0131042e56988ad09fa04d41b040cb9156230c43f402d914e0e5401685bb0133228c13f87aa805b0b9c17285e315e21d344618b2b115220b410282d705be103c5db8bcb156e229c1c58393071e0e5436c8099114a2a8c0f6838707522afc57e83db0d1220d422a8a7f0eba11e45eb8beb0c4e0d3c1ba85bb114628bc047827f020a044c53b840d14ce2efc5e98a7d14361d9c01688a7031a222c39a885113b62abc1f688b109322bbc0368216805b21a445388a3011e044c13f8375031a222c4568c0109fa301460d8c2b0d6a22b4451827f011e042c02a818d19a21d043c58c11005a0d841b288db09ea0af406584dd10620f0465383ed0b0615da35aca1110ae216c45883ed09ea1264577806d12c9160e2418694869f178c4538099114a0634454882d040a222c1c5838f072a1b640f288690b76229c451808f04fe0774085849900aa22c43e28a1110ba1e2c27a81d5106102662dd82e705ca178c45488c3105a081444580990f020c544d188690efa1e5442b4099915217f42f1820505ce0b94461888b1152268c195853301320e2c1ca88a71146023c089867510de20b435a8869069e0bc442d8a110c46160c27a88b10ff222840b382b5095d178e45385e306561ad4472486f84fe261a35ac6b51211178e1c783950f020234312839710de1b5c2f1486f8b5a2282428c4f509d6225a422c4ef09ca22e23d5c8a3011e21ba23ac46b11fe11d23bfc7c510d2172a3a8c48112cd163e508885711620fb42c7472f8f8a278204bc099012d1cae0ef865514451b4613a899c8d4b0f7c4e6429f853e0ac2323c0470c8d17e645585190d49017e035805f042d01960498065042d06e62fc8962822b063445241038c7a21a442e4101914e09ec2ed40eb837206dc07540ff8cea229207ec11901fe040c08080fd02291a6613b88c30489012e2ce81df00962af233dc6ab067d19560ef805707a1076647d81d8871320a4452881b0711183e0b883d08bdb2294244877e8b0b17f443482c28aeb0cfc1cb89d3115115ce31e886910b1142e4338af28987031c44844c1915218f445485fd0cea15ba25dc0770de911b61cb897e807722b41d5803b143d11a62fe88690fc5119644788aa88bf0dbc61544218b0a22a21d3c017002212ac275835a871320ac236434b915222b443588a10b121db42d585a912d5027e04f82f2822b075c27c811505e50cd6102820309b90b1615e86b906bd047e451811f076e044213cc52703be015c47740218042228c28985bb1155008601088a682bf2c24533402182be130425d84c30a2622ac2888021115a16b445089f914aa2b142df83c9162904ce45687a110ce20a44ef872f058904961e487b906c1010e2b087730ae500862898021008622ac3e787cd11c903c645882f30bda297a010c021114a17f445440438a26008445588a5008622a41cb834e8087144c4558021114a2a7419a88a10a2622ac0218b0b115218f411688690c45010e4ca85131156008445280430c3220a445383351142057c25d84c31246145c454834b01e204cc13f838d10d2229c2df88e501ee1a74484811b0fce0af43f88124826716ec455412591aa1082078c619009a0b6400088e48087144c45580430c7a22a2021c5130ed6144445585170b7a26bc01088a7066a057c26084bb098614042858923132a117c13c88a51052158c2ac88a1008203c445386d112120af402181250d661082078c5c1113205c430588a68087242415e86d10002228423288b1084226fc07980f102661eac1d383850712175c3dc804288cb1b44359445f811e08621c6c63d13190cd628985ad11550cc64c988a8865f0d3c454415f914e144c4558021114a1d243a584a510a212ec26185171152268c51485331146279c0b8860a81db228c05382d9009a03da010c0211151035e453818d0932246c2ed8028804300842618513115616ec451883b114d00a645387b505e605940ee40218a2200a43558021008a22844568735071a144c45584c10976130c2df85bb114e2c541e489f88043144c45580210b76228a04dc5fd0d09008628988ab0b86130c1c684691142035c45380290a26026c26084bb0a02142c0108331065e03b44ca80330e562b7427e40218d5622ac362814d0b8222c425a88a1114e0cac053833508be09fc45088a7031a13e43da81eb08ca021403d815f004112d626c82f10a661a62234c5130b5a22aa06bc8a7009a144c06b85ad1155035e04d84c31142035c4ca82d8871b00a435585131156026c26185110a2e1d042e188a7031a16ec4518a3d0d9a22b41c64465914207943da84af01df01ec077438d8b5a22842e088a70e8218f41c6873f15520d2c472804d13c50ebe0f283ae88af127c168894e808b22b439a8044875f058c0ef438d90d21df4430434f8c7a19d432a434b81161d421a3c08b0c4903b626180d701d900a626084bb0986144c4558511114e00a439a85ad11421e842df85bb0d9a) (q (ReplayFast.packedGroup 6 0x24161f687c515c923fe41a8a7e842b229c0c4821491f71c9440242fb80aa0bec29e48f987921ef4528414b856e052c1b2475b8f76228a0adc4f513e9018e45388b10796148c0ad80628eb31d643ad844317ad0a8645682a10fb51a5e24f86968817105c2054471891211c2042c119010a045a477c8a702de26223edc023003a2b64456455b93b21c642ad87da8cdf2afc1ed40fb81f627e20a6c14d0cdd238645680cd06810a7616a829c903300b440c47d790d213c445887c50ac9195632a88ef03bd0aa6011801d05511eee2d288a08e73041420b8669945e169450c42618a32248209cc0cd09fa098409c87388b3322b439685988c132c4459243b59796103c5404367876a0d9c1b2457b93f615ea01ec8a503d200f430442cd893e0b4451542a989fa0aa416645e3856e1f5a2b2c4f509d6217210ac16303ca01b20d8c1690f7606c40ef41c78aca178a031c16f0caa25b410a80630cd104260708109038d236602a8526881b1034452426984d21c3a46bc8a50abe187a46ac8a90c7a188a45cc05507c60f423f0c7e512821f823c6c3ed13fa222c3a0878c8e572bc419945cb9056172a10fc72b043d225e5208a78911329042b489b09107229c27e8655008e12740f7890090cf0f8c2394855914a1294428c8290bfa244232fc1270c5a29ac0fd404b83de012a31cc4d5061613ac26543a989b20ea2206c55f0ac502460578af10cae105c470840d1152197c0488a15136200140fd42b18c7222a2151c2a3056120de454867508411d5e4e5895d07821d5a3fcc9bf086e10ec4b847ef834616b445547dd915a135441247db92961be23eac5a514311f4e2fe83ba8f5b097412847ab82d21eda3c6c7fb1161000e50a80028ef32b44455476f991e1dd457b47439286187a39ec7350fd109e645388b102de12645818087149209e20ccc8a7034e01342c1403783320b6c01b473b8346280237ec08d05091bde114864e8dd32284340858912662b3a36bc5590ded1ad63e2815c800726c40018a4105e51a5e16e846a833b02d401a819c80db229c0ef88d703c10186030806d042d15ee316857b03f519ce3a083a88a430974290466f86d20d7a334c72b02ca0bca333c82b07c611ca312c5e708e5109e185885680ff1df4434838a80eb01d403f862481e322c41ea84990862228c21380f1095e192602380f68bbf0b9c4e2447785ae11da04dc829013515161e3869681bb151433486670cde09d42ef820303fe08042e085c301ba16b445085bb1146170c2e088a911621df4434815d071625dc4be8529123617d40478b030c46192407640dd915a1cd406e466d890624aa324c167095d177e2a288b10b7620ec45145458b7a065c2ef851304061e442a288a08c07124424e88ba8bc71c6426f409f89ea178c587809e87af0b6435483d68bbf22a42e085c309b219a42d688a10b76199c336866f10d2057426e87890a661e4c46985f502f2180c40087fd0e4a177a0e5c1e502b2072a317c8a301da0b640c584ae8bbf134438744bf990a1fbc643418b914e062c13f804d0d7906e60dc82f6875321f44f0894510a908fe1d484bf0b8622ac13b85ab114202ac45384ed12b222942ac823f09ef20a412f43a98b8622ac43e83a8897f16e445143a9875222a2242c8ab1186239a069c5bf0cd214c2067c0cf01a60ce21ddc8a5094a158a1bbc49907ce11ca18ec1710f6d0a36278831a84e70fac23540ef914212bc07782f2801314340044247914e12644a44009877600220fcc05108110746452815903ca07120ddc73d13b5066e45681bb039a12cc398864881fb07440e681210526228a059c3dd07ce22c40fc83f1098e0fbc01082470b7e219c39a84c7098a02cc36b819b0db902ce07e80b30e6a1e841f883ef05b2206c36684090bae244c4534247946a22aa0fcc8a50baa22a20cdc39709ed03f605987a107ce22c439a888b01fa131c25f84c50db219442eb85bf07922c5445340b387ba1a9c1f6886707ce22c440483f1098e0fbc262802101661cd412381f90db21e0418a84bb05e22aac45283770a92066c44488830dba1a9c4338809072e01dc2ef88a904621eb42fa827283f31cd436681f884e719cc242419b90ce0234430819b0c4a21ec43c8397115208c42ef86730c5d091e12383110bd20fc41f780b3098e131436e4247862217a439a8867072e01dc27b41f983f20fc41f780b307ba0f9c45884c7098a008412388a506ee1ad43c683a10bbe0e5c0468624848f175445441f987e20fbc05983dd0d4e219c26384c507da008439a824707460e843c683dd0d4e219c1f388b107da0a3418e83a10f1a0f743538867051a0f9c45881f907ba1e341d086a710ce0a341f883ef07ce22c41f688a504e6229a18ec6fd063a22a2123c6b511560ddc4b488a5048e20a444d87dc8d6b0e642dd83bd114507e6414855d03f109ce40d82d90166102402a804107461e3435380c305c2228c3de82730dd2137a1d4c8690f8a0cd214ac3a915920d541c38aa315422414565427384e60a52025c04b114d06be55388a681fb1cd40d74091879e024207cc0f901f91a6634c88aa879f0f3c584419d80220672061ca490185057e1e7815e8d671f6c452446d8e8611b2306c4831601178e43e860c8b0728244534577935622c21d7c3af114d12ee3e386b28947128c49b44358932) (ReplayFast.packedGroup 6 0x6ce55f814d07b504361de810c832b2234166418f8c86147c566416b8d1205aa0c5ca7f07a5061e15e89b30e1d05ae47f83d282b30414220411995fe2bec0f840f5823201ec07a414d942a00644fd8888828f002c57f8688828712340e5413b8612178a09cc1e1114904562b284f1158504265e58bd312f103fe31488a481f701d417940eb87c60afc453401d803a16ec45140bf824e1a2c2b481da816f0e244ae40a1814222b2059c1d1095d02861b482aa813b321464384bf0fee1c3a03cc81b07ad007600e88a680470e8440c401d803a17042e184d9014200742e185c109b2008c04e84eb0c1605c43d5808f15ba09fc2de85bb0b5a228408f888b00420c2c18c80ed05b2292431886bb009a13f41e382c5121219c44728549094215fc45284cf099602cc03c88a8814322b44cb88a8813b13ac3058171011e086413f85bd0b7616b4450811f0b86222c010800106460fbc4728549099618140b588610e6a1d044568b1509a60f1c45485f50e02154c33281a9114a235411286030c49008e2d688a10b86170426c85bb04fe008404784eb003a16f410284c7097213244548997115a008c47280bf0542027409d80a10441027605b8163013a085c15e86b904520d6c1e488690bea03ec07f8622813b170c2e084d91152222c04e8163042e08a41c688690bea1e4c3c48623021219d408a40bf803a170c2e084d91152265c4568209040e132425c820504fe023c2de85bb0b5a228444584eb0f9603b452486bb009a18c41e486cd017e09fc04786b9134213f404e8163120102fe03c809d02c6042205bc08f095e15f40238542814320ac3ec4079915a023c2758543095e04d40a6402383661d24011401d803a16b445040439146014c53d401d803a239436a884b0975008e47286d50975007600e85f5115100762dd88a3109a20fc4ab85bd114e09fc00e8209064a0d1c25688a902e201e433285ee803b16f427a887d109616ec19588a3003a02844528023114e05e45e58a2f020a11041aa874f15fe20d44608b2b14fe2c1453b85cf14ce12545eb800b0d12114c3ac808f04fe047c57d8021154631cc0908c11109a20fc4ab80b7114e07b455b80210bb231cc1958b05108e21f4415818b190a20ac6538bcb182220742588781176e30cc20785ad177e2fac50c8bd30c4e1144131864d1436010a05bc2c30fc61fac3f987f10fea17bc33280b70c1a22b4185872505361b3405f8186816f329c452818d0fb211cc2588781093a124405b8bb7186622b4600836f0726270c57884bc817f0f2413440239146229c13f808f098e0fbc25b84c50bd2161c31780230fb60534456404398321da402140a1909a20fc4ab85530be61fcc49c401d8b7a21f42dd88a3003a229427a8847109604e42d680a1017e1324454895713ce0c7445340bf9096213441f88a70d9a21f40bc88a304fe023c4ab887b10f213d445485f113ce19d446a81710ffa200410b86f70cb227a44bd83c90bae1c3c3d183290e3e1852050c021032a211c426883f10f613d4456830b0bba080c45485f10cea10e439288d5089601f415785930b221a32011c10b079227e200ec8a709060f74010832b10fa16ec451808f1096211c41f84f50b7a09fc0c687d9017e11cc36c85ad003a050c25c84c9041222a433a82b101d6228c13f808f004602840ac862f02761042075c97b072e051c1c280ea828f21f4451808f12ae13d426488a912f6279c1e48171100204220a1c63908590076195884b108e21f427a81d1003904e61958619114a229c0c7848300420f740e88473103a02fc00ec6d9114e124424e8021114a120c45185ad003a22940a38143016e1b1445683930271007600e830b099210b200ec8a7114609fc047897b07920e144fc87dd115a007418c862e885b22b435883c913f102fe1ee8473085a02fa2e9c8d30bea1fcc3f1458791460ef458a454f914e09d410181a31225150e456830b15b10e2660888da857f120c0c68694832719f43b888b3112d055e43487c50efe0bdc4a58686802f1f1c34f82bf0d85004e0ab801303262b1430080170db20b7c39688a90a221ee441588670d721a9c439870f04d21c4c371876305ee1f143434017915221cc35385d2802718040ab88a910e6005c00986a7158a174c288838884d309a4382452f992e326440f89a70af62294280c1ed114d0e9e01089bc868b1b343a484ba804f228c05584af004d09162df85ad0489098e53e892f08861a3a110c6ab054e29620f0c7430c41062e0c6837682e731cc63c8917111e1c0a084c8a703c2150c0ef40fb83ca063400f801b11620d1435e8163075e062c02a83e3093a0bec2a782bd0d72005c25584eb0f6e023c4f689a104060e9c10b88a911560edc0b982210d9a180c2f384df0a0213442e180fb04c616b445040fb821219d42978393115a161c43582b101f5153e0b187cb0f6d007e029854e80370634011801f0036126401448c99566255c46443d985ca0f62499c8ab13ce25f248fc8b113ba247a1ddc51912e5061618c85e8830722940c28183105215641dd4913914e22c424c80628edf113428e835084c30b5c13046b791460ef408846798426258230bc8a700a619e2247c8a90d02185a1e8c8c30d6d07660ec83d088fb242c3b74093891e11f2035c09300d60cfa488c8ad016d012608d8049022d))))) (q (q (q (ReplayFast.packedGroup 6 0x110429c843307aa26a214bc4f1031a22942fe8675097e21a431e8b0314920c543be86050982188c41480ff07aa0a5c4d482f70866166a11bc8690c7a222c42b86c90f9e23920e1c8b112560f541fd89a8836f11b433d809a826b1d1c03f40e9881e24b203bc055114201dc2dd810c80ef16ec03b88a50412187444586750b0622c435a87490e96129412d840300fb101c2b684a9098201f41974077914201dc2dd817880ef16ec50c82ab05a60824445862711622adc55f84b905f61a24209863d026a304430e88ad06de30045e581ed186633444508aa50666114c6538389046e2284104861d115a0eac01f80550c7a222c3eb862711621ad4451827f151a329c50c82ab156e2afc25c841305a60bec34481ed154a0ccc22983b7078e04845178529026a2f2c6198533065601dc0e1846d0afe06dc07441c3892222844568489007e30040f68cd114322a8c0e18279070a2a142bc840f125a17ec19e82ad0c5101de45088ad075609fc35e859d0bb628ac3e082d509621b14053807702aa03ba1c4cbb7081e0d5451c8579125a1d8460c8c2b13960f0427d895d071229f45e98bbf09fe037459541b7836e175a314c60309ae2382313c5bb0b0701542c188a2857f12641ea82be8c3b222c31e87350a161b243e788e48bf731cc608836f0c3908262dd8208839721cc33a85fd106e1c940e544b9951e0aba104c209003a22c2104c8a304fe17ec10480550a4e292400e8b02867312e423683388c4b205c3834287850e2572310c8ad18020dbc52342298f4e08a2039c0730f69181e0a48a788327286420588a114e2064a133c5bd0f21096e133825b0c0d185e445841c8c27172c586460b8fda24e20e5c7c9039516663d085988bf717ec00e88b08c0b19d441485fd0bdd17ee41d85bb114517ce4158376858f21cc353884f0f421cb44218763058d0efe16f83be8bdf24e4161829a83b301541f181d883c708740f144bd914a2a8431684bc8bc721f4502428f851e194a086c10d11451776461816900f1166e35187e6892b166c24a40fb83ae03ea0dec5f511f624e20abc1bd02ad0da655f83688baf01540b889008b9f0f8c24f870e89ff2c1427f45cb856222dc5394013802605420c2c35d0309164e39285ca8b2318f44458134866729cc1994587961a154a2bec6610ebd15ce16f84748ad329f41dd45658dc61e0c38745458d4e233a199cb05161a151419943cf950a0f3a2a9ca27029a125222fcb0508bd12ee5df84ba8a9329cc32f82b089ff29cc27f453184ce096c30f44bb86b612ea22fcaf110da14c205bccd1180222b46028c1b08be272c1e081e700fe02da2a2caf114e114c624a814d144d10361e483bd126908b611688a4873b0b5c1ce87b087030f9c1c0422d8bfa10320bec82902f9084e2fd893882071f1408140a5810e08b403080a4839b06f40e681578426055a296c8a703121f042c54091945e04145788af9161a22a4451809114621a2c53045058d961312280c73510c10f3e4968931079d13fe586849488fb30643b38c2b0ac2272c23e44f9803a28420e8c8a5090607420fdc12703f511d624f8474868f2efc1a341398aba04e2275c5050f59134e3c08612899f229c0cc842c89372f0424d44cb861a2892264c3ed0f8a249c1bc4291915602ac148424b915614c4481824a84c713bc1314429893210a2262c69d0e7d12fe0d488a6850f304414344bd94b629c225dc92d079e110e2218bd2880b067416c422789ca089a027c8a3009e1012223ca9f114d089e113844711bd027e04f885e874f080c1d3449787aa125c168875080af229c0d1894d00ae27ba206c8a51052103208dc8a30236192225bc7f514b912b642b82051075128628c873a855f0abc3578ab7081507660ec88a6892b2bc41948b0514e11236351893e8097012c45341d7914e014c13d81d686d30f6c45b810483cf119c0f3404b86da0da4025447994e222dc05744598f6a0bcc0f980fe8897228c13f8980814717b405181c0888320a445a443995e22b7a216c7cb1535105e453827b0c2d100e45288290805104e17d88348823102c53844038ab208620f7c0530805060635387a10dfd05fe0f781df09f2059402384fc82fb157c3d486f882f722b40bf817b02fa06041b588e1054e0b640128825088e089c27f43d789ea13a42b9437d86fa0bc2082c1050d5e2adc52d43d1856229cc2808aa082d71d340b5418b85a60bec34488350315027e43e809e8163056405843cf97da21021ddcbed14350e4e5f68626871b2fac50d4385892a1d621adc49517b10d5623c8758868f11e45ec43339646104a194cb2314cd0a5614a8afc86470a5457f400b852a002a18ec35515f90bee1aa8afe85a70d5400540af815e195a158c0af15f50abe20b84588557105c2204105820a11620d8c1b1114d072e41481ca84f30f3c395408d811a09e2154c00d07a10a861e7833284fb0b7c1dd401f803e229a011c3070045098e13e8544845321c429640d3840a034a0cec2d3033908961f182fa8037006c453422185660aa20f0c1bd0cf1072e2fe88050d4e21cc3f3414787da1f1443188b08233088455b829503c21ce454c81470b5a28640e5811915c2114a110c5bb03c1086645286750fa507860f08739153107865968ab7052a051c57f83d3106a29fa0e5cab7114e228c517812114ad) (ReplayFast.packedGroup 6 0xee402c849909e200240148039135203bc056841d0bfa21a42d983c6815b228c13f808f015a0382077c03900b213c44d489150a0e223c1dc8081115a0e841838499001200a40b784310856232c0bb841d06b219dc32a83f907ee09bc4704081805217f401c805909e20204435867503062c4c17b40e1877a1fe4088408190d600a401c805909e202041f685fd05ed02060c680290cea00e402c8499077217f434a80730c1a16dc5894029911600a203bc137087604fa039c4f1114609fc04780ad00e61ada004c281001101ce141818d093226a434a84870ff100a62dd8029114a016403b8081007201640b784f10aee0af4484849907ce10944d48021114a06342f983b91146023c13f8b030d4e1cd447289f90b7a0cac3e783c9021606840398a58810322b418584f11146246c13f818d02de1264477801b0bb607744f581eb020e16b4077407780520ee40bc8077115a0dbc608840f17962cac5518387145e041417d88a503da0c9453981f114fe0b4c34484530eba30042bc876119a2228c61980390b5a286465388ad06de30040908ab702be03a45788c1915be30ac5e0810880ef18f439a850b0d921f3c47240298b7600b4452818d00b218f41dc88a300ee0ee445180ad04fe0ef44f2808f00b2043402388a5031a13c424c8391056a00a203bc023120a165c28588ac80e70f54452818d02de1f2c040807900e60ff201cc5bb00720ee4451817900ed01ae40187ff0e0900e62dd83b902f2016424c8039114609fc44588a5031a1f14434863d067a078403586cd011e13c447780d70c6e0154196812509be055c268406b831a19b201cc5bb01c2222c31e80210e7a22b41b780590d6a14a46008b0519a230cc5518387114a07b40b784f109320ee45958c11114628bc0bc832504fe023c48d810509fe259457882fb031620d45388a7f070a03a42bc8c190ec230ac4e583c1023a19f45e088ad06de3004452818d194e0ed446d895d08ce1b4c0b9846103a210d4383881707560ab4174806b00720bca08ec27f142a191c54540e18b7606ec4568307114a063402c84f10772228c0bb827f011e0a0c05683bd03ca047c35b86c7023a0dac4b285e701c207120ddc88b114a0ee435381d5031a1f14434805909e2126431e85010fea200c3ff87df0fc218042fa882b038a0794115869515d20fac1f4841b03760b841888567051a0f2429e41d5914a0afc02c418587aa13c415a842f085105de18389e881ab16b403e40598b760162059c4211576072a02cc059077205e445188b100ef023c13f801d01aa1b34414888b0c7a1f5c3e285fd10d219d435a8103126621ec3c481710fe620043fe82170fce1c3c31186a30c290166458833d077218f445888a3114a01640bb8c01016631cc3e28869111607841b78a2f02b22a8c08282fb03da0c9453981f105a61a245958a7f08a61f5c2ec818d02f209fc6428c110d9a075445283b9007e12243e2818d02f2228c0478021030a01dc4338321058a1b8437587c1130a1a120eaccd10d6a13fc6538361186604344f481d50f16079a19ec88b0c7a22b400e873c83cf015441883ae80b302cc639836f145e0564551810505f622940f6863d064a29cc0f882d30d122cac53f8453116217641dc8179179632146088bb7081e0d5451c88330ec205dc6008427183230ac227877303ce321445885d906de30441dc817917962cac51781591546041417d88a503da222c31e832514e607c453f8bb714720b4c344845306aa103c4198761016631cc45181771802109c60c8c2b089e1dcc01080231866272c4858c8f193e13fc5df83b511b6257463c8c8b19361a4c02c835114de329c25341e799a213fc5df83b5194e0cf20bbc88b003a1cf2059c36f18222cac51781591546041417d88a503da222c31e832514e607c453f83b902f22bc424a88b1031a07440bb8c0101d230646158bcb150a0b4c3448453070a1f1443481e1081e20cc3b087d713d230cc4e583c101662c1466888a30242321465381e712ba236c0e485ad156e2bb20bbc63d003a2322059c8a5114605dc18c80b2884f2edc5e5840f133504263ab810911b5033e06784608803053c44e43f5977e0ed2192ca2f156e296a114c0550a4d02ce451827f01650686192852903410356442822880ef16b403b40cf8cfa1892059c8ad0616228c452818d0906074426a80a1016603b41538543112607a408d80d5019d0f1e41486190c3617121ddc2ab157e12e422485cb0b0d0ee62d688a0871b289c224868b06f70e24530415386f625920a8c2d90bd2054c0a8431b98220e32170c3b905c20c6a1c6c683071a30621dbcc110ed21d8460c836f17fe12ea1c6c38d08860eea1c4ca450bc2290a1b0c38501d215e423e4145828a0b6219ec81311b619120bacb17163203443308174834327e41e488f9009a068219bc0470b1503a65e58a8501d10cce043836d121d0b161628ad48643137c38583c9150508ae0b788a309ce27a419084ac84470fd420040ef914609fc450811b011e0bcc4bd80ef06c2088c11583c702c103be45088a3023603ba197c8c310750786294842683932f045e9897881a32c640f08b16819f0cdc06780d1039101f603b807d065d096e45683a108da15440db407d831a12fc452867504b61cd40d1874b0c2e268c03e432f841208da17bc8291162)) (q (ReplayFast.packedGroup 6 0x2c4c06fc8b1004e1cc42fe887307ae0bda059c0a9004e037c00b80b281bf22942fe86750306037c05440b3914a17f433a81830c7620a405940e7804e005c31d88290d4e1b6426681ca81bf17f443988b109d22c4c17b40dd804e1cc411b40a98002008c45640778bbe063413f8319062617a41df86cd0f721ae4382883100ed029e26f88b90e1d025e2ae8a0c8107009c3a0823680ef1504433882d03621e02031c6cf0a5613440834001800216ec451404180ee10dc09b4001804e16440008027111622c42e08499031a066413f85c301060f9c0318b030f95000654f888b114a19d42fe8183004e170404180410001020e31e807e8083164401340018b76229445883e7093205bc27484250796170445180970352129402080010106133a04bc8b11146009c56288ad063209fc45286750bfa20a43dc86cd07ce126429182bd0142222c0c180ff0ac6153c04b86e50a8d025e386870f012e23641658a490ed6000431d40978e1a1c3c2038571012d028638c85310e19025e164838e80db16bc0364089914a1574432404d84fe13a40b7818d093210b43e580830112078c0a889908083262c09182f28027081c0094029956e1dec2288b171632034434886610bc9009e2dd80a7004e0f9c31e888b0ff61d24020874b094a0fb428188ad11460f5443484f30a52246c1f5802907d2031c13d804d023617f433a84990346026c41489390d46025c06e8028812f060c14c8899065a05c422c81dc809b16b44504041805203744524027916218f401388ad10d61cd444584f8804f044402688690c7a22c405383ed1116009c02084dd02721ad2020c0290346010408e8111009a22c401382750b7a11b431e80a707da21a444581e107e20fbc26389f709d6037c1288097005201c413a80a707da068c24f83c305ba272402580e7036d025e3de86cd038e1812013c04d02220474236863d014e0fb4434888b03c2010445880290fae0284451827b011e025c05581a307de131c4fb802704a1028626e81210d6901362dd88b1014e0f74445804d0a521ad2026c0a7023e00a403886a9114601342de810b07c20f7c13a80ed116218f41ee88c90622010404281110346028422e80a90d52228c02683e10922117408784d7027d0286445863d07da051429983e5014203e20a2c60f13cd04fe272817a823f16b44504041822218f445880a707da00a428e851304760904121811f008221a42fe846d02061ad40f086dd0e961d24252813909ea228c08d808f02b6298c04b817109fa22643628311028904e63a58749094a21a431e85b71052174c29940418b7600a4088811f014e118c458807103461aa445189c5009a26e42e0804110520d1410c411f8b5a2282088c02901ba2292048c3890121037e01480a707de0fc42f5820312461e4445283dd0ba9009e03885eb04ea228c08d80ed011e298c02684fd01b2037c013835f0baa0552070c80504261342053c029022219d42fe8869027e1264053827502de13c421288d5011a015c0a940a7827e1264445811101c2029c01481a30f8a055c09f87c50052047c24c88690c7a04442fe867501c2029c0d1820304ce0ddc4a6882b0b2618d409c415782061fd4234882b08e504fe4458111014e22c409f801d116104fe08186b502431d243a584a50f8a21a431e88290ba625f208fc5ad114104762d688a0822b20ac239411180520374452410d915a1cd42e34037809a00da070c0290482038445885bb1076228a070c0290a2621a431e851d014e040c35a87c50e9603842fe8829078e174c4be40e18052037445240a78052068c08680a7116213c40e140a79116038445688730c7a1f1428080a701ba00a2053c8a50cea17f422081830fe615fc053410d81c222b4014851d0a261cd40ae889f0f9e2392070c029034618f443480e1111604540e18029074e1ad4081874b0e92043425284470bfa038436687c510d218f4414811101ba00a2088c40310aa086444c807d0ffa20043f9870b0dbe1f9a086c02901ba2292070c02904ea068c12080e100520e9c28e86b50e921d2c081863d048204342fe84a5022203740144111880622640b8815b0b76228a086c0dd1149038607088b0820f155c37d40e1893205bc0c280e081df0e5c30184d7067503861d2821e814f21ac107899905e102660ff813081171274131408588fe136c1d6852081030f14029808480b3022c0f74039890211da014c3b90c7a016427880290cea222c437803907da0f9c3fd8ab30a521d2c3a488690bfa22b43bc85bd08da228c08d808f123603840b388d4807300a433a886f00722c0c02c816f09e212641dc89a9084a16ec451808f10d217f40538735010200a42fe85bb114619d401c8b030c7a0ee40cf81a7149208dc25585250de9020604087350b76228c01c805902de1264278842513520ee409184af0131029e456846d01de067c053811b11aa059c07040ef9146109433a81231316038627e82f30916235204cc9f9079216f404c40818772020445680e100b2041c583810907aa0fb40148307007205bc2788499021a0d0c20f84c101dd043645683a1036d0426183802d1219041e1dc8081115a038401188a30052041c0d48616820f01640708499005a11aa077c5fd10d222b4183825b12720db410d40e180b2223c070863d0f2a1fea070c507111e) (q (ReplayFast.packedGroup 6 0x9dc45088a703460912022c1e3081e2f2c5968bb7142e0aac03a8aa1055e0bec07084550eba079451788a511422adc20580b103e229fc51c8833033e079c45188a70c7e30cc45581b3011e09dc60885ab033601140c8836f18021d8421385ab0336064445281ab068a01a45828285194e2c3464280b70aa6004a0b9ca2f114600640b94075915606f40f288a31142067c0f181e7114e18fc0f7807506de2f2c2078b2d176e285c1558ab702420bec07084550eba30cc0f68a2f18222bc441a8af914fe28e4419876103e607545828b0c83e716ac0cd8191190a30445db8bbf00260c6c5108ca703b906461078a0680eb229c0cb808f04ee13c40c881570332006c0c286370572132c179806f018e01d20f7c19b03d716ac02241e783ca228c458883b114d07962d288a083c7228402188a683bf13c40b78185043a087a0eec1030bb1011645680450d36281a0eaca1711420e3424a407380e62c320b6c4f105c60b740b6891e839716944788244837b072c45888a1114e1b343d4855b0b520d143e288690b4e16ac27689f105e209940de41cb9142229c2d2883b114506960d281890355032645580c910fd067e0e5888b033d074641185cc839722840cf8517114e169c43f41c5914a24e441485548387070c455419f915222840e287a90d9a14d40cf8027114d067e45080210b4a228c0cf88a6838b22842d688a71156145443f85a71141055e0c481568387031c13d8848837730441b7864a8087169c2d28042836f009c45341a7834e272a0d9c5a9114106c6453805304f614b441341ab90a222920d4c15d18e5069e1b789c68013127400440af9542285c45084bd015d06761d9819c8343004c51040bd8a3a119202cc8a304f602f402c419f8b622242027c0c1009d04b618e80e081ef04b407b419b8b56066a0cec39b0731066e2d484d8830719f424d417b839230120bcc1ab04e505de63c80ed02c2037c22688e9002105ce3458ade82e31a9c414854a82cf0c1c28c839c82cb31ec076410f81f2043a0b0c0eb0eee176464340af83b602ba0aec54d1071040e4e583c101f22a1c06f8c9f02061dba088cc01115a046c088415182a20bca037c2d9099601ba088c0e90af204420abc1e902ad056e0828669055d055e13d833682ab102c3348a5a822330441b7811082a70aac3348158814b1694517407b915a01ec1b6833e80cb00443b7405f80be01940524151856a267a0a2c8ab03fe284a088c7610221050623d8924827f22b40668161067d04d60008134827705940f981de824304841574139960a104c0d98608826f29c40fd8478826b22ac1018a0e82473084611837f070622ba088c5610221043e06f810e824322dc3374063820a22dc031411f854e0d02083c777020d044644a8110823b004422640e798f2039a08dcbcb081e1d72088c7731396037c526810f86a2327c081410781be327c22681038cb6004207fc7530eaa100207dcc2708b503e6233877481db119c64840eb92161dd2073c90b1921038616986888017002c34440df99a21c8a017ccd10e5100466688726801b00440068a490cc61c2401740dd817a03ea06ac4f5096d0236471808c801313bc00440b3831a19b2058c1050a9102b622f88a8815302f415440858a120212041c2cf027501f6006819c80ef0f3c0744073855e0ac201cc3d5093200e2031c0b107b5007658b8b19142a15f2009cbb707e900060008013004e144431e851b10d20e2c3e787cd117a000400980270a2218f428d886907161f1445883ed00e6000400980270a2218f428d886907161f1445883ed0a0e143445286750bfa060c09a885b09ea02b44d440178e320382009c0270b22004c01388b107ce18f43c64013802e00042b98077002e063400988a3004e1ae4054802700ee1ae43e2887d10d218f400b80131146000436c84c500c6007403b40638206020c2d188bd0cd601f42fa88d30c16018a054c54101aa018a041c0270d7203ac06a806280ef005c00088b1005a0502031c7bf0a79005e00988a3004e229433a85fd0306018c43985b3153e1efc03b87c9002e1ae4220837d10aa279c03e87ed0a7901de2d988a50cea17f40c1877d01bd018e0318591004d018e00088a5116212640318083115a22c41d0831309d20f2c3ce83ff0671018e00088b10932229433a85fd0306004c41480630c7a1b6416f8027098a228c45280770b66129203bc02711461efc43488a50bfa19d4116807d00ee16541a78289051d01de4528675105217f42b18271004e1efc434852b0d661b7c1ab406394a611ac1388296809b1efc3864013815203740138001015221cc05986a70026177c1f380d50bd20c6445883dd07da1a1c0268315031a1ee454f86b910e614f41f18a0314560dc4163404d87ce22c436c82df0f72137c38c84b30b31004e013804d01660824009818d0d72150436687b908ea1c12026c01301660504458401381da02cc00080a90d4e177c0c68873004e1b6416f804d0412005c35c801300ee1e0419383150dea0e5c03180010166009c16f80a9009a1ae410486d901da175407380eb0dae1e0c29e406380c604543338565106224443b2861080c71ee429e80eb101e15140cd8062809b000417280b30bbe22c424c816f09d2109402640ed81662a5c00040b3815202cc45285fd0cea060c013863d13aa) (ReplayFast.packedGroup 6 0x30401b407784ea22c40b784f1093212041ea822312ce201c16d84b111861bf200bc8a7002e009c4544017802e22a2014c49903460f541bc40179162229c24c8013002e02f445581a306f20fa41cf8029098622842d288a2805322ac06188a10b4a228a00dc8a71162030c41d4017914e22c44508017040a20ec2d288a2802f22842d48029114216a400b85ab0ef9005e05088a5015e229c45588b10026098445085a5145e055c00d8375165a285c1558ab702420bec07081ed1546102c53981f114fe0f4c6198ca71822321c2818c01002e153424b84351796046c174857902a21d84093815f00ee078c0818a210872072200bc8b1002622ac05088a504c2140c05788a704f6068c31b88a10b4a28bc366815700362cb450b82ab156e048417d80e103da2a8c2058a7303e229fc1e98c33194e321c639886903c213cc00b89a113d603dc362832d024e0f240af8111192e233438e841509a209a40ec870c805300a40f540af9142169445140a191421ea41a581b302c222c445388ab1142004c0d180c504f6126428180a1055a0f54240892b12ce142428782eb020e035a050cb2d142e0aac4538ab702420bec07080ed1542102c45888ab015e228400981a3018a169451780b103e229fc1e985030d9a09ec61986810abe12646538c8718e6026c43488290bfa1a8c0e281e109e6235c0ed891b027615ec0af80f70222028402b88aa814313f44f5871d13420f240504161914216ac3be410782fe229a07bc49905760b4402983c50d420bf2076c8b1114e22ac28188a10026068c062827b0c6e03b421a82ad05d6035a076c8a702ae09ec0d186370036004c36688a1013621a435586e103c213cc4f581b10aea1b144d083c905d61c3c3868b1f0832076206bc86903c215d2062c8a10b4a228a057c49900260b5c28c886302f22ac43fd83e905da14a43d7875a808b228c02380f6802722842d680451156080c0094075914e2adc0cf4017914e09ec06b4005815e001409b40139156228400980bd002e1464021c7a90a8d005e00980bd008a22a4102801710d6010c39a8a10808722ac02288a10b4a030c4514017808a2284454820502c2011445581ff002608e410080431142169445188ad047a057464288a703da30441b78c01165a285c1558af1063a2adc090883514fe109c44a840f17962edc09684550eba15e43b085191866272c1e08af9002e28bc45485d9160a329c586807503aa068200bc8ab008a22842d280c31145004e454801710d622842c487b3008a081400988a50abe1a043b6849306e6163426886cd158e25ba009c0170026229c45088ab115201141028189120e08042df85a90b5600c43be8a050bc61684458826b048e12644ee81b508e500a62d5877c802722a400b88a11156011400988a50dd21db445180c3041e25ba009c107114e07b4021840f17962cb45db8a1705562adc09082fb01c211543ae88ab008a2bc441a8a7f147220cc57c820103fe22a400b886b1142162410281710f8a2a8c2058495177e004c1db831b02ee00a4455808b03121e040628ae70e6a00c412988eb0b8e096406684f5060e2a22014cc330b4a1b3439e84e301da28bc4438881160a0a1c270802903a206020bbc8a10b4a228a083c8ab008a228406185a5114503b64e583c1194e07740bb8c85016631ca00bc045040a22a445080170b5203b443e823f020d005e02288a1115208140b08ca7115a010c6008b2d142e0aac455804515e20c744538ab7024220d453f842703c62be40d1836f1822103c5e58bb7025a11543ae85790ec208040ff890701da228400b85a5145e228c61988a903da057464281dd1442004c0ea8b051619058645286810abe1b343d48869105217f4247856f0a750576278808f033218dc037410790d21df426e40ed808a22ac45085a51146030e45388b103fe08040cc8b0305b1005e00b80c3116222a445081b30379030e06188ab008a229c0ff820103321e0408340c9914e07a44c740c38f76228a00bc017114a030c45580c5032e09b44568307008a229c13d824904b207fc100808b0f02067457388bb019a07ba061cc111802010c50b88a11146174400b8aa3145a229445381ed165a2adc0af8013180a3054456836f115601145788adf102e1c1c07d820103fe0aac15782fb088a0f440f88a7f084e22542078bcb176e038422a875d0af21d840dd83c1115208144348ca70f02241426e80c318e605742698c850191030e63c80ed02c2037c3b780110cb6327c6508c9915d6322a00bc8ab03ce1b3445087a9008a08040ff890711520814453808f11560314340855f0bfa20a4434855b034a15bc37c82c1091e00c429d865d037e259445887c5002e2bd406141ef89ca2a220f3c8a10b4a228a0bec6cd02f9013e02788a2836f06dc45541e58f8a2742021c8a10086229a0f1cc1106de22520dec7410b561e641d441ab920e23d4461410f8cfa205c087419f83da1042087cc110c4103266038c110976225454a87070e220f040644045914216b40224091945e2c1450b840b15e229c445080910541041e4ee8862808b011445440c981f601d205bc8ab0a3221fc064839510c501d65438107017a043a022c8a1115616944518277008a02f412281a3114d011645080450f521b3429a85a5114618fc4534045808a02f445581e51146)))) (q (q (ReplayFast.packedGroup 6 0x24e42b4802f15d6321441084dc80a712640cc84f1020e0ae41974049811e01c4055827b0346127c0298081078a075c4e0841700920bcc08b82dd05660f3448c89b50422036c127409f8ac22f2c5428013013e29b40f1867d139629c42978014813f103c496408390d2079202dc6a900b501d6066833e80b705144e640238a32008a02cc93b065d00de5138036809f028445840458bee053c0c040218d9a005e328879b01e20f244ba4005802e0084289851d000a22a4339819b114100be05b8561118a069c00a4021802e00844548869000a08fc0f2850513e1009e5e5855311a2027a010c8a71142080c0d181ca803f28e44688012802b2934075802e80270dbc608856903c6272c1e088c5014900164548021000a005400985a51141004e45188a704f6068c00f849f03ae014c02c83c50026013c4e0844b05b2016c04184fd0295005600a88a5114222b43d2834a800b22a400280219156009c4534005808a0dbc5e58a1705562bc418e801515420abc41a88a5115205dc6088013160a229c55b802708162cb40568a7f00422a140b080bd114628bc0b38075000a30cc64280b11142005445280170eda066c0b540b1980203a40f189cb078202c40ab80a5982a257c05240b1915205b405840bd8b4a2282052c17b017a03da03ac8a7002624ec03a409f881e2312032c0f9005f03b40178064812304342ec407583320cba023c0c10215011600a88ad114222943d2834a806f03a408d4015819622b445488a1014a005445380271156143c28485a501ba228a00ac0bf014a02f40658c01115a22a400b80131142229c55b8027031a22ac28785190a1209d461987a90d9a16944518a2f011e00dc03a86810abe16ac2df819b022200540238101008a04ac2c084910b9204a406680ee802b22a44508681004e22ac0638c85011e2c1400a88a9004e22ac0ff82010121005604f87490a6627c41958091002a0e5c118411186120c342ee84ca813f05dc00b88a1081a027a048c0131152009c45580370d5230441b78a1705562bc418e8111106a2cb40108ac114fe21b40bb82d909620a7c4eb8a8b0922289c09380e90892078c05489cb0cfa0f040af80f680eb032c45688a9114e009c45580a51142169445180c7190a14646198c0118220dbc50b82ab15e20c7455b8111106a2cb40108ac114fe07b40bb80bd160a2a8c03a809101d2078c4e583c10162055c60a895f01ed02c65178af11152285c05888a0825b2f2c58288a9077604b2063c013006e031a096c8d1025903de543877701be03dc1a8412d8e2e231205fc177014a02f458280cb115a0dbc6008a1705562bc4096831d1152304400b8013114231cc2ec88a7156e009c0f6811111562cb441a886d0a1e14642848a7f186616940e688a3145e00dc06e80c70086321456085610ee6037c1a8801101da29344e5889501d213fc5138449148202fa06ec8a704ea085446e84fd093e0634009808f003e105c4e08037078a132c360836304220372063c01312760cba052c8a9114e009c45081b7014a004c2d280c71145049e093868b025e04c4179411d85de1c6c00640c7806e031c52782d5023904c61b58226823b230c09881c2814b005c2ec8c73160a032c456836f1802285c1558af1063a22a40bb8c11002622844538ab7004e07b40888b2d106a21b453f82cd00422b0408e8167031230cc64285610ee6037c226801101da29344e5889501d213fc51380d11482029208ec8a10b4a228a052c0bf014a1122086c0f90239032e0bc80bd0026032c16688a6819705fc0bc80bd114216b408688a71156004c01b80c7149e0b542df80ca818f22ac1f083df018e032a086c8a1002e07d40868aa30eda25ba086c177114204342d68b2d142e0aac578831d156e044441a8a7f00422c14436819706de229c0f680170f8a17646398179017a05fc0c48c851102221c6198bcb115221ac608807506522a140b085610ee6037c226801101da29344e58895027619f42d286a710120c7c51785cd08a1065e45087350b8e22a20c4c8ab04ee023c0098921143a0b6c16a88c3149504360bc818902fe004c45488a102ce04320c4c88b115505fe45085a5114505ee543877701be113407bc01101da03dc0d488c682f322a40bb8017114216ac0cd8190823b037c076811c82ef22a40bb88a7004e080c45541779142229c45480271156068c28981ca80170a54005417382060c8a0b0cc1106de05820b8caf1025905b60a6867c81bb0adc15980dd05b1013e13b804e800b2adc50b8aa108160014453416b802e2284399896e82c3103c06b413b979629b409d40b195be05cc058415f94d2055e5e5817a82a30c5c03184ff04f22cb40138ab48277103c2b440b786de02da090c0630c25046e0f189ca82230aac09088a68207229c0ac836881ef328453a402f993e00ba076cc9f14e903865e0835a81bf329c06f40d790661d82062c8330ecd02de1c98766815f05b445840a988f2229a00ac0150151010e229811a804305ac08d4017802e004c45880211142229c3f783808043008400bc8a10b5a010c00b80bd1162004c45588a7034612641cf837907d2031c0cc8698808722842d288a2802f005c45080af008502c61bd867c815f22a400b8013114e0b5c45585191162218c3a080b7040a1fea031c063114d0286581832e806f) (q (ReplayFast.packedGroup 6 0x1d741b78ac1156e040c41a8a7f084e078c4e583c117960004596800b145a2adc0b98103106a29fc51c8257182205640b88455081e1d741b78ac100e22c1445181a3026a2bc4436805703461264278818513de253421a87b50f8200ac043806e80af321407b801312be234460a8a2701a229045308a79025a224a013c1350016228c5db800f0d9a014403680810016228c09a85a5143228b40008b2d15422adc52d8159020a0bec41a8a7f084e078c6088bcb02e22edc22a840f0eba0dbc5608c3313960f0451c88a5160a2bc4017886d11a2009c0098c15190a257c24c854d030a015c0328165151604dc087407987c20262036c73505fd01460008085034614744408887128e239c0ff820100a202e42fc8781006222941a68255093a124418380cd0d9a21a4414891d008a0e5c2a84051800214744a388871102254c366800b11461ef413a81a300a230043d0820f0b7e273c47988fd04ca22942f8864f01fe0cc2028c043001614745db800f11461ef436681c700a1012e0d1800111ce08040ff8781069a127405c80310922002c45187bd026a1ae411f82250096014e12a8781017202140848307019a0ec42a888af01c6135c08f89b480a330445e5800b145a05640b88001165a2edc22a840f0eba0dbc56088a3026a169450c8c3311ce2bc418e8201160a09d40d18ab7020620d44368a7f14720144059848311e6321405a80130d5223444338175144d01460ac8af1063a2adc081883514fe109c0f18c11179605c45db8455081e1d741b78ac11866272c1e08a39160a21b44528aa114b600bc01388d1182a004c4af8c85012212640c2805702ca2a2c09b80ce809721f450285b509b1003e042800b000209d445181a3026a1284024851d0a1e01c43198051001e0f840ff880702d201e430081690656020424f806d0a521afc025805280db1b342da88a506a619442df85b90f3e13b425a84d904ca1bb4377885f0c3e21ec43c806c810316e43a085b507510146250800b114604d42d28a190002012428e85b50e2a30cc516815902e22cb422a8b0504ea068c1b780710c660b744dd85eb0622014420484d903222bc44528aa10ce6300418e8105182220d453f835515822adc0d7808114b600bc642862d029a006c041408182b22bc418e8105106a29fc2d2871518662c1455b81af005e064c642808081070d1c0c1801281030d1c24d80128093127c0d1804880bb17ac01a811c80b303f453c881509a2058c45c84de80a70be417a83648093239c1a681ff04020b7200dca2d114629c430380a88017002c00d8043826a21a43a08083128e1cba011c35d015609ec0d1824d0402016a00cc8a5105214ec2ae88ec80172adc055827b034604d40008b2d18220dbc0388023011e2bc4619829500922f2c00c825703da22fc4ac893d0a3a142406181ff02ba321401d8c01008604d40d180ab0032095c49e8001117e147413d8959018600ec60081ff0092023c038848300160eac1ae803f028612c408888c30d5203d44db89670d9a0a8c3e1871b07c6061c179400b956e00640f681350002012401181530cde2bc4582886d00162cb45db84551796103c3ae8c1106de0a5441a8a7f1472035c36681a304f601c4055895903fe057464280c3117e142428e8257127a30cc047801311a213fc5138155162e2c640688a411546082c1068661110603242688a6110d21f140be81e1143204940e38aa4808731cc43487d70f8a17640f08b05004204641d5835d007e122425888c3136e103c36681530e361d743378ac1106a21b42b08a7f002a272c0f180e9144e2c5c520820b00ba220c4d080a680432f2c005829518660dbc6088bb7081e054c22a875d0cde2b0441a856114fe008201dc7351559008600a842702350066000813500420d7402c8c85156e2cb445280190092006c2ec8c73004600ec2ea8c0080772bc40058295114a2a841c3813914fe010c619836f18222b042b080151396078c074802f82aa056c056401980420d74452800100e202ac0d1813500b6147402c88b10032300439a886b142224f413285fd0f8a07d45038559105201a42b14019815600841ae80591162068c00c893d114a20a41a289f10ab201a412f401998220dbc55b800115e2002c5968295114a2a841c3813914fe01240218ac1160a04d4055802106ba0eac03886a900b2321445881a300b6147424082ad010a2f2c0118c330116103c366835302aa056c0568a85002629b443487d70f8a1cf40f084e309ba232c43d801910d2147400080ab06ba0eac038805911621f140f0808f011609ec0d18b17163208bc29f8a41029e00bc119891d0da20e5c2588a1f027e00ec18282ee805f092c0ff820b0962220c4b383e30fa1006633e8a7115922b2c00c814903fa24a40fb8825069215aa010caa1114a00040248bcb156e2bc40058295004630cc09a8b2d176e103c0aa815b08aa20d43ae8a7f147200bc00080490d9a008c6198135010a014c600873510d61e84010820f0102147450889f10dad020609a886b0e6a0d4c36680ab0346000456b82911422221c4148044804302ac13d88b1018613c443f851d0041014e2078bcb156e2bc40058b2d176e11543ae8c1106de0a5441a8a7f1472035c045827b034602b4468801300a63212017cc7310d217f400d80ad0baa1f142ec88d11802) (ReplayFast.packedGroup 6 0x10e2dc85b501a601fa01bc001001622942fe813510d2001c45884991146068c4148353006e010c28e8887128e00f447381ff0d9a13c402683ed07d224e416185eb00620994025829a809b002c45181a3000e22c413a82290002239c0ff816f093220f408989f30bd60af4018804d029e18aa025c0891299010e43485b90b6a01fc32085c4807b068c000851d11ce07fc100869707d206aa01bc00b114604d428280370b6a23f42dc864100fd00de00388b107aa05bc24c81a30a3a11cc1fd8536805f09d447980b5090900ae45884f102de068c057891f016a07e2013c07d123d006e37388fd0e921942008c561125a004c0f188d11396289c00a8073192e3264466881f052500260d188e7090a07fc10086a4800f068c00080070756004428c80b90bf20b5c0a38ad7006222940a0825d04aa002451d820105ae02e428c83ab03460ab4240834d00b60f8c01a81ad0d9a0bbc38d87088013175404d8869123a1aac1cb8009060e01d2008c135000e04645828275001628b40ac88a3034600045968c33002231cc0e6886900861f142ec8c1106de006c5e587bd0d9a103c2d283450eba071c02c8a1900c60bec41a8a7f005e095c013802b00da23f40698c010bea2174560893915e215844068aeb10da00544d88036805f0004596800b145a05640d188a304ea04d400881cd00361ef436680590b4a286403182fb106a29fc0e3840f000e04645e5875d00860dbc60887c510d231cc6198b05114a2a842ea848d013620a40398317180226c43708469144e2b0404e8af1013d00ae28e8953139d009e43486f10de6026c519401b8022010c03887c510d2001c13a800b1146068c168807d0036095c1668489032a115c2848027007e1f141d585d501361aac36d86f1042a0bbc187807b0601009e0e0803d0bda028c300809509fa24e420284cb10220adc152836714ca2114199401b800e0c0c008804300e20dbc60885d9026a1f1443481cd18e630cc08c8b05001628b40ac88a300022cb44528aa10baa1234414810518020a4c23482fb106a204453f82210af62adc0138a5b190a13fc1c28ac10ac200544e581e30b4a24b450c845101c1004600383ab0016228c0d182ad090201c400887bd0d9a006c01f807909620bbc38d84df00aa06b44da86a902220a7423882bd0b9d006e0058a2d02b204d44518001000e0eac156800f010201c400886cd00da2bc418e836f081e04645e5875d1822300456085a5090230cc582827503462cb44528aa1020a20d453f8ab7005e2a1400d8a6d0026321424c83d5127627bc0158a9312cd006e5168a5b1432228c0c9862d029a006c33e402b8932077a008c1a3093e1c8403e86a8801f12040d1851d11ce07fc10086cd139a12c41ef805d0d51001e0d18001000e21a43e2800f0a3202e42fc810900622b5c4528265113620a436687450bdd003e00781350f8a002c451801118021cd40c740119866001c021836f1822176409a81cd18e6002c516815902e200045968bb708aa2c1413a88a30346004409a8001165a002c4518a2d176e001c0218071009607b424f8c3306de30442ec87c510d20734639815902e2115413a81a3156e08540b9810314f220d453f8355158215840288ab702e6040c41a8a7f0bb21f14639882908d2204401540519546296c27f84bb03c6272c00a8c8511ea277401388111272180440382dd035e132c028401197961ef4366840f0b4a1d740e3805914322b04031856105f620d453f842703c6272c00a80eb190a037c114876f09be004438980ed1362039c4af8c15118a23445138121156e1122028cb3110ee1aac3f2404b8bb21f1443481cd18e605644528aa1091a20a4082829308d20bec41a881114fe00ae619836f182205640b8845506aa2b042b08b05156e009c64280151396078c25d87d50775009e13a88f513ba128a007c0070f8a21a400588a30346000428e8947001e02e42fc827d0f1e1e5c01888a5038e099444d848d105215bc0dc400f800214740038275001e30042ea88a50b7e23ca007cc33001628b40ac800115e20c7409a80070f8a251c434895310b2010c1b78c110bb207346398171165a2edc22a82751146068c013800b145a0564000851d11ce2bc418e81ff026a001c3e2894710d2254c42c804300e20dbc60885d918e605c45968bb708aa2c1413a81a3093e0f0c16e869708de280c00788f30126121c05a85eb0996277415b8c8506ce270c3048a7f06aa2b042b080151396078c25d8a2710da2adc081402797961ef4366840f0b4a01643ae8a191582018c2b0883514fe109c0f189cb002a3214114806a801f0564578831d06de3044639817108aa22945508469020a2bac41a8a7f06aa2b042b080151396078c25d80ad156e296a003c00b145a05640b88001165a2edc22a8b051146068c09a8085001e2f2c3de86cd081e071c3ae8051004e146405c85f9147600c40a28ad71542080457882550f0200ec082831d069a300441a886d07c6127424c849114fe05d464281231472109c51380c511a2012c4628c1103c606ec60a8307019a014c1e080f70aa2074c07d80d901ca2b2455b87071486001a013c0510d9a002c451806d180204d400588a3176e003c36680510102169450c8c330f7a071c013800b145a0564000807915e20c746088bcb02e22cb45db8455081e))) (q (ReplayFast.packedGroup 5 0x44738205066a1fa443d86cd0b7e220412488f310a60112003c003115a1e8409a873503461cdc00380110a3a002a008c3d50932000c456827510d6068c00088e70d9a04540598205114a16fc00583530492221c0224007800e229412b80110a3a1b342df86510f3624f445183c90fd2011c027401184ea00042df88f28017000c45687a1026a1cd413a86cd0b7e194445184f1002e208401d4007915a1cd4555859f0265000e0018007000217e2003c001000602e40d1851915ae001c4588499114a002c16b8039028e280c234858510d217f40188265053602244a6400b914a04d400080030172068c28c8ad7000e22c424c88690bfa20a4366800b0026229400580030d9a20a42fe8869000202e40d1851915ae001c45884990f0e0042009c031005a0994315883d0b1e15bc1f687850025002e0018519000e22c424c81a3069a0f64173800a802723dc00c4011806200b4132862b107a15bc29d83ed012d002e28c80010909000e00388b100e200040058011000600544ee8311160600bc28e81a304ae0fac2f5893d0ff614cc2fa83ed10d209d44ac833508c6009403b803f0756228c015822902de12642d286cd1272019c06a82bd056a1ab43da80130bd90056458827516062c7c16d84b1118602342ff40038016228c0d18007116209d401b8071002200ac11487bd00022c0c01785090a1e147457881ed04ae13c409a816f1866321c5168b2d176e16943668a1900da300400183d507d627742318c730bd600cc01280f300c228dc55b802080072f2c0ac817100022cb422a840f0eba0dbc6088ac1063a22c42788b0502de12646438135084610941ab80410e26018c001883510da289c53f801e8023002c45181a3000e22c413a816f09e201c4008802704521ef45818077075600f445285fd10d212642d286cd00261ab41ab82bd07da0fac4ee841f127217ac2588035087a10fc012882f05e5004e370801b0f9e026a008c03d00022cb40058a2d02b22a8408282fb106a29fc0c5803706de304458282751866001c64388b11146068c09a8bb706aa004400388b109e201c40b7827511ea247a008cbcb0f7a08a42d2840f0d9a28e450c806d01ae3004009842711a2078c4e583c100860f546398011003a0052021caa1114a22c4278816f093210941ab87130af619fc0a8403d800e22c40b784f104ea251c45280010a3a068c5818485016a00c4315805f0bfa09942b78887110221a424c800b1146010c01e88b080871ef411486cd029e1ab41ab82bd07da0f5420f821b127100de13a800b1146068c09a803704ae010c0008037000e22c40b784990a3a00bc57184f10225) (q (ReplayFast.packedGroup 3 0x2b5c13a8249000622b44358881110e1e5c02240078012001c09a8003115a09d40d186a70d9a16fc005851d00da228c1ae804f0baa00ec51f88a48017000426488f301362292004c135000622b413a81a30002002428e800b017622c401d820f040a24f44f8806912b208d445284f68013000c45687a1000e120409a873504ea21ac0d1800111ce012400480230052081405a82db006a228c458803b0d9a1ef412481cf0cc600344408887051620540a7813c800f001c45881350f8a000c39b88ad0f421cd413a886b0002004428e88750a3e08142cf80bb0322256436b88a4802304d43e28003115a1cd413a886b0346) (ReplayFast.packedGroup 2 0x1152000400288ab0b5a2282000c003115600044534003914e000409a81a3000622b443580070a3202e451d8ad7028a08043c0800b000e00042fc8003115a229428c81a30172051451d82010f0200240a38ab90746146440583f3001d002e39a858e8013000400385f9114a20a428c81a30172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804200800a000004040000800000000000800008000000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804200800a000004040000800000000000800008000000090000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804200800a000004040000800000000000800008000000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 87, 107, 155, 174, 182, 205, 207, 219, 229, 234, 243] 0x804200800a000004040000800000000000800008000000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

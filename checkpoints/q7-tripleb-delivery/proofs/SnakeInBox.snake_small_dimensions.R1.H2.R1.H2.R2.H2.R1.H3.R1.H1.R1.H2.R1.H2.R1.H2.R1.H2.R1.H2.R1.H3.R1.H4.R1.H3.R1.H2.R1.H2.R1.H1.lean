import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c69893)) (.fork (leaf 0x1ba1742d84d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe45c124e)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d21a432849) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcad8e240)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba15422815) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe619c31823) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbbd702de)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x5702e)) (.fork (leaf 0x19a2744688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf15db256)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021c43786d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd8daa248)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xba16c2a853)) (.fork (leaf 0x13e2744d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x109e0c264)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1be17c2b84f) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb2d5e2ba)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13224444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xeadce252)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd259d338)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e27c4b817) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x103e003fe)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xda19422825) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc357f2fc)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x14620c11803)) (.fork (leaf 0x1a224447889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf95eb25a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63cc698b3)) (.fork (leaf 0xf21d42a835) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdf5b724c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x17a2d44e895)) (.fork (leaf 0x1422744d895) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10e615428)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea35462895)) (.fork (leaf 0x10815d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba36c6a8d3)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe75c738c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xced96242)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ae2644b893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x101dfc260)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1f636c6985b)) (.fork (leaf 0xea19431845) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbfd782ee)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44680d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf55e3258)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdc5b124a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d893) (leaf 0x153876))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10c611266)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c23646a859)) (.fork (leaf 0xd619431843) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb6d66234)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19623445883) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeddd43a6)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4668ad)) (.fork (leaf 0xe21bc3584f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd55a3344)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbe15c27847)) (.fork (leaf 0x1722844c889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x106e06262)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xc758723e)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xda1341680d)) (.fork (leaf 0x16625449883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xfc5f125c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12781e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11161b268)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 17 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 21 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1742a84d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144858))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe65c5250)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e639c718a3)) (.fork (leaf 0xde1ac2582b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x121892)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xffdf83ee)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xea1a432863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbdd742e6)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x6704e)) (.fork (leaf 0x19a2b44888d) (leaf 0x148860))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12c8a8)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141852))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12589a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x20238440861)) (.fork (leaf 0x1b62744d88b) (leaf 0x152874))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10ae0e264)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c6a899)) (.fork (leaf 0xe619c32863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xb4d62234)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x19226444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xecdd2254)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23a4738a9)) (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd45a1246)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x20230440841)) (.fork (leaf 0x1b22644b889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x105e04262)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11f80e)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x15222414809)) (.fork (leaf 0x16228448889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfb5ef25c)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e638c59873)) (.fork (leaf 0xea1942a835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe05b924c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be35c4f897)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x185703604))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x110619268)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xbe16c2b84f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb0d5a2b2)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x18622c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1298a2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xe21b435865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd0d9a244)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e27c4b893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x102dfe3fa)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f636c4d85b)) (.fork (leaf 0xda1a432825) (leaf 0x126645274))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x11e80c)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4780f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf75e725a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3cc59873)) (.fork (leaf 0xea1cc32835) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdd5b324a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17627c4d81b) (leaf 0x154878))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10d613424)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b23544c859)) (.fork (leaf 0xe619431823) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb8d6a236)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7)) (.fork (leaf 0x1962ac45883) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12b826)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3bc738af)) (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x124818)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda1ac2684b)) (.fork (leaf 0x13e2744d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1328b4)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d21a433865) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x120810)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1541a815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12f82e)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe35bf24e)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1622bc568ab)) (.fork (leaf 0x14227c4b88f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13583a)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba35469855)) (.fork (leaf 0x1ba1742d81d) (leaf 0x114621440))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x106a0b) (leaf 0x146685286))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1288a0)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1b43582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcbd9031e)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2744c895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xff5f73ec)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f63746d85b)) (.fork (leaf 0xe61ac31823) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbcd722e2)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x5d03a)) (.fork (leaf 0x15a2744888d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf25dd256)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd9dac248)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xee1cc2b853)) (.fork (leaf 0x1b62744d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10a60d264)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1378be))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x11a804)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x19224444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12a824)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23a473869)) (.fork (leaf 0x1da1b435865) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x123816)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422644b889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1318b2)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc4581300)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x12222408809)) (.fork (leaf 0x16224446889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12e8ac)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63cc59873)) (.fork (leaf 0xfa1d432835) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdfdb824c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2844e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1348b8)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xc217c2d84f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63cc6d8d3)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x12622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe7dc838e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa611421803) (leaf 0x122814)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1025fd3f8)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1f636c6589b)) (.fork (leaf 0xea1b434865) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc0d7a2f2)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x15e27c4888f) (leaf 0x149862))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12d82a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdcdb224a)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f44087d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10ce12422)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23646a899)) (.fork (leaf 0x1c61ac32863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb7d68236)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5)) (.fork (leaf 0x15623c45883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xee5d53a8)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3345686d)) (.fork (leaf 0xde1ac3382f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd5da4346)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22e44c889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x107607262)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3544e85d)) (.fork (leaf 0xd219c32849) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc7d8830e)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a625c49883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xfcdf225c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe2dbe24e)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x111e1c268)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b23544a855)) (.fork (leaf 0x1ba1742a84d) (leaf 0x115623444))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee39c6b8c7)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021f42e83d) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe6dc6250)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d239c718c7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xcdd94242)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2744a815) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x130830)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0xd219431825) (leaf 0x13a844))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11d88a)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x72064)) (.fork (leaf 0x15a2744680d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xf45e1258)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdbdb024a)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xea1cc32863)) (.fork (leaf 0x1b62744d81b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x133836)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 8 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xce19431823) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb5d64234)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x11e23445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xed5d33a4)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c64869)) (.fork (leaf 0xda1942682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd4da2342)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xda19426845)) (.fork (leaf 0x1722644a889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x106605262)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13c848))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc658523e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a22c448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xfbdf025c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe0dba24c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x14227c4e89b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x110e1a268)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 17 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe17c2d84f) (leaf 0x118629450))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb1d5c2b6)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x18624c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe9dcc252)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xe21b43582d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd1d9c244)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1035ff3fc)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1b432845) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc2d7e23c)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x11620c05803)) (.fork (leaf 0x14224447889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf85e925a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc718b3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12681c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3345688d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10de14426)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f63746d8d3)) (.fork (leaf 0xd619c31843) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb9d6c236)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4f01e)) (.fork (leaf 0x19a2444688b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf05d9256)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023c4778d1)) (.fork (leaf 0xde19c2782f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd7da8248)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xde1ac2784b)) (.fork (leaf 0x17627c4e89b) (leaf 0x151872))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10960b264)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21a432849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc9d8c240)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2644a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xfe5f525e)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe3dc024e)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17e2844f88f) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11361f26a)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235469895)) (.fork (leaf 0xfa1742d81d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x128820)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x202384688a1)) (.fork (leaf 0x1d21a432829) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10613f) (leaf 0xcb58f240)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c868))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xff5f725e)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe61ac31843) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbc5712e0)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5b036)) (.fork (leaf 0x19a2b44688b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf1ddc256)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1021c428831) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd95ab248)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762744d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x109e0c416)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021842e859) (leaf 0x13783e))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xb355f2bc)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15224444809) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xeb5cf252)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23a4738a9)) (.fork (leaf 0xda1ac3282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd2d9e33a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xee1cc1b833)) (.fork (leaf 0x13225c4a889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x131832)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc3d802fe)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x18620c21803)) (.fork (leaf 0x14224446889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12e82c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63cc69873)) (.fork (leaf 0xfa1d432855) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdf5b736c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2744d895) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x134838)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3544a855)) (.fork (leaf 0xc217c2d857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc73877)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce38c63867)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9611421803) (leaf 0xcf597242)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1025fd260)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b634c4d85b)) (.fork (leaf 0xca18c22825) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc05792f0)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2444788b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf5de4258)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b1360)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023e440879)) (.fork (leaf 0x17627c4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10ce12266)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 115, 59] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b235464859)) (.fork (leaf 0xd619431823) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x11b806)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023f470881)) (.fork (leaf 0x13623c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee5d5254)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x140850))) (.fork (.fork (leaf 0x107145) (leaf 0xd5da4246)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xde19c27847)) (.fork (leaf 0x1b22844c889) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x106e0640a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10813d) (leaf 0xc758730c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xde13c1780f)) (.fork (leaf 0x16625c49883) (leaf 0x14b866))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xfc5f13e0)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfe1dc39857) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe25bd24e)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f636c5d89b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11161b434)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 24 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3646a895)) (.fork (leaf 0xba1542681d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba354668c5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x102a03) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xe65c5388)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1005f93f0)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be36c6585b)) (.fork (leaf 0xd219431845) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11d80a)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f63d479873)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdb5af24a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xda1ac32863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c6a859)) (.fork (leaf 0xce19431843) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb5563234)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1922a444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xed5d3254)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1b43284d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xba15426845)) (.fork (leaf 0x1422644a889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x105e04406)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23746a89d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11f88e)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x19222424809)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfb5ef3dc)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e634c59873)) (.fork (leaf 0x1ea1d432855) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe05b9370)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x110619430)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe17c2d857) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb155b2b4)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14624c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe95cb252)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xe21b43584d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd159b244)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1035ff260)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xd219422825) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11e88c)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x12223c46889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf7de825a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdd5b3364)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x10de14266)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be3746d85b)) (.fork (leaf 0xe61ac33863) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb956b236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x87)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12b8a6)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x124898)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbe16c2784b)) (.fork (leaf 0x13e2744d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x108e0a264)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d21c434865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x120890)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xee15c1b817)) (.fork (leaf 0x13a2644a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba15429815) (leaf 0x12f8ae)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe35bf37c)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2844f897) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1358ba)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1aa34c62895)) (.fork (leaf 0xc21742a84d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021e434839) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xe5dc4250)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x121812)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2744c895) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xffdf825e)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1c61cc35863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbd5732e4)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x6604c)) (.fork (leaf 0x19a2744888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12c828)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e61cc31833) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12581a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762744d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd619c32863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xb4561234)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15226444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12a8a4)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x123896)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722644b889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x105603262)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc4d82302)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1322240c809)) (.fork (leaf 0x1a224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfadee25c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e638c69873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdfdb836e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1422744681d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10fe18268)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 5 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xc217c2b84f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14622c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x129822)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x122894)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x102dfe260)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f636c6585b)) (.fork (leaf 0xda1a432845) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc157b2f4)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x15e27c4788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12d8aa)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc69873)) (.fork (leaf 0xea1cc32855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb2362)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10d613266)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23646a859)) (.fork (leaf 0xe619431843) (leaf 0x11e635270))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb8569236)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x85)) (.fork (leaf 0x19623c45883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeedd63aa)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23bc738af)) (.fork (leaf 0xfe1bc3584f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd65a5348)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba16c2684b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10760740c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3746689d)) (.fork (leaf 0xd219c32829) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc8589310)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13a2540e815)) (.fork (leaf 0x1a62cc49883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xee1cc33837) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe2dbe37a)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de39c578a7)) (.fork (leaf 0x14227c4d897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x111e1c436)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 2 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba36c668cb)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe75c7250)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xce595242)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13e2644b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1308b0)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b634c6585b)) (.fork (leaf 0xda19431845) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbf57723a)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x79072)) (.fork (leaf 0x19a2744680d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x102151) (leaf 0xf4de2258)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb035e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xde1ac33863)) (.fork (leaf 0x17627c4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1338b6)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c23646a899)) (.fork (leaf 0xe61ac32863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb6565234)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13623445883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeddd4254)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1b42682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd55a3246)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xea1942a845)) (.fork (leaf 0x1b22644a889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x106605408)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc6d8623e)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xba1340e80d)) (.fork (leaf 0x340580a012223846010) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xfbdf03de)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc39857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe0dba372)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x110e1a432)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 24 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe17c2b84f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb255d2b8)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x18628c41803) (leaf 0x1458da))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea5cd252)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1b435865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd1d9c336)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x103e00260)) (leaf 0x19a32462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1b432825) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc357f23c)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x12620c09803)) (.fork (leaf 0x16224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf8dea25a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc71873)) (.fork (leaf 0xf21d432835) (leaf 0x142854))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdedb624c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10e615266)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xd619c31823) (leaf 0x139842))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba56d236)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x5602c)) (.fork (leaf 0x15a2744688b) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf0dda256)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023c4688b1)) (.fork (leaf 0x108a0f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd85a9248)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb215c2a853)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10960b414)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21e434865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xca58d240)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2744a893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xfedf625e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xee19c2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe3dc037e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x2b5))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x113e2026a)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d4a7f0cf7d16a13f7e7be8b4e9fbb3df45a64fdb9efa2d2a7bacf7516893f667ba8b429faf3dd45a04fd59eea2cfa7e9cf7516793d9e7b38b229fa33d9c5904fcf9ece2c7a7e6cf6716393f2e7b38b1a9f933e1c5894fc79ee62b0a7e2cf7315813f0e7b98abe9f833dcc55e4fbf9f022ad27decf7f153d3eee7bf8a9c9ef33de45464fb99ef22a2a7bdcf7b14fd3dbe7bd8a7c9f0729bc7c18f6f14c13ede7c18a5c9f6b24e404e4fb3926a023a7d8c93900c53ebe49a80529f5b24d40284fab855a25327d4c9030b161c127d3c2dd09293e961fb83e49f47175c496874a9f430dac7a04f9f8c861aaa7cec94909663e6e16183209f331abc31e868e9f2f39547a04f9598be31847c9c2c512913e4661f8f4f18813e3e3ec87dd12b53e360b789409f17251c1878e39062d3e2649f868f13b21a3275cca95152e3dae2c6808d12953d962d0809b12853d9e58b8f4d16313dd659c8b3b1ee3193c4a081050ca2250a7b6cb25130e2c9a7b4cb5516ae3dde096813b127e19bc4a04f7d968e3d545a44eb7960a2c0c4c18adc9f0f3e1c5788b009f0f3e1c75b8f73158a3e0455b8f7d15463de45498f771ed23db47b88f751ece3d947048e0714453d967b28a309ecf3d9c51f4f759eea29227b8cf7114ad3db67b68a669ed33da453b4f779eee2a1275bcf731f023dfc7bc8f7b15b22b6c5648ac315662ad45538a9f151a29fc75b8f6f1ed6297c5308a5b149e3ae45264eb794de3adc5354f879ee63e047bf8aed15de2b747c28ad515862ad454e8a9512ee2a5a7c2cadd158e26045644f839f06292c7a48a4c9f073dac5274eb78c0624f27b9cab91ea62aea7c0cf7f1efa2a827bfcf7f1f023dcc7b78f6b14e229cc5358a5f14c2296c5278eb714993e067bd8a809eff3de45474f7d9efa3dec7bb8a829efb3de45484f7b94f23d4453d4f79950e3d2c5444f779ed23dcc53a4f699eda3da45324f6d9ee23db452a4f719eea3dc45234f759eea3ddc7038e0514413dde7b28a2e9eeb3d9c51e4f739ed23dbc5314f699eda3da45294f6d9ee23db45224f719ee23dcc7028e03143d3dce7b28a2c9ee33d9c51d4f6f9ed23dac5284f699eda3da45214f6d9eda3dbc7018e0114393dbe7b28a2a9edb3d9c51c4f6b9ed229047b58f6d1bfe37f450c4f6d9eca289a7b5cf6714693da67b48f6b1c0237fc50d4f6b9eca28a27b4ca371ecf24e45194f65926a28927b1c00913ae002a7b0c00913aa002a7afc00913a6002a7aec00913a2002a7adc0091392002a7acc0091352002a7abc00512d6001a7aac00512d2001a7a9c00512ce001a7a8c00512ca001a7a7c00112c6000a7a6c00112c2000a7a5c00112be000a7a4c00112ba000a7a3c93b126e255a7a2c939126a25527a1c9371276254a7a0c9351272254279fc00b1266002279ec91d00153cee45f800a9e7322f40054f379106002a79ac7bb000d3cce3dc80069e631edc0034f2f8f6a001a796c7b3000d3cae3d880069e531ebc0034f278f5a001a792c7ab000d3c8e3d480069e431e4c0014f1f8f22000a78ec78f00053c6e3c680029e331e2c0014f178f12000a78ac78700053c4e3c2800a9e2319940034f0f8cc6001a786c661000d3c2e32f80069e1319740034f078cb6001a782c659000d3c0e32b80069e0319540034eff8ca6001a77ec63500053bee31980029df318c40014ef78c5e000a77ac62d00053bce2da80069de316cc0034eef8b62001a776c5af000d3bae2d680069dd316ac0034ee78b52001a772c5a7000d3b8e2d280069dc3168c0034edf8aee000a76ec57500053b6e2b980029db315c40014ed78ada001a76ac56b000d3b4e2b480069da3159c0034ecf8aca001a766c563000d3b2e2b080069d93157c0034ec78aba001a762c55b000d3b0e29c80029d8314dc0014ebf8a6a000a75ec53300053aee29880029d7314bc0014eb78a5a000a75ac0070a560012759c0070a520012758c0070a4e0012757c0070a4a0012756c0070a460012755c0070a420012754c0030a3e0002753c0030a3a0002752c0030a360002751c0030a320002750c0030a2e000274fc0030a2a000274ec51100113a6e28680089d33141c0044e978986002274ac4c100113a4e21180089d230b5c0024e8f85aa0012746c2d300093a2e16880049d130b3c0024e87859a0012742c2cb00093a0e16480049d030b1c0024e7f8532000273ec297000139ee14a80009cf30a4c0004e778522000273ac28d001139ce14580089ce30a240044e6f850e0022736c285001139ae08e80049cd3046c0024e6782320012732c1170009398e08a80049cc3044c0024e5f8222001272ec10f0009396e08680049cb3042c0024e5781be000272ac0dd0001394e06d80009ca303640004e4f815e0012726c0ad0009392e05580049c9302a40024e47814e0012722c0a50009390e05180049c8302840024e3f80ea000271ec073000138ee03880049c7301bc0024e3780da001271ac06b000938ce03480049c63019c0024e2f80620002716c02f000138ae01680009c5300ac0004e2780520002712c0270001388e0028025000d38860028023000d387e0028021000d3876002801f000d386e002801d000d3866002801b000d385e00080170005385600080150005384e00080130005384600080110005383e000800f00053836000800d0005) (ReplayFast.packedGroup 6 0x250c87b9069129e0f8c4a39061220205b4881905b20d2253c4a1864d127e251c33585cb21323c1c34585ed0d6a3ba47848f47218642d444b87c90f8e245c48487bd1e6e43fa881c9450352133c26c894ca203416c4a190f720d2253c1f1864d128e418449f893d217e16fc33590bd1e0e1a2c774861b0c3a3c247a386b5218642d444b87c9122e24243de90fea0df1d5c83750ff92b63d0c4928ed90e9543ee4a390fb129616043f68905201a438c79690fd9e8e1e7440f50fb89d2253287ccf931c56389c7a48e1121f23e8c378908f201a3ed287cc3a707c543de3bd893c9ecb23c450488f6a0cb406c0f98240a183251c830858b0b0a252c86090ed87ce27041f15067a1d6389c7158e29006a00ec01c8947006e24fc865906720c243b483289430efa251449e8f6520ae418c4a78769048206ac8454f0992863be477d871521b23c22834c9430c9a24448459069112943d67b2893ca1e7336c67850499b9213b46e550d79f6637546f390d7209141964a281f3127a419412050f19a923d6c6a550ef9baa435a876ce271c5600d401d8039128e00dc49f90cb20c241fc49e50eb9c4a38ac71c90cb21ba2502874c36907c5439e38a8942a1cb10bc26550e3a1523bfc44d50db9dd2161c2f6894b0b7e436a870c3511295437e4a285cb125a1d1286ec94909720c9286dc35107c542e62f185e5217242ca86cd0bb2186226a7d9cfb31bbd435e7d98ddca13b42744a550d588422522869c5bf0bd9408e3348649204543464938930a19f242c483895aa19b24fc34b869f0d21427e214909ea19710644a450778ef61dd43c190771285432626b84d2a18f134c4cf84c8a18b42e430850c3928e3cbc79987c6a18315fc82e50bf928a090c4ce904ca17b1d5c2de85eca177251c7918f250f8d42e64ef8612a16f0abc4a650b58f3e1e744a6894b09ae0e3a859c5e30bca1842858c42709153c1e49f868b1e0e1a22854d0a9127d42be44b8a1711353cb67768f2d1e8d3bfe77f893ea117422c4a150ad97a6429a855c5b90af142a67878f0b0d0d429e5f4904aa0af415c83f906f20c5429626e90a38342133a796c9471e5a3cc43e350a189ba133a84fc94f09ee413a84ec391135e0e4a825cfb31816301c60f8c1b185e30b461e8c3b1f223fa462d8c5918d631a463c8c77190e300c6428c9b1832325c5ff8caf185632ac60a8cc5187233046148fe719ba30dc62b8cf11fca319c6828c5318ea346c6328c831a5a31cc6498d3b1902329c6a38c8f197a354c6518cd91abe32e46768d6f19aa34046bf8ce91a2e363c67e8d291b36344c69c8da71a4a35146d88d371aa236ec6a18d5d1a9e35ac6ad8d7b1ace362c6bb8d971b0e36946ca8daf1b4636e46d68dc71b6e373c6e1904a9e5b3bb4796509b927e1abc31c8690a13319ac3b586b10d55425e4a084b92025425635886b512b5424e6c184791b09411e6e484eb1b9540c60d084d49f6737647af8dda9f6b1ef43ff87970f29422601a8f6b127a3d948448037127e00e44a38e39007638647148e2b1c4a389c7a48e0d20c241fc83189450ed241bc120894f0336250c7da809f003202447d99031208e250c4a78949207640fc19284b909763e4c488900d1282424632688949dff3bfc7808686a10b24f434e86992109423e37886ef1e85423680688eca1172444326870aa0eb1ff483a508988322522843c74314121d22842c60b13da183279ec94320e21c2c79e890d12b5420e37686eb1e85412e6eb8dcd209542066cf88b51b4141fe3ab85bd0bd541f64e183e4a0f717142f550798c9a250283bc945036a413282bc86720ad40c61f1837b07cd419e83090670eae40c283ac7fb1e8541ce0bc8940a0e3250c38a8a070e1941be4a2876903520902836c8b5129a10bc2464f099dde3c247a3506b8d4627e435250698dda4032833c945048624f4832c76920c717ac4f685e8a0c321e443383e6a03725143b4901aa0bf3bc47a3505d927e251c82d863b0c7a3d0c7a387bd0f2e1f2282dc93f0d1227e4343505988d226bc235504f929e0684827505790e221e44a5835d07c93cb67968f46a0ab3cd47a350538eae40b2828c2431289401e803894aa09f1364268504d847e2512825cddf1baa379c6ee90499be237946fc8def1bee3faa823c8010dda17142bc50458eea1d0a821c9430dce244438550418ffe3d0a81fc949207626cc192503d929222ec192503b8652252281cc6e7129d40de7af8508a06b03d44a65033899a253a818d02d127a0f9c2de88790bd540be3cd87c8a05b219c2e585eaa0570b7c16c8f40a053250408184b51f19400e1739002a04f24fc2a486b30d2140964a189150e15408e7a686df0c7618da810c90311dd407e4a282550352091280ec9410c921a8a80dc19b049140661e283c11e89405e1e184f1076940563349000a02705cc4a0501192422404459892ea01f253c47a8a1511e1403644388891e85402e21484d4a00b2094802500986e60dd47a050079fea206c802c8291e8d400e1718f40a003192444486369fff250435689f70d4d3ff627c84c89ff713247fcc37106de3d027fbc43512993fd64a588171e5a206a7f9c35f06b63d027f8c36506c63d027f7c4bb09293fb619783351e893fae6fd8e0a9f233e446254fe99f2231227f3cf91188d3f967c88c449fc73e446214f7d9efa)) (q (ReplayFast.packedGroup 6 0x418480d90632102309478b906921e237b47ca90612036418c6088d331a7a37848408b5518f6140c488890f222237445e78cf5217a17b45ef894517f616fc68f83e321da0e6c4a58cdf1a12162c3ce8bb9189e412485f819b178a09d45d18bdb18622bc45d68bf715e62f045838bd71f962fcc5968fd51fba2d6c5b48b7f17262ea45de8bd317de412c88b8be89e2f374c44a889f1ee2193479788a71e6a2f3c6278d0b17be3c5c30d89ed0c3a30cc4ad90d120d243c46858c4f179e30947b5901b182234cc69e8de116aa31ec68f83e321da0db41d283a91296337c6658cf50b16207c5dc890520922f145ed8bf722363cfc878906917723094608866b210e089c11781d91746084c5d68be517822fc45eb90d69e7f25145fd819b174609041018bad0426071c79f511ba17e07fc335819b210d3c5e83490f1179e406c8318c111a6634f46f08b5518f642f42f6894517f616fc68f83e321da0e941d4894b19be33d42c58bb9209242fc0cd8bc504ea2e8c120820317b630c45d68213038e2fdc79f5119a21e389c49e8e2922321dd43c190bea23338dc5c6803716c638a45aa8e351606389c5638e2514d23e0c7bd8f791f7a3efc7e38ad5006a2b745748eb915362ac47e28ad115ca2bfc5878fd10076296c7db8a6d1ede3ee454c8aad1f862b345708afb161a3f3c59a8fd91fc22d7c5b890cb154a2aa47e08acb15be2bdc5848fcd16623f5c7ef8b5d16da2e245cd8e2b1ea200e4884893d221e252471c903f064a12e45bc8b83172e2ecc7a4893f2036251c830906321822ee45e2905b206a2c945958fd51fba2d6c5b48b7f17262ebc5e08bdd20763e4c45d90db1e8e430c857864d179e2f5c5f98fc91ece2cdc7ba8f7d16c22dd45c58b9f176e2f2c5f08bf71e5a12c425b9119128e418480d90631ed640347fb85b90b023b644a6848d0bda252c88384e9093e18740cd81d503ae09341088959077e0fc421251199b264452868c88121a1429e5c98ba89e7f2f045f28b2517ae2fc45f68b2b20963f545f48fdd17a62d6c5de8b6917522dfc5c9511797c6084c5f251158072251c01b893f1c4a38ac71c9109207e252419288bb0076389c01a90612186445481d8f93113e243c67a85031aae37cc61290af0c9a3dc4714901b20b642647a88e35219624f486d90891e92418c6d58f951ae6327c6598e1d18da384488b8f3f1ec237ac85389ed2232251c78b8fb50f2e43b44a588ff103d44667a18ef90b02441c4a5819b040607fc737821112b20efc1f88424a22f243c67a8503128e418449f901b21b642247ca8ded2222429a88ac6b50faa2302853d06921e237445e78d0b127e406c4a3906120c643045dc8c111a6634f46f09081191231ec85e85ed128a2fec85f85bf0b72066c13a8d1f21da3d0c5d18241040630c466f87971752072c1098c4f177a37245f28bd317da358c85350dba1b6418a889c6692039444630d861d219d443e4a091091c7238ac71290dca21b0b0c196510b8f362072884c4191291441e4a2866b0e91441621d84b3091543fe40f894aa133192477d909921b13cde45d90f89df33b6477c8f429e3b10bc82750c98852432278bc9471e2e3c743e450b592861dec2cc86ed21153c2649f86af0cd218e43465099917643e44a64ef584822512881c4df03b543ee23f8958a1a31e0486851018bf2180c2f650eb8fa643aa87cc48b1396123a858c4b3216141a66d98f5d1b69435e5f68c0d1812307c60d8c2f185a30f461d8f911fd2316c62c8c6b18d231e463b8c87190a326c64b8caf195633146608cdb19ae33c46768d051a02346c68b8d2d1a5234ec69c8d471a8a354c6a88d5f1aba35bc6b58d7f1af6363c6c58d9b1b2e369c6d28db11b5e36ec6dc8dc51b82373c6e68dd721ad406e3ab876920362514832c9a1048141567739054a0cf1e9c44a50f79a120f1c68550899b06361445688af1e8d43ae30e8884a19700dc49f8039128e38e47148e2b1c4a3d2486590eb21ea252481d903f064a22ec7c9908920da253c87b8037127e38a471390670eae1da48328944a0cf389c71290cb127a38ac7148037127e00e44a39089116a1234836894f1fee252471c8325096e22cc458903b207e3e4c87588bb20ce00d4830803b1ea241a47158e29006e24fc01c8947211222d4246906d129e3fdc45988b1219638e4712903b207e3e4c8758949064a22ec8338e27006a418401d8f510cd61dd485e8ee90c36187486788950c8643e47a35069928a42fc1d383e30b7e17b4774861b0c3a433c44a889f0c863d1c453895b124e220413e8930a1ef250c87b9068a11338ac8658e391c4a40ec81f8f9321d6252419288bb20ce43d48448037127e00d401c803b1ea238a47138f49220238ac8658e391c4a40ec81f8f9321d6252419288bb20ce389c01a8039128e41848448037127e00ec7a88e291e9224f487d8e271c4a432c49e8e2b1c7240fc8758949064a22ec81d9067006a00e44a39061211200dc49f803b1ea23d243ab866b217a1dd482d90c11e0e3ba47a3903521f2253c8818ef5129e068426e81d703de0d542674ef5929616043ce87c90f7a3d0c77a8efb21b1440e71590cb1c4e0da41f150fb928a42fc0f981e304820e9c3b483e320b643042df85ed206a075c77490fb129e13644a6510192860e9c1d183ad21ee41a44a7906f1176) (q (ReplayFast.packedGroup 6 0xa8c1c6516985420a6a8b3c5850e0940f620083f7207a17ba8b2cd8308f636128b1c5bb0a7e14ea8b0c5fb0bdd457e2dc85bb1e8545767938f2322b7252c8ac8a131039456640a894a9e0325048248f010d4d45564a184ff22aa39764a18e5d22af025c7a25155928603ec88d51539a12342c87b8837129545464a587f51db2233440b514f8332052a8a6c94f11da284c47a4fa186ce3e828a5c20912853e9e2598fa6a293136c4a65147899e253a8a2c7750c153a161d88e85076d450e345893e9eef3ddc33a8944a28324f43079121227f18647a35133928e082c10682111e8a0d248998958a27b06740cf8f409ccb251c18b8f8b129a11b42328e8f1cca3d1289dc75b04d224fa89cc4a9024e123289bc97903b544d610680ed03b944ce4a3849b06960c5a898c19f00ed44be4a684a308621192896c47508ee3d12895c0b3016e3d02894c44508863d02893c94921aa0caa892c7d70fc23d1a891c2f51291448649e860f1dc6182a88fcfed06214476120824b134e1d2a86bc81712953cfe26b842f09a9446e10682069cbb07fc1028e5d2097083c7a24f17906620e47a350ad83ae25d40ed50498d46250288ac493137a1232818c4f920613fde7fb848c9e173fdc24550db8b0217aa741c6c90d9a256a86ec9411292437425c9097064205bc74190c19cb63d12820c80120813efe4a286710dde1d02865c6e50dc63be63de8f42a133250c85a864d1222403444a50779152228c4ad50579ba2140c6e9506f928a1d5c83750479b92372c823890512954206392872312b54436259910ca1531aac77fc9df0d5141864a287730dce1d127dec7570e8141be4a2866b0b7a1dd4843510f89d20e32884c98b02e938ae45088a712b538e601b893f0072251c01a8e3900763d447148e2b1c4a389c7a49109127a443c4a7906d20de3ef44a4903b207e0c9445d8f9320c23bfc8548f0721c6225c335894d088e251426c81a9210141864a39061127e253c83790571c6a41b482d90771e8e430c84c8ef90c9a250c0d090cb128e41844a787970f921ef41b483e2a1973d0c2c0894b09ba432c44f84fb06aa133a77cd0c3129e436477c894721b21e5c78f87c89df3225c7a18ef90b721604883894b0352137422390809f7b25047158e25221238e486e50cb929e111c27c84d0a103134427d891b128538d630b85870bda252c2df90eca07b161c4a5510f9c4a442471c8e2b207e389c7128e2b1c5200ec71c8039006e44244a3893f221e41b4837903d129240ec1928f93117638d432190809c6b3d247138e251c5638a47a88035007638dc71c8e35007200dc8659109128e24fc887906d20de24f482b903d12920c9445d903b1f262e345b18b5516063f247b38ac714d23e0c7bd8f791f7a3efc7e38ad515ba2ba475c8a9b15623f145688ae515fe2c3c7e88b371eea3df45b08b7514b63edc5368f6f1f722a645568fc3159a2b8457d8b0d1f9e2cd47ec8fe116be2dc45c58b9f154a2aa47e08acb15be2bdc5848fcd16623f5c7ef8b5d16da2e245cd8bb721822ee45e4905b206a2c945958fd51fba2d6c5b48b85172e2ecc5e28be120ee418479690db1e8e430c8578f710c9a437425884b712862f3c5bc81a109f22f6c5bf8ba304062fdc5c98bad04262f045f28bd717e23c2c2c0894b06aa137426a8ff71b264452785ce271c523894884893d221e3d247158e39007200dc4a3893f20da40f483b900d1b264452840d0a9215d40f686e8940a21f38948848e2b1c7240fc88791091c7238ac712903d1e9242048878e25221224f485a900d128619344888e391c5622547c9903aa2330c944a45081a0d243c48878e271c4a38d48659109127a38ac01a8039128e41846998d3d1c6e2e3401b8b631c522d545818fc91ece2b1c5348f831ef63de47de8fbf1f8e2b5456e8ae91d722a6c5588fc515a22b9457f8b0f1fa22cdc7ba8f7d16c22dd401d8a5b1f6e29b47b78fb915322ab47e18acd15c22bec5868fcf166a3f647f08b5f16e22e2c5cf8aa515523f045658adf15ee2c247e68b311fae3f7c5ae8b6d17122e6c5db8de1127e42046448e39196638746368f5118f63d2480d8c1120c6252464f903b207e0c946b988bb1f2a3e4c6d591191d621abc3219089215e42a44518f0b1e2222cc45a894d1ac62c9c3488be51bda364c2468b2b0cd619a486e84b71fee3f544a28bfb16f237cc6ab88951fba2e0c488890f122644445ad8b97179e33d46e885ed16d22ecc2df85b916fe2f2c68f83e321da3d0c5c98bdf0736252c66f8baf17ea34242c5879b178e2ee46278bdb209242fc0cd8bc117e21e0c13a8ba317ae30946188ba917da2ef485651199c56442471c8e25221e40ec81f8949064a22ec64f80350076389c71a90cb127a00e44a390611c5200dc49f901b1b7a38dc5c68b6316aa2c0c7e48f67158e29a47c18f7b1ef23ef47df8fc715aa2b745748eb915362ac47e28ad115ca2bfc5878fd1166e3dd47be8b6116ea296c7db8a6d1ede3ee454c8aad1f862b345708afb161a3f3c59a8fd91fc22d7c5b88b8b173e2a945548fc115962b7c57b8b091f9a2cc47eb8fdf16ba2db45c48b9b176e32246598e1d18da3d4425c8b7917062e5c5d98bcb223222c445988b51b2625346b1848d096e3fdc86d8f4721123c5c3ba8783217d3c5e6ab8df31bda36ac7c98f951ae6) (ReplayFast.packedGroup 6 0x3f048c18eb91f723dbc7db9192a5a710d44a652d19b5246d46d54e359c6a418a8bdc25504a609648bd893e9ff7253c27a8ffa9f2f24b44a2848f092a050c7cb52cf9e9a04d407e80e0a59b094c07981daa38b3424685915323894b2e4a2812b1ef545b64a086af22d94b267a5807d00ed4b1e4a28775237145c67a79170a2df24fc359916ea58b251449691b8a26f083407691372269458e7a49162a1a33d2c04c8076a2633d2c898511b928603e488d50b9a17224f286dc5c321b53d8e7b190d0a227444c4a04fb59e9e3ed2961cf4b215542ce859893c9f333e6449f52c19f060a02800cf4d200140567a69014a4073cbc4a38f332406430a95fcb050c3e2c0a95ec4b71ec6107428952bb8bda278c2f952b9928a3bd44c982449d1f25347438e8f08d14ade49f814f130a054282cd0591299408e4449022a10f421c4a252b59ea602c2959c6a712814ac63568940a55f13444a752ad8992253a955c4d3129d4aa63898942a54f1c3c4a152a58e22250a951c70d12854a863548940a53f1aac4a0529d8d2224fa94dc38d12954a667a78794a52f3d744604f5f9ebe247a94acf610a1d4a4e3a28944a5231d044a2528f9ea616da946c81d12954a2e40c894aa5133dc449c8106a50f3d3c14d52859036252a941cf510add4a067ad8884a4ff1f444a3527d8f9e251a93dc465129949e67a680e0a4ef0e2c4a55275871e252a939c391129549c61ca894aa4df3d6c212526d9eaa199a935cf4b00ed49a61878946a4cf3d24019526582ea2502931c30d128d4986236894ca4bf118c4a6525d88d2253292dc46712994966235894ca4af3d74262525582e22502929c155127d49460a7893ea49f052c49f524d82a224fa925c153127d49267a68636a48f080c4a15245840a250a921c20112853d667ac828ea483081c4a1523f8646252291ec317128d48ee18a8946a4730c444a352378f8e251a91ac689127d48ce3e48946a4633d84497522f8f9a251a916c32b129148ae1908948a45323c44a752279ec624c2912c8ed129d488e3a38944a44323dc4a7521f91e6253a90ec8ef129d486e265894ea43309144a25217848e251290ac6111279484e7a58578a423185449e520f8c1624f2906c7491289482e307893ca4131d0c4a252078e7e2512902cf630a25480e50787cca32f013402589470aa224fa7e7cfcf232e2c345818b050c3e24f28cbcaf1232d48064a2874113fa1d128ffc9450eae3efa8fec14d127d47ee17582f31e8147e64a789110dce45328fbc7550b1617ba8fac40510be0f9a8f9c6cb200947c64a0813501fa3e3285ec54b217947be49683e2a3db2e3435b8b8ea3d73e0c2ac816b0d5947a62198f40a3cf3d8c28951e592821abc7cf4f0192823ffc78086b31e8d478e417883512b5464e8c98a6ca32f465c57c5047a08e373a8f0d0471b993ae675c8a98a307460c55451df824e04bc7d05133841e08344a38f45054e44cc18b51dd8d4a25028edc7cb128d476605e81a722f9475e0ec898903b947560788e6b03b5474e6598337196945f67a5835f22f947465f1872117c9473e684882b1a1547364a3830f1d0e0c428e5c6c303323d1c7ab8f44a39330947c18c22a38f2fc45f98be317ca2f5c4d28bcea38b20c44ad51c3a1ea02648e0c70b128546fe1f1897f07d946f61898946a3771dd439f51b98bae1cfa8dbc7530e8146d625d8948a367251c18b896f062546c64a5901912960d441fb8394a35f05dc4a051ad86a20fa28d5c3e9136e0f8a8d4c4931372122a8d3c94d055613a423251a5929a0aac26b8464a34713fc8c351a18fce252a8cfc3f1082a0fb28cec9450256094c123519b9286167c81251998972048c24b4f839f061de449e4f83928a09f44a1877f12793dee4a2825b1de93f260de81bb1e813e162cf860aa18f431c4a74f73928219348244f8182563bd27bfd03521593e1e19389489f8b253421784a108c93f1e7a4853a9ecf250c322871b0e1d3dd63f787eb1e853df61e183bf12b13db66598347196946568ca8f6d1efa3dd47e88b371ece3f1c7e28f871efe3e047b98b13162a3e147e48ac9160a178454b4fc9953a2ad47e48ac9160a2a9c2fb893c9f932b0c5578ac115ae2ba45788afc9f8b3f145688fc91d6e2b927e3cfc91d6e3f1c5748aff1f0e2c527b6d18916c146565bb8b75232a2d8c7b68b64a32b3f445998fd91fc23de68c48b5e9fa33f447bc919715fe46547e38aea9ef32c448cb8af115f1465e8ca8ae715ca3e147e18acca32b3f0c7e28ad29f873f0c8ca91971ef23dec8c98f82a32f3ae454d5195a3062aaa8c9c949232624f4535855914d1464e4a08a6b00c229a28c8cc311eb230ca8c7cc6d1eae31ba8c6c94918f60bc463e518b9a7a435469f5149929a367c2528da0a08f25348238dcb22923722823d047129d3eee6f58f611bd93da66f98f631be93f1e7e28ad71f8e460c7c08ab29f8b3f147b48eb91f753da68c18aaea3132d548c48b551ed2251433a8b56a31324fc0988b56a30f07fc4a15185928619343b88712a3072a9487a8aa6a3032c0c582862b0c4a3d1a8bfc9430c9a1dc4821517d810201da8bdc53f0bd545e64a788f511ee1ffc8415177928205bc72d8172a2eb3d4c7a25173928e219c4a3854b0f7a1f228b8c2bb05d60a6a8b7c5450d2145b632186a8a2d33d3c1709168a2d7)))) (q (q (ReplayFast.packedGroup 6 0x12a40249268a78f491c4c59244a78b3d0c9d28fc6a78713d42809224a783191495453bfa1ea483a9dec753277719ac3a553b9a36a123a9adc4d726b54ede0a081431f414ed696993a2a767253c27c90c6a76319ec0959206a75f253c27c90a4a2c316048b092c2a75b481c4fd9292a75706bc0d69350a75315047e3513ba276094c94953a79286083407c9240a74b19e433b8f42a7474df44a093a18cf612329cfc1271e814e7687a920ea73709e412553998ce619c47a1539792823ffc35a86b1219d4e562a18fc6a2630dac05a9130a72748e44d6923aa723250c1078097248d3bbe7728eef24294e3e2c386170bdd4e362eb88610b0e185c3ab85eea71704e4091893f0ea63ddc906538989424df29c3c4f90a0648929c2c185031640629c1c1b1259d4e0612a80bb0336092a9bfc139024624fc7bb8fbca0273e0c13c9292a29724fc0bf8047256d49064a1924112f6452a884c9412212404a9add35b24394d5617280b926a94df62468995092947a621891e8a6cf252c9b39361010a42729bdc76d0e9e421a9bcc29f250d4dde01e80b90242499a864d0c9129d4dd6077924aa6e7253c26e81af228d4296852894ea6e31dcc4a1536f837206dc7a0536d929e13640d6921aa6d7251c020935ca6d30a8c943536782f605fc80c536584b609bc9495363927e12b4079924f131a47f29b0c17b02fe3d129afc08925354d764a382ab095a49a2898c09900fa44c29adc4eb12994d66134825320c14d5e7fb84a112994d5601f813d24cd4d4e2e79212a6a30bdc17c8f40a69f4d3c431840d12954d3e43489469e373c6478f88949e433c8478d88949f573eac3d08946a69b345c68c90f719fa337c674534b85460a949a4c94b10be435a9a3c9450cd61d4c9115345928a19e42ef9206a68712842138fa6a6831f5c808c337128d3d864328f610eca404299fc4a105ba124299ecd651af14cee6b28d749d73356469a8eb8a673343c690533799ca33fa99acce519f14cce65c8ccea663463465150eb991e328a8c7cc8f195146468c8918ea3132fa45ff52d797d2301296fd2d517a53f8e5de8bd29fbf2ef45ec4fcb9f962ea27edcfdb17093f965b48b84a5d33f6c5bf52eb96d22dfa977d2ed25de348a976d2e725da3442973d2e725d633ea973d2e725d2339a973d2e525ce3342972d2e325ca32ea971d18d25c632928c6d18d1fca3f7c7f18c54a31b46346484fe5a5ba3f9496f8c16a5bb4b6c96e8c00a5b74b6496d8beaa5b34b5496c8bd4a5ab4b5496b8bbea5ab3f2c96a8baa9f973f4c7e58b949fa73f6c7e98b809fb73f6c8c48b6aa36f04e44a28123027e46dc49f4f5b90da3d6c875532f9e9602cc03f81b300ed472e35e819323954cb64a286790eea174c39f50ab8ffa15fc7a586e10b3642aa995c4bf0565411e25f80569f77141408451498a160d3a7e1c50b00a93f467e88fc2a3073f4457a918322922c2a7edcfd11fb63eec57b5069a0d2411a97ad06925e94bc697892f4a65336046c853279afe3642992cd811b1d4c8e6bf8d8ea643357c6b8531f9abe35ba98ecd2d1edd4c6e6838d1ca633341468e53179a0e346a98acd051a354c4e66d8cf2a6233374679530f99ba33c2986ccaf19894c2e6588cc4a61332c466353079f9a326a7cacf9519353e466058f90a60b30347c852e1981a4b82981cbe117e94c065ef8bf4a5ff2f845fb52fd976a2f228cad19517414bee8ca8b9e9f872bd47ed4fd19fa23f0c5674fd195962b8a7f5cde31fd53f3e6f08fea9fb3378c6f34fe19bc2379a97cd2f917113de697c8b86a32b4be48ca8b8a9fbb3f745b652f9a5f23de47f08fd91f9e3f4459a52f99fba2dca97bcfdd16dd3fae6f28fea9f67375c7d950479b8e411a97acdc5208d47866e191e0a5e737048f050699b3a41a2978cd9b20d1464e6cc9192a317365c8c94fb79b2a3eda7b7cd3b1edd3ee669c8fb8a1e334dc878918b1a8543c68788d4ea5df3434976ccf725d7338c974cccd25cf32dc972cca125c746346464fcd98b63f327cacc5d1f993f5662c8fd49faf315c7eb518f98a63f7a8c6cfe3231a463c6288f9518c5463e8c78c70a31b463463f4f91983e3e42970cc211f213fa660e8fe8a393306c7f44fe798323f9a8c8cc151fc93f8e96f8fe32322304c8e48c26a323464461a52df97fa4b765f392db97a24b665dd92d7974e4b565c88fcb96fa3f4e8c48b669fb72c248c15189a29246247ed8fd316522c1c7e55189a3122d628a4caf31f772b2c56f4fc194b63f027b4ca591f813fae7f58f691f7637c27b4cf691bf13fae7f591491f7637ba8a4cf691bed41a68348db12292369a834d0691b75464e8c98daf229236928c9d0691b713ede7db8dad2292368a7dbd0691b6d3dbe7b7918b1a8d3dbe8788d529f733ee48c58d449f7343c46a84eb99d72462c6a04eb9a1e235327e6cfcd1d723e546354eb9a31e31e27e6d18d190d3f567ea8fcd1f2a31a27e6d18f18ed3f568c68c849faf3f5c7ea8f9518cd3f568c78c749faf46346414fdf9fbe3f5c7ca8c649faf463c6394fdfa31a32027c8cf911fbe47246174fdfa32230f27f4cfe91fbe47246164fdfa32230ea7f3cfe71fbe47246154fdfa32230e27f2cfe51fbe47246144fdfa32230da7eecfdd1fbe3f3c5978fd69fbb46245ae5183a3063f747ea8fcd1655460e8c48b5a9f83) (ReplayFast.packedGroup 6 0x4bd696892f4a3274b448c9518ba5a2462a990cf6926414c7e7b4931e9f73535c7dc4f6fa9ae34bc7b755379ed2356aa9acf691ab954ce2e185c71e8542de43b92309f573eac85b894aaa63040493c4e37a3fa38dc925552f826604dc7a0552d92960aac1fb8351253546ee8dd8944aa57251425082e51dea123405e80bf23d154a67bb812b127d549e4a58f432a2a1e6c86b55258282050c7a05523886647a47d080bd21a1548688b8bf0aa3f24f475785552281547620c83e2aa371b8c37289410ee2193478d8f43274a3b047b95519927e096c09591fcaa2f4a2c5059284aa2b1fcc3fa8f42aa274b847448f44aa2349544ca9072aa1f24fc024826526c554364a5835120324272a85c4b9027a122aa57c861295d54264a3803f27253e565f1822117c94b861e483d112b13fa6a1d94d71ed24b444a18bcf222e3f8c5f692d718123fa49708fd51f2a325c9868cab21e6330498a8cd7263a33b498f8d012646345c9788d291f663ee4a6a8d5d21de35ac9798d7b1b16462aa83c94b011213a493b53c3a78613fc3738942a35b0fec8d652b9928a095495c50a3929e13e485155059286244432692a8aa072c1430f8b02aa032b1c2e08ac8a8d7252c67090f728d553fe4a286e7128a41843b989fb0e7d53f64a2813904f2485aa7dc763246953e6a1e8fc11fa6429c7e591ed16f553de254812b29eb12344e7848ea9e70cc41998958a9e33eac1c48f6b21ad53be044808b21ad53b6041820f03b953ae07994eaa8eb13a4a3a54eb809212b40ab54e9993e25246608cc329cf474c65394e59912324aa71cf6929ae358c4a68c9f129232546538cc319ae33b46808d171a523ee46ae8d6b29be359c6ad90f11a4a344c67e8ce919a6538665e8cbf23a6322487554dfa5a235f4a3c932925ea462ca6ecfb3232b4bcc87794d4a9a74a8c4ff91c09d6f1dcc3728eb6a9b70b941ff907da0fa0f9a97dcfc125f6536c5bc94d929a64652a6dcf7923295366a318b629ed335549698d569f832c9481a8b26a87b50f47e0854d1ed150f649f943d1f82153c7b4543d928e3da40278fc0a87750eca1e894aa9af34cca4e8d30a9ab37a47f554d39fba4be29fad3f5129553462e885992425533e09594cd8966125aa65c5d50aae4e52a64d1ed16c9531e49f803d0946531607991fc9c73016c71c9266a193253c27a90c8a6eb05ec9ba54c388260fba7e3c5d50aae3f1aa60c05d225952fe3cb87a325315266a4c889ca97b0fec1f754bb8ba217547a154b9807a499aa5bd2151d8e483aa5ac6190a8e4fdc4f085eca967186c30e895aa963252c7d594af8b16435aa56c9e321fd52ae7b5858b213952a671c805924cd529e2cc92c2a94b1d8c2a59062a94712944a654a18546527a795d1db1e5648caa03c5f90c06501c880549f857a4a1aa4ed49d10f210344a3549d90ea252a768c04124cd3b5676a8ed10bd141ae8358940a9372504357864323b952667948894a92f04aca4ac4a30919524e1769491883246faa47c9410d5e1904958548d9cd23d12a0fccd319de3404a0f548b92862444a195435a86a49faa44c59f0e2d521e19e8f44a90b13dc26a5483927e1abc31e8f9913ba4a72a40c49912b150a64a28279285151fe3578f46a8fb1ac4959547b9afa4ca4a0b94799b1636348498d731aed51de3cc9298a8eb0224a285473971a063c5c7547197c61c9c5f2546fa3da2dec975546d8956138c94a546b99d2460e67e8d129d6f16648e04fd19fa23adc8c15469997a519e6498ca6a8cb2e343638b8e9f5318f43b18fa8a8c72e340c18b8ea8c334241ea8d0aa8bf13fc16183b1138e0ef2787c9410c862274787929ea8bb359c6bb545b8e523d1aa2cc94b1f5624d415854579fc23f3aa1bc9411ee61934a1b5455971a1b0c5c7545397722f02786c941128619049548f0d253d514607981d4a89f136426a544d97c61ca45f24f179a123c5c685544b9dce3b84942544981e64962a23d0ff1dda435aa22c2ef05d23d02a21c1b103663d02a20c1a5034e3d02a1fcb8d0d7a2e3aa1ecc4d216e313aa1dcc4d1f56313aa1cc63924913c0e48a859f23363c0c95254379d924a7aa0fd31b269a4c74694931f1f72507aa17c719285d50d64ee927ca867250c38d93c0a4af063492b54319eee24faa17c71f12b550b66808d169d973b5c76592b0a8570bb49ee542982724132a13c4b30929509602f9376a8470afc943542187f60f92a0fd3231aba505ca0ecd6b283735ec6c5541982722502a0bd2f123163ecc9798fe121de3f3aa0ac71d1e8d504e13f89589f930bbc1748fc8a8230fa44dd83e4a81f19a43368f42a81b2f045eb540b896a4f7aa04c5431e85501e4f085f0a80b15fc9095403928a41344c79218a80314f47e353ff9286190438d92a8a7fb3c4478292a8a7f748444f4920aa7f348cc768927ea1fb252c80390050b1243f29fbc5470c3217c29fad0051e8e1e7494653f382564fc62519114a7df24f430b859524294fb64a781a927d7137490d53e9894646629f3c59b24254f962588496a7c721c42a593e18b161d8c2f553df8272122a9eec13927b712e424553d98962126424a53d7928a094413a9218a7ab250c326859f123247029ddc75727754f4e276894ca7a3185c2c285eea07b0ffc30b903ca79f1d4c88353cda55a13e44a153cb816a02e47a053c9928e)) (q (ReplayFast.packedGroup 6 0x4c7698e95349edf3dbca9a531f9ede4c7a7f3cfe71fad3de67bc8b9aa6434be45ce5535aa6a4c827e6d5351ad94bbe8788d0f1a4d3ae675c943b287a3f049774fd59faa50ec7e68c9cac3f3f5464c55379faa325a878d0f12a6d3ee66958fb8abbf02f4aef561da1ee252c78b86c10d7e4712b0dc5c1127958662ed893cac2f09a43b4893eaaef176449e503fa07e55da86ec949113a226445d8f93064155eeabd90dcac2b253c0d59554ab3b47ec7a091e92b39584e12a80bb02724e6ab08c2e906b652829afc94b09d24d7ab07c8870f4a3ed27b4c9450eea3da2a65c66d29954dd69ba893eaa3f3ab4a8f54eb84ca53aa781cf03128558369e78944a79b1b6c4a786dd0d9e4f329bdd37b12894da621582c126d14e261729388ac1746d424a51638aae458aaabc7f92aad55be241956eac1310c41a982a322e1567eacf8944aa2f545c4a55511aa222502b03c1b3017a0dac8684eb79d6e250aa36c40928d94eb69d68944ac0b1b642c7857d26a54e4e9c989469fcb4bdc7f254d3a9a6250ab01c90f2441580649f854b20b6528c4a695ffa3d24452afed1e927e557ee481921eabf31b6c90e55f7abba4f82afac4b1096e5782af9c94f2252486aaf8c1d301e624faaf7c5cb2bdb1dc437393baabd7400caf4c4a10919579e6948fb8abcb017c93355e3895e4a52af0c257049a2562aefc0bf1e8157762a5854d24d1576ea4c8f46a587160496154398c7e50e2aecc43708723d02aebc0bd24d5575698e931ea32b570c8ca89589c873f4c7e590a728c62de2aa1d5430ab22502720ce411c860762ae9cd132ba354dc69290f09d072e347418b8eab9f2e340c88b8eab9b187c49e53c7a78e250a726ce4b1c9e0762723ce471c9a0762ae5c5ef13b217c2a3fc6b328fd47ce5c68b8f28ca47caae4c6e50dc63d0aae3d503127957169048a052521465665991951969570e65a8cb3068225228cac34512914ce699c8eb8a67b35a46be94df26523584978933d1f6636348ca55c18fe20d544a55195a316465277cc7bf1df156fe6b18d66a55f253c90d89c5255d56f64a2920713de488a953d2a513ea4a9aaddc5cd15922bc47e855a38b8a15fc36995a2ab7304940948f40ab6f0bc44a455b599960d846644e4983aa39240ed55b392862f348e895b197ae2fb2a7dc93f0a9653eaad7d307180e4c348e490f31faa4c5464b931d19564c7c660932319ae4bc46768fb31a02535468b90ef1a524bcc7dc95ada3165076a9a941cab57362c8c555a9808605fc0ab54af920652ba825c20d2095569e4a280bb257156964a086af0c824a7aad1c7f90b3a484aaccc1431c1a0b9c01f95989d9725144968f43211e17749035481893e52028e3cbf3238e2f345eb51dba3b63cac7658f46ab430d5427c8f3eab3f485c4be904c9f0f25247c389b122314316862893cab3b0aec1a99368ab371d8cacb55999e8244ac9335471a8e251347a3559790ce152c2f651638cda458a822d045128943ee6c18d8522ca43eaacac947237a26ac91c4f31a01a3cc2ac9c3d3206d56462508946ab1f06540cb8958aadf12047a288ad2add5636a9a8d6aab17161c7a3558981123dac9a45575928a177caba55878d6e3ffaac2c3b713620ed2860d24b1c6e4302ac1c2a91e893ef64a293991f7955d67518e9f2aea2512ac0c773238155fe7c982c32afb227c4fb8898aaf725244a0805d0972446471d9096aaf31d542c585eaaae324fc2549570aaef446481d91b51f262252abac75327324a42ab9cf51079e3d12ab8c04923f9447e4a382dd223d442e4a5885f221555be7a88f469ccb251c4a682ab1cc955b63d39298aad7039cab4c26503a9559e4a3840b279155967bb8490aac709b40ea55618cd64112aafcf43201a1e9c3de9298a68f4d1c4a2555d9f064aa2aadc53f211d55662eb893ca0a7152c8294f31921e23e29a3c771268d4fe693f93f91e623d1aaabc5d127cd55564889224a8fb25043b7947ca7cb12649f25553929e06d47fe5551a946123aaa7c871293a252c1a883ecaa9b0d4405d84192979552e5c68b8f032606647a2513f8c2e44faaa4c2ab1299551e4a382ab094249a2730d1fd1cc249428bcc94f122245e2aa2c4a112994ef63ba93bca1cb253c26b90e4aa8701844a4553f929a12848d3508d929e24448465541929e5504222953f225155064a784dd255e4aac0d68ff0aa7f3fc49b9527795e23f42a42c4d9290950867f99420aa7b252ca9e9276aa0f252c044950709d254f64df929aa08b175c822553b9eaa3d1aa0fc86d10ee256aa58c94b120652c2a56c94b295a4a2aa3dc9450b9624b490052d1929a4b44a3d4f698b7a4832a6bd2d129ae3da46618cd7197a507aa0bd2d1282d4c76a6b931c9d733da4a6b8eb89f6f4b447db50f1a9ae43c297bcfc125ed4646a1d9190a31b3f04a1d943d231a32a27ebd43b1fad4b6e7e0943d25b630127ead43b1fa94c1ea1d93069ef33f047bc4fdd9f823f727edd43d1f823f6a97ccfc125f14b8e7e0943b287a4b8a998d43d1f8250ec99852df9f8250f496f52d99f8250f496c52e7a87a50ec7e092e6a5cb50f47e0943b25ca333a974d43d1f824ba296ecfc1287a4b72a9cd43d1f824b6c5ff4fcb9f8250f47e54fd39f8250f47e94fd19f8250f47e852d59f8250f496a8bd8a5fb4bec97e52f1a5a24bc2834d2d120d1) (q (ReplayFast.packedGroup 6 0x3ca42508495086252b437389452e122522794c6e7128a43e4095893f1e52251c7da90830f7e532c49e5719929e10bcb8c893f0946480a804c2ed20121b9c4a290f902861064ae484a1092a47a405e90ed07ce0f8c200970eab931064373894505da43e4095893f0282050c4a395c908320bb487686e7128a02f4ace55c992965c4405e91e9092a152c43894a3246d5c464a583e707c621ccb87c36d21fd4026176894f085e125424590090dd24bfa804c94502860504804970f08ba45c420c95df07c5480e26c9448ae0310bc9f95719929a253c2178f331e523cbc79a91b52e3225344a791b52e02480cb8889472e1a24f2901c94d2e02253c21791b524060b7424a5719ae32528c25089472b9206acae0971709ae4abaae4c947128a281433595c921964a6493f885d10ca20fc41e971312b55c664a7894d085e136492c80eb129e10bcb8c91fb035e4abab8cc42f09295c5e4a5885f21fd57064a7842f2b821364b8757158eae4822b89c74f24115c464a6842f267e051c26c9258a4072534b80866d1e92253c2178f331e5e251c3df8543240649f4459885f10ba252c4ad90590d6240d494e874f128a06ac0759662ae1f06ac90d570d8f7e532ab80d4a309425c044a3570b929a13a425180f32d8247a492c5709abbe1064b6857079e663ca4797912305ba4a644a3908310ce5c162a0927cae07251ca5197018a86480ab7fc4a1085e1252b7ec12b2df712a424756f99136283444e56f7826a04f480456f587ea0f9ab79c12f024e40229eac9430ef64f52b78cfab055652bab77c5f10bde572c027961723f959061f99640adbf0f3c41996deaddb24fc0218e31249d4ea62e493a8add725143aa9200add3251436d9200a5db3f9c5f68c02a87b0ec44df83b2adc75b8c912543b8336485aa57d4af129549c694d8e4b24e13f064a5858b2dc943c697c90f11f8250eca1e92ed1a4d3f9e97c8fe69d734be475c5191a5f246428e4d2f923914c1697c93049f234be47c852e3a5f24b8a998d2f926614b9697c92e4adcb5b944a556e792963dacb72c90321ad5b8e5019220adc316fc433885aadbf54ec7a24e59856a4a1a72dce5b1cb2492a968cfcd25a2358c6b356dd928a09e482656db86b21fc44a556d9928a19dc96350cb8f7e432aad7d2f9178e4c0c5ed8f9128a656bab6bc4a309215b560818472ada707d40f491d69c8b0eec72283b0ada30fdc1a883eead9f094c9cd56cd928e528c2518f2b0a9624fab65d42912855b26438854b0bd55b1e4a789030fce48a2b62c2ed283b12e487c530f992632b4b61930919ae4c3c67693151a02575468b93232bce5074a0b56c3995a53a2810c94f0fda4082b60c0f304a6510404081d4ad7f253c49687f724495af62de87550e955aee6748d032636575499192f11f66535487792f32316362c6bd958d2bce345c9a696b9a39e33d2a29cbf1238e4744a2956b789f2192c4a1555da0a24194aae56b589b213d41b481a909a95ace27481d4acff155cb3f56b1895204ac24656af971a1b2c5c753cfa22e2fb2b48c66b2d224e8a9a3c6cf128a1dc49a389f3279d5ab63bd864d0e2d5aae6c48d6326755aa6795947ead03360c6c288af2d015a9e6598cb51eda521ab52d42713224412b51d2b1253e550c8da922aad433e0c907569f8e9e1d644ad569da69e217c9e4558bab16252ab4dcf571e8d4ef649686db27795a66250894cad2f59f488a558bab16401ab4ac9450dce59a2b49c5572c755a46254893ead1f08441058958ad1b1b7c3708f42ad1732cc8928cb4ad1358dc4ec938ead0f18843139088a5f33044b0b8c0ea6434c8497c968517054be697c8b9aad0b2e345c78b7b13322de2b41cccb06da3322b40cd832ade3612b3fc5c7275159f6a9493a1128959ee3bd893cacf33b4c7a35677a36a122a739c1d51ce6075ab3ac5bd127959ce0ce843f2a6159c64cd81d2a4a724fc8cb826524a548be4a3922f13b649fab37d1b5096622729b8cf83049642fc0cd9370acdb167ca5b566b87de100c1fa8958acd325143b8867b240d599e15b9286accb251c25082a124d150063df9400acc7253c7f893eaa84f10eca134f1d9e3a253ab30c94102463e32b2fc5cf0ba63d0a720c581242539367a2904b010e391e7238e4d1c824ad2b2ec1390495596e4a383f705563e2ab2ccb9723da595ab1ec351083258f2b2bcb651fca24fc5cb8b9928c62de49755655928a02ec12d9065928a41948285653a50a545cb28c401128d58f616d963ca44f245c913564f928a094ca208ef4ac9b1e6c7ba9298a867250c48886d528665054954539b83364e6ab25c5bd0e95592668f83e721da0fcc4a58cdf21f64cdc9918d192bce56346bd8d8b25ea3ecca2b90ef25e6464c6c38d771ace5744b23cd131a2a473c67a9334ac8b251412a912b1de9590e0ed8e491cce3fb2aa1d543127959061fe8958ac7f251412a80bb1de958f61fb83ecac7725043bd8f72ac7302eca6d56378b0e185c2f85635887a10fcaef563383b625e40ee5631830e063480c562f97c608745f2562d8ee6481ab15d1b521f14bfe4a784d9255d4c0e98192ff17c62f945ed8bcf134a2f32b14c85f0fda216ab13c5ed1dd217aab12ce111c2e3e8415d84190761588e4968ef4ac4324f457895011fa13f5e1b3951caa6b32cc65a91d30fbe251a88ed11d2521) (ReplayFast.packedGroup 6 0xd44ada8d1f1e4a32d479a8d0b2622524c4a4531195ba41bc93b8b652cae4bdc5d693212b625cd45d88c031fc62f147f3918917b6324c8c88bf1231e301c65e91c919a654dc98596c319ae4c446779317193e43ac6c9933319d6405ab46d1232e3e251cb9e8f25017e02f411e894905da553c794894d23d21232891d73d1e4a5c7c4a280bf017a4a644a3972d12920bb4aa78f29129a5824b9d5299ac7a252293fc84f108643fa7e2d58d1af55cf6b9e95c9129d4a2e80c9274ae7b5c7cb9e928b1e4a3f14ae49221125a2514433894d10ae49fa794d4a3246e152c49f84a312993f164a4971f20123cd4b9e928b2e2e2534b048fc501d60b747949221125a5c244a2572ba9661d84acb4fc5a5163cd4b8f973d2e2e253415584e90942252416e8fc524f648842198431125a5c244a25203882e5a3a9cfc12f273d4a2e4a6894709422524945971f2012068c79a973d24060834a56972b09d2075c0409298a4075cf479a971f240613a4a565203a4064a2cb9e8f3520125c7ca56894705ba24b44a281a31eae448cb468e4d1e8a021caf08407125a2514b0484f12bea43e47cb822906ae4342af0c94705560b7491e8331066613f427895e0a247251c16e81a31eae5a347268f452246021c0d191b52c5612540a1822923d2024c1ab926aa24752647b8864d27214a66901894705ba24b44a296092e76383cb84527da1d63ed68c49190ad1b251c16e965aa4075cf479a900903465c7c910920329594a2eb9e8f352e3e4a2cb4687a31f6a55f44a388ad129a128493e928b2d1a1e8c7da973d2e3e55f44a688a1114e4a648918f4f0db6251479a90091242249c424884110aa43fc76f9743296624f2ba1cf251e6a4a04715875f0dea17ba93ed221085e49f44a650598a9a013c49f4edf928e12842059547007e3b7a945cf2512923d2436d89451e6a5c7c945970305ba253425096092e76384cb8450179e6a342c6e98eb31d5e42246b98d031a2e579c7b79323282e362c6bd8d632b193b7eb9d932f81320d5c997527da5165bc426b9260ae7b5cf4804927d127e12a476f894905ba1b5436d89450fee1fb44a5836d0832405cabf82bb115a2534b84843320b1405e4a2894b0346405c04b897b07760f0c1df97432e82251449f825d28da2532ba0d741096e09ec8f35017928a24fc09584a905ba252c0d18f57202e0ee4a1e83c5077e13f473a8945127e252c204825d09ce578a73ace752e8141660749058ae8b013c2f55743927e04ac25482dd1eae39d61278e751ee2396ca4c8fed236a48b2ba0c2dd29e62564258922c9ceb24fc13a824f2482085473a8f45008e4942b9ec7ff1dbe5cf4b464edf9dbe5d0493e894d0fda252c7a686ef128a252416e96092e115d06b9e9040ae7f3dc4a4c573ba3d25494246573d909e458c49e4edf927e49f43f6894b0ffe238476f90092e7a585c1298945274a411449e573d927e12a4b9c81a31eae44dcb9e8e370256251484793a5129224fc25497391eae44dcb9e804705ba0cd4aca85410f7e5ceab9ed04b1e8a021c0ee573b9f8e24f2b9cc0f3129949f64a387ff1e4a5c7cb818867211e25144a6884f24ff251c93f927d2d9a153c4ee893f01e604ac12991fcae6f0ee44bd83ba9e4b3c94799957ca517252c2c5928aab632ee488b8bc12b615cd6a80900903462e8c7e990a7171a2e3c4cc8b792b8e2bc47e5573389b2076ab97c0f32e5d5cc621784d928913cd67938f352af95cbe13294ecae5b10644a4572b81e22532b94c42f27115c562e59714ae4f03ac9675725929212e4176922aae47219ca4e83ec9fa7540449e8af12a063f4a93bd2772a03540449e572197862f5c9e7571f9e463cbcabe571daa6e32aab8dc94b10e2162c8ac571389ae10bc87289a325555706a518feea89325342519448ae1f2fec39b8bf8ab9340244a684f903465c1a901d5a11299429627c835521493ca60d1894d09f25c1aa96cf4101320ec2b83c42f06d2513a8a3c9cd228d5c4636b86d91e8540266e989430c9a52648da90092afa5c444a794cb129e253421792feab5f10bc97f54cb83521ba44a256219fda0864a79528b92964564508928aae233c9c7928f230f463e4c64f894912862f3437386eb0daa420c4a281ab2e2258847a489451292250c32694cb12923d2417680bd129a43e40a0959ca9975c0c16e894d094213a424a91e901020d5c935893d21ea02543bd94bb0aae41c490791271fda0874a65562192961fb4a5657118f46420c7a486e7128a0bb420c97112c7a43b44a380bd2a9e150485d94a3092a47a44a657118dce251468f86d5177206ac5d192fd0f46420c7a48bfb0f4a5a0c7928cb51e4e342c67a8f231b263abc75990891ae6337cb8880bd017624f4578962115ba5404a8192f7295a3f6c990836d11c223acb2c8bb107da36f45d6949d2e32251c64485412b5e42ec6b094a32e0d5c461f19711276e251cb4c848ea99703c40eb5703928e15043df886724f95c1e8f48494ae335a6424a91e9129940264a1864d293225248da88b9116e229c79a8f2f1e6622b44a69009129a25248da9719129a252437386eb0daa2514b8387ed2082252c7a484e92c125c2c49f970305ba251c89194cb12795c0eb818081127a5c34a968946ae073d248f49525092a4cfcb8157078dce25144a68f2f1e6a2524b8390f90282))))) (q (q (q (ReplayFast.packedGroup 6 0x49e40f081da9f771af43618f46ace7039cb39528997c65c145f252c1a5824a247dd8282af1f44fca8f85552f1b27a4908578b90fe216abc4c0e724f15e1e89f85eea7d7253c1ae93eaaf0b3d4c7a3530f81e64c3abc1cfa107c55d56b4c97550bdd54761b687ed2a395e06ae585f10a9e47f2891d12307d95dfe9989332aefb34241e58d0aaef73b1c2f45779914a22ac4ad57778b9215042f557758da6529abb9c8ad1e8d5dc6a1b8f46aedf251c0209267063e46f2bb6d0f719bd515e7d990ef28ad46367628ecf23b9390e7fc9170ad5735cc6bb96aaa5e74bcc8775501896e53ca987d3d324f5415e1b49492ad075a0c82b930ead77415cb5d52d1a0ae4b4280bd0172a02390ab24d0572c9143c6b4190172a0243c275cd6832a02405c75c4fe9ad06415c7f454dfa0ae537aa6bd68320ae535aa71d0572d06538aa7cd0172a0253e2a0bd057282d4cceb419332a5f3405ca8092f923194b6ea80901725b54c4eb419312a1e75a0c8794fdbaa023f6a971d501202e4b8a998d501202e4cc296fd501202e4b7a96cd501202e4b62973d683202e540497c92e6a5d3540497452ddaa02405c96e5539aa02405ca9c4fcbaa02405c7e54fd1aa023f42853d017214d4b5680b950125a94bf680b92fca5f7405c97d8bb517953ece82b8fb2a1df415c877576bad06334abb4d01717615d9e80b8bacaecb5a0c66b5763ac82256420983ecaec3025403c95d6aebf09840be924aae8b5d744a3974524795d76438854f0bd55d6e4a792ab1346486a816c5eb205a55dc1f15745a93a5d12bacc31b2479505638d9414aeaf162c3aa89470b7a44fc2f991f720b25d56a4e9268aea703a493c575181e6136493d574f81ee49e29e4c94707fe4f22972d0172d06540464f92e4a9bb415c97a94dcae9b445c5e6574b929e431c0d68ff8ae932fbc5dc8fe2ae8f405ca8092e9214e53647e552d7a5ae3f9aaf1cf71209139d625691fca87b03acb594e6b9d2239ac7a251e79fda4e4aa36c41f2409548e0719278a4c7251c2569262abf7253c3f695faae6b03ccb595057a0ae374448d8dd2a0af415c4a1574197ba471ab9cd125129212cc17682c3083248b2b18cf83046a4a4a9c2d3852c623df299ed3a50eea1d2a9adc4d7129e4f4c9ad8a17243d5a662f789db0be553562de893cae0b088410e8f44ae3706a497f5017974640245d2565989524df2a90c943179e2f6ca905159929e135c1ae921aa01306ac4a286e90346250ab4bd2d32d2d5cf64a7836909f2451a794c94f06ba4392a65c94f29964bfab8cccb3268232d2ae4c9452bc2482294cd2992b92253a8a3c94f228e4ab294cd29912965c6479482ed12913ca679495150dde2514a80973d2e5a5a0cb8c929912963cd480481a317465c7c794836d0fce23aca8a83ed237e0f8c67a8dbd0dbe1bbc3758add017e2fec5e7949d24ee24f4578915925ee540c7ed8c9f1ed659645d69016ae335c64b8f92991e6a252cb9e971b1e525c143f3972d06da0fb42009159237e5354b0b858b1ed62b741fe83f32d3233d466488eb11c2364c80481a31eae25145fc86e70eae2f3c49f933d2e72322c0ee83010616412c1088949249e563c71884b71f0d5356b8c94d4a4c349844c4925cae33540464f89492e7a5c6c794836d2532252c3f3972d237e5c7c79a970507da10048ac858b15ba49dc97b8f6b07fa0fcc8d5969911d636f467a8cc91e9240240d18ba32c0e24f457895031fb659645d6971903461b9c11e8235091e46d425b84b12e825262b8ccbfb202e2f3c3269499236a5c6280bd00903462e8c5dc92fd24ee4bdc9908bb1178a4c0c5e08bdd238e4c1460391c91faa445cad88f351a164a6466f8f25196a4c3487993151b265cf468f90090346374c7598eaf211235cc6018fe72c3e32ac6608cd719da340480b8d1719d2579c6698f6f197a4c8c6539417192a362c8c88d7b231256347f18d612e6a548ca4b8b62ae835a3cba1cf71248153564a28ea31d4254cc33c90870eea24f299ecf351a164a6466f9009222e068c5d18bb925fa4c047c8927725ee4c845d88bc517b62fc460391c91faa3c9465a9537261643cc98a8dbd2e7a347c6e98b652cae2eb4b9a95b11fc6300c8c48fe72322324c8c796c3197a335c6698ced19d2340467e8d171a26579cae88f6f1f9a4cf499c8c9f266a43ac9994fefa096475a794d71f1e6a4a64a56571b85da2522b82d71f2b9236f464489471e92364c94c8cdf12965cf468f8f25196a3cd4685900903462e8c6e98eb31d5e42246b9836d11c21f9c6648cf52e5a5c14adb8949193e5c6c43891591e523dac93b8fef03462e8c93b8d731d663abc8448cc91b26347c3738bcf29aa2fe41f1823d091a548c4a64fef928a2feca6a8bcf0c9a52647f7952312995c1694c894b1e4a5c7cb8254d597724bf497b932117622f14981911717b62fc49829307261a43cc98a8c07239254dc6558cc119ae33b46808d172bce3dbc99192f11f66535487792f32316362c6bd8d632b195c164a388712e093b7e25b968ea2470c7491e529986a24a64b9e972d07c60bb44a45299ae7a4a648914f9789f25c1aaf0c77512794c4602383352b2956d6023911ea247448c49e568d8d2a1a64a4c51239912402489195c9129e1b6c88b81a317462ee497e86e7179e4c04b9e972d2d1a2fe47c893071b7a) (ReplayFast.packedGroup 6 0x584aba4d61704e1622ec458944b00f1fbcc0357758afe5dd29d4c7bf275158c6abb9630ae635cc44a654398cd250e29a3d347128958462159610a6d30d4c9b45877b0ee5d22bb6d76d28d5393e7278e6aae435c84ba45191a62e5754c1c5189a3124642c52d3371a25538eaea94e2b07333a46818d17266e60e2c21cbcf2a425c846038c032392610ac51cd171a265fa2bbcd7791b0956064a1859f2b0161fe6b9987eb14343ac9998ceab13f136490d56cf823e5b3aa9cd5392321627604392b4afcb5f946c1589b914a3612bfed5d51a2e5ff2c4cc7710d9e1d2aba2d7452379625e5f692d6b0ef61dcb90578f927a3abcbc74fe79eae412a96dd2db1fcd625632497eab04f4cc4999962f304d624e26c95d9243550ee4a2825328755fc61f097f0a1df33ac8779336a283340c8778ce8a51f1654947578d927a44fcbc69140a8a31364a28541ba646506ac48c8292519623e8538fdeadf33f8cc0690a6a3134b7c88b9188a093155c82450778c3644fc30e864320ee5be2a2bd58d1ace35ec6bb8d8b1b0e462c7db9456a3c3462c8f0588d928624642cf877b0c9a534a8c1d1831f714936925896d2499517e20c945eacaf595cbb3576b997e5daac45c5bd0ee66162c44c2db2921621e3b895bcb0ef61dc5f6552d87fe0c62c29c4ff05861064c2982e92a5943beb1e8cdea3c341a47db8fb323c23f648778feab10b1e744199716b107563c7a25881a7a6135c86b562dacbe58b2c3fd08930fb358cbf3587ba82a1c2438394989f9310647e490e89ecf279c7b34ec79da63b1c8ee58799eaa5a9ac3bd1d1179d61b6c369190a2eb360c6c29089090612048ba55b9ab723bd291dc31b2475451e4a781b5228d5fe6af395d11ede3f3499197f8a79f4f3c4a15875a9be358c6b351b98ee646e2c39cfcd1af55f8620c82db2fc161c62de893cb0df49a482c85eab0db60d48c4586b9916251c4a48c9f23a63c8ac34c8a329653b3676685eab0cf2d9449f894116f6518cc234f7b928a02ec7bd5865994e613ac31d5770176481ac30d749222e2fb2c2fcd091a1661761e583d312b139d649f80491ce95c6eb8d894eb0b7301c8e458598d9e1d5494956df87aa5b7ab99c0f32e65615e5cb9766b0ab40dc1ce9246a8e35154a38552d9f4254b2bc4d4412f11614e1618fa1293e54b2c28d1cb171d601e2c19806b09f32f4bb5584da0963d1404181d2b097020c7f65849929e2444841914cb08f4bac8535845835a06bc7a0576f928e0b7cbb75843aa6e3f9cb4158078da65342a70cd6329d25d946768cf51a024c6caea8d7329c2538cbb58d091a165184c0388392d0161064cd9242afcb5f946c25839abce344cc1c583f9a2e5754af397e6b07b075c4c281d8b077429c5e14e85a78e3a148255839aba24b42c1bc19b259960d68538fe2b06740648ab5831a2224aeac17c419129154d66598cb52a6a1f6c4ad582dae922fb48538f952a9560ae6848d0b28c25b7ac14d1e121dd609e7ca96a6a4fb49f4999582589f25fbac11c09923b160861858c88b03f325465356df90725b7aaf1d5e3248d607665e976b19d1606e0f181e507616066659833d1969605ea70976ab02b15548ee5813a86e5faac08c94905720cbc81d580fa5123d5ca38580d971a2e3caa58f531f755d265e19748b01701048fe58099fce2f0c6019749979a56cc5eb9748b00f33d467797fea2af0eec1db82b922ad60166018fe6b007251c02383352379600656e893d15e2540c96f57ff9a024c6c9a695d52ffb579cbfdd3232b1a5fe66bd8d8b23165372bfbcd012ba24c6c9a695e71ede4b4291dd23b128d5fd64a79111296623ec9104fb1aa863ec2bf9c19b09be0844966528785764a1abf8c3d924d151a6a34976aa47748f44b8923aafdf5764a2757ed929a136407984ad2bb249ea96ed2dd23215fae78795daafd34c7c7dc97e7a6465634a0dd41b282d5f9624084831e895db66758cfd2c8e5db46894e439c863d02bf1c5831fe95f861b483ff01760fbabefc03f24cd5f767fc944ea803154ca0057db8eea46ec5009208a6634cc497293332fb3474c6445751aea22532bebc403252946568ca8f23a1d64ccaab6c79b2ad93c9e7938f2321fd5f5636886d31e855f4e4a383ff24d15bd620996f4afa34c3c4a655f9929e240cafc57cfa12a3ffabe6c94f06ba5c4a736d04d1cda3bd2bdbc7a52f6d5f2e76985e8af93162c4818ff4a94f420ca5357a1af5a270cbd057c7a74e3972be2c907244158560d4819b2c2a250abe1d7c11ee241aabe0c0eb24f15efe7808f4713be45b2bdec53f2a295a36b46947eaf77151430c92baa8ef1e8ca3b57b98dd649263239248a4c349844a64f01a3ca25047a385551e015ede45688969ffb0da47fe57b5a27e4aea720c6e51c815ece32188af2df15ec649f86b30a8a450abcbcb792f2e2502766cecd0bdd5ebe80486e71dea094c4a25469993e25244a38c8b23a651a2bd6d49d10c20f92bd5c8610bd55ea60208ed102c64932720c59d1c815e9eb0b825324195e5e9749796af4b16f449e57a39db23d0abd0d49d10c20f9abcfd19329b95e762c0859b26a55e560629794a8af41a48f09456af3751847a297999a120f3c6855797a14e532480b54e1993e252464a8ca729c15e5606191fcaae7342468594612ae63c5abc9c581294d548e07b9522af23)) (q (ReplayFast.packedGroup 6 0x1b6c3a99906b2171fb41b69490b213487c50b921cb20f4a444f89222b20b1d54c81c5cb252164065f691c89d7b337cb5d57fb9a264c7c7dc97fab1ff32ac98490f319265a0c65394612d4e535ac37c947101220141fb986eabfb151c30c85ecb16f171cc5b58f5a4ee63d2c74ccfd192a63a2b2ed4412cb94b064a7892d2bf5396eaf391cf1a2d4c3e6609764b1d763ac25c8948b0032b7449e8af13002540c738cfb523a262a2bfbd2e525c65dacbfb4e9d927e128cc7b58f59fca615ac7bc93f04a663dab49d693128163aec758943127e63d4373894f129a128c2179750b1eb24fc4a2812b31d64024c7a894d0946094c8ce80f31dea3a7492580bf017a39c48f4930f1cb64b02c75c93f129a128cc7595fd0fea253c2179750abfb24fcc7598f5128222ec4a195fd0ee263fc4a68ebd129e128c21797509d7b250c7b9908b25a6403446d8ebd240e4fcc4a458ff928257f433c98eb0cee54544a7893f129a128c2179750b1fb10bc9f85571927e0994ab858fb9282250c326943727fb47049fe92a8b1f30ba494355fd927e2514afe89492e022532763ccb32d160c6c7aa8ec6a117250c48889410c9a422ca82943727fb3b949fe55fdb1d624fc4a7894512920bb4a8e80bf017a57f44a658f781e6492aaaed44d231b3e54c285771ad4e3d4cb455519927e128c0799518b05f200c6854ec799665a9c18e8e44a4bb13640d4921ab1eb12cc4a45861abbe5472833c679274a4034833540d97722f344a19767281a6182793d80d25c9593eb27958aaf1f5e3c7a358659292327c8e99864a61f04ac24682f705f25e249a850438dce48a2a53c2e9294d593e3ce94acb1e7253c36a96c6a98b0994a6258ebb1c2253c8da8941128624fcc75864d122263ccb2787710dce410c8c28ee5129a128c079930f125a3c9cc70894f2c9e24fc4a198eb0dce2534251930f125a63cc0798911128246143b8864d20863b948da887131ea4ff496988c9110e497493d8ec70cf612248ef8f0d305e3d1c1f6879d115a0e14bb890ae9d8f25044a1864d129e24443b886e7230a410c772893f129a128c987887131ea4ff449f894d09464b4c88a89489e4f251c1728f2712821dc43268ec7286e1ce4398918d25753c9e9fe92d311924d5c9da925d24f6477c786982f1e8e0fb44568401070a3c9c85753fd913a52649fe8f46b1eb25043b8864d0a8e3b1ca1b87390e6217b2b27c93f2c9e128c4a6564f927e251409598eb31c2253c4a1894d31de593c80497af017a02fcaef825301e646748f4975331ea492ab27d8eb127e251409598e1236a2534c77825301e6492cb2780bd017e577c8f494412ea663d48ce564f928a094c0958943129e24444a0864d217e593caae8f8305f2422c7fb8ee5113a52647dd8f1123ba3d1c2aa893cb1eb396c74e8e71258163cec70894f128624fcc79894d09464c3c49698f5127e63844a798f312862534251930f125a0994a638949222a524c1b591e8b1eb12248ef982f237d4c3e4a786e7129a24448fc921f25a64c3ac79c93f128a04ac05d894d094663bcc78c93f128a096c09594c72c9d63be17b8431091963b6a209644b1d712cc4a458e9994e6072c73c4a301e613a42374fc190e23f027f5c2e52d215f5e27297d6a1cf164c8734fb39f663faa9a4c79b2691639627c8ff909a9638e4a287550b9662f2c70c93f129a10bc2519750b1bf06e40db95eaa9870fd4a6153ff92861dc436793feb1bb1664907552d89520124a9658dba73e12329fcd44727f243fac6ccec11d8658eabb8c943128219343b892a923823b9486b8f270b024e947869770b1af3ab4bc758d59a263ee2c69d76d1f7141264a08775209159564a2812b2ca96346b0f8caab19f34547dc5879b0f25a2a9ffc9430c821c6c9ff58cda252390a913c92b1102489ac48c587312159ce0939672b19713741aa9030b193449491b58c7993e252464a98ab194e32248e9984eafef629cbb697f6a793251c17293c8b18b25043ba894322fe1934a1b89110b265faa7e7c64d29313f867f08fceb1874014b9b58c1928a1b6c3aa947ab17f190c44b58bd928a1b3c3b8920cb177577cb674ffb89ea5d2c7fd53ffa1ce27ac9ff55b3ab666012c5cc6b90d76256ac5bc8710a8255e2c5ac7551ed151c67e892eab05b3304bb450a186ba4282c30d861305a2fb48538f5728e1628e6819337314562ce64498aaafff629cbff58b197722f047ef9860b15f340c68b58ad87ea49bac55d18f2ed6327c87558a997724b647da974d2a7153ce42f971713ca4a32b10d621042e53ca989ceb11d56562a720c5c31c816146c288b8c9fab2e347dd8b8ea1d3106487454a786e6527abd4c93f02425ea2753cea71d3e529ab60ce151c1a5b02b26c7bd1d525932aa7c8672a9d56667088e0f2b314c169828fd49f233e447ea5307a60a4c1a7eccf91260d3ece7d98fd89fc33ecc7f05765aeca4c4ac53d76519dd5da6bb28cec9ef33de4bb45321a6425da28e4cc0923915d9e5cc97669cd7246c2818942b087610c4a1582583426092b84c2db2e1158b6b168944b0b361644a25885b10a252a8dcd1b912895f6ebed8944a6234c444a3575faebe24fab89d713129d4296852894e9f2f06847cb56b588525ad2b3fc6792cfd5b3625096cca77b175c9de546b878a13fc1a88419012e0b0c1de56138336) (q (ReplayFast.packedGroup 6 0x43cc7da8c95195a0aac66f8d9329c1653e82581d6a6ef61345e78943222e4d5456e927725ee4c8497d93010b7a1d5c76b894d1ac6112c6c184271ae6113c21997491cfa4b4cc8b8dbd129e12e44a38c8927c65b245dc8bc517b62fc498393770fce20244018cf519be342cc30994ea6ef2bc49bb8139091d4dde644927725ee4c8497d930117722f145ed8bf1260e540c6de894f17f241bcc2d8b7b2a6e2e0c6c999372b62601464996c3195a4c24bb297471fc63ed4c5598a72ffe5aec67a8cdf121e204c910594f99124bdc5fc906f30b62deca9b8b831b2664dcca753559dae2534229845108665d2420c984d1286445c5e78e7d25a6645c6de894f0972584c898935527962fe48f499151912017c9bb8e3924ce647c5b1904b1fba4c8497d93011fb260bccb18bb9215a2f148048bdb270e45345f8890f30b633d4a9b953324ee51bcad89805329a175c9d68f830eea425c95e99491f1a45dc131897504d603240fa8f45256a4b8474b8f86b29b12e420c8c89086639f49e58d630896360c2138d731a3e65341f58cdf1b265ff4c938d08b05f1fb43fa87f306da4e641f5990d2a670344a995749883261344a19117179e3b5c73e99171b7a253c25c892d1a3e364c4a6842708661144227844b08a66514b628d831ac604f409c8123322a3e8489e8bf916c644c48f783ed1fba2b74abb8e3d15e20e0ca4e93210eae540ccaa906f24ee53e466f968925f65eec9d38b7b28de5c849808bc72a424724c0293052c3e5d24a908bcf2e424724c02961f0706337c6b987e719ea60bc1848c8b193e63fac17c94719125b24c179842ae9352c45dc8e7303aa075c7f18e9b041e08447da97492d4e3254139930b2d864cac879976928b26584153904b24ae51b4bb15459a4ee51bca7c9721300a3f8c7da8c9519be3224a2c98ab1eae5e647a3931728ca5754785546d89fa51b2785d2e5307161363b99917129e12e44a699452d8a04e4ca5596db22a5b12cb0c2fd05f6123ccb083ecb2c7253c36d962d92066422723d04b1c8e3d1276bc93d0972647476b938912995b5627f96d49daf645c76b962d29fe253ccb186db2012106425c8947129a65b4b169917129e658c36d972720123b5ca7f8419097244c4c26805d00be3d0414e904b32ce3c2ac26d7270972647c9158e77279664547a084911c72118422e984cb2db1d5c2de995510e2152c95d96892dae65b402e8e810a96528c230845d1e0e65aca6e4e81892205949208e81209565b64a3854b10e23eac7c3993f32d165ae7f3913eb2d3251c78398c8b2cf118422e90acb09b412c8564f0b8922059ccb2c1652481658e25c991d2c5a3b5cc8b894f1f5612e44a69963321223fc47d996502726574b098f0b294626b4251914d128e1d5c438854b1216450c85e984d246d659676b8757320d613679d94b2b293647cca491771e8238e4c265953921e4532b93c19d2e4d5b5616196d4aa67032c0e95963a856645c76b894f32c61fcca99511b9e8244f4b935963929a3b5c25c9963135a65743ab9906b2c7645c76b894f2c5a22248a68e6b06da1f9c4a694ff083212e44a39963027209e4cae993b321654749f4846108ba55dc05e822d04761d5cb25854b27c6392488d805d32a5658e76b8757320d4d5689893551e8153fe4a791f91112221ca15965f29fd58b625c991d2c5a24f2cb0c36b322954ce3ab9532ac5b645c4a789430dce3b5c8fc8889110e50acb16564b8eae592a76bd917129e3eac25c892d323a542c245849527be1064091813529463e84a4891ef07da55dc182949d0eae421c4a38f830a963c1c8a192372c4e3b5c8928f47127a3e1c9168f570ee601740b28e771286412c89e9240b2bf412c06b968ea9bb42b40eb8f6b2d914ca67dc958d1af64ca46c594dd1b26462acaec139092d656ec9f9142a05364547a0805f205165662de937f092d54cea999290b2af06247a259559f0609e4ca5523190de48c2ca8c5d710fe6542ca9d1430d36643aca8cef92c51653ead898052ffb324cb618cad2ed24c24680976526365ff2ab1d6712ac565361be838305464f2c1f55231924623fc918594b8eae16f484359499cee48aaca3d3cb07fe0fbab6bc1232dad65167bb90f8b287162c829593d8bae64f2ca0cf772d8964fea518494b27b1b3c3b9938ab22b04f4c8a593ba9461242a1ad435128d5fe66748d0119fa345c68997f8b273087c10d8f44b26f51bcabdd4d930ad643ec8781352af564d66c9918ab22f645c49e5933835e4b22c8bc4b9322e2534c978e7b085e4bfc1b8992522ad64be26c842f0b7a1d5cbad921b128664943b9992eb263167c80287a51232208ac97d92d1eee122ac96d00903524832c95c05f1f19391e0418e469e0b3c1478892a2b25313cc4ac5033834213e4819592787320e6c91556fb82465beac92c1ad035e47eab88c7532e224a428ccc4a9233151be7f2985728de5d9a740ce811d0e48b2c91ceeb2215648609a81ad01fe5f02c8fce811d0e0cb2c89c20d3225643ec87922ab23b3ddc24551578972542cc8a848aa237446c8ab591bb23239728abce5d1d12455ac4dd89b1b05646602e83351f0d645ec8b842f1299645e49e82ed27ba1d5c25c848b1eee5e94843894d0ee63e5c4a15915826a3d02c89c0f121594d5602f9354b22310641f7590f9cee3d0409e957ab21b) (ReplayFast.packedGroup 6 0x1d5c4a7894d097248849e188111a3e3be4b7097f50c021284ab29086a7233be4b705029b0a6383481451a39286040c8d153c3928636f44a784b92442204c66f96bb1ae6040c9e196d51f3a4e44a6057f9a4ee4bdc9908bc517b62fc497e930323924c14c8b8af11ed6253c37795031b7a1fb43f388031012545468f8cf51a16337c7a498531e82327c6b9960717f241bcc028b7b2c3e5d1c6558fe3261253a47da8d9321e65da4c6393152ff1647e4a6992f0972647cbda894f325e12e44a6996922ae1d5c9bf979d110e50ac99f8fbd309a251abced14d120e242ca7f8943222e2ee456e927725ee4c845e28bcf17b62fc497e930327762dec5c199372b624724982979d19ea3b5cc8b97272a0636f4b64854b10e264ec2c092bb2462186c30e91111d0654d457897471fc64b5cb0f930b30c264246b188131016204466f8d0b21e64c54cac93991b265b5c99f917316c6327c68f92dd1956538acacd727320e6564c5d84a122863cec91b591f928e1284cac58618fe661847de584d8b025b22bcec94f121e1f9c8a6979d110e50ac7de5157b25e5ed48ab92d323f2250c4a69131086264544e584b9091d455ebda992f29fe250c76b99172262455acb2c5870be93d7ec898e46a7771dd49dd57d7893e09acbeb556981e655a2cb4c5bd1279654e4a7900d32a53f9e1bb87ed20655ed64a697b52d89521e1a39486af6b04d409e8ff9129a5ed47f3578b8fc65e2abdac4d9201210bc90d86e71f2e250a74cc4591d3242b27f3c94d325e650449e964b0ee63e5c4a159038eae640ac25c5cb26fd64e64a391b3327242b48eb80f130953a163b986e72c955a0e89f95ca9da7423c90e591786ce63e2b7bc32f2ded3c4e8799314a82f1604ae55203a40648b2785d12927655fde20c8369328d5a7e45b969ea8df384c70b946eb2730cbc19a9938acc76114b31546f888a455a9bbc0f91e8939fe825833f2d1d48c63ac9230ac434f2c1f2541384ee504ac9cd9392c415bde15c922cb033613cc6398191eda4a247da592f89720bb4c9796f71cfe0dacc8a90f912995bdec9782ed0972542c24581351f41558eb0b9562b25f64bc4a78a091252248c49696f726ee24f496982ed2f4a1d5c56e927725ee4c8497d8d931a3e36f44a78ed72f76540c4a699412d8a10c421389cb027a04e409199151ae62fe4ca58b6315e21dcca3794f912862f3c5e39721260654848e49805260a587cbfb91d326163c2c8e98bf92a062b74a7c894f32961dcc5e79721300a250c8378b7b2f4a1d5cbdd8d1f1b7a473c3f3890f1ac65b1c9148bb911f6445c7f18fb5192a5b0cbb2924119be5da498b95d508320fb4a4e903d21124c8ca0b8d8b1af65634af38d172282613c8c792f919163a0c30e90bc9e171064b1e809907c60fb466f8e3f293a40f487990891e161d5cbdd903d2112474c985963d19be43cca4e8cf53282652c3b98bcf12862d8c5fc84271ae6272ca818add1a3e0bb476b91171ac63c4c5dc991727c2322c2a68ed32d053c2e6b18f0b12064f8c9f092290a9a39ac8de83351d093c2e5e789431772445c78957f7929e652c3b98bcf1286540c56e94f91f0641bc5bd8bf90eae36f44a38c8927c65b242a58871217a324c5dc861d2d8632b488b913d1fc64c247da97653156463cc5397f71b7a253c8e787e7121e4c5c6b192292baa23ec4098e831e155fde67a97f7171a51cca3281591fce5ed2769d1bd066a60aa789ccf529f23f8c7da8c95195a535c64f8ca6a483204c40783f72bba41fa7f3cfe724813c2e66f8f0aa6ef0bb4b7b97a50eae64bc4a78a091252248c76b84b9323a4ddca15950b09164834091894d2712251cb64854b10e2161c783914325763c4c7698f2d1e8e1e748619969246e1f4c3ea895b11f6433c7af893d1f061dcc4a1821331f23e1c89e9964adef64bc4a7892d05da524287ec90321f964bec97842f129959e64a396c90a96565c2c38f0722863cacb3c592fb25e0bb425c848b2dee542c4968ed7129a63e4a70d845313d64bec97893ca6ef528c24a592f85da64bc874957726ee10bc4a653778eae282417684b9323a50ac906877312863e5c4a653558b7a1d5c78397b4b25f12e41b4992f12995ed63ab97b49daf0bb476b893cae93253c36d892d20415ef6bde93e0b22f642ca8e957727c53b5e76b84b9129a113cc8b8139091d645e4a684b91f56645c76b92d32e92113c9aa937729c20a9cc26894f0fda658c22984511cfa1d5c4a184b9328a6554c839009274e123cc8a991920963d1403c81d6a9c316f43ab894f128e565cbfa87bd0f7e423c9bf848eafeb251c2a58861129e1fb4b709233110222cc45897f4a6ef3b5c4a68433083239f468f937729c204e4aef83e320fa3e8418395e4a9c3253468f9377309a250c88b93552e9253841558cdf309a2f3c56e927725ee4c84c8b8ed7084e658c5dc8bc517b62fc497d930117f2616c98291d31286253c8378b7b170664dcad898052c3e4c2c8798d1f2a06358c2258d831ae636f457897471fc63ed464a96c32ed2364cc3296baa9c33b5c4a684331cfa645c4a79861322e253c3fa87f327321f9c4a693770556337c8e9984d179e250c88b935515ba49dc97b932125f64c04a818ed7084e5d246de8bf920de64345bd8bb917062f14c9b95212b62616cc028af1260a587cba3930b1fc6)))) (q (q (ReplayFast.packedGroup 6 0x40a44a254d392861dcca695029a74a4b1a871c26103b5493625c924ca25f2534079912ea3c335cc6b48d772d5636348f04fe78fda3f9c4a74f39925a5d6a99fc44322e164ee7a0902b2bcb54bcaf25937a5ee25045bd8b83326d514e5e0952117ba514a904cf710c9a461abfac58b10c217babfccf4329764e52a7fd5431f394a06b0d83e2a49b64bcb6b893ea6c324fc25180f326c2048c926537589464dd2741c2ab072d59464399650b14b13fc1de5877a4ee4bdc5c1985717864b54c3b92dab10f4e94c4357ff8246128cc7758c7929e24b43f6921caf3f24fc3359482ae8f1db48434ee19dc23b9ca8b57fbaff625328f9c49d091d5fee49f894102465b144a4530ba262446aa9ccbcf2a715de6bbc8d82a49b493449f55b1a5a610bc914591b80fa55a288dd1e9223549062c39328b2af2324461889ea8e71644909523f929248fc4de903ab1475da498b98a2a4d70204935554b971a2e3caa5893f23da2504a3999569f171d5427480872be3585c3ab95f0aaab253c3739554b2d324fcb0b80f323f9455e4a383f72a8d4e9e3739224b0df402436d983cad7f253c48796beb0c3402495c54c5a98a24faa63c93f04ca531aba6c9110b261c5a971cbb912862f3c88b92e2a5b749dc97b8b8330ae4bac85398b117724b6496d974d25ad533e25194ceabf340240d493acab23432cb344ebdaaee02ec843592f85da64babdac2ed325f64bc4a697b5129e3af436d959125a610c421995f90fea24f42de9860ab235ed44a78ebd0db61d4c4a6992f0972658c3f987f527325644bda894f1d7a64bccb195772a395646c85929127c65644cae590da7326432994c8710a9617a2c8fd08f270d3af649e894d0972651420c97b5129e3af4804992f323e4b4c8fc89432652251c25c995530de140c9d3586fb0de64bcbda991f25a647e48ab894f2652251c76b894d32d21d5cbdd89cb1f16109c6b98dbd097248846b188ff11f6490466f8d9332362fe4837908716f61ddc6458943222e2ee456e927725ee4c845e28bcf17b62fc4c2d9537170664dcad8980519265b0cbb492fd26064c1c4a391d3261643ccbdd950332326194c158ce9262e340cbfd8cf523e62bc4974586faf6a253cc97991f25a647e44a191171772455c56e927725ee4c845e28bcf17b62fc497e93032652322c983894723a63b5c4a699690eae5eec4e58f8b084e35cca818dbd09721fb4c3787e71a3e337c67a8af11fb664dcad891c92a6e4c2c879991b17f241bcc028b7b19265d1cb618fe32ed23ed4680918f2636613c9a695e71ede4c8cbcf4ebdb25e5ed4c8f92d323f2250c88b8bb922ae49dc97b9321178a2f3c5ed8bf125fa4c0c9948c8b260e251c8e98ed7129a65a43ab97bb13963e2c2138d731b7a253c25c93bb229a2dec4878b8319ea64dcad891c92a6e4c2c75e86730ce254546c9991b32122fe46b19241300a337c64990f32d865da4680931b2ff53af6c9787570972646cc8357fbb2326194c158ce9269a33f4bfd5329929a12e4ca297b5129e4ca4377992f323e4b4c8fc8943222e2ee48ab8add24ee4bdc9908bc5179e2f6c5f892fd2606540c4a6875732d2152c95d84b913965b245788fdb326e56c48e493052f76161c8448581084e35cc6de8d931d7a445c5dc927725ee4c845e28bdb17e24bf498195031fb664dcad891c9260a3dac3f687e7101254544018d1f19ea337c7a48d0b23d2327cb038bf920de60145bd961f2e8e32ac7f1930929d23ed48799769318e4c546808ce9269a33f4af38d131ede57449684ebd993e646c5fc906f210e60145bd86012c3e5d1c9c88cab1fc6347c98494e91f6a5d94c6398a71d7a243c67a8d632ffd3af66de92211ac6204c75e5329b25e647ccb4894d26fe12e44e5848eb23704e4247591f929a647c9c48946adef3dc444d53a7a74e5bdcc8d51f3928e474c64591cf23e64c5c8538fe31f6a463cc278ce91a06345c98f932930d662928f9c94723e63a0c435887d0c3a17b4940854d066e46f27c5c94722ea422481e8f8aaf3f251cc8c986b30565db499a93392ba235a4b558fcd1afa51e4bcf591faf6a253cc8f86f10dde106476b992f29fe250c88b8bb922ae2b7493b92f726422f145e78bdb17e22534b9392fd260665a43ab97bb2a0612e4b64854b10e2161c95d908915e23f6cc9b95b123924c14bfc8c9f2fea285c6c996d728562d8c5fc94f9300a3f8cb0f8fb51956631c98494e92eca48247bb939932764cfc3cd9231246e48cc8888f391e321f543ef8f47245a0b0c8715209af6a253c837890f19ea64bca7f89430eae5eecb6485872112152c95d8ed7322e2534b938dbd32aa482430090291ae64e4468f8d632ffd5fd6bda894f323e3b5cc978bb932d2455c56e94ff12862f3c4a69727222e1d5cb64854b25765eec2c3908924ee540c97b8af11fb664dcad897f9193e4c845e28bdb17e24bf498191c9260a1bc43779009083236f425c8d631b265b5ca158b6317f253e4c028fe32c3e3ed465598c7261253a4c5397652fea64bcbda8d630eae5eecb6485872112152c95d84191dae645c4a694ff12865c9c6de894f0972654468f93c3110e40349cc8f4932aa48247a086010bf602648d18d732d76337c40688230f4a64fc9aa57f599ea5fd4443900d27323d2490498530bfa35cc9d48d1f2ffd5fd6c9797b51ac6) (q (ReplayFast.packedGroup 6 0x1bc477c894720de25049c4894ca0ff39544a789450dde1bc44a48ef92a8a210c1ec95b7129a272c2198431279624f483f906f0a9a57744a091571dae252aae2c9450cd625044a6994112914ab68048e6b11b24ab272ac9491caa10bc4a64e55928a3954c97894b2b8a632c4a14e5590ae39544a055c5928a215cb0c95c5128a19ac4a0894932822532ae2c7572b894e9e9d3894eaf2308941189790aa8b215caa28ed9128239564a2866b127a1d5c8225797af2e611a76cc8572a8a3b648048e55128a56dc9f584b912914faec8e9902af6b43dcc514ed99caa551442b8ed9128a56dc4a484b9323a640a76cd5451caa3b644a295b72f6a252c9f586ef1df24df44a384a112993956aa2894510ae39543358757208a24f272ad545128a3dac1ef83d91caa55144a28f6b07be0f643df8949128e64bccb9894c9cab39543de8947129264bccb9894c9cab4b4caa2894510ae213c72a93d31da613744a5992f1291395672a9545128a3dac42b83df07b60f64adb95db13f64e647a58ed92c62252425c992f12964a6c73e8f411c5a5c44c8755dbac32215caa295db128625141ef9903211e428aaedc9450eae5712769ced3129d45ae05c91289cab252472a96c5129940ee4a4903b12e648b2aa2c9492a8a2504adb93dd017e02f48f4894cb1933eac4a495b70966122c24a922d02560bf44a3854b31923be2aa2d54522d625247b5885707be213c1ec95db2c2a4fb442788572bb6585405e80bf07be4884c5892210b02213c42b95db2c2a55144a480bd017e0f7c1ec95b7129a5fbcbac8e6b0f7e1ef480688f9210660944a158b1b12625329f6c94b27da2534274929b3162513c8bc8ed9321162168e798a2a44316044a6917990ae213caed894f321255144a4893d017a02fc42583df07b60f64adb9619292e5d643df87bd0a963be477e9179281e3d3491089432bbe243c28196252c120aec87a973721724314c42909b227d585680481a927cb64244a755dbaa8a45ac4a4893d017a02fc42b884b07be213c1ec95b727a6576c9f285812c2a40240cd81a91286253484687bf2eb158569e9921b111225349c89758abb70f647b593d307be576c94d894b2a8a45ac42788572c2a4de426a8949316225329f2cf6b2b6e252c939929b129a0a8ca928ff7288243e49f2849f08c212dc7398f7cb1630f7c90d893d017a02fc1ec95b705465d64aef95251e9a03acbe08ef903ae07ac85a55db87be4f4caa2916b109e215cb0a921b26f2231c4688949127a02ec05e80bf1ed6212c1ec95b72c3216042c3894d2eb24e443249439202a40d40ea961704525eecb3b90b12bb54de61ef93d32a8a45ac42788572c2a486c05d8add2b764bdc578893d2a063f6cca49321178e2ee4a298c9f12924bec98191ed017a02fc7b5884b10860f6c1ec95b71b7a4de42c0858710262044405894d1ac6337c6858d932856525c5bc984716c64b6cc5891c9260a587c655930929d243ccbac87bf0f7a152c9c89849281e3d343248943179e577c88b92dd302e33a477f8f4d129a56dca4b934309421f0caf582a1092a3c24114942324c246d48eb889b041e55ba77fcc8921d663e473b98c9236a12cc6b98eff121e140c7638e4526665a04c514effa93251fc77f537987b23dac9e983df253649cc4a5916b109e215cb0a9545129202f4adb894d0546577ca92943d21f24f941268257096e3df277fceff1e016326c9f922d1e126322bacc94709421254b9d82a12eb245a2aa2c0bd017e47a44a652978faa4a5a8b5c9491ed615fc2c5916b017a02fc8f4894ca2d7252c05e83df07b256dc8b595b71e9e1ef4aef894702821234250894ca2d745ac3df89472a8a125424693792a4945ae1ef83d91e863d34aef894b2046253c4a684d722d54de614f975926f165ce4a582ab221d65c64199736af6b5ed44a457a39292048cadb84b909153bf677e97a2af6b56dc25c942b0916251409197b5127d65beb0b875724313d6e416887d1eb565ae4a684e9129a0a8c8974e81885e4fa2bb1d1e927d1495e040819f03a9658607984e92ce25cd29bbc20f26ed639e2138f45225a0aa4c735459aa9662a28a2c93d0aae174c8a2532b824624faa46ce372919610e1768948b1ff24fc31d94faa99f109c17694ce9f1b021c0eb5377810e074ab2ec2552cb956562549594a35f152c3b385eca21344248d7805d26ed38c68d78e311f195c4604383c524e544d680486e70db644d44a15937b26e595aabac945125a1b6caba9710b24f1284217937ca087253c4889042a9bf24b4b1e55bf9b7a3f34adf94dea28f253c1b491469f3b252420c8f9ca26f066c1299136affb385c7088ff909f20ec2808ceab1d5a44948084e97a946123295dd2bb0be617b47b5949d253545de4a285bd2dd56526c2b91ed2cad6536095867b128954ceb3e848cb08f2de44a0893f16c647b4c2356ffa36a5bfac17c6ed29a13ceeb8690231e8562ee43394b4a9c7253c36a8911201d65664a484b3057a48aa800c6ef20016136c3b98049f2b3e54aa5579d9ed6022482954c19a2a5742ab2d62728fd4ea6c978948ae8b585c3ab8081273e38da82fcecd20bd46ce8d99744ab6b251c2548e191c3656d2b5dc3392d1d468e71d923ea78760348c4555f8fee557a9bac12326e952be4a587ed295d4ec609193b112815b5e25c96d6a053) (ReplayFast.packedGroup 6 0x38f471f983ca34f253407991a6a437486cac8894f2a8a24fc42b83df07b256dcb0c951b2f4625044a6949701e6128c4a2848d274638bcb4a81271286571495690090de21bbc77c89492b6a12dc89982a1247645a2899cf411c7a24f4822961703ba07542729132a55b4b1c49e55c5aa8a24fcadb894d292e215cbd189412b22253c25189452746251c3df87bd211e4b1c49e521baa8a24fcadb921b292e2532ac8d5452b22250cae28945127e215c42583df109e586495697a32cb2250432689470f7a432cc438eb729a2250a75bd0c71cd63adc49e54d1928a24f483094d10b321dcc8595591ab22632c4a5521baa8a24fcbd18941128a215cb0c96eb0db21b5c77c89471fd65f6c49e54738af651caac8d545127e56dcac896a512914ab6aa2893f2b6e5a944a451a7895a469aac8d5912b8a2514aa2893f10ae212c1ef8843109e56dcb0c951b2f4646d4c7089411f564ab4aa2893f2f462504ae2894510ae0f7cb0c87bf0f7a252490d87bd10ae551449f97a31282213c4a290cb310e5e4c49e521b928624f490d908f2765486e4a291bb0cf64fc44a652ad928e59642548feb1286123449e939f23761dd48228f4b255a486ca8f98cb21ae49fca2390b31e323c7c44f8f0f20a9511e4a0951f127a511c86b85e52416155c7a18efd31295646ae289452a8a24fc42b83df07b65864ac8954531c20a844a65591928e2524bd189412b221efc49f98e11e9e215cbd18941128a212c421884f2b6e3eac73b97fd12924f4c90d9449129a4fc422b967d258e24f2bfed7fd1f563d3ccb5884f1086251442b90d70b0259a49d957fdaffa4eccc6590f5127a423c86b92c321724cf2ac8c9432b224fc44a6551b8916264424a5669a11e3cc2b2cc9452b6e59642548941092a1234b3491b5255a546a90dd00927a6234490d55c5aa8a24fcadb9497129955161ef88432c325514ae280bb017e02f4ae5893d20fe4db4a05894d1292624c8948e171c86215c4258843109e3eac15082a33102435c4a3928d11a2231c46789492856250479a913f28723b5c9c858938352624aa05d5c526da41fc05d893d10865514b0c95cb0c2e0f6cadb80bd017e44a4a058941127a02ec4a499590966529c15e9105284e5a947d5922d1eee08a411b94a305fa38cc7438947294a152c91b9341224a51fc7aa8f891e8a253481a845d1c914db683f95c5017624f442195452c32572c30b83df109e0f6cadb894f26da545c4a095bb2c6a122c1188237293e3a9cc64549f92926564a4f82bd245a38cc7439154b19356dc4a4949f057a6322addd5c5017624f4a8b894126da253c83f8f4f017e551442b8843109e0f6c1ec95b72c3256ec753864d0ef6503cc818ec10f7e3aec4a492b10bd61a0c15d922b245a38cc7d880651f863ebcb32894cab77571405d893d10865514b0c95cb0c32185c8448d732b764bdc9908add15e2540c7ed9517128265245e391ed16f24ba48538bc317ba471c97d930326da36f483f8e17017a02fc6c983df109e0f6cadb8943179e5c848e49305129a358c21890f9292e125411e8b6309422fec8c489471912252464f9805192a5294c55953725c632acb618bb9304e4c24675976531f25674bda8cdf310963e64a484311c2e0aecc7c959d2f6a48ac91697371f5638ccc175903b206253ac17d6df25195a862508494aa2f4db4ae295b7027243e44a65903a10642329b6d36d320612e44a45903ab8a02ec83f95452c3202f405f83df07b60f648da894f1e9e24f442195cb0c2e212c42795b7129a10c4c8193d32a2e12cc4a45517929212c425b97590f7e414ca52854b0bd6585cc8b8fab053a39dc151928d1296545caa189df247e5a84a079533216a127c230819b1cfe076ab50cf0122ba209441997372131545e7d5928d127a545c0a2940f2a6642d4230819b03b65a8490b95573035545e4a586170c3245b4b1d913f27ea65c44a15903929a640c4a4536d928212e44a4584788624e22c81c84f086256dcbac934b322d41feae295bb25ee02ec56e8af1127a540c7ed932125f6210caa296192b96185c30c80bd017e364c42b884b07be213cadb95df2a4a3d3483f93d3129a358c21990f921125cecc8184a1292e25045bc9847128e32245b18949193e47b4ca48bc320a652949c8854b096612dc5e38bdd238e2fec5dc92db0bd635cc981930730b662a4a2084d909d24db426f961f1926585cc0b8dbd19be545c85a982f19565b0c90b8ce9222e2f3c984827525ca5d94a4098a307963422b50d08f1db65a8490b507fab8a02fc05e83df20fe4024aef9525017624f442195452c320f64adb8ed912922534219975920a652942a585eb01d6585cbc89216af6b252c67097b49db30f7caa295c5017e02f449e95df20fe4024af98f4d109e56dc4a18ea71df2251c72a894ca0f3122c9ee90792cdd41feae280bf288256dc42b80bd2a4a252405d893d20fe2504b0c93bb2a8a0f7c42183d91db257141128f8310ae02ec49e961920fe25049dd80bf288202f4a9295df10865514ae5884f2b6e4fac90985f9129a10ccb1597c2a7d75714aef8f4d017a549477c89472a56253276cd2172c2e17ac2a58ed923d2253276cd75912993b5e81890b49cab1284b9d5909b212253a83fd5c5017a54944a69903ad8a2522ae2c857128a5714c81893d128a41fc72a894f0dde))) (q (ReplayFast.packedGroup 6 0x43e48da95e9128e252c8ac854b1e0e48d481a8735127a55dcc7f902d11a6236ca6992791ee2412479094992fd63d0c89f857d2d31534e05e80bf2b3940b639d823d1d2e57a44a39497017624fc3ab854b22864f744a086b504764eec87c91b5017e252c8ac8a09246a5e0439a8923127a02f4ace90350a961d5c8ac92791ee2412483584192a9e40b485e91010afe1c0488894d3201a56849145185ad6613a47b581db0bd65a64b47941f2222250c3959184af030d444a553bb927a525c9dd528f8c2e20a494753c192861c9c9e056efadde5e044a353bba77602ec11e823b2aee08b4af4893f0eae251c836854b312a5b247b5894909b207548d0924d12814eee05d8add24ee4bdc99092fb047a08ecabb822d129e36f49dd8d1f127a2bc4a818fdb32922f1c9818d9321f2123474b9497236a128449f8b63128e1d5cbdd94f9312a5b245e18bb92e823f7c4a49959216225046b98f6b127e251cc4a8bb92cb2422443890bd2462152c3ab8c890cd64684783935522860754b598f171e5a5a2c3ce90bb21861ad49e98cdf21fe48dc85791111ac61f9c64f864d1e4a33d446d8fe8a25f10641f65003aeba5b248fe4e59853a39629ddd3bb292e24fac8ece4929194eee49e894f125a02ec430823d047655dcb4489492776647433599411281647690d8757129e1fb4c8e8fa30de265644a09163211e4034a3b53bb817e02f490d93bb32b225229ddc9410eea19ac9dd916328fe423c7a78f412f823dc4b3b929eb23b1dd4cac8940ae9f0394ba75199a36a546ab48c2dd2d22250425c9199323a24faabac0eb2a6150c6a8d94310915612e09c984b12894c464a384a905ba4c42924d40f24914e663ff8801128a4e64aba554992964f4caa4953caa1f12e424753a385ba5072c86d90d12894416882894b274625044a2892d2012251ca8783d93096400cc978948a0072534250819d033e400c49f912f01e644f4bd490f8aa1f44144a587ed128e253425093a3128206740cf9003133606844a285d7125a4024a8793a312822514882894b325e2522a87c93f2a1e048c079914b2ebe2184897913d1e9201049b194a724d2473495b996926b244ec1338f450302404c8b09953201a4e1c04b924302ba056c9028ed12a260f6c1ef83b6a25f253449f9009054250e48975105928e4e8c4a08945220a0fdc8ab894d128e06740cf900332d64dac89e5157927e64bc4a45661acc207dcc195105929a13a44a382ab09424e8c4a0819d033e400c4a285d7125a402488293ad1f06455cb2d83f7253638a4712980b2362497c07c8e6920e544164a68947033a067c801893f32d65e8c89e54a7927e12a40bd92b6b01707040e1953ca74706740cf8947128a24b480492c70cd624fc25485d72402585c33d90032746253449f84a923d203ccc0555d9abb23d047fc928785424a1a805c4f520153b969548ee52381656609c96c4a34340d4079905aab173acc7558eb127a61364274958b2342253a76bc0bb01824f8a994d3e30ec6162c4f69328a8734f4c27484d912961fb49f25669ab6e0b74b348946b10325042aa86b31ffd62fe45798be9c8747ec2455785a8ca5e14aa558938fee502a8c3c25f252939964a583fb2a1941467c1877120a149c617690e8aea73d048f49752a53725344a3894b05563fcc94d9271010247a47325841b082461a83fd00920fd502e4879603140648929b6d2d327e62532a5ec351297941fe2639224a173402436d9474acd319cc9ca589d812e6272b3ec19b32255ff683591b509215c6e4a7842f2e354ad6b439778ab9b573495a4e778ee2441a78ece6b12323c744a1550b85e6542ac4ac5bd27c53bf6b7d9055b25e24fa787c43f09153a467448e9124bd3c7ec7795dea88f585c1169086a4ff0b94b7d56d9adb24102859c94705ca596aa68c5f32d323ade82c8946a02f084480b588789f24e1c820894ea40b106c902501788fa40daa3ac26528e964a62779928ac9b3e4c443964c9f3b06dc0dc91fab087610c7ce5797a4ee5e5aa76c19b04aa53b27c6c4e91f1953e6a7c9017127d627ec4f894e9de73bcc77392a2a197445ca268942acb316f42c388710c2e48ee2a587570be9431649e85bf10fe4312899c42f12994f167a1855727894ab677c95c5a92625227bccf79171a4c847ee8b6516c6265c5c75877929659442074fad928e153c7d65679acf224fabc8c9a12f21597605d965ca21344244a057f99df25fe2bfbc2db2fed4d569aa893eac9f252c438964ea90b0684a424fcb9f9661daaf2ce112bc961367e5984cb03360644a454e1a9c2253a7fdcffb129d38be251894cabe31d54af859698eae65a274cc4551d315b5625e96d4b26f16f49dd5033a066253aca5d94b12896416c828944b2431104c9058b5b16a25128ccc2dd23316466c8c8948a44f1ddc91350a1a142253aa96c2e52a596246c48894a9f833f044a553139d664c4aab6c7e52ad94a9e95389429ecb3d944a750018cee40029bad375127d4cfe1b7933ea46322cc918572788665c9aa12c2ef2849641ec8389449c831fa4720564d9d465932ca4d949326d5e8e4a383f726d5580eb01894eac33387470c954a9c3f388c70f954aa80b2004a0257818bde585cbc05559aab2404ac8fc92d2082647aac8d0192e6d53cea79894aa91b4964a46924a9c6748b4719922ab07b) (q (ReplayFast.packedGroup 6 0x38bc091950eb1f719dc8dd4fbdb1f2251409587ed129249c405e80bf225238bc88a56cb8c92192cb6589409ce34b6473858f98fda238c3fa894908320db449f98f905b64a043f988eb1f7a49c405f80bd31f625240a095d9129963ee1b687f30fea238c49f894924e21064c7c82db250223ac7de80bd017e44a424684a1129963e61b687f30fea238c473894924e2106446b88eb128e0bb449e98f925020fb4994949d1f7a152c8c281a9017a02fc89498fb129a238c3fa87f311d63ef405f80bd2252251c99496891292235c47384d91f2e250c7618fab0f3a201cc6695cb028203ac89f9079115e496a761cf97128613641b688e30fea1fcc4758fbd0352402c05f80bd2252251c2a5894905da235c4738ec31f2e250c0d4970709b202fc05e894905da251c20c8f4d2d6e577cc6682bb053a529c4a0940f2cf64054c1795052d4640d471997050cfa5372761d5151d863b04a53963b12825704b3d92373102523c76458fb929a13648058f9731f648cc7958fab100e6334b6495cb028203acb0b913f242e076c7c193c0b1f7250c17695c1327e41b425c8f77128259ecc7d4ec99e4a3d1abbdc90320853b16762977aa03b250480e8649253e3b24bf5548191a2232cade582f928219348da84b3302554e6335867b27e224fa82ac4a3273e125abf2cf532fc94fa69f49054aad7022426e81ad2ad539c67389538b10b3854706984532355ed62de893cb1f30da4a49548db04e5232ba9d39f2ea53a2615c8e890765609e745927aabaf01ec049835f0366575ab61ce211c32095482580830336475a971c945274a62d2b90c4192359471e9dd9577210d409e49f947f0cd61d4ca418f470a92409c8a19035294649ea911d22313e64832853c4a30246124ab33c42705ee0a74b3350eb8a96589a7d2c3f30a96251ac4ec20f078a6272b91d72321793fce7098e0d1fe63e92924cf430c764922bb5d76b193e43aab5ec6772d7959964a1877b0c8e466a9edd1b727b53ebe4a2906f325e25027c2c93d10fe3e12bf6c94d1c2a0a84bf657938dda5e4a887c94b0102443a94ac4e704ce0fe494a541d824650727e1d2b732215d5616e81392ea94ac68f493f0a583253cba48a1725813aee806894ea6d30bdc9b451558dde1dd4b2558c985ca53da7cdd1b52a863e6a8c2d92f23093a9e7b5807d0bdd527e3938213128556ee68488311a15545e64f894926124c34bec9536addf128c07981d51ed65bba819c4d9206547ce25891f2abcb069c0d2912b1e8247ec01e95e49f130cecb5d5341a08242327cdc94908323e6a743cfab2465509ea2092c8a6d7155494151b182463fdc251894cb0cf63ac24b57d1a2b64a147d597d0acff1efcb3f53538de24d4a8e6c947009212a41ff82e523995b6eb6d87ed30ce5cda975c945211e40a2a06c12b20c9544e4a08b7923da3b42b6ed45330b55596ab29142ab73094cadc552faa5e5b72731c93f01da398c0ed5797af2e3f8ac33c3c112954a6e3a8875d12b56026aa19118acaf1abc9d48ffeac430fecb105309a612327c655565b96ca24fcb2d8af11fa2595c7f298092536619ca8981a9034206bc5fc9805281a4bac5bc812323622522a89caf11fa2595cc0498672a26596c49f936b0cf625249f8894ca6d7544c49e87550b7a4daa839cfab246d46c625c8e42b01749dc9754e299f564a3294dce0f1c2e6112b2dc42f12994f3e9e79804a6d706a40d098bd1285455e0df81c523f9544e0d489449da32e0cc2b58dd927a597cc6e8f42b01306a40d08bf93011578e6c1844b1299505e43085c5282d5d0e8358f732e855586ab08944a78f4f1caf150d3a27e434a921c27504f625629c3d1b52df945860cd82552431404e4a28775220d533616e94cca2771acc941535997b62fc2864c94f06aa43227c2c93d0ef63e1295bd3bb12995e16b579784ab230d44ac854a7a25250aa9b1d63529a54e36bdd938d1e8d5d7e2c585f4a29743dc4a555eda27e57b2bd4c2ed1d295bee25c82dd2df53fa696991b508e2227a87fd41f2bf9596620f8958b2933ff44a74fc78f7e3f1ac4ad1ed127d399eaa1923e9cc7398c733924aa817502c4a755ed8eaa57b2a69c4b329a53c8681a81daa0f30bb483c54d385da122a816cf47282a165c38b54898ee65222947c587251d5e764a786ef2d7d485649e861d10fa485281ed03d128d5ace396926ca5af4b4cb5f52dfa5be445c96b53fba7f624f2a88c0f31c6d60c62a58757246260c273ac93f01e639d29ddd3bb086210ccaef5385a70a54429ddd3bb05da2522817c871205d3c1e9e984d927c957b62c29698a46b135c80554cd89425332bdbd7b71e8d4d764a3840b00924d72884d38522115d5625084b9092d5346a689754a2b3250c37395809d2b1064aa753bba776252c11e823b2aee08b487c848d1d2e525caf48e95093e24fc4a380bf017a02ec8ac893d0eae152c91a894927ba12dc4a099370cd65804af686db1e0e40d44a196b309d23dacbce81db0bd65a64b47949d0c3e44fc8cf84151eae0de473f926ea30b64dc4a05781a01a502a91ac949047608f49dd90f9292e24fcaf489470176252c8ac8a090e7624b43ab854b1d2e48d481a9781228624a4491893d091a127c74a9577045a4f7425b919f12821ad435891850e76525c05d893f0eae08f474b93dd12825ec4858823b2776) (ReplayFast.packedGroup 6 0x3c94cab88cd326d3f5e20c82ed20020f8c9db84a3127e406c25089470a960f9ca4e90632deb0bb480096f508320f8c9db836b1fae128c49f849f093258fc9c08f7f04ea09ec92187532cf95b967c1877520993dfe17690012dea10641f193b712823cdc876894b06d60db41f3949d1fae43a4251893f0942251c24f84992946272c8a3963f270209543ba866b04ea09ec921968f09e2137c7bf85432cfa240cb728f6b0b12077c78084590f3a564ca5656e5a93a252c49f89032dca517c7fa8fab2c0a409a7bfc94b127e48c4335905b22863dfc35886b51206658c38190d71fea594c4948fab23c6409ab3ec4df09e2126424f968f04aa59f48818e9901d640dc7a083cd1c72391a800c4a1128e0bb4800934f10be4384c885001894624fc250894729461064176819b2002152c76f84a3127e12844a390010a96554c80d948705da272c0cd964b128212844a384a3127e451caa98f372e1a40042df96890a96528c725892d10ae40bc82696cd0cd248ba725c4a3127e40042df96890942251c2a5819b2946451c17689412e1a403472595531e6e406c82d8ef70b7e24fc4a3866b22aa3be4b3c4ef7a09a3e0c8178ef70c9243647804edf929658241a884e9304654941f7901b07e2418c7b599591282416c381849f0932528c4e591a109163b7c0eb54878b02418a917cf831e01592e9f49428a05f251c77c902f1e8540060cd84a3127e12844a394a3228e1064176954d2c2609544a589412a3a5c34aa98f372c7e4dc4b1185d7277a19ac91896c323ca40044a0866b0de2592a800d0011df23d0cb14964d0f3621ec44093f9245e4f4c47d967d212a521c73392b2a00325043358ea90c924004377929f0cfa4cf28a3c94f09f2451aaa9c9cb094624fc250894708320bb42428141276e050c96f955307c65274bf789cb2856327c4a084a3127e12844a3841905da4edc1f1970d25be5274aa98e4b1ae62d8c7ee8fdf16f2544c9e2930323da364c644849f09323d2c04c81b32c0e3daca2f8bb91f2e4b248be807928a62f046de8add20a6252c66f93072a0616fcc058bfb1ac65b24b4493f72c2a616ccb7908930f2587c649971d04ea09ec8798ca7305a2bc4c2f984f262e39c46748f231a064cdc68b96472fd15fbea92959d0576645c72c894b1c663eac230845d2a3a5fbc0cd904b04aa42b4b7381dea8bf5274aed90231296240ca9356679ec6256a725c2ed21624edc25982c309fe272c20c82ed1c6648b4725841905da0f8c27f914709660b0c251893f0942251c4e596112cce645c4a58fab08ae118422e951d08e65fbc07d8f45012e53b4a2f94f29c97549404c9607077a392c746912d1e8a03ec2394e39828638e28a7c93f0946453ac12c1b52b415fbe2df819b2fdd5a8621384b305ba5a82bf7c94b2652412c0ed94ddac2e5372c58d6072a494886c1d94c91fc95a169a89496aecf253c0d095aeaee7253425180f324c2497c96993d32c0565a63ab893f094665a275bc54f1d6d62fe44b98bf2ee549de93b98572ece5a14c0558a1b14233f2c9cd7b52dd14e4e0229392a30f5b0c12a8947230e59f4c9c8fed054e4e4c0228f5ea4df0fc49375109a21225029f6cfb52a9660d2b0ad88f25da6014c87d11724b55c461fd935e9c5b24f4578950325d139f6c2b94d91fa161d67e69875129958c620c8e1d05725642884c3c507824422aedc3fb293a5292cb9c87b10ba216abe1d83529b23f8ab15c30124594fae4478891253d3b669d6893eb1471d5c8835049928219e482453c1ad760d0c8254e7fb0b6545ab5dd6bb1cfd3b26aec9520ab83602cc1a5705a93e49b292dcbcd306947064a187712381636e25498daa2072564b479102a4b349644d6925ab05f250c5e7911717ae6402783c25503361d4c3978f071ebd4056c2295ae9fcf1fb44a784d91fcd3f467e898572ece5a14a3856ddb19a2e0cbb3951316ca51c2c7ac93f16c647b4c7a52fda5fa5b727c8cfdf2bb24c0ca908f909fb763347ed576999865da2c53ccc3314d5d966619764a6133304c53561fac3e4c22a53d61f195954dea9b9308a3932fbc8e4580597de60127bccf7917894f167bc8bc6a5f73de497d5321a6422f12aecd321178d3f7e99092faa9f353e47ef4fe3a9f23f8a7f2d4f9178549de93b8fe4a5ef49dc97b4fd19fa23f92924d4a3236a125296fd3b732214e362eb938c9f973f2c96f5951925a6542a97d52f12895af636b96bca2ab19c48aa5781af02253abead7d5249156e6adc8944a05740acaec565facbe4f12af7c92d2bdd63eec7d8944aa9b0bb4aa656db8fee5b6a7fecffd129d45868b08944a05f40bc4a3554992065522abac19d2ae94a1e16c9286a46b0d5491a501789be405aad7d5af129d624ec49894ea90b10a4a4256e3adc6253abc9c7f52f2548467c190f524215fb670897eca0ff4b4c83f5447aaee511a9a4c94b2e1a3dd49a48f42adbb4c0cb6e56b7ae9255344a5540d84b650327c8d85b1f215b76b6e8f90a0f3250c5e79117260163367e892f69d87250c5e7911726b138be4a18bcd23a24d62b56c59f12325ab2c7cd32125f62f1c9814fbda7a613647b2532bb25e4caac10d8211915543e49e950f2a2a3ef4c7c88eb11c61fb44a482ed24e24adc9968941024612e4717848eaa1f3ef4bda98f911d6238c3f6894905da49c495b98fb1282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dc43268bcf17ae445cc17953721e661547b5894b120652c40e88ff52eae4192c2acbb9306a625c64994a7305a4c5cc2a8253044e2d8c5fd92e530ca33a48a08d172bce3dbc6b19648b0ab615425890f8ad870bb425890f8b0ab440c4ac968f131211342789854ad6f10c421995df20ca10bc969900105da5adcb61848f226212c48f4910312b25a3c71c80f1131211342789037079a3d12c11c0cf05da106421884332bbe24f4c118b03293a3dac8a395db129654742178dbd084e35cc9698add32de418c2a2854b128e50a4a4e8f6b2bbe65bc831854b128e3adc176836b276e3e84c9d904d0496499c4a087750cd6550c79b81c92e8550a61f185bf2d1217bc844965717f650a4826940324322504a9484872a4a364c04c973b1e6a39ac48881c924895cee5b18941128e337c4a5913f28fe358cb9d8c8b25ee3f7ca898b79278a4c0c7ec894123da602cc1d974130b654dc879877b179e2bc48c48fcb192a605c8c7986b294e629c67493372c8e340c68c8fb926364c7cbf3573b9ffe3d54aa1911900f23fb2b2bc2ed1ed6252ca8e992f23de2504c9b87750cd6405c89f8f2d1eaa595c8da8f372a86549488c80791fd9405e7fa88c51e69608ea4e8f6b018e187cae585bd0b7e41349db83e29e6b3cd4b8f928caf230ae474883bcabb7576c49e96092f22608ca9284e9033655341a8900108320bb421991e92bbe5c2471c90ed07de406c4a385bf293a0fe41f8854b2b2e17ac30f8f6b313a123c25b84b12d1e075c0ec80f12bea406480b55dba0025824c1195252229405e7a284f1202d5e46aa683512c12451c20c82ed0ec65e4496984270866577cb8490ed07de251ca4e854b25a247a4a928f49127a16fcaed95970afe5cec4a3854b1ec2408c79b90411df23d0ca5f913f0c864a5c45888a324663c54857573bb2b22502bc8d54d0ec6582480082ed2f224004b04841905da5b4405f80bd2e755e464a38e950a961234a9296071ed6418c49e52978c86444444e8f63115252ca84ac9071216152c2df90d32b2e186c30e9111212a38ac4589296a5a3581c7b590631279657617684b932b940068a382ed0942128c4e594a3093e251c49f9001017e030405d80bd127a3a54968960906a25674a9294432f223b5ca5294b51ed616149c1893f0ec6251c2a58f372c0240d431e92792a623d1c7b890c3217642ba9c1c941097209e49c1946d2212117c2309274af23400405f92d12c12510c05e95252b3a128c49f84a1128e02ec2a582ed1d2a24f406093bb093e12644e5841909d203acbc892172c2e093483185ed09163dac30f84b703ae5a3cb5d8f7d24dd4b462508c8920024eec5fd84a316c63f747ef8af11fa257649818fd901762b7449e95031fca5d04c2d9537127e251c2a582ed1d2a02f406080bf093e1264a5189cb1296337c76b968921e62ee488b819b1f2e53e46de92ed1926529c968983f041e082ca6e98792c2e08a4c1690630b025f042508c89222e128c5b18fd11fca53e49768c931fba5764ba0985b294e60b4105820f1f2e36f47ef93031fb254dc879893f128e152c1768e95093e1264a5189cb08320aecc8b83671cb23eac825954b246648dc6b183471c66327caa2903b096e329c68f8b791b26617cc27935523215f06aef911b1e9a5f044a08b7903d607b48f696f51ce24af45e78d1f3156617c9728d9319d24c5c98e54dd83360bb480080bd2776127c24c8419242e1214a92946d05765aec916583f894624fc80084a1128e252c76b819b0182272cc1f991708c21174a6e8fd6b07f0bb425089cb2946126424f84a3127e2d8c800894712963b5c7cb8dbd25a232249dd8bfb222e2bc47e880bb15ba24f4a818fe5177253e49768c931fba5764ba0985b294e066c7ef93031fb254dc66f90f31d2a0304b44854b017a02fcaef952522363d34aba921712822de46b99617049a47b473890632bfa62ac8c78581211233a4c538d631a064c6c6c9848b2dea12dc68f985f307d4c7699b96473072340c68c8fb926394d567388f22adeb251c2a5970d205d4b4664493bb17f6251c4a58ed7222e2bc47e880bb15ba24f4a818fe5177253e49768c931fba5764ba0985b294e066c7ef93031fb254dc66f90f31d2a09e413a827b046208944a08b7930be47b473898ab231e33a4c538d03262e345c968823104f6066c4a3854b017e10640f081e303ca5a3cbe08fa12bbe0aecc8b83bd1f563a4c919954507d94b467eb99172bbe5f0407581f922062f3cae18d6325ca4c7c64f93372c8e4b9c7dc92ef1b264b427ebc46108ba076a800d001127945860cd825522c2031c8eb91ef32c540064e5841905da40041f190ed276e252c7eb827927d242fa7ebc19b08320bb480083e3276e250479b90ed19be252c1b683e7293a43a468f84a3127e128424f84992946451cb72901b1fae3dac2c596f515ba4d545fd904d1cda09ecc2f84a119122ee4251893f128247b45b18b7930163f74a898bc12c2a324ca818af13152463c88b93c528a6623cc8094a7128e62acc538ce91a06345c7ef9303260e54dc87993172bce3dbca51901b0a96416c81a8dbd093e364c57898a9222e2ee4c1c92e5179e079c0eb84df193e4652796c9410eea19ac78053559296161c49f89470a9625042de866b2bfa47949aa91431e5a1e7485d90c30d6a52b491b98312e72) (ReplayFast.packedGroup 6 0x56e4b0a8b63192662a4a53918f305a613c98b8ce91a06345c6c99646a63b252c71c8eaf30565c645bc96dd319a57644a091ed2a4a419406a8add2a064ba4c1d974125f64c0c5fd985b260a4b4c66f96c92652347c5dc91172b7258545b1961f315243cc64a94a7305a4c5c98e894b1d5e60ac66f9821315633a46818d172bce3dbcc1c531da4ce550c835864d179e327cc0b93311b2633a498e5839993e3c8c6c99838a9372de4b6e98cd2bb225048f680d515ba540c974983b2e824bec981985b260a3a6cb0b8e3919be252c7568eb1293660acaa18d9324ce327ca8b982102923adcb8e90f316c6418cc26858b192662a465398172ed233a498b8d031a2e591cb64830b1a3e3eb4af390471ede1044c1c98772b863c8ab23ccdf129661ac99b96471f723dbcc3f4e3596f25b74c6695d9128247b483280d515ba540c974983b2e824bec9818bfb30b64c1474d96171e6e35cc66f894b227e38d489f8b792dba6334aec894123da419406a8add2a064ba4c1d974125f64c0c5fd985b260a3a6cb0b86b30aaa5b942a2928323ba162c86990110c9a2ee46c9848f1a3e32cc5e791172b72585425898351f6a2d8cb0f985f192a43cca5392f9305a613c98b8ce91a06345caf38f6f3072327c9984e35b0563d1c71a968924823adc2df8c8b24ce54dcaa190f320d619345e78d6317ae251c8e98d1f19162fec66f91172b724bb45b18c932312529c8c7982d309e4c5c67491412baa61acb2450b7886210ccaef98552c0e549485f56e5ac2e0354cb2c54520c5406e13c992f217d444ecac91472bb610c421995df12960bb4a8e893d30aa581ca9291e91c7241f44a08f372226106496984272d92250480d996512963d5c3ce8fc12dc96596cb2866b04aa4192cb2c54b0b7e252c42f99651f064e02cb2d1e51e0244fccb256e5833609547f756c99296217c4a08f49203616fc0cd96c92b2e5a24bdd96e50b0242dc4a08669281e3be4b2694771e8e526caa185ff24ce48fcb70830312425bd44589296a16f47947809185203a425447f8921116642da8c2cef928ee3d0a889c941086210ccaef82ed20fa6154b0391e92a4a576c4a59001222619ac832848f230a218421884332bbe0bb483e893d0b7e251cc2a960723d238e48a395db12965474800819b04ae0934c08894b065e5404ca795f6b02348f4153994ea227251c21898552c0e549417684332bbe41f48f48e39127a451caed894b2a3a400420c91132a866044933959920b221842df93e10336653c7f7923d04ae0934a8090f8a227066c8a395db12964b4c21884332bbe24f4c2a96072a4a47a4176907d10c2250479b963b128e38e47a4951d20025b94889939d128e47a421895252a12566418f90f8a73b406c2df96891e023d5cca795dd247a418c9f08333066216047f78f432096095ca3b97431096490c9ce84f1278d46168c28946aa030ccc82584b72a0213c426f81d701e211347a292e1206d4616a84831f2b31653e22984512962653ac2ad5db12960bb421884332bbe615483e886108660bb421895df30aa64447d092df1ed624f480091852c2e0954831854b1d6e48e4933831f21f14616aed894b086210ccaef82ed30aa4b7c83e819b127a451c8329623230a10c421995df05da615496f939b12823cdc49e937120ca19ac8f2907d0bae066c125827b2bb6252c969842f304664447d08f491ed6451ca8e842720021cbc37886ef211e405c9c68f2d2fae51f421884332bbe0bb483e92df049609ec13a914732223e84aed894b083200fc71289472d6e59343cd8ef91f4a48faa3ed2672a863ffca3e91210d6a22048c3894b2462478c8855187a30e11449344fa5868250d2c11c1d12e924192c2ac19b1ed65274067893d08320bb421884332bbe61541f185bf2b96576c4a59689304609e48a3951d084e4b4c7d28f6b2b96187430d894b2d1225047c191b5116e22e44fb8f372a52549403c90cf227e51fc7aa96a323d60ae488c8f45066a251cb6487672222256c45490dc9f4b491c0e88bb9222e24f47b5949d019e106417684310866577cc2a83e30b7e572c30e861b0c32576c4a5968915ba540cc118279128247b45788b791f06451ca8e842f1b7a109c9698cdf2002585c1118253044e073c0e490632d923cdc5b18bfb1d6e3e944a38c8b309a324cc328ce92dee337c5bc894123da6134c6696dd2bb24ba4c1d9741311e640464994a71ce2463cbb492fb26064c14a9b90f31a064c6c4a58e3924ce60acaa18d1720d6526c3268f47179e3fd479a92e5121e230c99b8d6319ea344c98f93351f72364c9779874adef47a404c80792dee44fc7aa864329363fb4aa1848f237a40fcafa8fab089639acac9915aa19f252c7fa8f3511fe433a923c61d0c3609e44a0827b04ea3e0ca4e894b248e54a4a9282331e023d2c04c8ff522ba3cd4b7b88ff1216230c10891111c564e5c7ae889b0bfe5904b659391128d491e4a0962320ca64dc80b8f2cadef252c7fa915d1e6a23fc7358911121638acb7b9246b0ab608c57898cd04f22de4b6e95d9128247b40678add127a540c974983b2e824bec981827b04ea3e0ca4e8f6b228e576c4a582ed086210ccaef951d085e36f42138d7319be400420c83d7276e3e8468f901b1e6e38e483185450a963adc7d2982b128e322c93391d307fa4c1caa1906b2936)) (q (ReplayFast.packedGroup 6 0x475c7f782b93035638617695db256e252cbd091472a3a615449f936d08321b6c48194b131c24004c2a893f0256451c9b695db256e252c176951d2f4252c4bb787550b1603cc1b4836b32c64ac439e8253298e400abb7c41905da251caf48433085e5d2424783e32ede3e82c70d1ef31c24872aedd855127e04acaed825320c9576ec2a893f025602fc05e92b0b0ab4004c2a95db22295ef6bde94b0abb74004c2a82ed092a576c66f812b16c64004c2a995d16f240f45fd8fa315e25d0c56e894123da24f4a81984d25ee544caec980b30765d04c2d93b70282577c15d91691912324ca53894b128e3b5cc54918f2ed24bec98193052a6e43ccc558ce91a064c6c7cb8dbd018221c4b4499171f560bb472c8237045254a48a38419236a12cc6b98d9329ae1fb43f38d1f2e6e3db47b593f722b620ccbdf54d79ae6337cbb4931b127a03044a5894710e25a2476b99171282451ca6b89470a9621c47d58f4f127a03044a0921b2e1a48cc45888b32696160484a8f430d0242a29a5c8712b964d2c30d861d222223ecb3354d79a3e3db47b594f127ee572c47f88fb2112186c6b194d72e3254d43c08f009edb475c7f7820f1eda5a046b194d7abaa535ca0d8cf51cb65632854c64921513e8e0a193b720026154cae95292e8640f4aed894b228e1064176951d2f420f8c7d191b52f9e240ca5887630b163fd4c8b95252886581c74d8f83127a16fc9c78f009d37074490c57cf9f4612c490297cf08320bb49db83e325be576c4a597432f42451ca8e819b20026154cae89412a5240f474d83fd2432251c7c1854b127a3f1c24a85bf310246d4259968923ca3c0492382bb27ea3dac2c091d73036243c806901d23094fd64a5879d27ea65c48ad5247927a252c2df9689033654947a59607201a3dac92395ca9f470bb480098550929481627e827b096e4812be7c41905da4edc1f192df2bb6252cba197a1228e066c81e900130aa65744a097cf08320bb49db92df2bb6252cba197a103364004c2a995d2a5240f48a38f4f0576645c8b48fab128e152c24a91b509663e8c7b585870b023a4c20c82ed276e0f8c4a597a12a3a04ac4a095292c2e0934a56854b12821064c2e9737121e2094413947f228622c4459893d0b7e3d8c78354ada95a23fc84a893c9d2748648eb81e303ca5a3c74983bc9f47066c4a5915b1f463e0c13a91e5127a6174c4098c29f4765bc831893caf9f54947a596071ed65f3cb0b8223049a07240e681cf1f4662c4b20900d0b9245eab20c0992c8213c49049245122259bc23f9258b163251c2a5906312793e8e1768494af9f5494b038f6b1e96106417693b707c64b7c4a597a103366574a949219127a16fcae59689092a18747c182ed12965e84a8e819b128246d42598f01248e3fd450b900d11fe23ec7b185572f9d42562a5970d1e86403484d8649212a52648694f07a966565aba1d03d30aa576c800914708320bb405d9743293a100c1fa8495091a12dc25893b704aa066c898968f2a4a645c7d58f07127a106417680bb30aa400424693b707c65d0c1ff8947228e576c4a5990b32ba25044818fa331613c1e8eb8f6b22b64f5cb47966b09e2137c881845b2b2562c6811894b12064d2479d8f6b1e9e62c27d1cf4b0b0654949a59916ae874004c2a82ed01764b7c88a503da002615417692b7207a4b7c88a503da07a24f28b0c947065e0a9c8de503da002615488a903d07fe251c1fa840320026154cae89410cd61dd4c40949d228e576c4a582ed256e547420c93b7045608cc11c83e323de4ef4b8684951f2e44c48da84b7096254948f2968f1e9e0aecc8b8e5923ae4584ba1908f1f563dacaa18fa322b648fc78390051c765cdc7ac985ca07b4004c2a995d12821dd4a4e91472bb6252c17692b70cd6106481e87570b7a444c9db83e323de3e8c8aa86f11d4e3d3c15d91691e8659fc4a34ea7aa4a581c7538f6b20a6556c4a388872686595aaadc5bd0eae1dd43358fa32ab65eaa889d001222a615657884310866577c17698552c0e576c4a5893d2a4a444c80d8941216e3cdca4e91472a3a10bc91d819b2702576c4a584310866577c49e98552c0e54948f4911320362de4b6e98cd2bb20bb48a392d3085e109ca8e8e3912823cdc85b87750cd662048ba923b1772514c5e0819b222e4bec981982b23da36f466f8f571d665c647f7904b2c2e089c12a82532e862b745b195432a064b5496d9267193e6404c6898211d6e4c14a9b930f305a324c98b8ca7309e33a46818d172bea252c80d82ed2a3a35cc20c96c91a3e579c7b78d9330f957d64a383f305fe3e1cafa84f109be075c81a80f1219a397448897eaa7033cb481e840307ea4e0412a827b23ae5b0cb47503d8b7a5a2291dc94b1206658c39e875312821dd433591e5293a252c2c58ff5227e3cb491d903ca16f10c4c2a96072a4a0bb4aed894b0866577c49e91e92226406c4a08f37293a38e48a3951d085e36f421392d3200210645fd9065216e3e0c13a827b13422bc4a4d8e352f92576c66f894b086210ccaef893d30aa581ca9291e92226406c5bc90b715e25b74c6695d9128247b483280d515ba540c974983b2e824bec9818bfb30b64c141768419228e109c2178dbd2a3a527479b8f831342400471c827504f64b4ca4d8e35263a322ca9b90f31d5e60acb8c8eb31772) (q (ReplayFast.packedGroup 6 0x57b675995ecb1bf53549c596c49f7f1b6c4a75375979e4dd44a150e985b64adc874590d9fca5364c1d5847b19a3b24c23946316c63f94c175167a82a459ac23d83b305d4e164a49385325e24fcc2386db129e2534740c2ed1d014e16c2386db129e1b3c4a19009129656844a652bb97ae4112a68c2ed1cc1459e8b38f46a1fb252c3f390fca3e30bb49f4575fb1a2539a84bcc9330a94dd6c1d9374b09724b4c2550b3b076623a77ec4b91df961ee766987aa55713d421492aab08f611c4a65855a94e6152c23d84702465b144a45847927a611c2fe893f2166425c49e89f10bfa611c49f854b2ebe252c3b989430d423e0caa191f1129142ce85e97a912915d7e438975ea1ff360c6c2989b211222ac87f51f189725824b9091f12795611e350893d0ee6250c2fe89f1212e3e0caa189472712611c219967521665bec4a450b3928e12841728755127e42cc49f992f129142ce4a5835107ee0aac85983ed2bba534420d92bb1ed652ac271950d01f24e129b4d369322950169a890f8a83f22aca0f5833a01a47e284bd097127a1dcc4a19833127e2524c9790a5129560cec199097127e172c496893d0ee618144a19405321a60cc76085cb127a1814a028f832a861dcc84b893f1f7e250cc6f894c9f7f172c4968943201a56dc3aa8fbf1df2621c4a4910509723e1cc8c832f2f8d64364a387bd129264348a3894cb1bf451c4a45833929a60cc4a398df129e24b42e59097127e24f43b986092dc2250c9cc9147129160ce4a698df127a1dcc4a186090bfa60cc4a59097127e4d6c8a38948a6b71284155894f125a172c3aa939905ca5b849f283f726b6551caee954906a2033495d58df927a60cc84b98df0ee6250c304894b06aa5c4c3b98943127e172c49696e1273260944a65713ae262532c6fc93d0ee6250cc19894b06aa637c49693aeb1bf60cc4a5893d0ee6250c4a385cb236e637c4a65833a12e24fcc978948a67b128c4a7842f202a39e4ba85495885e525284bd097131a2524b62894cadaf10bcb6b5097aa863e0c35090971291637e21798df2b41425e0919096ad7b2fec95b8bf8a06740cc4a75595ab2a251abb4c93f1e824e7ca635015a02a253a741c4e91d0548865bc89412dba4ba491052afa29a543c47c52bf96f225045788add2a064ba495f5715a7a25c544a18f9712995c560a18945025e24fcca6813d12821dc49e89715127e2534217894512821dc44f9892d255e4024c5152af89b24abac36c943179e445cc365939b2722512b43d687211218a4bbc54e7b05a539cbb4537597ae411688b92ecab27564c94653d182862514ca693d1129e24b409e8941208a24f2c32d86531654f460a18945025e1d5c49f56bfa5a65afa98dcc95193e605c6538ce9314e340c98d931f1a2e34648e78cf519f938e64a285d72fb5620e7098e0f024e4ac287ed0fd129549467178bb928a5398625c951aa5a30bb4a37575f8eaa5d7aad4c1232b514eee9dd9577220d3cfe1aa8f3e9dc717a477192a6ae235c444a5579f927e1d4cbcf55d78b2e4a9abb1c9450db662d286bd49d07ee435ac49cc95231d5fce09c89449c6f3fe48054fc389465d42848c911212147beae38fe2aceb4f2ca6d594d9eee04fc49f994d1281628ec518944a57f24f457892bf2441638617684b309295a2eb45894723a62522b53d6a712915d969029764b26f16f49bf89410eea64dc9d8893ea727251c7a28fed2725544e93b951316c94e4e1ff9392adbb2de4b6e55dbaf0a60d2c2ad769240b327c6535511927e094ca885161928e12848b057dd89f25f72800d1b5092949ae04c835724d5451e1768419228e40049029855127e04aca67936d2bb64adcc708351304a5534b6890ed2cea47bc7e18947293a0fe41f88e372fe638dcc70954d05da576c1a88fc30832451c95b91ef30aa24fcb3a90ed304a58249b6812b240a400436d875531265d8c1f883f9293a0d4449f84190132581caeb92d106fe3adcb9b83b71cc2494415c84f131055d8ebb198e1304a0bb420c91472bb64adc1a891ef30aa24fc9b690ed312655343aa86db1c6e3f0ca4e96d1128e59d409590011e9238e449e98bb27a24dd43ba96bd267a621c2bf9833318e17aa99ec7550db61dd4b5e933d2082621c77c94bf2a7660ca9bac93f0256250425c827900be4dd4b30824aaec75d8ca2191e9128254e488e57f3afe644dccb0819b31ee13a4b67958f1c9a3dac1c096ef128224f47ab963105725b6c9fb8f370c2e3d1cbd99772b18f3adc7304e37b0aa094c49f58e1a28e576c95b82ed12965474c2a893f26da04ac80080f32f4263840cd8f9704a624f412591fd1c6e16f475b98c706ce0dac9668e91127e531c066975303c2475a748ce91228e576c95b82ed12965474c708f9730aa24fc9b692cd1eca243c7359001127a066c0958253049603cc8fe8e37318e0dac1b3841903c2078c8259753057238941d98e8d247d3a468eb8f6b0bd61ccc397921ca59b0bb48009855127e576c7cb893d033604ac95b82530496451c07991fd1c6e631c1b583671d6e16f4bd0951d08324f4c96681d503c2078c0f2904b1ed60334ba982b91d2217ac7a483b30e661cbc9f39952b18f3adc129819b256e5e848a380f32a3a4db420c91ef1f860f8c06998c727a64b340f181e52f22412ac63c19b318e580c39790631ed6) (ReplayFast.packedGroup 6 0x5852a89d2f72a2554869e29520a55f240c36a8911255d541e1549506ae4f4c5c6749726adaf4bcc7f05325abaa5d7c992524d9926629c9a69388a38b635498f90e4acdb21fcb3658a19ac65b84a1691752bce5864aa398dd306a613cc50593190fe1f8cc984f5db0be3d748e254d9a9b249dabe6d3152f9956b6c688c93314e329caea984f26464d34ad657e7912622346b98d852fcd62867da98a12ba55f36aea975f264650b4ad658dd9ac66372a10c94d28425f344a482ed249a2534be68949325e24fc17696d6a49b5d24969924caf9b50844a690df2f9a5afc2178fbeaf9b5f3449f894d1292048c25184b909255f364a4893d0ea65f3436d9421125a3ddcb62894ca6d34c5cb93d8af2711633e98c9335263e633c87254d9a9b23b42ad5d8572d0256aaa50c2eb294164f667e971330393f6e7e894d91fb55f364a6894b284224f4be68943327a5b144a458dd9ace6372a10c94d28424cac4a456e1a62a50b4aea96e0a8435084b93894ca64b4c8ca1692f12bce3f14992542192861b3c4a6893d0ee6252499582ed2d8a252c09e8135271655dca1055adb096579c7f095ad30ad63766b1894d31ba51e48c598571fc241a68349093a64e56348498d72b1bf574c8c58d6728f1641e6b398dc9eef04e47bb9906b28350b49c4d5d52bce43969918fc525e24c966c58fe123164bca878d2e71a2a43c2977cd1325dd4cee99d8d889f9b3f346be558dab1a4c92c6ed58d1af94e166818d18a633340498c53019a0234627efcfdf26014c0e7ef9302a5f74bec98152f19b7a4bc297acdbd25e94bce6de92f2b09736fc97858579b7e4bca909cf6b24254f06496894ea67b4cf44a657899c1e5e22827d04f1289598eb31894eb06760cc4a7561dac3a2512ba3d747128939de73b8944a1cf439c4a14fc39f862532b5fc42f2d7d4aae955894e9f133e249e056319c4658c2a66c42729994b567f292d4a447488c4a252bfa57e24f2935c19f24d553e67f294f8a52b129c94a5575885a55d29dcd94d27715d7ebaf89489fcb49dc7f24fdb9fb6615abffd0f3262d5d1e3a69746ac3b24a43bb9292ad5742ac9714fb7a5a6122ac14c5d70ee64eb2b43d5471e454ad695a86232d0d574695b8f86a1bf253486f995912914df695b9270ac431284a5184a329f6251a86fd0df12915c9e4a583fb06a244c4b93950726a20a8cb1050dfa1be4df44a5894d2c120d44b62813522094df69be992f12915db66b98cf52eda4cd4ae88d671aee51e48c590691fc260a47db8d872d56360c6c2961d267141e697d9078ae9b5054ba6537d927e4df486f894d2ffe24fc09194c72615413e9d291baa6fb4df4827894b21be0d44a498948a6fb250c9be893d125a622a827c94d265625229bec94d26fa253c27c842f209d4df64a4894326fa437c4a786cf127a1dcc82b8753244619cc33885d72526612c4a5938520ae0d54968884d220a3d3cc6e584ba6fa64bc4a455dbabb63ed29bec94d127e128c4a7842f2ffe4df417c9014a1bf437c49e984b12964394994894727122532872d0df127e429c4a6584b929a24f4c2590e521be650449e90e50db61dccc6f8948b283250c27f8103328204fc9b4995501326102ca0d6c51291612e49f90df214e253286fd0e521be612cca0894b29be2522ca0d0df1dfa2522c25c94d21ca24f436d8755320e612cca08948b097612c49f557ba5ee2e0cabd92e9321a4aea86fc94d21be2f3c4a18c89128e4394af68d1f15ba4bdc5fc8cf5273224f4837950326522dec4a58ce1170643dcabd8ec91f22616ca9b90f3262a47fc494892315e24ba4c868bd7208a425c6808d172bce3dbc4a4932912960d446c98eb11ae60bb420c96c51f0e5824b9199152d0e358c71f958d2b4236f4a0d584b82465b144a451ff927a439436d99372d8a25229ccc93f02465b144a450df929a439436d893d0ee6637c4a450e5a1ca250c4a6894f06d210bc81950e5929a24f42de87730d9e4e2cb628948abdb25242e587552bda43944a7892d0db6437c9cc91ff309625348db892d0b96414c433959b0afe3be442d8601127946de9d18946a1cb2534af6992f129612e42e590e5125a1b6c8db96611e7e250a872d5ed325e252cb04842f06aa4394a859844acc31b3c2e591b72d8957b64a6893f02465b12b4dd4652d5e5a6a758c5bd1d6257b29a6ccf5269962e689696d4ada3106416d96d0a69b4d349028d00b14f33d498c93151a0243dc66f9096a40b4814c535153a2a656ecc5c553b960a18ac58158c7aba2360c6c28d132c3b22bc2419572b17362e4b0e57d385c25f4aac2c097078a56129d7c2db008e0cd41fb82ab09420c62be9c049095a0a84be95825a6ba2532b53cc8b1e45527e5f2949f17c538867118e212d4d5c4e7558ead2d1555267598eb52d15551e70c8e1b2d4d4e262139388a14f12d421390a6aaf755ec93b569bad36552a9adcc893166463cc5350e78e3a439ab70d5e72fcf36fcbf34efd85ba3bf2931d09728594d764a3804908160aac9ae89b524c55f1e7358ee4ad8f253c48796c6a6574cacb6251859eea4612c8cd2d32e914e169c2894926565b144a64f8788320bb4876510587f64f2c1769910b10f3b947a34f9db11e41129c2d3850db6252c36790a512854e164a4894d270a637a79fc4f91e7e3e7487c576baed633a273ecb831cf9)))) (q (q (ReplayFast.packedGroup 6 0x2b74a898bc125ee4c84a29982f26064c14b0f90f31286445c5e78d731296358c4a68949228e2fe48f78fb5192a551cb8991d3294e61548ba98b3231956b64a0893d0eea16f44a1893f129625344a495392b5a4fcc843961725f25cc47e181a129023a2ca28973329e25be482552f999be2ee456e951317824bdc9909453305e4c0c9828943222e2bc45b2893d2a0653e45e791c9312e587c8798941127e25344a493f317f247bc64a98551296364ca9c87750b7a421cb0b94a725f2473cc6b8d1f1ae6358c79388712b7e24a49f79369302e33a297cc2ed1a3e445c66f894b129a2ee467a8f9708324c6497c56f9a93a21c4ada55bf97f235ccadf55ad928225244a6953905da24fc49e87751a3e337c5dc8add2a262f0497b932128a660bc98193051286445c5788b652a0653e45e791c9312e587c879894b2a1e54743f396bd288e33d48f78419192a529cc2a93191b264be67da92f923a662ca973c42709660bb4a8d5181a772419a793cd1f1e4d56fe6b18cdf17722b74a898bc125ee4c84a29982f26064c144a0893f179e2f5c5bc8b653016560cb0f90f31296473c64f975f262e57544a19117129a25248f7981719d262bc9b495e71b063614adf8481115a22bcae9980d23024cc499b55c799be2ee456e951317824bdc9909453305e4c0c9828941127e2f3c5eb8b7916ca602cac1961f21e6252c8e78c8b212e4c5c6498949128e474c4a191171ae625346b191ef30ca33a4c57931f193e61ac99b98d521ca56fc6c18d8525de120445695c7301a4b9a793cd6317722b74a898bc125ee4c84a29982f26064c144a0893f179e2f5c5bc8b653016560cb0f90f31916425c98b91ef1926619467498af1292251c8e98943222e35cc9c48d831b0a22b445791811e4d5f1647d97c4a343075c8eb961723415f36c98913ea7df24f42de8d831b0a626c84488ab27de4e3c43e929aa13f427c4a756658dd65992ad2cbb91e463884aa392892b4960d6c1694e71c42551c94492eca70b420cb5655c196f257044a051c995ba4722a88cadd127a2bc4a88579797722b74c0c95c72f2d5696ae392e49e4f4c5c6b98b65127e358c4a68b791282463cc278ce926d262bc6c18d85231622b42408f27266d498e93193889c5b2b747164f9ba91e3e6cad250a395e239c27cfc9411e2e454c7cf52ab929a253c26c8369255635cc8518bcd1286347c64f8cf51ac62ee49c29817306a5f34b1e8c89192656b46538e212a925be4c0c57cd9296337ca4f97ccb06b2ee48ba90892c3260d2a4fcbb928c25e64a4f93eca70b634468f8d63129a4e1487b963d262a3224aea8c93194e4814b7098a1289a42229c2cd63129a252c66f975f19d24c6467e95d5270a579cc6e8fc52ba64c9c6848d0b28c2612c41c95ab1fc16506c169940aabb2ee4a898bc116f2250449f8b6530165572a3ccb65127e2f348658942b21b5184c8654e5a61e5d948e994e4b1bf25045dc951317822de4c058f9d1ae64bdc990945330b6106468f8c9f19ea358c4a698df28f2605c73896191c3e5154bcd959122ea4c5466f9324a8f34bdc990951328a6616cc688d731a3e358c4a68b79128251e46498c95191239c48e9963d2c32387ca2a930919be5e6c8ba9726a8f335cc68f8cf51ac625345bc8941269a481498c918d2316360c67e88af090612046748ceb2ee2603466f8e7128f1637e64f98d10832251c64594692c7a0b6c64998a725f2252aa3ccf232c7a32228c5cd63129a35ccaf38fc51ede4c9c9788fe125e6462ca3c8d6731be452cae952f99a3e25349cc8cdf06a265841c383ecaae735cc68f8d63129a251cc35963d21de637c4a5562f991651a46499398a93f527cb1795729f6b4bdc990951328a6616c97e8bc117ae4bb4b0f97971f6a3254a5397651ae633d46b1894d16f22504c2a93192732613c97c96191c3e5154a1f95732de54e666b98cf51ac64e644a658dbb1b624fac43cf0d310d472649e8af12a065e5a9d5c94f2b5e4eaca4a590fb202643c8e456f3a2ea65029dad5bd276a47e2ae0c93f16c647b4ae04fb399ea33a467e8d731ac62534c6993351f8a4c9c9788fb325e6462c6c594791b0636146b38483115e55cc9775673a90a0dd4b3984a32de64d44a7a5399a69a33a467e98dea31b33d49a693192711432e865918ca38b33f48e255edac365e8295dc1411e1d55d60a09574b21b5e64aa558dfabaa579c7e2932727124bc46c18d851fc2120c45792f32ae6637ac63cc9530ca33a4c634fcd99d24cdc9c28d63129a33d4c53933531a6633c98f96811f9a518497754c9b05645d4caa564fabce358c98b95d3263e3f32c63cd63129a33d49a6931919fa579caea9389318e3f32802d0052c9d3e366c19681089a083c7c658e78b8a42328c6cb79231a2502817c669205d65be7c1996eaa23540c97251ef9286445c5e78bb915ba47bc7da518db00246347da5835b06a432e8658fb49cc704ac12984e90946398c095825301e6544472498e6a4d70504a9295df24d53e76aae95831f3a5324a7c5841a66e6556c6a90e4a0d3185cb4c4f81928a094c7c05583a08a5572b85c94d09d224fc25180f332d604ac12996c12a2247f471391e92e16510493d91d51c92560a7e6cd63129a359c7e6947923164bcc8348fe0a21f252c1af910e9f7f43dc9b4555d979a2f5c4a192ed2aba) (q (ReplayFast.packedGroup 6 0x2f5c88b92ed2c3e43cc4a491d3129a3e5c4a588610b7e5a24a818d93033635cc4a091ed16f25c540a093b72eda10c48f495df21a201e4b4098cf193e5dfabb6d3b7028225046b18cdf15ba4bdc5dc93212a26514cc2d92fd17822f5c88b92ed2c3e43cc4a6894923a63e5c4a596892a06364c0cd8d7323da2de494395252bbe434403c9681319e327cbbf5955aa5643e4b0b824d04ae12dc25897bb30be4224caa4f1f991262cc7e692e516c6128c78f58c78256094ca954ec195ba4bdc5dc93212a26514c4a4894d12963eec8c697a117f6616c97e8cf51ae625048f68cdf1ac62f045bc8d1f05da3b046c9893d2a06327ca8b90f315e238b4b0a975f31a24c64aea90db16c639c464a9817318e4d342178f9724e20da4af38bcd017e02f47e293272eda569464492871ca9436e4a0877b0c9a244417684a3310604ac129936d1e6e63bc83595df0aaa5ebc83293fc9d83347c97b8bb92642544ca298949129a252c7dd918d2f422fecc2d92fd19ea25048f68cdf17822de44a18bcf222e38b47cb8bd725da61b4b0f8c9521e6529cc2a93191b2661949cc4f1fb10604ac78f8f80af43250433592b7228e1d5c4a189110c9a1b9c3b895ef1dca0bb420c97a107c64edc79b943730263dcc8f2888711123fdc9ab8f47128e5b342a58ec121b63d0a8c6c9491f76252c7d7893c9f7725344a4893f1f76253449f84a301e6252c4a4918d21964564095825323fa250449e936d02561934488979305da3cdca4c8895113a1e9c75f89410fce4db4c1b825320ca389c05e92b0a2b3432c8c6893d129a25244a089450dce456449692c6a2b325048c6864d1222432c49e894522b21b9cb5682130ef6167c2de921531ae364c56e8bb92a262f0449f950315e22de45b2980b17f23e744a597931ae625342518d631292347c1769181210e56f4bd3875d12525de40d09732aef3337c56e92f72642544c97e945330b6545c8798c9f2ebe252c3f391cf16f225043a8977926d233a4c0b94691ce22e345c7943f0d8a401447d929a9f77109c25982ed2a353afe49e859f122225043bd96651e0a3d0c8af978d1d7e5a4ac1bc64d12221b9c8ac8fbd2d5a084cc1b50cb929225344a5893f09464634865812b26da3a74079825323fa3eec49e85bf233a2444373892d05da4534217848ca33b25048ce88610c9a24443bd93f305da58da7ddc94926da04ac4a0864d122224f4bc9877b05da3cdc7dd82ed128219343739147256e4df482498c52a3a1cec8464fbb9f76094c095819b20ca50ec71380bd03f207ec0fe96252ea53eeec0a93fd2f5e389c05e92b0ac6f24fc25180f323fa3adcb1b89411e6e123ca4c889d302a63ac7dd93fd1e8e11448ee90091e0a17e4b77519d84a604ac079819b20ca467471381e703ba38f4958581592821b0cc0a50cb928224f48c6877b129a24fc251894b1292251437385bd219624b41769695292a4ed2865c93d128a16f48c686e712821dec49f894d12920bb4865842f31fa3e5c8cc95392d2a237c84550cb9a3e337c56e92f717724c84a89945317f2616c97e8941178224fc49e950315e22de45b2980b1f3a587c879918d1b2633d44a590cb12920bb468f8cdf15ba4bdc5dc93212a26514c5fc985b25fa25045e0893f127a540c5788b7916ca602c7ce961f21e646346c989450b7a33d4326891112965e4c6b9894d0946358cbee92d331be2534218894512960bb437389410ef6128c9da89231252106468f8d930b7a33d40798cdf1ac6653409791df273e421cbd3913d07c638f43a88c9f03aa0774baf84e50892082c0f881e72632360c95e8f5d2711637e79b848f23e6526444a889d096e3e4c64f98df2ebe6344b0b826104ce4c64b17985f10e250b49c795fd21124e22beec41905da364c37389410c9a24443bd894d233254e4a8d8f7320925e9caa1900d207e4374a4c831b31bd432e5e691c921963254a5398552632605c9cc4f5d9eba50b28c6c94d127e128c8c6894504a603cc09591fd128641947138949017a4ac28c6c943129a25248a3918d125a24f4bee8949128625344a08bf9258e3e5c4a5893d231a5f746c9892d15e21bc437799512b8d4b1eb5f9539258d5f768c6892d1296337c5dc8add2a262f0497b932128a660bc98193051286445c5788b65127a540ca7c8bcf2392625cb0f90f31ae62de46b1894d1292250467a914717f247bc64a94a71b265f742178c9f2636605c674934d19fa3ecc998961928aa5322beec93f129a2524c418d931286445c5788add17722d9449e950329f22f3c8e498972a262f0497b932128a660bc4a0914717f247bc64a94a7231a16fc4a5892d05da1dd466f9303260a587c87984a31ac654e424690872b7a04bc80486f10dde4c6cc0b934d2fba252c49687ed193e540c66f894917722de44a08add1f6661ac998967f27222e345c7900d10f6220436297c5253546364a1894d127e25248c68949128625348a3893d16ca2bc4a818943222e2b745dc94f9179e4724c4b8d1f129a56b42178d931f6a252c8e78cdf17f23c9c4a1911715e22b745dc8b65127a540ca7c8bcf2392625ca898bc125ee4c84a29982f19be25045fc91ef192a61544a58871129a10bc2de877531ae473c98193052c3e43cc6b98d632b7e24a49f79369302e33a28c6c9450256094c83280bd017e4ac27daccdf1772) (ReplayFast.packedGroup 6 0x4214be695432d464374b268f11270955b64a0877b3102252c438956d13da16ec4a588712f2625043bd906f0fce6204844928f2482562cc4887292c2e1e6c8418f4327aa5ee40cd8f20aadb5a248444f1bb29a503c79b8f1b2ad9585668f8cdf15ba4bdc5dc93212a264bf449e8fbb28a6616ca8b90f312963c7c8e78c9f178225048f68b7930165854baf95031ae6358c9b48ce9302e2bc4738557392920bb449e894b21de5e4c4a08f1f0c9a243c4a689472ae6640cb7f8eb3212222743d38f971d7d55ce4a0893d21de1dec7dd8f1f12920bb44a59793129a251c250918d3102337c56e92f717724c84a8994532606322c9838c9f23a64c34879906f2a06473c6b991ed1ac62f045bc8d932ae62184af785bf2d122fec86d908930b62d8cc058f092c2a4c5ca348ce9315e4c7c87298d5266e428cc35557392963eec49e90ef128225244a6906f2f42364c66f8add25ee2ee4990951328a64c0c6459307127a3eec64f8949128e474c98690f3128241bca81894b1e3e473c8f6894d17822de45fd90db30b62d8cc058f092c2a4c5ca348ce9315e428cab950efa1de250c7cb894ca1df337c5dc8add2a262f0497b932128a660bc98193051286445c5e78bd7129243bcb5e92ed2c3e43cc4a08fbb127a41bcb0d950312963c7c8e78d7323da358c4a68b7905da02fc05e8e2d15e247a4c368c9530aa4c5cbac8d9327e62d8cc328ce9315e46bc98f90e526d2635468f933725ca3224caa95e8aeb325344a08fbb127a41bc87780bf017a47a44a482ed2d7a3c7cbac894b239e250c88b8bb92a262f045e78bd725da4bdc9909453305e337c4a091ed16f238b4c368c9530aa322cc328ce9315e25348f49303260a587c87989491a3e364c9f9964f16c64592941cbb916f238b4c3651af90e25a242a58d831b0a422445586b30c321554bdd98d7235e4a0c3b087811f1d5d661ef83d92eb14596a889336a1df25348778f97128543be66f8bb92a262f0497b932128a660bc98193051286445c5e78bd7129225344a58fbb1e3e24f4877980917f64bb4b0f90f3128241bc0cd8871239e35cc8f68d6316f238b4c368c9530aa4c5c6c9916510fe16fcb44986519d262bc98f951f19be25244a6894b1f7624f4c048bfb128247b45dc8b79128638b4c36911715ba544c5e08bcf17ae4bb464a906f03363e045b1950315e261946749337193e4cc2a8fd8d52a3d45966c98943222e2ee4a898bc1179e2f5c4a4894d12963eec78f893d30122fec97692f72642514cc178cdf128247b45bc8e2d30da3254c2a82ed26064c14b0f90f320de066c7c08b63239e35cc6b18d1f30ca33a4c5793692c9e360c6c29165266e106483e847f2a220f8c8268c88b0132504bd0906ea09b0ff41f993b724864132877ccdf25ee2ee4990951328a64c0c5e0982f260a322ca9b90f31292251c8e98bcf17ae25047dd893d20de250c0cd91171e3e252c8e78d7323da358c5bc90ef10c221fc2df96891c5a4724c4b909719264c5c6c9980917f63e04c368b63231e5444c278ceb266e62bcc6a931f2a3f4394844951f32de5eeac04c94120de252cbd0894ca1df337c97b8bb92642544ca299303178260bc9828c8b2a6e43cc4a4894723a62f3c5eb89411f7624f483789430336445c4a58f1f239e47b45bc8d1f1c5a4724c4b90971926364c877894120de252cbd0894ca1df2fec7c0986d16c6463ca88984f19d643bcc57964ea0db171480655a595ba5692784cbfb2ebe38b4b0a52d9ac0e65528c6d40f27723b063d39090b08361acc20590385ba640a817c9470a9619b48174f1f9e3e24444a58ec110c225244a68fbb231a5e844a082ed127a5e4c86d85bf2d124b642179903128e5c348068f09329a19a483696f4a5b333d466f8add25ee2ee49909513129225344a58fbb231a5e845fd92fd28a6616c78f893d2a2e43cc64f8bc1128247b45bc90db16c6602cb0a975f2632634476088610b7e5a24a818d931ae64b6467a8cdf15ba4bdc5dc93212a2625244a6894b1f764634bd08bfb25fa514cc2d8f1f127a545c8798c9f178225048f68b7921b62d8cc0596152ebe4c64c688ec110c216fcb44877b2a0610641768d930c9a24442508af11ce23254c0b980913f24ee4b4b91dd2a86155481f83352ed960264a0877b1ae6337c4a58d6331024224bb691c5066a3c5c8f2948f236a602296ccc891926329c57892d91ce260647918fcd2d0e5db2784c9470a9625043bd864d10c26204c0992492dea3c247a3971f1e4a48dac81c42f12821dec326891109425bfca999693201a604a754c941128e5c342a5877b0c9a2184b7a8ea91e12640c42b91da9e47425c6b98eab2e263c8c7e6576d9ae6337c4a58d63129a45d4c1591c599ea33a49a691c4b2ab2534b8a93b72a4a47a49434f1f92963b044a4894d1f764634bd08f1eb1cb253421797150282639278fc94b10c224f42df96892a06364c66f8add25ee2ee4990951328a62fecc2d92fd17822f3c5eb8943222e4bb4b0f90f3033635cc4a091ed129a25245bc8e2d1f2e61b464a985515e23c7c67a8cdf25ee2ee4990951328a62fecc2d92fd17822f5c88b92ed2c3e43cc64a98552632529c4a68f9712920bb44a588610b7e5a246c9819b1ae6358cc638b6330ca33a49a68cfd263e65546b18cdf15ba4bdc5dc93212a26514cc2d92fd1782))) (q (ReplayFast.packedGroup 6 0x322464a98ab294e5d9492690892d0257f41108f8aa52b634c8724f9d929a25247dd894529aa24f44a0906f127e0bb4c62843332d603cc2748f9d2c2e495c9cf8f4132d2389c7c34f9d95ba25045dc951317822de449e906f16ca602c49f8bf92a0625247dd82ed129a2514a6a98c508662bc47ce8d730eea4a54c6b890f1a3e4b4c98884a325ee4c84a29985b25fa358c843867b0cee19e49dc8d93091e41d4b1e8c892a6e418449489231412324ca5397651fd2166ca3992c32112338484b8fbf19d262cc8f798a91f9e3f527f4c90f0eea4e9483387a70c861a7c7f4978d27f63d6c8cf5061a5ee2ee4990951317f24bf4a29985b128225247dd8945127a41bc49f94d505da63146b995030eea25342199295210e58f464495370cee19e483a8d9309464ee44878d1f222e2de45b2980b1ac62f04830920120fe2f3c3788bd720ce560c321869f0d26324c5c794a72eca61b4c59935b2f1a54447598ceb1f1a3efa8cfc61b1c554a5668f893f1f764a544a482ed32d62534079894529aa13a456e963d06a258c47c3919f15e25e8c97b8bb92642544c5fc92fd28a6616c644953712822f045bc8b65301624fc7ce8c93294e5d944a684a301e625142748d630cf6364c8f9848f096e5a3cc1e959d1c4e47f4130895921f613c4926958528b262cabd1d087288e495c9cf959d1c4e65a2c62d96b129a03cc4a089450eea13a4a9c9199210e585c9f8939f1e96495c4a198c52c675a4c8065735ac2e128c07990090dce5cd4b1989432e8a412a988c2ed129a128c079894509d2251c98897a30556469c1fb91e924be0d7c0408e831c9e57c4c37983d28f63fca861c945125a1b9c3b89555268a481c33b9040afcb5f947c64fbb929a3eecb8d894d1f76430c84f8941127a250c3bd8949129e10bc4a285bd220e253cb5282f32679441e49f87572996441a861c94d1f765c6c49e894d1f76253c217894912822514a9c85bd0eea430c3ab992d2b5d430e49e8945128225347dd894f218659ec32689192b0256bab3dc94d2ece250a861c93f129a128c4a48fbb129e10bc88a812f1b262de45b2980b2e62337c97b8bb92642544c5fc92fd28a6616c8618c892a6e43cc4a0893d128a1dd42de95391296358c67a967b2b5e5d9c99e90092cb664b4ba58943179a46646499097314e1d74735864d286e489c9fe8ee5193e62fc7cf8ca7285a2bc4bcb931f2305560680481a12b01460e67491832fcd430e4a0893d128a1dd42de8949129a3eec4a7842f2a72430c3ab992d2b5d430e4a482dd129a3eec4a7842f127e5fb4af4812f202959ee49f8945129e2534b3d965b2b5d42ee85d90c3112d64764a6842f127e3f0cb988e8b094603cc26c81a90256094cc8e52aba73e4fc2b3dc941129a253c21782ed23322fe4a9c9767128659eca1b8d9325553eee4a5894d129225047dd90ef1e3e136449e906f03525334b5a900b127a5ad47dd894921de3c7c4a0906f0352253426c842709665214aba98e506e2390a805c9432f2641bc21384b320160dc41b795251c8644547a694a32de95ad64a08fbb1292253487796b51e3d53364a0906f0352253426c94cd0282050c71b56b5a4e25ad47cb8945128619ac3ab8771238d3c7e78f894d21de109c4a484b312823eec4a582ed25ce623c4a38871327e24f4bc98f9b0fda16fc81796891d513e6e4a08f1f127a1dec7dd906f12920bb487784b3129a109cc478947327e152c4a588710832534ca1892bb276e3e6c94083e32d12577cb9c9073322d623e4a4894d268643ba78fc93d128625344a489411f76451c8375337884e4cdca6650efa1de250449e8f1f129a623c4748f9727a9623e4a482ed12823eec49e906f21de4db45b18d931112221c969894b129a623cbc9900d281e5a4c8da888b249212546c284a12dea5e845fd9614b11f4bdc5dc93212a26514c98189411f7647b45bc893d20de2524877936d16c6602c5e0988f321e4c14443888922be364c78f894b239e35cc66f8d63129a250c5e791172b82625cb0f90f3262e21c4b449283128241bcbd08bfaa5074a0cb278c952e1a529cc2a900d0b02555c8a893f711ba4224bc5981726361f0467490e5191262bc8b298d4ac9f3eec49e90ef128241bc4a482ed25a62534b278c8926ae4cde0a082ed08324edc1f192872bbd4c5e66f8bb925ee4c84a89945312823eec8f68b79127a41bc4a490ef26da2d8cc058bc1311e643c98193051286445c5e795c1312e587c87988871112457c78f894b239e35cc4a68c8b212e324c98b933710c25a24caa986d2f422feacaacd6330ca33a4c57931f05da251c9ab8d931ac62534caa92d900f25a04c20533792823eec49e906f1292322c4a5894d2c9e5e845fd564f9a3e250c88b89411f7647b45dc951317822de449e906f129243bc9b68b633016623c5e795c1312e324c97b932128a6643c66f909726064c14b0f90f31b26252c78f91cf2506619467498af2c9e544499b50ef927a252c8779793128219347dd8f1f121e25344a482ed2ae63c6cc04894120de06a43bd988105da19344a587e708323e5cb8393d5075e2344b5186af200960264a0894d12963eec78f890f21de193449e979312920bb4ab98f1b0ef621c4c048bfb1b2641bc86d8b632ada58542df968930265c34c4084190b7e21fc4a0877b0b3e193448790c51f0a) (q (ReplayFast.packedGroup 6 0x42f4a818d732386358c6c9995923b22fe48378b7b19ea252c87b8add25ee2ee49888c891fb24c845b1927728a6616ca8b8ce121e64c544a48c9f2e3a2bc4a7c9835285a4c7c49f8fe321ca445cc6a92ed19fa324c6748ca730c93f8e67a894b21ee2b7497b8bb9262232247ec932116c649dca29985b2a2e338487993151292327cb8e8af129f260d4a16931f264624fc4a18bcd1fc66064ad28ce9266a634c67e92ef28ad5e164a28949238665644a654659292470c4a694652e363ca44a2932b129551964a491c3129a5194995894923862534cac8944a8cb252c67094652f0a24f42de8947217a3224a818d73193e25248e18d63129a2b7497b8bb926224c846c999592d8a4dfc5fc8123329a1b9c37786f11fb224fc5b1994b26f62f3c761875724ee1ddcc2d8bc115e23f4ca8b971d17ae5f0c8799835303233a49c88d1f1f7e360c6c2989b283e43fa9c8c87f0fee4e42bc2c94923862534cac8944a6ff4dfcb625865b09e619471095492f0a62a2a32c93d217a25248e191d9129956966448947193e2524ad296191c3e5194b57980f2ee249f2ad2caf1193e6004ad251d9b2b24764b628f97128a24fcca68e85128542f64a491c3129a42f44a78e63129a470c4a4893d217a253c9b489450b7a24fc3ab95af128a06844a18773325a12e4c92842f28614da64a690bd2e35606664f980528ce606285ed0bd26d13c6625c81391e3142f66448947127a25248e1894d0b7a24b49358d1f1b264cac49f8b6332b25b14bd4894b0a961d5c85e8bf920de653487b96270c3e2decca5877315e2250c5e78f97313a48129b4c94923862534cac8944ad0333f4aa3981ca40b327c56e92f717724c8493b945330b65c7449e950329f23f8cc028c93194e6064902894926223f64a8b94e51ae6358c4a696812d364da4c549342a7bf12e421793dea3b3048cc7e526b85da5072731c12331f95d562179754b24f0b74c9350c98fce580a9b5c6190d664daa845c9430dce25044a1877121154c469909302af3b2224bce541fa83e43aa9a1d5a519d53eee75286eb2119470e4a6894923863eec9a189469f7725247dd93112386253486484b305da584495d95df1f0d43268e19311129a25247dd90c91cc6109cb08926b29a5480e7c49202a19343244a64e6392923eec98891c31cc6250449e970d10ce2534213961129a654947a5900d23b1398e4a68427096613a449f8e632d8265ac82a81a523f54ff6c0a93fcae17549478cd1fb21f163164a089430ef61934835855527f93b067608f42a0db172483651c3a6223eec4a691c326223eec4a698c51e324b4c21884332e1624f44a089430ef62524aef8f872bde193448882ed06a25c24c888947269e152c8ec8f371f9e2274835855527fa402477a961721a6440478251c3929e06a479451d992825c342a589490832250c3bd85bf216a193448882ed2a525494c4091d921ea470c83886eb2106410477c94bf1dd61abc782957f2d453bae89f8f471dd617c2b85c94d1e3210c498884332bbe4b4c4a098c512861934488894905da24fc09582532f5e3cdc74e905127fa605449e4f1992923eec98882ed318a3c64b858941127a42d44a696092aba02f490d95df2a4a458c7a680eb1e6e3d0ca9f90991e2a3a5c8b9555d9282250c3bd90b50c9a24444a482ed2da2251cb86900d2aba250485a89492da2251cb86900d0a960bb41a89911269e1064b0489430ef6193448884e92a52050ca929881288202048ec90f523861bac8418ef9208252fca2d8f931e2a5a8c91986af0d02434aa2dc9430ef6193483890b5201a244484c957d24923c14a2d91a0aabb3cdc74b906b213215549fe90831e2a45cac73c8590b92639ab85c94d27e624fa78cd8c512924c447dd894d1e32553cb858f869e3325247dd963d128d553e4a082ed1f0e02f405f8943127a1dec85a854b0c9a5824b1e84192a9e5674a928f4d1e6e41ac2ab90991e863c6478a8e9724656316988894d228e2522988cfbb129a4c44864894112924c44c62893f20de24f2c62d2e712994c467dd8949128a53544a689412622253c21798c5127e1d5caae93112ece2532aaec943299639dac62c94d32d6253c21798fd310604bcb315311929a4c442178fbb12922514a6a894105da24f483798c5127d4c467dd8941127a41bc49f89450eea35cc97b8bb92642544ca298bf930b64bf44a494d51ac625341769311318a4b4caae89491f762514a6a893d128241bc49f82ed318a4b4c988894d1f3a24b486187f72f3a5afc43f86f12721430e4a28f9d125a25344a48fbb29aa24f44a0906f127e0bb4c62843332d6128c079877509d20d44b1890c32c2e5cd492b996126ee4ec47a097451e8a65a49258e271cd264441c0925ea187252456e92f717724c84a898bf925fa514cc2d8941127a3eec837893f262225147ce951717822de45b2980b29aa0bb4c6292d321862f3c5eb9583193e6344a7290f719ea4c54b1888672cfe24b488b894d0eea540c6b98d63210e51ecafe867720121bc48478d9320823be4a5f980d30da3254c0b934d263e544467a8d7317f2358c4a691d3275e2bc48ba977f252954466448af12a2233acc698cfd1f8a43949938f8d2fca4e3caa38ce121e23ae48f0555d92862f348bf955d0dce430c2cf85932c3e54146c98d1f239258f420c954f28f2) (ReplayFast.packedGroup 6 0x6036945893f128e252c994893ca7ef251c49f894b265224f28c5c94d128a462c176978509664aea8c5d28b127e251c4a5932912794a2e4a689452516620cbc2538999ea4c546448c93294e35cca818d631a3e251c56e9097285a4e248c58d831b0a33f424188af115a33a49fb980d31661d8c873528b9fe22534967928b32822fec64492f72a1a544caec93031fb24afcba0985b2a6e2de4578893d1a3e337c87994ab179e2f5c9e78d931912324ca5398a7128e252c9948b6519be35cca818d6315ba64349cc8d831b0a4f0cc5954ab929e251436a89111c616506a678944b21b3224c538c93294e49349c498b32a0633d4644894715ba252c66f9329212e2d94a16990d23114a2e4a689451fe2253c4a186d5122238c6c4193f305da5e14218894b2bbe240ca8e95b0aa1b2534cac8944ad33347c4a590691f7e42247a88619296a5a64a4e8f6b2a194b3e4a0894d128a65644a4595d92960d448f48941027209e425c97a92b3a6574a5280fd259e5d3c7b58e3108be118494553f7a0d233d468f93f721ee0d44ca08f510a8e1864a5a90190be65274a5553f79296337c2c5887127ee44b2b08d6112bbe0d4420c82c3288a6294a08574d9cd60ec294cd299201d3ace75986d52e993fc67f89775129a5cf4496842f25fd5cf64a6973d23865dd47f88947246a5e7ca7d937d27fe5b5446f967312920bb48cc97b32e615b568e197752e7a253491a94fb26fa65249ff537da1be0da4c4f8f9726f953ee217894ca46b2534b9e91c3128e250491a94fb12915fee9f197faa9f75b14a6882ed0972653449f993f0c7a53ea91ac42f12995226367871b0c8a5222b9ec9492eea3fc4b9e89472386253491a87552daa5ed4ad090fcadab0bb47f8973d2eea24b48e1894d085e1d544a196d51d022504a9c8771238e106487656d5929a10bcbba894b2daa47c44a050fd929643f42c588711d993a06740893f329624f2b9ec94d2e7a2534794920d2daa2522906d775129a3ca44a5842f128247c44a456d592865dd43b88947238625344a586cf085e1d54a9c96d527c64834b80893eadab5e94bba5235a1be56bc4968f9726fb25043aa89430ee2252421797a52a724df48434ffdae0254e4c5e578f927a3ac43ba978ea1cf2d948c453c3890222b49e15775929a3e5cbba58a5ac0e02641bf98a4aeeb470cbba90e71ece24f2bbad1c31fe2439c4718943127a5dd44a38ffd127e4ca44a59235129a2524adb89431fe2439c46f89452386251cb6a93df0f7e1ef4bea8940a46b3ff449f893d246a251c8e193291296152c3b1960b2f522522b05ceaf21ce251486996d5129148d67f88947127a470c7fe893f2652252c4a69235085e439c46a88df11ca2514b0589472f522522b05c947294a16147a396cd12926564176960b31893ff64a68945025663f44a450698b0a41a2873d5af1299522e4a185970e3a4a9a87ec94b10e243f27b3c9430daa24447b3948aa05b2464326877120593fc64a491c3128e3fc48738ffd21ce470ca50894d0db61d54b8098fd329a5e949484ffd927e5ed49f154a1a94225342178ffca1cf251c8e18ff121ce24fc994893ca1cf2514b80894ca943251c7f891c32942439cc5b961b12861b54481950f2b7a390479855bd92861b5486f89410ee22534b8095bd31f9586e4a3893f27c6586cca19270a1cf251c7f891c321ce24fc9f194a112864abc9ee55bdb29a56f2957d06d255d4f764a393e32c3649c2873c9452e022532b6ad6d5128d5286ad7894cb117437c4a0574d8c9a1decba655d797ae4f3aab2d6cd2ac93fc64a58ff12b422532a0ac4b1093212527f8cff112793b8e4a185850e3a3b8a7ccc947127e152c3b189432b4650c4c9f8f9931fe5ec477c8f2b282a575c7a34ff19286470c7f886d505da252c4a3988b29421decbd4864d21ce5b542df98bb27ba24fc3b1854b2b2e5c347b0894d20f6417430d861d32b210bca5188b124923cf4a9994072c7552868e189433116250409c96c512994f76b80894cadab106417696d527ba528449f894d246a553aa50d3f312993fc64a58f29129941ee2bf907aa103420478b566392861b9c9ea56d588861114aef99209fa72b747e95869a27e22a4c34512d9e2e429e98a99419ac64224b459940b0d361a489f584381d6069493c5445ac221064a2295df21d95e16b0495df1f0d5d6e217975aa387470cbc29843214e2532c21d843128a44b48e18949325e24fac21d1c3129265644a6512da25a470cbc2894900ba610ac90c2ed21d944b64a691c312925e144a5912d3242253a896c94d2f0a470c853894d23862524bc2894b225a24f449f994b28d6250a896d1c3129a5e14853893d127e2534bc2912d1292470c213994b2daa250ab32d66512856486c9084292a1610a4b318ff129415e168e1978512925becb94894f129224f48e1894d127e6454cac8faeb22b2524bc291c3129a252c15583f7221e5824c8a93a2ae5716fcb95895ab2975b14cac994d128a1dccca557f3925a5fcc9d15729af0a470cb94894ca1c7082c8715785af0a402485e893d1292470c4a68f190b7a4dfa78cd7851292470c4a68945034a069c78c5785af0a470ca328948a3731b9c8dc5465929a048cb625785af0a25248e1893f325e2534ad79785127e1d5c49e85bd128e51944a497a92bfa152cb139089129a))))) (q (q (q (ReplayFast.packedGroup 6 0x40b438c942f0f4a38ac45b90aeb0b316f43b995d130b147de2de894f0db61dcc9c596c4a8d72f3c4a182ed1fe2253c8c591c30db6358c4a68d1f1912251c56e92f7127a2bc4a8185bd1d6251ac43893e3316e47dca5a893f16ca187c84492771fca57647648bd726064c1cbfd982f1b2654dc99592e916f235ccc23914717f24f3c64994a729ca4934c86902131655fee2de97faa8d7462c49e85bd15e22f3c4a182ed1fe2470c4a68c8912963384a358d93277650745bc9513257e41e4a908bd7305e4c1ca9b90f325d258c44a682ed231624f48e18ff1129e51ac2de87550db61dd49dd92e90946251c855890f2c3a57444a5561db16a587494992e32a724ee4b4b906712461fec3d386430d3e56c4abe978f27f623f4a595631a28e43dcb188bf9279e4e22c23c94f21564034b6354b3914252ca974c4b3084e546a9ddd18b127a470c3aa8ff1129e1b6ca3587751296253449f93bb1f0d51ae4a6894124d651ac6b98ce119122dec83c8af115ba24f4a8189411fb6548498391c325d2611ca9b90f30972462c4a589471d6216f45e7894305da3fc44a786db0eaa358c4a68d1f127e2d8c6c9995917f25874abd8c93212e5b14ca28135027a5d1c7d090ff08323efcb918ce90c3e62cc8c4989d2d3551ae8e1918b129624f42de89431fe2253c36d894d1282040c21384b905da1064a3598b900ba443471d926524aa3e0c9c555b39fca56ccac8984ca277620cace518ba316470a808c619202244ea9b1c4b305da4d8c95d9782a7ef0b0c719578388325e0a8c5c9491fe2253c8c593f7128e219c4a689452b4662ec7c0893f0ec6152c83d9391124e3d844a78947127e1d8c43390eb0a9641ec8118ef931c13d8649e88670ec6152c83d8f612e1a4034acd5391929e24fc811939112796386213893f0a966384a9496cd28fd3e064a2894d27e610c4c4195df1f01566e487959b2eee583c3d398692af962ee8c585bf1279568e4a6894532b22502a45c93f2046250c32689470a961d8c48a86d52916568c3fb82ed31763e6449f8943122a1b54a4592d3139656c48c686f90e025414b46929c9f333e648da8ec10cda5004a418f470f4a225c7998f2f2e053b068068ec0b177109c2598f99928e219c1768f98af57162cbd553f792923fc44a7918b27ee24fc4a388670ec6152c83d8f61127a16fcc5d90692b361874a978a15124e529479d970d110e1ef4a5f905d227e51fcc3488b10c8618f4b59972aa94b462c4a393f7127e24f44a68867294a3dacb038fd2aa5f462c9fb893f128e24f42df959b0ec641a4c5d8ff1129e219c2a5907b1ec254bc79d970d110e1ffc82e96e311624442a97c94723164fdc433893f129a3f4c49e94a51ed6581e4a09329129658244a296072a5e02fccae502196f224f4a818af115ba4624c4e9850aeef219c3b1854b20f63cea9fbc94d128a04ac251988331de577c7c04fd392923fc44a7918b1fa64fdc49f894d128e250cbbb90f72042249c6c98bfb19122f3497b91d11fbe3f64c7a95d91c5e616ca9b8d631ec247b45b18cf5128a2164cac943127c6566c5bc8d7319c24ad4c0590f330764c54ad98c93294e4714c0098aaaeef219c49f87630a9641ec36a894b295e162c481879d0f365ddca93940f2faa3beca41916ea04325244a38ff12316250c7e993f72042253c433893f0ec6152c83d86d5129a24448118ee32bf633849a085c90cda327ca4194012d16422487b8cf517f632245e692f7128647447ef8fd931ea5764717985b2a6e43cc98a8d93128e358c49f91ed16c62514cac943116f235ccc05983b2b66324ca538ca7309e47129a0d341129d50c6259842710ce24fc3b1854b20f60bb4a949431092a64fc35798ff1df25b34869893ca043219c49f87630a9641ec4a786d5129652bc2c5890320421e743cd97772a4e503c84d8efb22df45bc8b353f792923fc44a6918b1fa624f4a4cc945129e250c488864d128e16fcc5d877b2866533c09582ed26da3cdca4c4fd392922534cadc94132b22512945c94f0fda240c9b69228a31725244a2894d32b22de45fd8c8915ba4bdc8c5928b31ea57649818fd9127e47b45b1995b1fa6616ca9b93f7128e358c3b18d93259e4b4c7f8894f127a2bc4a81961121564ca4c268d73201a252c6708c930b7619b4879909720d2520c64f968b194e5e14c2781412e9e33a4b4c595ba3164fdcc46893caa530bb4a6984b32a52656a9fbc94917f6322456e92f723164a2cc7a95d926063f644a2893f23da2d8c7e9985b2a6e33d43b189471b264b3c9698d1f129a3fc44a799592f524fdc20c8b79110e222449e8af1324243dcbc2915f2a064ca4c2680bf017a050483494b519c2324cb0094d321e6529c31e8d73214d4a2e4a2894d259e4b4c9f98948a31725244a0894d32b22512aebcbcf15ba2bc47f295d6b01b3f945eb4fd3a5ee5764ba08fd330754b3e9678948ab23586470f9590a59f24f4967980d128a25348c5928b1fe2253c4a39611121e24fc994894b05da1d8c20c83512f523e1cbc29281296a02fc05e8141086641a4b008f37206a18f493c973f1e8d584649f8945128e4ca44a582ed09664aecb08580d929a2514c4193f30862577c7c0518ba5164b3c7f8894f12861b549ea893ca51725344a29147251624fc4a689451fe2253c4a3918b301a6564bc284332a9d) (ReplayFast.packedGroup 6 0x54ec17283691292106494092710eea253494395af085e4054a9c80f3201204bc71397a723f943a6a9d89452e362532a9dd41d129258f44a5953b21d23bf44a0925b20de24f292dd25b085e253292dd41d05ca252492d953b127e5a94b1e894b1dfa237cb48919921163e5c4a6553b929249c4a0e953b2c7a252c4a280bd017e496c47196512386507417294b1267e39544a652fba9b24bea9e2cf7925f55366a6c93c4a4b7507492d9871129258f477e894ab0e361c4217894cb0e3250492d91c30eaa0da4a0e9871279a3facaf0874aa4b750744a282e5129a25249389287017a02fc72a5045a166411492d9804a5133884aa392889d8b3b1476792a09d9b2f3c4a191171fbd54ee1b4912eae272f3c4a18add2e2654ec766918910e25a9a9f0c5c927c1624ec49976aa50f10dc1b79286ad0716fcb41505f929621842c587ef250a3fd43b1858b0da6417c31e871b0e09417e43085c520be505abc3cff52f0d3ace64f9466a2db45b44ef91e4a25f0b6c89751b9b29a04e48dc590fa166643a755ceab1d6540462a290109d5f3abc75a9930aec30dac0d39760a373251449691b89f77253c7508fbaaf13385c0929788a9b34bdca6c95129cfb5b74c668e7ca5eb363497a59359b1a64d28c9cd8d2325534e6c592f4ae83362cc9a53199ad235dac25cd9330954bc66c992f0a61f4c3c98c50f3a1e64c627f2cfe52e8160eec1d9740af974b4c2464fc99f922512badd75b129d4326864894e9e3b243c78e57c5af8a253ab36d66d127960a6c148944afa75f4c4a34ecf9d9e5f2a7e4c5bd283a1dd4c518f690cf63f2449f4fa98daa1c6c7d4562b85b60b0c20c962b20f940462aa9010a7c314fc9f04fdb9fb6544a95dc4b305ba4aec20c94d31f4e050c9db9853060a0fb27e4c4a929e950764a48947283a470c7e4893f265224f27e4cfc91fe22534c7e91c325165c04bd281a112855e960918941329a1d54bd298bc9f9350747e491c3128e4a2cc5b8ff12012611c49e4fc9a5165e949458fc9129a50748e190df1fe240243aa894712824f8c2c5975d094624f47b4994d22ad3f26a0e91c325163fc411d8fc9251650748e1894d2e0264649f94fc99f92253c481894d27e6451c17692d312865474821528b9fe225140cd89451fe206a4a0e91c31fe240244a28943129e24449458e3112995076a0e893f2386656c4a287551fe24024a6a91f7202624f28fbd1f7129625342178ff11282542c96896c503725672b62d1c31282656c4a28ff1201253544a696c52716250c3b9893ca83b470ccad89450eaa47dc4a58ff129aa50744a6842f31fa3ff409789432c124dbaa0ec2ed128250744a6595ba3ee06a47f8588b928a6304c4550f799ea43dca1651f7a3ee656c4a78e3f05da25347c3995b23ee2514a6a84a325d2253c487894523861d54b74892312523fc48048947127a62d4b5587752d2e4ee43fd87a71eca2254cab88fd0c861a7cbc794b327f538fe49f906f127947de4a5894d23ee2504b62813d1fe2582489e51f7b2b625044a2894d2386250c8fb893cb2b73e1ccad894d12963fc471f8e5703625e1272bc93d311a470a71fc94132b225327c3c93d1fe2656c4a58f871c7e395c4a291c321be25044a6894f201241bcc5a893f0cf6128c89d8e2722ad395e4a5995b129a253c7f889472f0a383c72b8e5303624d8ccac93f32a9e24facadc94d129e470c7f8900932b66264496990523863fc480492d7129e24b43fb82ed128e08e4a45953932124fcc246893f2c421c048295905b18264144a0994d2d8962664a28ff103366262a45d959128162664a2894f32b61fdc4a38867129a470c7f8900912866264a458943128a2534cad89473132253c48a87f710ce0bb47f890090256533c25193f321f23fdcad891b531ce42444109024a91724fc2a5876331ce522c2f550259286193448a91c31fe2402481292a70df21bdcc3d5899b2b22502cadc94d129e470ccad85cb125a1d5486f89413182451c4a195ef313224fc33b867920825552cadcff1128a066ccad894b129a64fc4a29609128e219c176894f23863fc483d91c3293224f283dc93f0a961d8c811907b1df2416c9e89440a0b7416c969888720da3fdc74b940f2ac9416e4a2894d32b224fc4a1894f12220bb47f890091e6e631449e595b928a2534cac8940b27f25144a3886705da470c25994cf084e24fc2a5993f0ec641eccad905b0c7a18ec77c8f2b21a624f27f8cff12316470c9ed946b2dd6253c496894d0b961d54c4c95ef127e19e433b90412aaa2522b75d18b28d6172c7f8894f125a470c36d93db2dd625344a191471291555625182ed2d2e55529edd3db12913a967528e9f323d4f6e4a0918b28d6172c7f8894f125a0bb48e186db21be4b5c9ed546b929251ac7f8894f2316470c36d894d128e24f48fb89412442240cc5b9793265224fc488900d1eca38c43f992e2a443322456e92f71fe2462c4a691c328d624f48fb95132bb24c0c578950324425d04983894f1282364c5bc85bd0eaa1b6c4a38eb105da358c68f894b19c2574425192e7310635cc488864d30b224a449198d719ea1064bc297a921ee2fe4c5e8e77296a616c9dc969716ca4224a9b889521e63e4c98a95b324c5574649e85bd0eaa1b6c49f95d11ced635e3268911127a1dcc2de86db0b3e635cb569489242a)) (q (ReplayFast.packedGroup 6 0x445279dd8071e754c4e4a6995912915b5e98096d6ab9365644a6562d929e1fb4b1653419286253cb8690b52681473e4a091cf2b92252c430950f0fc6253c48193130b163fd44a7950f0fc621842c5893d0b7e42acb7e893f27c251fcb4195cb308e5e04321863d0de62484493986924d957260d4950f239e250449e988d129257244a651cfa83a25342508d6312965a4c4a789032a1e1f9c48782e51a3e473c2c58cdf15ba2de497d94d92a26250449e8af11c5a540cc46819b222e2524b508d732652543c4a7890f318e4db47b25329927e2d8c3b191ed26523f9496a8c8b2a664c1cc8092d32b6254dcc79940b0de65c3c5e7928f26ea462484b98932ffe62bcaea95e72b1a578c844854520224dac76a949d24795a4e49e894d2a1e25047cb988ca00312848009692adaf6354b6b56fdaa1e24f44a78903121e507417285bf02565bf4a7b9357236a4324b639749124e2484804894d12925fcc4a0929920ee5fd4b0b952aa0ef41dca87553392964ca43b1950f0fce240ca0e84a105ba25042c59001222a54cc24a814122da65949db941d09420b74a4e97ad22460a84aef5965aa1e6594803574fa73e5d3aa4fccdf293e252aa87d41d129225348e1950f21be251409c93a2aa1f24f4a87894f2ec625048378949283a46acbdd894d2c120b74b6851abaa1e253cbb1893d20de470c4a68949277a1b6c3ba914723565412bddcbfb2386252c2c5893d2ec64ca4a87894f120625048378763283a2534250894905ba1064bdd8fdb0b7e52bc9f097ab2fea21843f68fab29c63adcaee9787250a250c8b091bd2fe20f5c7aa83351fda412cb6f9761012e5cdcae682bb03a241927edc93d2386252c2c597630ec6543c4a7894120de5eec67a8c9f283a25248e991ed15ba2bc4a818fdb25ee57645bc8e2d307663e49948c8b260e4c3466f985b2e3a60b48798d63129a347c99b95d51ae6408c7558fa921123c5c991942d2bce3f14a698fe12e824bca811c94d2a1e253cbb1893d128241bc4a4941d266e35cc67a8c9f23a647b456e8af12a063f6c97b95d916f238b4c1d98f92386252c9948c8b260e4c3466f985b2e3a60b48798d631a3e57542c587632f76408c4a18bcf26ea519cc0e8cfd2602579c7e290932ba63424685982b107244bc8448b6323124bc2ae9ccf5193e50744a491d32ec625048f68add15e224f4a818fdb25ee57645bc8e2d307663e48e1894b2652322c983930d19be616cb8e982d21e6358c68f95d5129a4dd4a33981d19fa4c04af3950f129e41bc99b8d731f8a424c5e789430b161d8cbdd90232ba6517499392f526723f8499a92f330d6464c8c48d8716c644bc8ba5065aa4a4192978cd1f1292543c67a941d25e23f8497997411f8a641c6b994c1257612cc99a96352c5661aabb1d41d129224fcbb184b924fd5b5e98f958d9f8a5634b6b5763927a2504bb198c92ef6470ac64c93f025624f44a097630ef61934a87894f122250744a482dd31924d5c9c38fcf1caa253474e98152866470a72ace5512995d8e8e189432a1e253cbb1988b1caa2532bb1c949283a58f44a18941127a50744a482dd2a1e253c4a5894d1caa2514bb185bd0cee19e4a8a980d1d2a3f043e29578b01b33d464f8943222e24f4a818af115ba4bdc7ed95d916ca3f945e7980d320224fc4a0894d1caa2fe4aeb98d131f24c14a8b941d1292474c66f975f261e252ca87894f2ec6251433b86792a2a1d542de858b1206347c5bc8c8b3006519cc0e8cfd2602579c7b78fc92ba65304a30979930564cd4aa597129cab451c4a456d1ada202fc05e8e54aef750744a482dd2a1e253c4a2976322ee537c33d86770cf2252c9ab95152ef544bea0e8949066a252c2c5950f129e240c897836d30055eeea0e894905ba1514bdd95ed20c5600ea0e82dd095256d4c018fab21ad3f26a0e894905ba543c4a789450eaa1b6c7e48d7330e546aea87894f228e250c3738911256e507416e963d0832252c8d5951d276e57a48e186fb2b615526c0e8e212a924a24aed54e39296253c48194e320be4032c63d8c728394f8643093e0adaf5d04a6996d69ec7242c7b15327a64e4c62c39d873264e4bc47f092f3326a358ca2e512f88321d8ca0e82e50b1612a4a87894f225e4a04b2897bd236545de4a286db22ed4c6698c92f51fc24bcc8c98d632675543ea0e894d1292649c4a6842f2a1e252cc658943283a252494382dd21d22504ad79009035e06a4c6d8944ab5f2534217950f1296632c4a18941283a252494384a121d256bc8d2941d085e469a8d2c93f2bde25148d280eb2e11543ea0e894905ba2534217950f2eaa4fa44a2550fa83a25344a4928705ba10bc87489412a1e40240d781a903422514c6d8942aa1f25048748861283a25344a4928705ba128421784d92b5e543cc6095332b92250c488864d2bde251480091c30b161d8c7d489032de21b5476295e924f65a84a9290351e96459c7e796331279636e2e587713146636aae4d41d094210bc16e98c12a6656bcae4842f09b240c41b8941d09424a1ca929114ab9325142e58757125a5722c60d5af318224fca0e82dd085e5ac2c60d8c1238543a6a0e89492c7a252c8748efd127a250493890e90eae19aca0e89492a760b941b4841925021dd4c9695af1299527ea169301293e63a2938c93d283a24fc254894121d2) (q (ReplayFast.packedGroup 6 0x5c6e8e1825530c22e34c4a9639129a5c6c73a892d23da63b44a091a92386625412a894d1cea47b44a098612c725c6c49682e72fbd46a68f491a92bd60574c2158eda386384cc765895825604e4c4a8940afbf470c5c680b72fbe057c85f5623a3860954c30944f0176588c4a75861b0c2470a84ed1d703a64f4c804921eb0c32524c30894123da24fc84e990b03524db48a6590ba89e61844a091ed127e642c095963f1f2a250c8a3894caa3703ccbeb91029f2b4db49d3590ba13a513c176990b129d427684e91c2a547250c326877b0b264a8a7b1c8b91ec542764a5954d129145364a79009033645344888942b0c3470cc30894b07f661844a591c30112586470f9019213a61841a8894aa13b42744a65507aa0e252aa8ec94b09ba0d549395861a386518c49f8949289e253cb098943122202ecc97942b05da6184969951d2449596620b9658afdb253c4889225274e618273bd0090352068473b591da386525cc8e97ed129d64764a4991d292e253c7088e1522523e544a2951b236a39842598941129a5cc47e184d92a723c7473d989f1e7240244a187710c9a50dc7868ee52f6d6476c8e996b292e253cbb38e111c2a44a470b8ff9218e39ac9d98bcd12863fec6b98cf519122ee47ca89452a3646d44f9892b124a2fe466f9495329a26544a08b790c9a1dc49e2929f286e3f648a9894d1ac63a2c97f94cb325a3b94786868321125a2c5b2965b193e3f74a33930d26b26074789985b19fa64f49915495a92e253ca4a894cb23b65ac4a54f95a92e513c4a75497925a2514a4b894ca4bb24b44a2954d1291525e2189496b1db383470a98eca8135024b2f544f86d2470ca1681a9129a10bca27925d1f2a2504beb991d04aa02ec7cb894312920bb4a499911298657bc067901f1cde64a27cac94d085e50ac4a45705a8fe3d1c3219704b2535054c9453a7929e24449d34fb781065232787c4b31e1d3ace7e88eb2a8435084ae451b9897246e47db58eb86a2524a737ce6f23ad3f467e8894116f247b4c755359a642514c9ac8f951da154f64a583fb2a795c46a16894b2e2251d41519440a3a3252c1519710a6070694a1e590f9772633499096dd28a62de44a0893f16c647b4a38990ea9530be409e94a8b053251449698289fbf3f7c98191d117724c82ab8c66b2ae152468cb893f04ca524492955718cf655c2a62c93f09465312c42c4d93109470eae491c29d175cc47458fc2a84350b4a1089449cef39dc4a15927ab92470ab49c42f313d5d6e26c975aab932524ae496932b925074c93894cab93253ca0e893d2b925b4436d94df326e25349d1950f22ee451cc4653a3a7462502b68c93d2b9225144a69609283a0b74b6855c9aa1e253c487941d12961f9c48195c90eaa1b6c7b292d31dfa5a444a091cf1ed157264a295c9239d5d9ea169767128a50844a68949128610bc4a09347127e128cbd29114aecf2534217942d128a5d9c36d900932915d9ea1689452842250449e8949129a5d9c21789450eea54e49625323a63e4c8aa48c991249d6096a1689452842250449e8775304a524485291df06ce251c17284a91f8a253c36d94db2cea1234abb8e512c1a5e52a48d42d128a3f144a794910db64b02c12cfc5129e50b44a289472842250449f866b0ea6609449e942d128a50844a087751d7a536ac12d42d128a3f144a794910db64b02a48c94b06a242927e2c36921494c8e99198d51f8942964a390a512920b6ca4850a5a85a2514a108941214a250c9a3893f12921b3cc128947129250b44a29421128242944a19347127e0b7489c893d2b2a601cc7193a51e9e5fdac71d42d128a4294a10894131c6250ac12d2c1304a252aacad42d128a251c85294211282250c9a3894905ba24fc02487710d9e252caca9567053e624c89cc445227143de87b8eac9f8b3f14c259740a14b251c852988912914296852894712922534c9c962d129e10bc819562da85a251436d892d2c5a620c94397f6b2732534a1689452842250449f87533272253c2179032ae835d04c2b8fe09d5b519c67a8eacb27325144969938a14b25244a58947214a58f29aed42d128a50844a0866b0ea63af41f250a59292252c852935d129942964a5893f214a50b44a2942112824ef449e589389520b74a168945328e0c742478755329a488ac0fd81f31265f64c0e5587aa86561a8f3c94707fe012416d91e6a85b2524a16894f26265c044a6542da6262524aa6894b05da50b436a891126da642c48192292e022532989c93d262625347b3971aa62724fc49e93132e3625327b3c94d1292451c7b35313929255344a582ed285a4c4c4a0990b1d564d5c82b97e122663cea9abd42d2626250475589492a9a252c48182ed3216244436a877b0832193405d9229129a4b4c9ab942d2626250475589492a9a252c176990b0176050c0a092df2f060ffc79d5357a6ae3cdc4a3906b23ea15542ab8f472fc6403292ed25d129d50b64a48943228e253296fc2ed25bd3ab6c9e8ead19ea337c4a5942d26025a04c15593d99be425ca338cdf129650b4980993d1e2d63aea389044a91b253425180f3291a5122965d0090e6e4b2a73cce7931d53e164a1893d1f0a5994a5d4f3b9206251c4a08f3b110e4fe485594a31fe94fe64a3885f0f7a1e6c9fc50ab92823cec3bd87bd28ee62047a34ff5b29a) (ReplayFast.packedGroup 6 0x55344a44edda41644cc4a0893d0eea5c1c76e885110a60db48e1894f289e5d9c9a298fb20523dd47a7894b2ad644144a4520ba2662504b838edd06da470c905894f1e861b8c4a1975b12993d0e8e1913312825c1c76e920b129e5d9c80493ab1e86470c89989412e0e43d476e920b129e24f43ba836d27563d2433c85571e16250c7b991990886111489493cb32653d0e7a18f751e9e252c1fd956b21420224a8e93cb073e52f2905c93d0eea213c42988470ffe1bbc847965f0aae179c9055707a2662504b83894f22fe1bbc9098847228a4102909d1c32e0e253c8bf86db04ca1b9c4a186f10dde40248998941129224f43ba85d72756484c4a5911f1c36388c89a820d01da01f485693d3129a53bc8e1883b10be5a7490797d308a2550c9cf952329723d02a77d4ef1f5651d49e4511fae0e253c8bf86e712863a3cb83894f22fe1b9c4a186db2386484c4a59131226625044a4841904ca1bc43779009127a4eac88f885f1e8a5cbc4a64f459e8a50249e9894d2b0e128cab480f32fae5bb48f48f6b215a438c71997d1096212dca8d8f8932be6174c565409a75644cc4a089490832470c0218f512e0e253c8bf86ef0de23be437389432262484c4a58265127a1dd44a684a301e65bb4719924f236a19aca0491e5110e51dc9a4879b1e8e3bb4b8b56ed9df2593415d939f23d9493e92796ed23454fde4a484b327ed447e4a786e712861b6c804894709520ffc024911f2e5e2532909d17f23865c1c4a790b9129945fe8998941129224f4b83894f238645fc3f692132db145fe8bf8949243e451c4a6521fa3865c1c4a79133128224f42eb8775125a4ec48bf8949243e4804912921d275a4d949a991311f6e2532909d54d12953ede9e980f3298e558c8f48fb6a6a7253c49689410bae487437f9200a44b285c4a7521f8eea175c4a7892d243e48949e9894d228e2224443934524023d0c9a992130dfa03ccab1517fa2662504b83917f129d4d4e496935320513c2e8988f0aae0f5c1c89989410c9a3cb488d8f2d22662504b83864d06d24704217894ca383431c73591c12996253288dc6e712224702796cf9712995c1e4a184f903425c1c4a654b9825e02e4a5c569f92825a7c79653ab85da25229b9c3fb129e02d4c99937307560fbaa54c0b9295144ce899812327562532899d1c3284224b489989432236252c3f68e8b27a64f944a68e8f2e5e4d84c9789489d17446c4a59421238644cc4a18265129a3a3c74580f31336074c0419361325e25229f2d00903424f9288dd133128650848e18265011265844a656d9925a1dd49a296d8a26724f48e1913312960fec88d9425129a099409180f30946541c9b3924aa84b470c89986e7284a446cc149711129944ce49e892d0fda44cc9d3894905da46e2899d13329a22522a12d1c3284a252288dd1c3223650944a4511b86da0da44a7892d07ba46c49d3894306ce44f48e1942104ca253474780f30946446cad4807d1fdd3a2e8e1942104ca253474780f3094656a47af4e8f9d1e49848e196552b0e2522747d1c3129a128c07996551d1e2524ac38e8b2a5a2524a0e9131129a0bb4c13939f23be3962c13c94d09460bb42464e8b9292470c13296551d16253c496894d304e13a44a58fe732c650e480491cd10be4f4c7d594ef23ae0a742518e5f273e5d4cb6981eb2c060bb4be55603ac0610647445827929a128c07998272891397e89891c2a4c3470c4a6913123d1561e4a684a301e609941769715284a00f4a6380b9127a25040ab866b29721dd4ac35475929a3e5c4a7913128ea5cbc25182651fde3d147b594ef2a4e3eac7a491e9322e498472f9752b0a31f9ca8787ed06da524c4a4591b8fce543c3f6836d292625228f6d4092cbe465ca625895b12a25048f6893f32366144bb092cb31da4d44bc48433129963b68e198ed30c20db4b9691bea59703cc4a65861b12a25048f6893f30c203cc4a65861b12a25048f6893f32366144c3091c301764b2c0958083289e253c12a942d29da250c828922927a6074c1109504a453513c4a791c3285a62544a091ed127e646cc2894ed12862444bb0986101764b2c91492d32f125a144a65789b12a25048f6893f0256470c12a80bb30c250b4c8d985129da250c828944f129e24449658083034a5e240ee8f7104424aa2c8dc94d32363d4caa59895128247b449f91c309d2252c09594c709463dec0cd81a5034e51049a891e9053a619a7bdd1c3312a25048f6893f0256618405d92cb289e253c7bd873524ba62544a091ed127e04ac8e194c7256244c48e152b1a562252292ec94312221934772591b9ea62534c4a894123da24fc8e18255285a04aca63948d086247a4a20991ab1db6184c76892d289e253ac76d8ed289e253ac76d86131da252c92e91c2b1db2534c4a894123da24fc09598ed2386531c25191e9091a124c05d940d1cf263c2c4ad895238602ec5c6971b2b4e63b485f81a502c250144a6571bae36518c49f992f12915c6eb8d91c312960fec05d907d2e36470c17b82f92b9e5972b8dd1c32c26250ca27894f1222252c05d971b128e518c49f854b02720224a1592d3171a618442288572c4624b480481a5034e42fc807935102c24f4caa88e872a79573e4a591c307f602ec04495cf1c3e58648d683512032104c93984e109ce504aa15d42b1291)))) (q (q (ReplayFast.packedGroup 6 0x402473b95f91dca19fc34088572d51532e20c992720ae0bb4a278945299612e4818894b2a3a45acaa083a122525c940b4848aa997513c4a2992720ae53d449f866b08320bb4bfb89430c9a0da43b8894d085e532cbe394e124463b6415d8857108a5a8abfbc94d06d25fdcb4981af035a40ac4a457f79c1e3844bfb8948af8f250c21794cb2f8e431a7e8cfd1127d53f64a2819b29f959c607982652ce255a2879d0f32d725ffa809c94b06b64742c09c9410c9a604ab0bd61704aa404aa8ed92712960fec044951ca2d7649c1ba916b26e538560598e15284d44161a89104ab3f567c4a255c9ab924d744a757f7afee649a981d42d2605607ec0f89489fbf3f7c76652fda8a64bf473f54198ef650649b84fd196c63f429a0c9452a4a58faa16d42d2b915a4e8b5969312994e568b596929f5f3ebc4a752b7a56e253ac28d851129d3eee488894eb05360a44a74f639ec6253aa23d447129d5936b26894eaabf557c4a754e1a2d65382a65d16b299558a6b14894eabe745acaf95541a2d65502a82d505129d3c0e781894ea337466c4a750c7a2d6431ac8dd06f129d42d685a894ea107420c4a74f0f8dd6253a969c6ed129d47e63f6894ea28f24844a75693ad26253a7d7cfaf256f253495b914712914ade49e92b722d6250c8fc92d31e1e2534c8d8fbb0dce4e549a0992f12914d064a0866b268242d44a3900130654e569ca963912914e564a0992f129158e6b1c8947127a4e54b315639ac72470a787c2ed12914ade4a4992f12824adcb31893ca56f64bc8e1892d05da4adc7a4978302823c3c83e949d12821cec39a87331412536c4a3894d0a86451c21998831e6e250c74b97b11222193485d9886acc764bc8b5894d228e250c85a966312221b9cc19900d2a1e24b4a4993b705da42c479b98c4a72b2534c97866b2e1a155c2e993952cd2451c8e1894d12861064c6c91bf276e3cda8b5d927127a45ac4a18f2b0ee61b9c952892d1db3513c76c52a5a0ae2522777c93d1286164c77792a49e57513c4a24ed9a8fe53d476c516b9292649c82b992722d6513c4a2893d206253d449f906f128145ae4a583fb09ba45ac4a45031a9ea24fcc978948a2d70bb4c938369226264448b59030ab3f4864acf8141225551fe2df893cad475a8ca3f86810cfe3caaa7ad4f5297a470c49e97af304a52f44a291c3025658fc0d281a726a2513c4a79655128602ec8d897ed292e57944a457af929a25044a2812b2c7e06940d39351289e253cb2a8943122202ecbd784a331de3cdcc7897cb31894eaeaa68948b04b52f44a291c3289e253c3f6894b2a9a2522a7ad4bd128a470c095963f034a069c9a894f509462532a5ed1c3297a6094132894709524eac1ff804924722524ada91cd2ece253c8998941127a1dd44a6958701e65f4cab893b120121b9c4a18fef24c25cbc03e93932e9e3d029d8c0f304ca24b42eb93b1258a50e4a7594412c8552f68998941127a175cbb3894f125a470ca5e80bb31f609944a4877524165c1ccb092d3142e221c4a6904f27e203cca9c8943276238e476590b9119a427477091cab2c344cc4a0893d0bae5d9c4a7892d238652f405d98fb2e0e65844a597c50b366542be2d767129e24b4905996112965f14cb1885f274e250c8998941127a3d8c2eb91c3297a02ecc7d83df017202d413289490eea5c1c4a69261094603cc8dd95391ed6020cc318ebd2fa23b6c7738ef9239665cc8479527230a5a7c7a7939f1f6d65869059767129e24b49d389432266250449e85d7238652f405c80b504ca4eac044894d23d26582a5ed4bd2ece253c49e9707129643d42cd979d32a143d6bb3894f125a482c4a5996310be253407991c304ca25248998941127a1dd42eb90f51112221c9d68e9f0cf2155c3df970d23da3f1c7ff812b2d2a4ec48cb8943201223348a78e8f28e94eb64a78887142e4b4c4a680f304ca24b43ba85d7201a423c85a93b12872451c84e93ad291943d6bb3894f125a482c4a5996310be253407984a323862524ac382652266250449e87750bae5c1c9d593a712863a3c8a39261226263ec87a8f6b01065f4477391cb1da63d3c3de913d273e5d4cb148f712182181cbfe4ed3a74e250c4a7908f1da64ec490093ad1f6d43d68998941127a175cbb3894f125a25344a4920b274e250c8a398fb238644c474784191296658c07984a304ca43d474f8ea3265a1efcb8696ed2cbe40248cb924f1fdd43d68e1920b2ece253c49693a7128644c44a68949228e3a3cac3893d2e0e43d4899894127a63d3cb128ea525d54f4e4a7892d274e250c4a5996310be03cc251826512821dd489e939f2ea6475cab4972f1fde43049e98fbd1ea219acab086830d0a512c76993eb2e0a1ef4a5f51cb92821dd474f8ea30cf2155c3df970d2cbe3ffc8e59490a97b252420c91c3275652f2c7dc6ef31f55d9e4a491c32ece0994a279133128224f43ba85d724164eac4a6973109461364c42842f01e654e4ba88fab06d2627c96286e711a2421c80489432ac639248ea958923cd627e217989f2a724024903991d255546ee49e920b12921064496913312821dd42eb970721ea470c0799539228e46ec8438edb0dde558cb76974d1f7965862519961274250b4bed504f8dce1664827509d841e020c84e520ba26625048e1893d24163b743f696d91296) (q (ReplayFast.packedGroup 6 0x55368e194f5128a55344a45039909e25348e18e1729ea40e44a498a31c1a2514a168e11128e56dc8e180bb128956de5078275096e12c4adb819b04aa3bd424397d708324b7c9db93412cd60fd48b891038422137c27891031f56475c22d8f6b2b253846a7a97951291383e05b95ffa38602cc11895fe9c1b385c8e194f5128a066c12a80bb243138a67b58e28a07325248e194f52a9a2512c51d4f5128a25244a695b7314640e47068e0f1c225c2a81cc9491c2e470c8988e17238653d44a2942d2b8a25340cd91e9092a127c7c49967322e4d02ae2ce1704f651b2c51d4f51292628c15d9340b1472524adb841924594d0670b91c3128a066c8989340af2b385c8e18945033602ecb1f83ff25bd385e70b97952386628c4a195c5207202ec80492b91282384c70b8f4919ea3a8c4a490832a9a0bb420c8f4f1296651caaf8946ab8b470c49e98a31e9233d470b95c52336470c7a48cf5127a628c05d894304aa506470b859f1ee252dca3f949312913dc68e18e171ee2470c49e98a30176250c12a94191e9233d47818fbb28fe3bba7b8d4931291466e4a5954d129157168e1887f2b89385e8e198a31e92270c4a6836b19ea24f405d894304aa50641b38e1723363dc4b36947f26a20be49db8eaeacdb470cc518f49138625341b58cf5127a02ec4a1825528320d9c70b919b1ee259b49a893b712923a74c624eaf92923a7487c566da38624f4c5180bb12860954a0c8f4919ea0dac1b38e171e060d444a58fbb10fe59b4777ceef1d5e3d1a7a4cf4912914d468e191e926a246fc9db8fa1308625327a4d1c31e92628c49e80bb12860954a0c94c51f765534176906b329a04e4095814125be250449f978307fe251cb86949d236a12cc9d5864d216a420cc0992a31de6648aa4ed1c3127a628c835812b127e02ec1768f4902825e0c09c894125be0ffc4a3970d28fe53d4a4e93b7329a55344a5841912860954a0c94c5321e402478792d3210648649568f4f2c9a1e6c7a0922b286a3854aa193bf2422523c89391251dd23bc4946590f929a470cc51954d12962bc4a16906b025604e4c878bcd319a3f7c5dc93212dba494498280bb25be0ffc644953719be0bb47a481412f0653d45fd8fd1212e43cc49e893f1282251cb868b6316f251c4ca6894304aa5064c4a8fbb27aa470cc5180bb20d64b7c1ff894705da3d249db94c3025624fc09c8941329a106449e894304aa50647dd82c3084e53fca4793f7245a48ac7d8806522921934c408ee5282a3d1cb9c8f5706994f566b993ab0c9a4f54a8298811ec6423485988b71d663b946b19089193e451c98f95492b1a33f4c6a95bb210141ae8e198a305da24f405d894304aa50648358e9d21f22532835d1c31286402481c963e9d3b250c25c8941096619348da893d129a3a749d5855720d53a764a184b9128212cc32691b5127a628c7dd893f1d3a4db49fe4f49a386628c4a18e0d1e9238440a18e17129263148da84b309724eaca6358c5b1460be40a190f91299531ea63894ca75724f44a18fbb12824eacc6250b5929a42d474f8ebaa6a30bdc9a8952530854236a62908d1285557e78792d321061e6caaf508da16a423270bd1c3201240e49a04e13a386384c70b81a526815316a62985112955e564a4949323855316c5189492a9a470ac51d1c3128a53d44a482ed314624fc20c94c523be46faa62c2ed2386253449f84a329ea03cca62979501a60f9ac51c93d128a250c3b990390b7a628c4a08f85129664bc4a44f859292470c4a294f531d53a8e751893d0aae3e1274fd1c31d463a7c75094f5128a155cbfc8fc7232e5462a7ad4f532355da68e18e0d1c1e3844bb492b71279646e49e8949127e646c9af893ca75742d475d535fa3864d7c4a094f5127e252c9d5992720de253a9afd4f5127e25344a4992f12964d7c15491c3127a53d449f8949325e252c4a6935f054613a4044981f1286387482594211cc94d7e8e1894b07f64d7c887835b32d950868e185d709725084c0f89432ce224fc9e080f901e2644c0e99563201244f4b0b8f772ab264aa70ed1c3303e250c70e8e19129a4d844a4992f12965824a54930ab03f24f44a4981f207260a4cac894cb03f53d449f554997725524c0f4fafb24e3ebac8dd9271f5d4adec9392b732362502c28d92730a13eeec938fbab053649cc1455c9b24e57227c2d9271f0a253a7b1d9271ec55b5ec9396d6ab1b649cac65447b24e511ab26d9272c99557ec93955eac53649cb14508db24e4232a82d9272a093c0ec938f02a337649c8cd50b5b24e42d2841d92721053aeec938eba9e1f649c7875039b24e40e2969d92725a547e6c9391f8a28f649c8a3575fb24e28544a753c1b24e4f02859ccdf17722de47bc945330b633d45e68c9f21665d7c64491d3293d42ceb8e8bb921664114c1a90f6b24f649c7cb894cb24f649ca658941289e252c4a482ed097251bc88294cb1282513c4a5835d324e04f48b5984523a225328b5d44f1296252417684dd06ba45acaf951058916110c882544fa9962504a27992720ae2522a27d44f128a53d49d4893ea9972524a65842f1299532ea278945324e415ca658e0f1c2244144a5903106d20bb405c9911293a53d449f866b28fe5fdc4a1864d0ee2431c73593951cee4a7cb8a9676a72b0da49ca894c9cef513c4a289430ee2) (ReplayFast.packedGroup 4 0x53d44a2942d04aa066cae18e212a8e3d7c26f924301764862a73d1c31c2e53d44a2942d17720954a7e8af117f6128c7e88c9f1292337ca73819b303a4bf4242963ea5fb385c8e194f5128a50b45dc825529fa2de47bc8af11cfa2fec97e90f31396127c24c8949033643e4ae2977d2dae33d4b8582bb2406659cc8b570ba386385ca7a894521f205044a495c5285a09540cd970b225601f486891d707523e24b2c56d799fa272ca7a894512925b5c6c193b72682115c8b8585fa606252a901ce1729ea25144a495c524055df670b91c31396127c24c894929ea2514a16819b04aa5df4c2f968f04ea659cc8b959ea163385c8e18949139642c4a7a8945285a09540cd95251c2e2524259849f093255d470b8949096653d44a2827b28d955d67c49659057a470c70b94f5128a2524259957522625c2aa92d1d732ce01f4c8b9524acb3385c108820b1292596491653039c2e470ca7a894504aa0224981819b265e5824a929644aa9b553420c8948aa9b470c70b954d129653d44a2819b017640e4a3f93d72c52251c17291f910b64d3cb1f81431c263e841f753d79c2e470ca7a89450336095405d921904f64f5ca16963f028624f4aa6894b23f2435443f883b12920bb48989341276e4b7c15d97373036100c4a691e927b2475cc8b985d1c51))) (q (ReplayFast.packedGroup 3 0x49ae70b9219238649ac49f9613128a64bcc75894aa4d749ac4a64faf9f5e252aa49d2192386524c8ef93f0a433252490c94f52f2948664a482ed129a385c8e194f5128a09540cd92191c2e53d44a2894930be3bd40a189472162217c13a827b2bfe4d048e18e172a9a2524a7a894508625054981975f285a066c12a97d7276e1064c8b94c3220659aa90cc0bb24314d06a7a93409deb385c8e1894929ea25140cd82551dea383c90b50b192924c0c4a5585f9292617c4a48d632606470c70b90b11ae6322464f94f5128a50b4578825529fa2ee45fd84a31fa2519c24f849916f23de473e945330b65c74a738e172386) (q (ReplayFast.packedGroup 2 0x24fc80991c31c2e582449f926b2ed244c48f49492a027252c8099721279610cc09393f0ae43470c90c9720ac1358247d7893cac1358248e1943d2796470c90c9720a87b48648e18e1724d62504335893d0eea50f48e1921907f624f493589410eea0bb41a895c8a87b02240ce943d288e5c82809d0132385) (ReplayFast.packedGroup 1 0x1292253470b921923860bb4b0489451c26066c05d963f02865e0ab04d1c32c12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49000004000000000002000000004000800088000000020000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49000004000000000002000000004000800088000000020000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49000004000000000002000000004000800088000000020000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 87, 91, 107, 122, 157, 206, 228, 231, 234] 0x49000004000000000002000000004000800088000000020000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

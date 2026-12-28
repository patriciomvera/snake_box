import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ba354668c5)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x128820)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d2394718a5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xffdf83ee)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc39833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbcd722e2)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4e01c)) (.fork (leaf 0x1762744d88b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf25dd256)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2744688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12589a)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xea1cc32863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x133836)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235464859)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11a804)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b817) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeadce252)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3a473867)) (.fork (leaf 0x18622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x123816)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e891) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x105e04262)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc4581300)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2844e895) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12e8ac)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3582f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1be36c6b8d3)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe75c738c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021f43d875) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x122814)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f899) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x102dfe3fa)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1d439855) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc0d7a2f2)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x73066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12d82a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2b44680d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdd5b324a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15229c52889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10de14426)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021c437851) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b22644a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xee5d53a8)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee39c63867)) (.fork (leaf 0x19226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124818)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10960b264)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba13425845) (leaf 0xc7d8830e)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x19222424809)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1a22c448889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe24e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c578a7)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x11361f26a)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43282d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1a233c668cb)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe65c5388)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca38c62865)) (.fork (leaf 0xf61cc3583b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xcdd94242)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x101dfc260)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x109147) (leaf 0x11d88a)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x5b036)) (.fork (leaf 0x17627c4d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf45e1258)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2744888d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdc5b124a)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x10ce12422)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f637c6e8db)) (.fork (leaf 0x10a16f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb5d64234)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10ea1b)) (.fork (leaf 0x1722644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xecdd2254)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee39c71867)) (.fork (leaf 0x13224444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd55a3246)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x107607262)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc658523e)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x18620c21803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfbdf025c)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x14224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba372)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762b45582b) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x111e1c268)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb1d5c2b6)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1298a2)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043f841) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xde19c17827)) (.fork (leaf 0x14227c48821) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x103e003fe)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc2d7e23c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf85e925a)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239464869)) (.fork (leaf 0x15e27c4788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1348b8)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61dc3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb9d6c236)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5)) (.fork (leaf 0x17627c4e89b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf05d9256)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623c45883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd8daa248)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee1cc2b853)) (.fork (leaf 0x16a2b452825) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10a60d264)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43a859) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc9d8c240)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfedf63ea)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de39c678af)) (.fork (leaf 0x1a625c49883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc024e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2ec578ab)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x114621440)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1b43582d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1be35c678c7)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da39471865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x121892)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x130830)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61cc31833) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbdd742e6)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12c8a8)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x142854))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdbdb024a)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023c440871)) (.fork (leaf 0x16e2bc538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10c611266)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23646a859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11de34270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4d62234)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x110197) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12a824)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c63867)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd45a1246)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227448821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11f80e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x12620c09803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfb5ef25c)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11161b268)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe7dc838e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021fc3785f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd0d9a244)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x15a29416825)) (.fork (leaf 0x1822844f891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1035ff3fc)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ea1d439865) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e80c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x79072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf75e725a)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x12681c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10e615428)) (leaf 0x10f1d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 7 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc60881)) (.fork (leaf 0x1b22844c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12b826)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11e23445883) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd7da8248)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x109e0c264)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x106a0b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x120810)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xba1340e80d)) (.fork (leaf 0x13e26c4b81f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfe5f525e)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13625c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1622bc568ab)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x113e2043e)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc35867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1be36c678cb)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744a815) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe6dc638a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3a472865)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xced96242)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1025fd3f8)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d439855) (leaf 0x13b846))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbfd782ee)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x6a054)) (.fork (leaf 0x17627c4d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf55e3258)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239c64869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdcdb224a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10d613424)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1422644a889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeddd4254)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce38c53867)) (.fork (leaf 0x19224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd5da4346)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1328b4)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1cc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xc758723e)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1322240c809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfc5f13e0)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16228448889) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12789e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3945a8a5)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x13583a)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe9dcc252)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744d895) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xf95eb25a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x14227c4e89b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x110619268)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61d439833) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbbd702de)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7)) (.fork (leaf 0x1762744d893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf15db256)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd9dac248)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x20238440861)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e264)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021e434839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xcad8e240)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xff5f73ec)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x17a2ec5a8b3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x114e22442)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be35c4b857)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394668c5)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14585a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1288a0)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da394718a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x121812)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1005f93f0)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc31853) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbd5732e4)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x4f01e)) (.fork (leaf 0x1b62744d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12c828)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2744688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdb5af24a)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1338b6)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb4561234)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xeb5cf252)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a473867)) (.fork (leaf 0x14624c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x123896)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844e891) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x105e04406)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4d82302)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfadee25c)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe05b924c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e2b45582b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x110e1a432)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d239c728e3)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe7dc8250)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x122894)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xda19416825)) (.fork (leaf 0x14227c4c821) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1035ff260)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc157b2f4)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12d8aa)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23a472869)) (.fork (leaf 0x15e2444788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xdd5b3364)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x10e615266)) (leaf 0x3a43c86b0d41a630849052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 7 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c437831) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb8569236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722844c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xeedd63aa)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc214426811) (leaf 0x124898)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10960b414)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xc8589310)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12f82e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x12e25449883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c5b8a7)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x113e2026a)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba36c668cb)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca38c52865)) (.fork (leaf 0x1f61ec3986b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xce595242)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1025fd260)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21d439865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbf57723a)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf4de2258)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23a473869)) (.fork (leaf 0x19a2b44888d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdc5b1360)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10d613266)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba36c6989b)) (.fork (leaf 0x10c16f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x110a1f)) (.fork (leaf 0x1b22644b889) (leaf 0x148860))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xed5d3254)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce38c63867)) (.fork (leaf 0x15224444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd5da4246)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x132834)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xc6d8623e)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12222408809)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfbdf03de)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12781e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da394568a5)) (.fork (leaf 0x1762bc558a3) (leaf 0x63e))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb255d2b8)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe95cb252)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043c871) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xd1d9c336)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844e899) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x131832)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc357f23c)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf8dea25a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdf5b724c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722c454889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10fe18268)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61d439853) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xba56d236)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x85)) (.fork (leaf 0x1b627c4e89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf0dda256)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623c45883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd95ab248)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ca2d452825) (leaf 0x154878))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10a60d418)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce39471863)) (.fork (leaf 0x1021e43a839) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xca58d240)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xff5f725e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a626c49883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xe3dc037e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1722dc5a8b3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x114e2226a)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae31c4b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de39c678c7)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea39471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xcd593242)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61cc29833) (leaf 0x125e44274))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11d80a)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x5a034)) (.fork (leaf 0x1762744d81b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf3de0258)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744888d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb035e)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10ce12266)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b23544c859)) (.fork (leaf 0x10616f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb5563234)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1422644b889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12a8a4)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c71867)) (.fork (leaf 0x18628c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd4da2246)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xf61cc1d833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39857) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f88e)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c868))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfb5ef3dc)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da394668ad)) (.fork (leaf 0x1a224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762b45588b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3384f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb155b2b4)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x129822)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f891) (leaf 0x150870))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x103e00260)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d432855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11e88c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf7de825a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x134838)) (leaf 0x1ea3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb956b236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023e478881)) (.fork (leaf 0x1b22e44c889) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12b8a6)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x109e0c416)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x120890)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfedf625e)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16625c49883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe35bf37c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec568ab)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11462126a)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe75c7250)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da39452865)) (.fork (leaf 0x1f61ec3583b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xcf597242)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1422741081d)) (.fork (leaf 0x1822844f899) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x102dfe260)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1d439865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc05792f0)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x72064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf5de4258)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744680d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdcdb2362)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10de14266)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021c437869) (leaf 0x139842))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11b806)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xee5d5254)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15226444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd65a5348)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x108e0a264)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be35c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xc758730c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xfcdf225c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1a228448889) (leaf 0x144858))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x17e2dc578a7)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1358ba)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb355f2bc)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xea5cd252)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd2d9e33a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1422744c821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105603262)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc3d802fe)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12e82c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdfdb824c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x110619430)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61dc39853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbc5712e0)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x87)) (.fork (leaf 0x1b62744d893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf1ddc256)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12581a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xd219c32863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10ae0e41a)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021e42c839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xcb58f240)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2ec5b8b3)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11562326a)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x159e3ce8a090f351436286894c8a8f0edc4d883b88a7f1c0436a44818752120229bc44912a914d617c85250e6a1e8a040c0810a1e2532299c94f072e0e7c04f83c30575140e13085028a6304fc1d8452f8b8e18a2296c31506220aea295c52b12be06ac0c8862a8a5706540d8862a88c70c4c23183048a531ac429245278f3e281c3d145258f5e1ea417c452390b621944b04507901a141a286c2890fce141e40882f88a07097c15745018c6627c431644fb8a1e142c4a080d509f303dc07c82ba89ef0b3416582ae851325343f182890fcd13d64a0833d00fa0332279c2c7058a0aba278cddb1bd511de23b8c3a89df11dc61c44ed88ee30da275c477186913a623b8c32875f0ebc5a744e7875e2d32272c3af1695138e1d78b4889930ebc5a343ed87da2d02263c3ed167d12ee1f68b3c89730fb459d44b787da2ce2209c413164512d62098b208967104c58f44b188262c72257c413163512b60058b12895711cc55d44a988e62ae2253c473156d12962398ab48947061c54c443388662a22250c433150d10d621a8a7a88f310d453c441594d611e420a8a5c893f11e452c4247927a091a02dc93d00b5127641a8a0d1071126e2e08630893318dc2d885fa892f16542cb8960892b253c39388c3112d124e39388c30ea5124617e85050f9613f223fc0ef128511f66268745189d11de61780011861117e59285b9164d10c634f86a10d461a9417c87c10f862582016c94301d600b4078442f95222a4c20ec50d128d104e58b834316310fb659a8b370b990f665928995164d05865a88b5302c2178c4a243af96860d645a240bb8a8e02ec4a540dd96062c0456a898f15ad036657580d915d9002e0058afd15d62bb40ce800b085a11cc57e80dd15562aec566800b08e6061c57e80dd15fe2b8c5728ad515ae2b2455c847d1551067655f898d158103765768aeb15422614551400b88fe03742398abd085a2abc22f8a9f08662a3c0ce83d907da104c20e83af001637a46f38a1e8017002c51643af875e28ea20ec42f1489104e20e8a5287db104c53143d987b229ca0cec43115010376239842d030e10cc21a8ad115a62afc5608abb15562ab45508aa315362a2453d80dd082a0fb452d8a5d14ae292c0ce8a4881bb29ac5328a6701ba11da23fc473085a061c5738ae915aa2b5c23d8acd15762ab423eca99152225fc549447b95ae2b5455f898b158111e623c8a4705f6292223cc3ed149511de2b9894288e72ac41a38ab2885b061c22f8a9c830f11cc23b842d082a0fb45368a6f14ce296c52e8a571496061c5244477886a29f2239c4331515117e22f8435086229fa22fc433151910d653a800314ed10ce54182fd150910c61ec842d14e10f6620983d914c1104e20e841314a11076217841d148510be21784311bce379450e4431801628aa217c3af147110b61ec841514bd0f6620983d9149d104e20e84131481107620e842d1bca378c50d442d801628a220ec3af146d10561ec83ed14990f6620983d9147d104e20984151bc6378450c44158016289a209c3af14690fb61ec8a3d07da104c6ef8ddd1429104e0058a2287db0ebc51843d987b20fb46f08ddf142d0fb60058a2487b328cc1d7c93d145d002e49c8a20801300244e5800a875b00244e4800a875300244e3800a86bb00244e2800a86b700244de800a800f00244d5800a800b00144b8800686b300144b78006868f00144b68006800700144b58006800300044b48002868700044b3800285fb00044b2800285f700044b1800285f324fc49d895c857724f449c895a856b24ec49f8958855f24e449e8956854b002c49a8008853f24b4005428f923e002a144c74f000d09763a5800684ab1c6400142538e2e000a128c7130015093e2ed8006849b175c003424b8baa001a111c5d3000d08862e88006843b14dc003421b8a62001a10bc52f000d0816295800683df14a400341ed8a4e001a0f5c4fb0005079627c800283c713dc00141df89ea000a0edc4f300050766278800683af13bc00341d589da001a0e9c4eb000d071627280068387138c00341b58976000a0cec4b70005061e25a8002830b001c25880048307001c25780048303001c255800482e3001c254800482db000c253800082d7000c250800082a7000c24e800082a3002424d800a829f125c004414d892600220a5c47f0011052623e8008828f11ec004414588ee00220a1c435001105062198008826710c40044123885e0022090c42d0011047e1ae8008823b0d64004411584aa0012070c2530009031e12880048173093c00240b5849a0012054c24b0009029e10e8000814b086c00040a3842e0022050c1510009027e0a68004813b0524002409b828e001204cc1230001025e08f8000812b029c00240778146001203ac09f000901ce04e800480e30264002406d812e0012035c077000101a603a800080cf01cc000406580e20002031c06d00090186035800480bf01a4002403580ce0012019c065000900c60318004805f0184002402d80be0012015c033000100a60178000804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x250a075c0eb1285160e2c1894289fb0bf427e457f8afe250a2c0c6db129513462c0894289671b544a543cf8da2252a1e4c3c9079e257a21ac94f11ce194c30f404d809a13444a2419d896606745858b0d16062c0406e8711033a2c2c06e8b0116062c342c6894315da2bc456d8435157e02ec5604711928203fc4a18aeb15e22b6c21a84a7957e1554560419d8e22129c5768aeb033a129c575874d0e221d2c21a8add158612942d28165094211e435f849f14aa25dc52b474d894e2bac388894115ae2b6c3a58434833b2b5456d819d08691d2e55f80b315811d26677860919e11d1e4a586d313f21b5a0bac17512891d16424854509391cce1318267055d1ca64a8846f12a204fc1ec471d9066282c41c450f92a60fdc49389b30a1d1c664a1820b00aa03aa2b4cb850c7e2e1a1b6c36d055d018e03180310ad103c607889428e2f206c41189608e2b254c4d983f68d7f1afc53444a7894e2bd222ac4551b611c4e22a8dae8e23129c57b416582ca2a522d2c5a515491c364a38509128e1a8c33f42a3993e0a8c650470597ae1a9c5ec46eb99de204c67846e98f0a1e0c47384cf128a01344a046cb8c9a06bc17c800505751b1e60a820918251b165f28bd717b226a2361cc9f0f623282360c81d12c119864a080cd1312032a2b8c7010da115762a886d08a1f1d8c419441b91f6106c4a844bd84860eea256c13f0771128e407880b12c111ee285850f08e7250406a897501a110be4a7823108a60e5a104c705129608243868942837706f40dd82ae885b25141fd81b102ed104e2e58628865f0cbc409894c87db253c1b483ff072d0ed61da895087b3108433043af85f612f2156c9470d0627b433f41878f961f2415a40f5928611fc4c180f481b30c4c187895e81af327c1568ca0817b20dc507883280170f6436083af07da10cc5998413094610bc0058187085a11cc5898b01162a2afc23d80d715822afc5818b0115222a4c05e855d1281035e54c8aad01b22b0455f8b0316022a8455180d70ae2250a06ccabb15522ae45678ae301b22be2217c42f159212b406e8ade894712b406e84a315c62bec0058b148d8305845ae43d996e22dbc3608b5f07b22d82360c433165e131c27384b582c22d6a219c4b50d82129c57d843309462b92360cb11094e2bd45758aed161e2c0c4c88b00894f10cc5708adf08f610d620a8ac4886710542178aca882b129c36086c3086610d435f84148d87059454b46c18b4a2a9a35fca6509c2299a35dcc21000e308a35bcc5b000a317235acc690ec631aa359c6b3128634841a98d1e8d67347c4398d208bd317a44a78d8511d2360a2f4cd830806361222ac9551b5a11546d544ab9b960eb46e644a99ba600246ea44a3885e2b3c25585a5085a2aaa217c4a9085e0594251442f8b4a2aa20b2ca91128e2a4c2178081128105865a8816516a205844a585e916a505964a28b5302ca254a23ecc4f08fa25441228c4c8d63172c37d86988b4b2a840498aa28b3f2c0458185a50b3e0be2357c2f90d1f0d1c15d468d86d608a41d0468b847a098c10f46898e521faa343c6a30d421492342c681128d0f766b383dd1ad10f366b383cd1ad10766316822303b20be233cc66d0d6615d233bc7e1129919be0d8895e844718a4111862c8cdb1adc35d85248cd70ae415882ba8cd31c242e286288ccf33bc67885d1104a253222ac4550ca6253a05ac301016a0c1a330c243076117de2fb894484430884126862a8ca7242c4a346518dc61b843738941128a012c067463387860f1415d438187020dfc157440587f610144af414b8f7e1f1417c4149800a052c0a4825683db250c2c081ed0afd188e3f1894c8c3f224c4a7461d91f218a2307cd67118e35a22b1c5070606122e410882705f1112641d89e71079100e201895284d304ac2b540b784d20fda01ec94f078a04ac1ce403b9286023c05b80f080730afc224403390ba21a44b0402584760c841814023807200ec4a0894512aa008c2b189528047255401d894500722504011848b12a5008e4a180330046009423f803d01e9158e24485630dd2252a245c48b0912252c2a286e90bbe1c1436a460d8eb60ad2305c5cb12a1182640b881505f1181e35789608ac315842c345ff97162e822f9c86b107d03ce07989428be3252c2ef86da8bc71fac4a645db8e8623e42b345d98b8a1a422ebc3e312bd17566cb835d1b31174e3ab883a8ba333bc18b8cf08b9f359c6b488cd119e0be22d9c20b01e916ae07a89428a430be439287ea81df250c4c080ee8127024c29089428b47330c66b455f9a560d6c69640e79b6e16ca01ec03b128a00e44a085a3007a21cc29080e70abe25544a985638912122c4a585390bbe14fa2afc55f0ac2158c2d5458b8b1637022d9c58b1b7d16762ce894c8b0b230445f89608ac727442c242338466158a2d6c6a10d3516ae2af85610b05158e397894e8893114c224403d8b4600ec01c8941007a251442685630dda251a2d1c9831285168632e85a68afb246c2be459d85da26b4177459b8c7218f44b045979ace0f1c6b445958f4a27543d1458b9b760ea46de45898eca1db43cf457d8b961a422b1c563128115ee29d857790d620da2bac7ab0f5a25822b1c56513ba158a2b9c74512a115be4a285f513ea17ca2b6c73b0f3515ae1cd89ad073915a609f84190319) (ReplayFast.packedGroup 6 0x15d43548524912f33ec67e85d119c633146674895929a211c31148939296177c37086d49123252c2f68559079d11864a883c108c20eea446c94101aa25f4067485387fe096c1fb47e192a211bc09e83b08fab01fc06847d39a8e35723e2cd471ab113ae69d8d1709d51f066798d048f7f332c67247b59996337a3d9cca519751e7623e8c8e8ddf31ec64746bb98f6325235ac6bb0d691b465ee8bf28d972f745fc46c7896e2f1a35fcbb1178d1ade5d88bcc85030a045d0416182c22df2357cb6516f917a60b08b768bab2d945bb45a189e21f8467a44f189d21f5467044e989d21f4c66644e989721f1465e44b989421b1c65344a188fa1adc648447d88fa128425c84e9188911f623e8c7c8943132425087c11815132626487bf17e9132626387b517bd131e25b87b3179112de25b879d176512de14086bf17450a0615c84c9171901be00c801b0006250c27c805301e60a0403742b982c212dc5bc4161895e05845b342b185721edc3dc82b10d5d11d632281a70d950eb64a585ed0e02153436843578bd621e41a185c70b5e168210ac6ef075a214c4768907125d084e10a821284930d5c124405d86ae01720e0c4750381105620a84c688f3105457884790bd22c22257c415095e13c457944558baa11523f1c7e308a91f9e2ea87e690f71f8c3f348759aca35d2439cd631ae9216e6b28d7290a3358c6b948459a82354a416cd411aa120a668784ee904733b4680481b99d6340240ccced19fd205e6758cfe902b330c66c4813993632c2408cc9d1961203e64e8cb2901b1394643447797fe11da405cc0108ed1ffe5ea8be88ffb2f4c5f447fb97aa2faa3f5cba91779002e0058b9889cf002c5cb44c795e212ba20ac4c7082a2b1a263cac315b912a66e184a8896b370c6e3419d833a2e0224fc19d16fd002e0ce800b170510ce24f8b68833b1fac25a84e7098e06742198b308fd7127c5b647e9893e2daa254cdc50951162e6dc858a88ab36a422a47e79b4e1152389cda50e251f966d187128bab36042ea47e39afe17522ddcd7d0b751ace6bd85ba8b4b35e42d244ef9a3a13ba276cd1b09d9157e68c855f0d6634922afc55f1a611f8666e87d599921f4e65c87c599461b1e64686b788fa31e2272cc4b09c9138e62484e28977311c25d46b5988612e223ec4e90d6a1adc620847d18a11ade35b8c5e8d6b1ad46364477982211da258cc0f0961129660684a48d77302425044e98f8213a435d8c070d8e305a35dc6bb18491f065f887bf97b61ed65e287b3975e1e765cf86bf971213265ba84b782c22d8a257cb0708f105862f48161099212dc5948b05095d05860b08b548bd32bbc278cac315b1059652b8164895729540b244a989e212a42558dd0895312a46ec44f189e217a42558dce8bd312a46eb45d58baa36542f48d8a8bab17546cf45bb8b76364c2f48d888b7717546ce45a58b4a36442f48d868b4b17546cd44ef89de1acc69444ef8abe34d2276c4ed0d66349a276c55f1a6513ae27586b31a4513ae2af8d2e89cb1394275847d18b113ae35b8c6689cb1ad463a44e389c6139423e8c5689cb1adc63244e38d6a31ca25dc4bb09c611f462a44e38d6e318a25dc6b518e112e625c84bb08fa314a25dc6b718c112e635a8c6e88ef11dc25c86c7183d12e635d8c2c896313bc25886c7183912c635d8c2a894b13b425286c71835129635d8c28894313ac25086c71831128635d8c26893f127c272819d165a12ea24fc16116b111e623c84e3097212c4595447982c22d5a0b2c4a50b4a05942508479093e1afa1bcc5bb128d0dbe1bc895106de21ec4a743539b1a106c6c7416790e60d4c4a141258686059c09c81248d8333bc67886670d811c6e000875f0e7a1c6a344c94d10321a22345c94b0e02157225ec95108d212f230ec0010d150d9e1a183670252049203cc2fd015a023403c426980aa138430e403980722552113c94f078a09a210fc001044e0d9410f449989322512108c2090421124e00284928f1319140d38b031602164c2c686cb02222502248c30713620c2204ac5570cbe1242036c07700da0c12038c071012a0c12387c30b13060c12341c83513ca20f2340c9470d06276434040098e1e002447e8871126503be07780f28ad715ac4a740ab868e02aa1d8c3b112a119fe33f89468cfb19f44a345fd8bfa2512174c2e912991e1e000871a86bb0d7447f4781912a253a3bfc8b512a10ea61d489208ea700143a9477b91662542068c0d1128115962b289408daf1b5c4a546d38da6252a3bcc7e912991dde3f2894c8ecb000410f47518fce25321cbc397129d1d3e1a1812485cf0b9c4a642eb85d62532176c2ed12990bc6178894c86bf0d6c1af42ef85de25322eec3590bb90bee17e80788197032c4a040d581aa2502066c0cd1281033e067894081a7034c4a0403785f600da12bc00504ad0e7e1cf894e872b0e544a7439b8736253a1ccc399129d0e761ce894e87670ecc4a843bb877625421dcc3b912a10ede1db895082ab0d640aa443786ba10da0bec17d128905de0bb89448b4f000c037417382e625120bcc179128905ee0bd894487ef0fdc4a942198686169a003c00704311d3644b894e8e9722644a745f98bf225122fdc5fb128917d62fa89448e23226c4a746db875a24ba36cc00912651b5636c894a8cf719ec4a340ed81da))) (q (ReplayFast.packedGroup 6 0x3f44af4a23857a09044704a21822a0aea1a0c33706821d5c22449c781ba12bc4f18aea935b23e429789c70acd10d64a7872108690b9e4a682e7136e0ba242bc86b0aa220ca29fc5510a7d20a61ac82f88fc71b544f385808bd314e42c0428188be2dcc4a089ad15ae17a42ff89f505010d4e1a987e289d7215c41444ab8956215c27545a586a616922afc8570abd1fa622f87e88d6b216435a447d88be21640b2847d192912ee42c84ba89c72164271480d90b2203224fc45f093d10ce22f843282c3059422f8160833b117c0ce44e982ca216422f84e919bd128622f885902ca12823cec16508be21643ce46c788be059436344c788be059426344f182ca216422f84f08973059422f8859097232ea50fc16508be17a2264c45f02ca132250ec45f02ca0a0215cc45f02ca0ae2257c45f02ca12ba06ec45f02ca037225bc45f02ca12dc5e647eb80161faa43dc35310f511561a984548fcf0d4c3f345bb86a616ea359c3530d6521162558844905b12ac41644ed90ae13b2277c8571a2213ba50dc4ab1a791cb62558d3e8a7b14f42a082b484671cb4119894c9433250407c804501a9267e09e874e8d7b0904180403582ea00d40bd45718ae2252a35cc99f07ed15ce35e86b905f1091612285729403034c4b980d08ea31ddc500875093d725142fe89eb0bed0ac664f82b11941274642489d08647137c47c879a86370c6c191895e810302044a3458d9606163458049b3929a331c2e889b2942f35bc6b8860f1aae356a376c6ed0be928566b386ad1ad128360b2845f057215a42ff4a0b92a6101c0ad83f694130a8c502cc9318ee31fa4fdc3531ac2120443a87e70d6625d62c5895d8fca039c50346938d2627ec348465b8cb6251a273c8c707ae2542005c45f09ce25745b984cf140a002a4aec49f0015133e4cb8b5e8957254c69b836f1a71117e59284ab164a2c9c267845f128d133e09689448957253c1bc8b2686a70d4c4a9416582ca26b44a084cf095521664ae89751299215e68a8d1310ae21644a04a079b9212a2502c433033927de2a5851909f9053e4a883b1076a053c1e049f58ad22d824ccc9510486105c1d848db8b7e191431848d9929a1424413867683d707ac0f2857e87b30f644a846ad91b6236417c433f86720cfc4af422393321ab415d40718f42088c292406d80da01c406a49f38126147c18249f182ce219c18549e984762796188870e93c72c0c07f8b008a9f152c2a782b493bb015c4ebc03f006d160e2c181c30afd27462858622939b23a44eb88ff928e1a8447f48e9928e1a842da8684880723a4201456f928a239c2db856e8807100c4a749cb8452272611f87648087010c01b49c78e7a0ad2125c24b0c5516463198546810b02144b2458f8b22163c4b049c581420aea4dec52505f21c9c3c245b188361e7a153c2a7057512664a286370b6212644e785fc87f30fe44af49bb8c6e0be2240cd6f1ae2165c6aa8d5a88af115c24049b3999e11e66718cf6882b251c33e89e90cfd037620a80dd08f126c603f8898935b12ac0268164935731fc649499d9ace236c6b44999929a01fc18a859c932f2e140cb8b86932b33bc1938cf09323251415d8899008a05f24c7cd491ab526364a1809101d5071620985cb0389262e5c2864d170d261e5d68bb4930b03cc05a84f8930703e44a1448b99de122c6784981843a085c3a8421b8bc6086c311497f810e02aa4bdc79f140a1e824bbcb850c8a2e1a4bacc3d046630fa42bcd1310ae34524aecc3d0e5a30fa1e0c3c112b925c627c80ce838b071431849698d3e25a24b7c4df128524d6350893484a3094414f896092db020428580cc82232c0c5808111022e0aea4b5c5090a4925a6352896092cf339c67d496580f60bea4b1c12312bd1cd629282f90e6a1e92197c32f057525761df895e92b71a8c17c4959976a2f2a4abc4df0bb5252635185170d2d24fe4a1886f1286147c26f857e897f12fc1d745218b7e1a8434c41d38efa074c3c2450d929a143428385090a4124f64a6872b1212188a486c51b09f915964a08855099a250428586ed0ac911664868459129924864a68509124124ee33d82170d09243e4a788c3121d108e293842292731e8c18045f18dc217c249bc2b5125e0eba49ac5c30d3120161228805060105f64a28177132605f2356c94d045e0c4417846a98a4a1ab435449338bde057c1e7493191f2104a261c4c3075d24be2f685eb056924b60ae82ae8f47024c048857e8df31be438385848bcf07b426881d7118507663cd879f04ba07622f2c5e70bca0ad2211c951027e11bc39487a30f3e091421183b092570d642964929929a14144848921929a1cac44a45ad8b8616b248fc2f90a4a1cdc3d2490f929e1c443a587270b6a0be2485c84310961612483c6870a4a23fe2da867c91f721dc43c82b491df1c843c348ed8a2a1a8c475c69b13e61a5a38dc71f0e35067e43b88ea833306640cf852c9187230c46282f8883b10744a048eb8e461c6a1b6c36b06d923964a688b7113201fc2ce48e1844a1d9246fc2410ec922f60dc81b7055d22ee114876491731be436f86d6916f063c0c9852c916b07dc0fe86d6916704e43a7489d86fa0dec157489b82e626740ba4899831e064c15d44598ca611644a74169928a01240c98178808301040b4803690af0d0442b894c8d53) (q (ReplayFast.packedGroup 6 0x2232548c94b0bd61a2a547c95306e60fda546c95306c2297620083f6877b04fc1de4a51861601cc1804a07999e33a44118a7b10a221ec2c58a0701ce1f943598d6f1abe29945408cfb112e1bac66d498797ca1b1438289869407251c343868087ab0f5427382ba86df0dbc4a949cf8df6198c15a85c50d351ee664f87b9194124fe2738a028ef724fc38489428bfb25443bd8a130efd17c6423875708910f1e32a894b0df628ec4f385f0874f35541d38d56854f359c6b488cf078d035e64f8ca101ae0a9a2fdc5fd139e17ea51ac397025b04b44a345238c7218f42914a0387aa29424dfc09b07750fb64a783ed07fe027c1cf49a983fa19ea4d1c951027e29722e9c8630ba5260e4a8813713051bde36f86f70da9052e64f814b194124e64a884210a612116048834b06011a5648886a50d291f3660281fd18050676422819d0a822dea0cec19d172515065c28b8713462dca161ccb7196a0b0c3e6894c878f359c1e38d688987150426145938b26166417c492b92961bec2f783ce921f121c4aa453192a211ac298475d8eba12fa483c16313991e064a0833d009619823a5c94f0f02280c3a5454d81260914403834f060115262a4854d05691ffe0ca819112bd0f664b086a5120619fa1d9c95107b2108412189bf07651fee5b086af128a2e3c5c8899716e61752397c70b10d21be648b86d88da71c7c0c387868b7733dc67c86eb19b61ed20d0cd6b0b75066e0cd81a10a590ea648083a88c3f1ffc3fd8bd717b22f3c4d48bc0851f187c147874c8ca7154c3694495921e253c461865313da24243a684950e5e0be449582f08bcf250c37c85e6905b11b449c472d920e251a275c4eb0e5913be277872c897713bc41644a5894a12ea24fc49f172521160ce8b948e5b1cb44224a1b8e5a353a272c55f19e63422271c4e310b2139464446f389c63212378c4e31905157e2af8a1a89db343427646478ba22534245864b0c8e1b022aac0b30aaa250a0fec6f1128e1bcc0fe89408de3251437889468aa702cc2a9894292ff007c4bf49dd928203e452380d290a7214c4a947e38fc6252a2f4c94b0e0217a24e6c0af13b922ee4e68946900b11c440248b98be2252a38dc8b9129512b63e4871a80830984020436586ca090445d437b92a211ac256415980aa0562112c37b0449288e12f837514451ede3e88a348cd71edc33587b910510f4e6b38d69079a0f4a1e3c3e7078d0dae1b582bd045218723a8c75112991ae635c89529517196427f851109f9067e3e4819e8d5f1fa435747d58faa2502544c48f12a52a1e4a1808701e102ee32c80ba86ef0dd41bb82ae950b0e043b24a8386e62542540cd0b09d929fe26f86288caf171432b825894fb253c20483bf073d09662d782188177141412c40b3816602ec4a04979928603c44bc80f294f713ac4164159815e05644eb4a798c1e254253bc2b9143a17fc4cb8b7294eb33dc537ca1b1a0e157a50bc663079d234e4698d68937718ec4dd46638cca198c15a4105803e00745818b01022204144a0858d128526d64a78d431a92358443a887b0b16281c07387e5142e1aca4aeca71093a211c53747c1993e26d465044ab8f8212aa3e9cd4b1ac227ec43a8d4310f61f4c2c58d7112b929c63e68a7094e702f4538c2bf129929b64a9840714d92576359895c93ff252c25986d313fd29be15f894c8c1b1d743064a6d8bde0fda535c86b09be1e7a246c48d124e252a4f7c94310d615fa4efc94b079e277c36a46978d2e27bc34a445988b2251a101c943040603c2500ca0112811bb65e0870517962f82266c945099a1bb24e3c94115ae271a4f0c83d13c220ca4e8c9d1129925fe27c897e8c5f0ec405c83b88b83170447c862b13f218ba31bc6370b7e18c2162c7cf0fa20ad212cc7d10a3a13f2112c2c5044a09644e443fd81f603f41e484f887f30ff41fc46c597ce1b145e08bca94d30dd446f45e1844a09ea260c4dd0bc213041d743d387a6257a29fc53f1295175e6b38d6907ba175a2dccbd70ae62f620d6c1a9035a257a096c12d0b72251217dc08f05f5291e05680af055d0f1e1e383e512a20aec4668a4694cf342c6af84ed14cb1cb46a64a6384861c3a530c091135d297e37288e30db5214e20f885294bb254420c83b094b7254420c83b887ab0f54463895094b315642ab82b49313253411782ea81d703ac4c480ec94af0914387473f8ebe1e1c39d873f0e1d26be18389af060925f63af885685d72534178897d05d50d6e1ad896094ab02441834a5380a603ba20ec09112850206040841c949b25142038a4c94a31ab400182ba947b28f44a54a4f80060c8415d4a4d809605d2525c05301e5292609d83b0948f000c17c4983813e0ed23a0c7410f0d176e43185da8ab7156c4c18a00948b1514426883494871d6c4774a41835206b406c4a3f909e211c1744a3b9476252a373c6e30ab6260c3734a3d8df622424c1c5450aa2260c4a04a3b8df6224a373c9410dc21b9c4a28045019d28e64a2812d02f10e8637086e702ed0de609583c5074104b60968379129d00b6519802d016a0aea059c0b30aaa250a51bc6c3195128d62a5890c9467250c07b808901e101d60668075019d28c65c28b87034e06bc15d4a2f869e28b60488300813b05d404e817694571d5c4268836945317342e583b4944f137c2684a2581f6) (ReplayFast.packedGroup 6 0x2a041f388cf14ca1c8c55189fa872b0e6c4e083948b3f2b545b0859f0bfe00145034b5b825612e251bca3715f52d666498b4282372c0c08d8b00960b2c144a14b578aa607d41e74b5599de33c418e8789864a257a1d1c5ff01661e245c2430b874a0e8c1e2830a96a72fec25843d59ace0f546b44b518caa1b8c36b4829864e20a246fc8df055d2d3e50d89b48d7b11a415784f70d792d365c78af68b3f2b544a08b61128a17fc05989770b3d2d2e6a18cdb19ce208c53d894f199e225c6718a811a861f4c5328d671ad226744da83d70e4629d259ac2cd16692d26044832706052d1e23a8b86968b14144fb4b4399522bea5a0c3590b252cfe4a1899109f2136a59ec8471677296424e4b398baa17fa19ac167066a11223bec04d00961df24fbc65913ed2cde6778cf1149e0c9418e81ac966b023c18048c5962e35a22e1c5c3118a16d435085dc966717fc5db4247816a0c04122824694ff1c0453f47138bfe1afa073c71301cd2cc66408c929053209c4144b2f8d7e2b32596cce3165732a457d8cce96532e145c38a31068e236a593cccf1a922c966718a74894b2fdc2524b238bfe2edc5e5430b861629445104b21847a0c0258fcce71046225c53d8b1d950221445328d5f163735bc58cc6b312e91c6604887188993132435a4b1787ca0f9c15d462d8896113c51281ab014618b423f4b159ace1ab46b44a29848a28a256cccd119c616ec56c8cf695b707e40bb44db811225e2020c055015e01021d7c549056a136c1d7467f8cfe19f40fe8ada9167080423f466d836e22ca294c66d0a512b1656282ae9627000452c40eb812203aa3aec4d30eb92c46380857113fa12ca3cec79d09421ecc151c2a318ed2c3e37787b2961b03ac4a14b0b89f203ba584cbd70d4e2f62381c7030db12bfe2d18afe960f252c5078aac8cef1cac33b4b05944a03d257fc81714f52b765b98a1f0f0d21562858854949f265415d898199de0c8467847878bfe27d405941a19ade356c0d089748e4733bc6788995149e122a097c12f15b91916391873d0f0d170632285c091b7191432682f88c6f236c31b817a8c5b1384316424b849e092a01bc28913020be2011c023006d2bf63ce87b29197200c2be48c99192232c4b04adb825a05ea2d6c5190b59274e3d089d30f49274639189d095b317446624ac589ee18723f2c7e501cd113e225844f12bd29de22c8909072d20ee29d88671075283639d859480b7138402d4a0795b22b123e9cadb140d02ce56c80b314ed0b0e56d87d282cb0b0c56c80b302c926d656d89b493f72b6c4fd428181662b6414047cd95b202cc50647b385861eca23ecad901661f3423e4815858620522d1c2c30b450586059816089d30b0c0598ad90f9a13a23cec0b315b21e72363c0b315b21b1a263c0b315b2131a278c2c315b202cc3e684f0943f02cc50f44c981662b642644a1d81662b6450e42b981660ae206ec0b301b917fe56c85fe896f2b6405984b68fd72b643f5400b95b2002c5d48bbe8b172b6c2c540e795b6039a57dc2c3197d2be656c8ba695ef2b645d24a878586330242ac855127919e61568a868a5319e42948574806f013c01b4af58cb606cc3a3495b8d42256a579c1290e9d2a1e33f868108b228d24b1c1ff02022a1a25cc39b12c605161cb81450735128656c82c3016612843d987c1097125d656d87e712e91ab61ea83470d592bc623789a295df1afc365c6cb09492ba643585f095cf251402589450252102c0ba4ae584820c12571c94310d6289a570c5190ec107660f681d895bf1cac524413182622b76093874e8f831f046454adb95b625446d9891d1b692b6e6d984711b69066e5e886c4833306640cd80d8916704a44594ad99736196c5ce405f80be0aea551ccf715452b4e5328d5e8ec31d7c3b082b495a325541b48acf92aa11b401c492d82c624b2566c6d10d69150e4a7823108a60e7a260c5430ec21302565c7b509552b2639b87a0958f14b415f82f2958b02cc2b489451462041453b4ac197ae079c5ec4abf825605e24e3c0b312862bb44f182b8895f0ad41628786894f02cc25789c681672afc56084a70166250a561c4df10de1e9a55ec847030e1a0a55dc86b0f4d2ae63788c96956f21344a04a0f8cba197c15a4777929a19dc5078776895f12bc06e858d15d929264a688470bc522764a8889d0486292255ac94308de02441818943048a08ec12184f9156a1e82414c321104220a255ac4e101e51e0e026804b0f052ace4a080f9152528b62378a2c9563090c2378a2e955f0c540448490955b252c3718746955702444db4aa9894a2f845fb466b993e19ac65043338aaa213c199849c954f0af41574aa5857e2a7a551ca6f1a9126de4db83009543089c54f49b7936e0c0a54fc52d13d20c1c04482ba90b304a41cb45a189c2015c3d0455f85d201dc178445f827a0d9a0b2c7cd0abe117c42c81650b423422252c7cd09491ad63e686b489631f34258480b8f9a202a23bc7cd08ed12863e684a08f3b1f343ce44b98f9a12e254ec2430b2925c64a0809d12e10bbe4a682bb0a5a08ac177482990520aea2d8c4170b612a6e11a876493630c1c1828167048a1e922dec5bd0432093431a42ed85e20bb411589b088a3113422887fe9533254412184bd01360ec20ecc86b03b12a5e3a78a9589ee14da549c941008a)))) (q (q (ReplayFast.packedGroup 6 0x105c2438489129636844a385f110c611a466d886916c210cc0ce841916e62dec246874515ae129c2ea8af7177625144a08847093a15444a189e315da02cc5db8bd10d8a002c30f8bed16a6138c64586c310261d5c19a8b5b0e561c1432a89090aae155437d840d1aee340c24183ef08360fa41f9814d035224bc364819f1aae2eac38688e90d6e14943c484a50de6325c6568815035e174415f89e9102e2abc51884c7159a32046498b4316d2339c67d8a8109d60964484870d11d21494234872b0eae25044a280fb03f2242415f833d01b20bcc39f8a5701021e8433d82ad0c06220c440869f0db60d740ea425998ee1e1408f88dd11c629bc4b48a1b0d02223c4da41a9890e12244a585f110c6336c5b08433033a2dec246874515ae129c2ea8af7177625144a08847093a15444a189e315da02cc5db8bd10d8a002c30f8bed16a6138c36188130eae0cd438286550aae15642aa8da11a06120c3f181fd17561adc3c484a50de6325c656881501f631dc63f8c9316862da4673881b112e2a0408f84eb04b1028e4a78d450a66251c5d586550e0a1adc3c484a50eae1b0c2f8833510c60b9463b804b014624bc38f81a90c46020423d80d303f2202a0d4c14d12a60fc41f983e908360fbc6bb8419081a105c64584891296121c24689450e8a2504423849d0aae120c37d85550aa2251c32a8757066a17c44318d0317da2dcc56b894315da278c4a78d4517561c145b080b308662dec25385d515ee2edc35b8789094a1b0c1728c77014624bc38f80010d9211a41cc8397074a0e9c0968129166a280c34082af0d42008c0d782bf0615028e4a5848d0fc6251c4a189410a66253c025865107420cec31682e30732028c0d48a330c650b9666d8b61086606745bd84a70baa2bdc5dd894501662edc5e886c516a61bcc005861f09c6325c4078cad102a31fc6498b4316d2047c56d42e396ba253a13bc94105c60b942268a251401095e29286e8835f2d84219819d16f6129c2ea8af7177625144a189e315da02cc5db8bd10d8a002c30f8b5309c6204c35b8789094a1bcc64b8cad102a336c662893f034e2be42cb837919ce1c8c40d8cfb150213ac428887b096a12a43f286b31ade357c50d8a6f19ee338c6678b431926320456686bf098e2f045c28b87131606ba0d3cb61086606745bd84a70baa2bdc5dd89451286278c57680b3176e2f44362800b0c3e2d4c27188130d6e1e2425286f3192e32b440a8cc5127e2be45a58b431926320456686bf098e2f045c28b871316069c0d7c1af10522ad208fc46919b62d844a288b30f661bbc56684c7170a2e1c0d38b37035e33dc6718ccf154a331207dc46912822514025809d01f60afc5598a9e81f71cac49e893f08f613ec4b680fb07fa047c11d827704ad09665378a1b136a165c42d887b096a12a43f286b31ade357c6ab88fb04b229de0cf8a58949333a467d4979812225e20d5cb8503562e1a4ecc6bb0d862d0a299c0f701f603e4299493f908e29243bcc9d90ef1236e0fc83c0913b2d1c5c24895885e29dc44a48759ace24fc6b4480d970a236c5c345dd943626d46af85971ade21d458c45b58b6a1772405c33b089d0bb64a6833d05d91b4e009800f113905b63ad816d0da5138e40584e288ef11dc271458b88ee203225ac58b09692056543881496d32a1c66a4af9950e334a24fc49f15f106760ce8af889632ff42584af797222bda238c47112a2247254bca9712a919fe20a867e936326bc4d84b6796ea252a5a8cb6712952b1e563894c968b2d444a5439f873e25322aec55d12952c46588894a8c8b21dc3224af195e22542397c8fd0e5d156e2a2855b128125fe00e897e837f196c0df4ad996d2252a529c7cb168919b61b8866c90ab21544a643c7878e252a2a3c54712a10d9615e836491672b644d943e1808a03e40c980510b4d0e561ef83e109f104860908123072a253a368c943144a22cc4af466581f603f451286d1089e0f7c1cc44d38cca147437d857c897f250c07c8a5288ff134c25f4209841211fa464c8c91ad123164628d66963b29ec67d8b1c96ef2fb42524b6d92361bec5b649158df6195436e4703922a1c0a5bac6fb0caa0f3a4b1c96312852dc63d784d70f4d2dbe2ff86b68e13246c28f870916db172c349447988f213b20c5cab30a5906260c5818901e92dae02782ba92e705ec4b981788ff71fec57b4afb99562bea5b4c5390dfa2d42328c9410096194406781f70da92d9e29c8b1096bb0f045ae453381fa253c1b1844f0a651e263828be0823f047c3c44b6584761c3a5b1c52514d52d76227839882172c0c0858b00874717fc1d18b8696832c0c5808b410221264e1a78b34873f1c944108a488733253c1cf899307312d6e420885d10792b1e28488270ea1188e22c84530c451b464a780fb01fa2d6c27c43d9958e01fc15d41d587b2251a0e1c1d5038618aa35ac35901ad0e8e5b083a312891a3e36886b48b9f359c6b485cf07ce0f943474443929e110c21d885909ed03ae07589428b1b2b544a08b61128a250c575858d016519b60ab866c96370f941cf40cd9abe27ec43a8d491a8a183c58d406780ce033256dcce714de208c44b8d4914f628d65408a6513f5157637e855c940f064456d45c99436357a12cc5c90432096451a46d18e261b424e0c7d3199e225c6b38d6919c6) (q (ReplayFast.packedGroup 6 0x250c1a780ea84932eac5da8249128d194e0fa865289632f84258467981ba129c5768ad915ad19a64978b6682671bc409944438eae1954221441b8836254a332c94115ae271a321c019002e006c4c84641995a205231bcacd0e0a251a316c95506c611a429b45f395da16fe4a386c70b7d17a606e84a715da15ec56b45bf8e0a2b322dcc17d147226a22d0c48912a9164e64586c3161d15f62f6818683b31bec4a1855109be19a40ea81d883ef0e6c4a086fb03fa07dc4f386d481af035c1a3814a8ae7094c3cd453d976a1bb2299c86512321c2c36c44eb8a7a2ab225ac96f13dd12a64a28a4f166e01140b943a392862bac1d143a7896a12a21cfc08901e50e6e4a586e30a8a08420bcc94f128a04ac1cd80a102f1093e1cf8ac705f10356127867c80ef01dc06a402b8a4a0e9a014c029005603ba22fc1b708bd06fe37d8655037d13562b9867c898714642bf44b990de255a23dc74310de0c8a23ac6cb0e0911ce26f81ec889f1374261444390d61bf44768442889b15442f944438a4a247c21ec4d50a4d10b667b84ec8857237445f871083b3250c380886b03b110a63798c96884f33e427644258d6a052a207c4f70d7a0fce0dc807887df07f450c43a789ae1e820dfc5bf0d4206fa17dc4f705f50e961c08ac4861715d42ca42f38a4a1cd426b897a85cb0d5c15a42e38df617b426c841285ab249443686f8859f276c34d429191f6290c15a42898b960714318818905f109de2368a5484b319544ad868084931adc3c4424791d223fc0fe80810cc108864978221056907de0fe81f70421088626e86fb082506be4a180ad035d084e16782d5060d08464a586550df616020eac94315c227ba0e0c1f9111906fe34d89db0a4106a637684a4834f2c0c2c98b00831319043218960829b1b8c2f4414181ba1752099cc97024732b457c412192b619f208ecb4315f61ee437785b91599032663b89d8814724bc5884065857e0364183405d83f2027459b817680b70d5c53b403b92a612244a5848709060fbc1f4814d091a25140d389470caa04744a088470076104424e85550aa2250c0d48188807712344a98487108e12745b08433033a25144a983ef07d2069c5d58bb9091a121c24489471296195408e8ad7094e1abc5b985d515ee2ed45e886c50016187c5f68b5309c6028c4a885cb0df60fc44a088470e0a35144a78d551b4235dc681841b07e615542a8894315da278c14086b70f121294379803b091a05344a9848707e20fcc1f483ef090612244a580a3034e25144a38655023a25042a889430aae15544a885cb0df6211c4a7841b081e27340d4805b0912252c37d89470caa253c4a88487091a075202dc34f0886187412c829b0eae17c4079878d0f32024c044808f0c5624c434d82af125e1a8c094871f08ea1e0c0bc403b99161d5c36185f1192e204c19a8863195a336c40a81bf00021c7c39e829118ee00ec4eb84e104d216843648687140619e4110896a807725144a0804b12a612244a58551128615544a783ef07d20fcc1f88443007604cc0a08123024209ec0be83990252032421e82fb055d00ee4a2895307d2121c244894b0be2218c2218941108e1d5c19a8551128615541f78947129e120c20d83f3029a06a421284290856092402e821300b607e40328943011e00ec123846d042101961578129112a12e4040833b1401016e4a0894500962b9c2398177055e0194079802f00b506fe64584891296121c2ab85510aaa25442e586fb128a0fbc1f489470caa35144a78d551b4235dc681848308360fcc0a6848d14b224bc1a1852f0fc6071431884e103fa06fc1ee842d01a6012c13b41bf928625442e5894b0df6251c32a894f0352109407980ef084e024c04781c10d261a6c0df891d0cea19cc4ad803905110a465b08433033a2ee425386af16e6175457b8bb517a21b14005861f16a6138c40986f3192e32b440a894518fe324c5a18b6901a6339c6b38d691046225c1f288cd14f62a045948a65098e27ec5668d490dde29bc3d988b284ef28145a1425992860d3c236809101de0a44180425790c617c20eac5511286155c2aa834f03aa1c7c3ad883d10061fcc2be893f159e06dc0dc8ac483ab296449783430a5e2b1427081af811e03ca0d4c665129d069e4a98487091a12244a3894b108e028c4a88357033e2cea08fc09d09f504764a58545155903ee02985a681a72da458f40a39b42254c2448bed129635dc2438d0309060fbc20d83e907e605342468b610866251420c8417081a2dcc64586fb16f61d144a08ad7108e129c24e85d50aaa15442ab8af712862bb44f180b3176e028c4a984891296121c2468417128a1d144a08847093a154457689430aae155456b841919162dcc2068da117da35dc681848308360fa41f9814d128e242432a87050eae1b0c2f8872b066a218c23481a908762eac07d892f0d92067c38688e91aae14943c18277127a069c040839108962894069817503f2113c19d811d0f0a221439f40fb96c210cc0ce8b7316f62b5c25385d515ee2eec4a2894113c602cc5db8bd10d8a002c30f8bed16a6138c36188130d6e1e2425286f3192e32b440a8cdb12961d5c19a872b0e0a195437d848d0fc607f407d8c7718fe324c5a18b69023e339c537881b112e2a042758a1b136a0e4431181750c6e142412b41a992a6) (ReplayFast.packedGroup 6 0x15de3b7876d0be915be3ab857687fb2514370856e87a32a0453784ef0bb90f2e1fe83cb07a2289258bc093012215ae4a187010aa212d2268c94f08a62c5c268856b02560aea268c94f045e2c6a111c94d03db114c11141d783da13440eb82f885db0bb40bb45e58b6e17922f4c4a70bd2213456b496d8f822d0a3dbcd5f10b625b20d0cd5f0341158643387b70a3615825b1c951081a0efc1db4b5f8c1a20da4bec25312f92d7600f8a0696af02c42a988328bc7086c2f1881f05f12d1e4a8841706e612f259ec2bf0a5a0c3250bc6fb142d1f0e0c38b3c8d33058c130804283df1a640f7869086bb1f0c325835c80bf028402f4b3b88861bf449a4395872a28923a4c1b30a7b251c5d5853c895f0ad439d84ae8d27171437d895b059d0cbe3a48003065d182e23884690c161a4a59ac9490a492cb6162874095df2f043828aee93d311a415f89e8963f14942ca4227866e281a061c22701852c7602880f4963317341674af3857a2862031c19300a203e402280630b4d1d2e22c874a86db0abc1b68af2953b091454e459192a20d842c84af192aa114c1b187bc95c329bc56fc5d119ed2b764a783630185278641989e1107a15544278a06938b090c1a7830c8187253c15d8633138902fe05f80c305d1290e23884690bf917964a285e50be914be26f88f90a5d28c61058059031928764a78401044d281e4a084f9140e0aea4d0c9450256063c4b5493792a2090c3f047d5836e06e439947cd894e1f520d3c7cd01662512053c243014d060e0c2818313c6069c4a144d9856a136449b449f893e2e140ce843316c22d7c4d08b8683f70f140fd49db9486250a45dc9db129d11d623a89468a0f141c4a641f783ee252a123c8bb048d12de50e84b68d6b2874518402b830200aa355c6b512a9096612c894689d713ac4a542a5854a1aaa437c86f12a51cfe39f895291df1b8c4a3477990ee23ba3a0c8770e810ef621083bc8e0f10643bc463b84ca18ea227c5ed089d05360a6894a8afb17ac2be42d58e0e0b52215c42b129d1c0e47b870295b72b7c4a6499f86fa06dc4cf44b38966252a163c2c715b5020e05680828f1301fc3c44a039406254a167c2cf0d310dfe165837e8ca7249c329490784ce241a52ec92716ad05b60b5816c865f0cbc6774a2d8036005c4714a218042007447140a788de0c0a052c0a5014e0ec238cc719128525e64bc8942927f091439e873b145a25420bdc93f129900d61ce803502f51bde37b894a933715d4019852691b708ec09b84f89137226c4a2435d91e20d72251c8f109451f5656e8a5c876f25441dd899b076d07ee4a083c309f21f540fd88da8343253c6a181a0938b08bc1cc432f99e2265419741a19a92068201ac03513890e2e4a089450096282a0d0c9511aaa183c0d04387871604ac1c382eb0abe28823eaca930faa18ca4fec3c3022a350c6778b1c847308e44a8457f8aa221ac05e44b3896627f41e7421f8482087a07fc57f01fe161a1a4c16706921c72542ca85055d2b6e03e83f2959f1bf447a82d4958b1ae4561c927129508e611c8938957f33a44118a7b10a221ec1d387e50d6635bc6af8a6515022ad62e88cfa8023005400884f708da0c0254cc167069620da29cc94b0a722ab254acb4d0ad21fea543c75716c529765b9894516be15a459c49bf937e0ec23a0c7210e81296e47c8ac294ab09143a18304948702d45b58984946312dc252430782ce218c18346d392a20aec31986d28adb218c2b64a2f99f229ba1f6c94f04620fb250cc943148e0abc02a80f49417250404e84f91119281e03f8a0085db22dc17647b98e661ee24edc74b0e22100c4ed4a03883e096c50549658bde0fda041c08312c927be4a7840110b321644a74985930a250a1cfc94301ee0e7a0e0c941015e00fc4af8a250381276e09685b702f5276642e88368e7f107c39f497f92fe07840f4895e939b100c1fb49a992961b7c37a86d69323252c497868a90df106450547bd90de25523ddc48d12a91e060fe86e10dc61e044a2461d88da28ba218c7bd0f7610c21bfc37f0c39032e4a0807f0672043c0654987976a2f444c34975803a005c044852d060d0af615e82410e1d1e2618a808901ee02aa25bc4a70fd22dec5a68bb7096e1e244a34973940e25121bac95104820dd4578496f848228b24b6cd6f123b1acc48e4499928a177c24c44fd8cbe13f223ac4c708e9136e4a180f709b523264648d6692d725cc4a24957845e2262494c94315da278c50f46ab8d561aa22c9cc770b2524764938974923325343e5892891df1cf447748e3946215a44a248d382fa027402f48958a5a0baa447c9450a5a22dc55f48838f5a23cc3d0475f8ebe29622eecd570bba2542440c4690486264c39947bd92d21ef4218486f88d614da436c86d12a91a0e423860d0d0521b64a38489078d095e3e382569017168c40b47918f2207523f1c15b113206323dcc907055d18ee3b18847089117e631d85f8877b11bc12183bc8f67254409f8a5a8f1b29bc5968cf68ef3056c54640bb8aae02ea39fc15b14b91cd643385510e39141e28685070ef10f6e1ed84368e1725442348a988dd3250c02c820b01d50d7e37a86d481fb03f41af46db9aee1aca369c13514b51b2e14e87570f621e12363c8d31acd1b164a8846913311ad62368a948d43254423486d281d7))) (q (q (ReplayFast.packedGroup 6 0x2c52030c48712a900c6018806101dd1296538895488c72d0c57d87c10ddd07ce1a781f2847f254411f893883cf250c2a58519096905560f38154888b1c9c3a98821062e2532220c5250a4e23e426b891e865b249c4da4329865a0ca43ff44118ece1dc43cf43ff8b9a172c1d8ca830d890ebe4a88137078a0ed21bbc95106ee26621d1c55303ea0f3a164ccef103a33c200dc01b046e2cf20d8c1b106350af653287b68343355442881a082df05bc51842a596e615a4486429f930e2d4a103c20b040e1bb214dc9c30a6d0a3e4a989c314050a06270829b0acd09260b3886b161908f63e686be83ab2c6c4a241d183e222f20e7c3ff12a506f640788110f82325a0ddc469154903a651389428167251c059895281a325a407489608167034457580dd0ff609245b081bb01a22bac06e87fb049216344a18b61128a196c24689a70a722b5c059865b134e1d244a18487091a0eb4548868b0c3618642238441036506ee5b985d507462b5c10887488367250c380815f0aa212d43c8886b0ef6024c2bf84c3135e25344be83110f4e1ea45a0415f9286154443581d510ae15cc26140ff857e0c444f940d1928e03fc4a280d115da03743fd824916c2265c2ff866504221d2207fc0d115da03743fd82490e922d845b985d50b3e278c4a38211050103a648886b081a303a407f828f15ae129c3fd81bb128a251c5d58bb5037a25044a987b903e21ccc0e889a501a225441a7837f059608f418680c702be2dcc02c841f053a1d5c3d881b282bf219c3fd824916c225142ea891b0a3e17fc5168a2112ee262c594852d0c121ce40af894c83671d0c52d415f8f8e202207fc28f15ae129c3fd853d094a269c5f640e992a603444a8828f15ae129c3fd8941128e21ac3a485510492172c26f870113c6251432d82a5036626940e681d1038e073c2468447090a120c0af88b5053e146452980ff129a137c47c87010f120af43a18b61128a091452b882d08c60c4418780e911c614ac2ff80070baa03645b9841103190af626f88f90acd0a963a48acf0aa2172c26f88f9128e1c0432d87571676110c56e8a6b122208d43d586350312248c37286dc846b137c47c85eb046a24ba14fca9109be23e411a8990851f12344d38ad9128d08d6435873d0ec21e6a0f9c2af09ee2c820f8c34f012208f4008414d846a2a6c063870e81a303445b0894503e62b5425387fb04920a3c0f98ad5094e1fec3a4865b01a207c44a085ef029a251a147caed0b3e17545b9815b12a507ce06889e302be254a0cbc4a70ba9057e4a2815f1296056c37d85ef16e62d8432d848d1256277c29d855115ae1fec2ea8aed0f0e0922068c94701a212344d3867881a31fec3a4824916c2065c5b985d5128e0344576859f13c60a0437186fb0cb615140f9425d944228b44f484690a5a2ca454f870f0f52059c54e42118df612344d38b7683e712344d386d681a31fec3a4824916c2065c5b985d50bfe251c0dd85e901a21d245168a2110d60a3a068c94503e6249c2a886fb0cb622445bb8a911282034403580b1015e2dac162873481a31b5c5c3855d0c0221ac26f87570f360914108856d01a22642108c46910d6137c4c58a6b0f360974594880d12b627a428a894d0d36084405e428f8aa21bec32d8953091a269c2208447090e22442ae8a910e3a15f4162894d0a5a298a126c7ad0f560a9430386a88377003c00a81ba832f1fec0cb89a717da14f42524211859221120cbc1b30ff607444a3820b027e06dc0dc846b049225144cb85ff0e9217a42228b610cb6254c20c86fb057a1bec4a98419128e06cc3b187d5032e15144938b44832f1bec4a381b316c2251432d894115ae271c2a88a6b09be21ac3d586870ace09141d885cb0e7a0b5445588b10d3a145428c8a87125e26442de821103ee18d414f83af032e09340c48773009a1dac0be828e857b2a342468487129e2ddc4a08ad702b2271c45e85510aba0004435892f0e3a24643e889e9057a1af418a80e90fc52dde2a28b449673151455645e98bd2269c4a543b188d6073c1d8460592a6101c1fb45e98df62d8432d8953091a269c24387570bd21fec12486050aba277c576894115ae278c0d34aef8a8a218c51546058c3618145b98b87167121564a6818710a92b762d684428e93252c5f78749094906ee0dd8b77117a14f2486cb7b1699130e4a1854909860ad241fc1870be11c46388894e837b06f40dc86ed8dda2dda124c947175609242528aef03662fb23b2c94d01b20baa29dc0dd094e2bb429d8ad68ebf097c3b244af8aae15643af84ae8ac3007c010801b129e114c56e40d18fa2243404081db10ce07f42b080d1109e1d5c41f40d1928203fc0684a938bbe17bc546894491a7121c4aa487189be21c447e85668c7f058c5464113836218fc4a240cf81b214b40fc8113152501d6067807511a52dd624389548d43254421086a0823b1aec08e4b6b81be038c35e4b5f9482169a46acbcf17c9234646888d512c12cbe3e68b2e96b325544a5848912a525b664586c316b104764b6811c965b2e145c386490c9e258237ac6f50db92bfe4098afe913704b444d41d592861bf40ea4b1b8092064c0bb4a11909a174a4f6c2f912b6145c34e476f856a1834596474d9b422afa388c71113da1d322fac837142220d22eec84d16bd133647385b70999) (ReplayFast.packedGroup 6 0x9761f58bed12962dcc126821d03ca076c0ef81e302a606d43bb8c8b06921dac68180931aee36844aa887910ee0dbc4fb851d078e2bb44a28b610c0e1d4c23486dd091a2c1c495894115ae278c30086af03362d4c12e876b049a08740ef895d12a9097628f8c770d861d5c48c825d0ece1f0c3788ab90c82174435a8301198e31fc1d58c93151a2d0c667869d1756131a28fc9450c0a0eac3b3830089d71d5c39643eb92aa12244a9421d92aa23ec4a98489091a252c32a8a3c836b1d8c3bb876b049a254c4aa88ab115221e4453887714260dbc1f88489091a0fd41f5894b14b2251c32a89a9043a218c28e85f50f361e9428788fb10961a1c3f781b5075212cc37f8574843b1dac4aa848d0eee21dc43c89530912252c52c87b712ba1b0c63b8bab0fd6251c32a870517da0874663894d0ec6322c1a48d03049a024c6bb8da11156229c5098cdb13d211a42e884eb12822b5c4f18693033a187c2c588130b46205c3e681670af22abc57685f711c62d345da8987078e28f45a98b6111f62ae40d381db0a22048c554872d19ce31fc4438cfb1926350c5408b4314f6149c28f47cd92aa123443b887912a612244a58a59128e19541f583f507e209341b7850f03ca28f447d47b7928e21dc43c876b12aa254c244894b14b20fac1fa8485091a120c10e87630692093404984eb12821edc41b895512a612244a5894710ee21e452c83eb07ea12142468483043a1d8c3bb8349049a024c45588a70f6e1dc43d244eb92aa254c244894b128e195443b8879091a13aa3dbc94d057e11a44a58655060e0c4c18783c70e8e25140fe878100960b6c16b83a1013a06b4295472d91fe00ac39689b1088a0be210ec76b12a6255443c8877091212344a58a590f8608744a3479f80b218a23c3c4690486264a3bbc95512a612243bb88fb091a28f44a58655128d0896302822512591dde12681e510ee21e43b5895512a612244a58a59091a024c38e8167100611a412189b71232251a2a7c469069e090c4db434992861ddc47d878704862554234824d0a36079443b88790a9e024c2468349136e24644a34787928622ac435875706451dde4a1877712aa123443b88790f0d1e464aa87d515e11e1e2a78549128d1dde4a9848912a917964a288e70bc91dae4a9848712a91cbe41a85f5094a2ac238bc71713751a766a18cc7129a048c5878819091e29ec6748ab514de2a045a74549929617b4588424d92a6255412684890ad6252a126c95312aa0934244894a849b254c4aa8489091a09344a385ed10ee21e452c8b66849b21dc43c8a5912aa11a44a98487091212344ae8757115622b445488a7142623ec3b98947141e1a443a3809115621b94015854913f21cbc34e895b049a1daa10ec5ed091a2d9a10bc217043a1dda3bdc487091a02f22f2c4c50bc91de60b3886303751dce43187d110651dae22289b085e7218c17946918df61a423b3c16706961c723acc4190fc51d565e584b087670ecc4a8406780d6019a29fc9270a7d037606e8b4d15ee15040a047538c0e2dec57b82a516c205023a4c6af166615a45b0429f8fd60a7a304c6b70dba187c2ff8608843308644a540cf819e25020b0c60702c11d066578af88e4f32bc5b44707995e2052379ccad16d106f637981bc8deb1bcc64c46f18de206f2377c6f11931127e24f8bb88ddb127c5dd400b893e002a0cec19d17711b760ce8bba8d6f067400541a7834e1ada35fc1a70d7d1abe0d38bb6894f129c3574693894e1fa206ec0dd0d5d178e2f1894c8a93285c4a544d98cba1a4a25bc54909b111d625b84748807100c4a646c596ee252a31fc63f12a5182e4828a5e86cf11b4305402b82e200aa0abc15706cd1aa64aa846d03720b3414d428188360a0233cc29b12a919de3aa87788ce31c1c4a9444f8eb2113a2fdc257129914fe29f89550912254a2eec757108e061c226453f8bba2b5c30085dd15ae129c2fd87fb0dc2177c29f45fb97da177456b84a70fd206742fd8bbb08ee2d4c5d589868c032fb425387e9033a250c57685f713c62a542fd84770caa2d4c30081a714762d822eec9550bba12244a9464d858a1cd231bc75b0f9e1d022eec54517da25542ee8ad915da03743f4819d0bf62eec23b8b531756261a2eec6e30c6e1b8c5a887470bd6197c4a9886b090e177231bcaed01ba1fec2ef89148bcb251437085e48c6b2eac4ac429f8c3e0a7a304cb5308ed0a7e14f84768c0f03743f4460197762edc0cd43b3827e0eca2ffcbc10e0a23522fdc00b1776187a2fbc94315da278c0b041a3966e068c0d28b548bd311b4048802c8bb31bec2ec45d588361064314452f8bd61c04297436782760d9a263c4c70c6d16f66458c93146d167e42685450be916362fd89448b03015c0774573928a253c094815710b2255c4b54311862225322a5c9a109f10c461888988843317ac10c86710da90db63df85ba844323e41104021925a0db200dc021003514f64a182bb09f2013c077453b8aea00cc3d241f3920e07ca201c9090ced0e5e2fb812d08060e5a295c94d057e2252293ccdb1365147e6a18a65065a29bc2438d028a331b544f38580891f331c4a687bf15bd034e3618c8b18ee1bc464b8cad102a336c63f8c931686034c493848f1295145632a86df0de90bce3ab82f28987195437e88ec896b2e145c38a2d0c9a)) (q (ReplayFast.packedGroup 6 0x131c2c940c1929a251402582ec817f0b9c05f80c102f9073e4a68453062225144a181cf09fe0ba42a588b501820822367c6c3024514362868c808d9b253466385d11595144e425860a89ff253415f833d0096102c1788643111d13f628984ff09f91b2e6b38d690d8e285446b858e8cd70afc29689ae84db250c4f480f501ee13e409ac1350eb1091e4848c9f04da09ac123426d8562007464f866b04da1424351825c8d7f1abc51d8b60831b10640ad818c8d7318642ae46ab97821afc1e38b608b0b242c30585848d030b14340469d8aae1dca345c36f078e2d8208ecacd02390ea648883a88d032a2c15a45fb96de0cba231c463199d08765bd821c8bef246c49a45b392d20b3a0b7c13902de1d3a2d5c2c70f710b9626e82e48a1b143456645a582ce21ac4c6456589de03322a0c115073114f65a187268a7308c4229855e8a4f253419e807d05d10d26214834880f331fc03c451f96662dba0d0ca8114de29940d04169928a253409482f102d214b203cc6f500f1144624389528a1b2eac38944eb8ec6106454744a792a60da439f437186e22162073c0e71aee1692178c94d0462114c1784499868a1142174c94d0462114c174441592a20f141b1813708d60ed2156c943010e03dc2d540c7928e19543538680815302a4063830284bb251c48482ad082a097433e40e98e0203a2248c5390e022b5c4498b6106dd11966818a808693048c5048740857b355c379834919ce174415e446199ce0af640c8cfb14f62a0415e445b8f8e143220ec7c9160d0fee2528af087f3218c1a043ef88ca116c4af43b987960ee21edc2450b2909ee118827a83c735144a781e30f7e29bc67e8d4914690d2e0b3834b0be10ece3758cdb19c50e164a5855116210e0e4a180af0a790db64a2840113410c6e0b3886b10c6107405a41b1970a2e1c0d581b111c50c3663f86ee861313843cf4303860626e4184402f814200bc15d403986d200e20d2c48d03490b0636786cd106507b64a2894d080226840f642a58daa277c1f7429d928a1b8424c4265801e22f4092420399021aea0fac94f06d210040c984d083c70db424741c985822a9a0d2c487106504163b18265106d040e35f8713020a227202fc1a507b500be02f802f01e504066b388d71ad103c632080570e0d03b61b782a516c1029e121846f069e2aaa046c0911389022e5b9875280f7355c55f834880f3048c3a080578f82324a018c943011a016427c80ad0b650046008848912a9009e426883a802325441b08417126e11bc4a5895500221d8c13287d500722534013894304ae2202008c951129600441a789430aa2105c54989271622251a013c86b0aa21dea008c95104860d840f180270c66105c0188951082e0d844a5846f07662a4c4aa89990b9a154c02b894b0aa62544121841706c2255449b809100c21d5c03c83650bf6004203cca4712822134493872e80af250c3808a7f0f2e1e3c24389270ef6015c52e403180f2250c0188053053901e64a88417129611bc1d98a9306c226642e68a7f0f2e1e3c03089511296105c54989550aa2249c3bd868b00af29cc4a6865b15e1009e01383fb129615444a8846f06c2105c4aa80570ec61f5401c886b0ef6253202bc94b1526249c5888946804f0fec4a8841706c224dc013873304ce11bc4a1834f1332252c045854500ae25040e5807b00f213dc4aa408b92a2129c01389270ec6250c045802712a2105c1b089370e66099c1318943069e11bc4cc8a4700f628cc0e5807909ee2552045cab70e5d009e013848512a9015e2a2855514662502013c95104860d845b1802700ae0c6c241895480af254420b83610202129c0458943069e2544121846f061a12940538027082e0d8423081e3126e26641c1838507f2040c0e480ed12860d3c2aa80f101e6072c02b86aa81db07d4427884701da25320fac4a50ba507264a081c9040607d45ac41c9929615145084101958a1ae44a58a93020225042a288ef13fd04064a8841708de252c253808b12860d3c121830d094a0d8449b80f70202253424884f712a904064a180f7069e022c4a8841706c224dc237899906d61e2452381c901e103b603f82e6804f250c1a7808b12a211bc1218361082e24dc4b1810103fe03b401384eb12860d3c4b18101011607fc076802712a20d8420b89370a2213dc4aa4511862a25342aa895104860d840f18417126e14442008385128a29a45238565128d144618a894d01162544121834f08de0c043e38327126e1ae44a58a930a2225444e4823302f6251a288ca4712820e6c4a344eb861a13dc4aa44a7890e2552248c943069e015c3a280ef015e25021fdc48912a90516096814487d7250c07c8b1c86df129c5a68af70a82065a126c4e704990d26662894d1aae1f4a197c94715521c1212ec1fd11350936537832f19ed08765a684cf01b9033650d80cd1369078e4a88417076d077e4e686ca83b722645b281b591320c6418f87fe8333251c0acc95312aa0dbc126821d07d6254c12e8419049a08740f281db03be078c17e81b50eee0d243b5809312aa22ac4538a130dc61b9437086df128225140ad8159151e120c24684850eae24641fd871d12ba1dcc0b3886909221af4234819901b204ec100818d0a2213ac27089011106266a1f5c1df03c62554246895309121d1a1b7c4891295) (ReplayFast.packedGroup 6 0x25444a7860f18ee03344a8894f0c1e35546a1894d0ba2336c6638b6108662bb406e86dd03361adc30f8bed16a6138c63b86f10b46205c53d88510b321ba40d4807919ce33ec5408a651abe35bc6bb891c819b31fc4b686f51366089c0d0408f92a201444a7872700b6253c4a88757033e25542468847106a1f2c334405192aa254c2418485128625140ad859906da023c0c0808f129a174466d89530b3225540328bed128a265c4a189e316c22bb406e872700a2151456b86af0cca049c6638c8b08661b740cd8b5308521b3c6738cfb0d86123430088130b46205c6818a8109de35544a88da118ee31fc4b689b314de35dc066405180a21c9c4a9859912aa023c0328757129a0afc4a2815b06da100424686551a06250c4f18aed132e2d8466d8a99023a213c0a882f102d2010429382310a06059a0c0c94d08a60afc4a284ff067a08c40fc82230eca0adc1f0416785ee2a12028c9530b32255404780650d86322c4a284011286056c4a682bf08a60c442a585d1091a1c143938d0316c210cc57680dd0dba278c6aa8951132e36845f68cdb00a2154c2a2897915ae19945e086090bfe1abc093850d10262d4c21480f112da205c4d9822709da29bc6bb856480a3254c2cc8955011e01944a682bf128a056c1b6848d0caa1c9c681894313c62bb44cb8b6119b604740a8833d044601440e74151929a17446638c8b0d8610cc06e86dd0caa2554246873103361adc30f8bed16a6138c40985a3102e35544a88da118ee2ae40918ce719f62a042778c7f12da26cc5378d77019901964a284011286056c4a682bf08a60c442a58483090a0164483834f06d606bc157812912d623940ca819111320ce44af808900c904765b08aed01ba2eac5da8bed0bf62ab4332408f9aee254c4a2840112aa120c24289c3091a19543938d0316c210cc57680dd0dba16644a189e31aaa25440ad89971b422fb466d8847011e059c1a783450eae17c454c85530a8a2b5c33286010d5e066c5a98115023a012c37589730bae016c2be8d4503ee11840be8cc50ffe150c1ef8a0a823b250c047834f0d86322c2cc8955091a1c9c42387571532151456b860110262fb45b0843315da037436e89e30d5e066c5a981671aee254c6818d5512a2368408e8017068e016c2208d450302173c0694115975617ea047c727108e25542468757011e154c41a87cb0f9219a2047c6c31aee254c4a2840112aa120c242848d0e0a1c9c6818b6108662bb406e86dd0b32250c4f1815b1b422fb466d84db011e322c08a854515ae1804357881303362d4c0fa804b0dd62eac4b981a7155210a4320881702a107d65f68b6108662bb406e86dd0b32250c4f18727022a151456b86af03362d4c361808f191625542468601102635dc4a98483090a25146d08c77157219040fa82bf040e31fc0d4871906c5081e66d86c3198a048c673881b12a625140ad836d0802340c6aa895112da089c6678a8119c613bc0668a6f19ee068c52780450b7507d62cc894313c62d8457680dd022a151456b86af011e136c4a9894502b60db44aa8bed023a06a410385e882a307d41f583e10566082c2eb815083eb16645d5894312a601044a2815b06da1c9c68189e315da2d846d08955118a0aec0a8846d01220d8c05a415197da10cc06e86dd0a8a2b5c357819b16a6069c55484291aaa25443558acd19020bb41138a8109de214448e8d6f1abe299402d8d44823b1b0c645859912aa1234393854515ae18044098bed16c210cc57680dd0dba250c4f186af03362d4c63b8ab90c8235dc4a989450802340c6aa895102b6368463f896d0de6016c6a280d30e5a359c6b482a7118a23340fa8171008a28e41d08258822b1c9c3ab884712aa123441a87cb0f9219a2047c59909b61c9c6bb8953128a056c1b6840112aa120c24289c30e0a340c5b0843315da037436e894313c635544a88da117da107c253885300b21ba4145827f18ee18242ff83e116a6231415d86f1000a0c7c2a28ad70d5e06a463f86f501e2054408a8303011e1ccc1a18a59033e351453d8bab10a21aac48e811d06310c7e4aa87270eae211c24688350f961f2433443199ade089c533411589b60c6408a831f036a10dc368473181ba1abc5568ad68dd7251402586ea8e4f255424389528dc71ea439887a08b33249c32a89410a8a1b8c3a34127975617ea092c2af0702049c092449596062c040c18599022e125222ec85f108620da113ccdb112e015c673415199b6206c40b8ce70ba2331403c40578de6015c39340b1803e007400b89410162089a032c15108ba0192323c6670592191a3b5c6c702022582230c1bd067e168c2304767867e1d4e6ab895116961b0c5a1437d86fa04c23a7c0bd0ab220fa35ec5f10493059c12480550d791d062928ac905f11cbe24689fa8e5b336c673881b14f633144e0894c8c8f062432346eb834616ee6778cf11042268451c83a1149e000c12c44bd8d8631dc4a289970e0a2f046458da119b62aa463f8c931686333c44b8ce307a216ec2c98acd17561c4a19fcc8b08521b3a0f4cc8b1572331c66d86cf18fe339c6498cfb07a226cc3618b4283c3250c105894107d6024415d802d097a1e240f081e906a20cfa25ec94112860fac50343638cda13da1afc95106c612f2176cc81192628da174c6c315f90b9e36f835e8413))))) (q (q (q (ReplayFast.packedGroup 6 0x322c5f68b6108662bb406e86dd0bfe2d4c55c812319ce33ec540805108d200e40598c7f12da26cc5378a1b0b321adc5e087050ffa162c40985a3102e13bc4a189e3091a36846bb82c309561ed42c98acd01a6255423482110071034e56b8bab0d55019604b8cc70ba22fb463b8b6108661adc5e087050ffa162c32a895512a6121c6818483090a12340288373083225140ad8da10b32336c03280df0aa22b64066849115ae1b742ff8b530de2168c40b80d315d635dc0728aeb1a8625542438d030ba2336c6638bed18ee2d8421986b717821c143fe858b0caa123424886dd0bfe2d4c37885a3102e29ec56c8ad70aa2253c15f83731b4205640b48c7f00f2339c67d8a8114ca0cb453789b301922b342b7884f020a090c234828d136e024c2b54105939a12545d586aa81cb1c2c5a38bab176a06a463f807919ce039435d8acd0d562c0c580811b022204641e440e599b62ad41e889b30d862d0a06fc95500a2025c0328d43198e17445f68c7716c210cc35b8bc10e0a1ff42c58953090e340c2468945132e36842cc8cdb12862bb44f180dd0df61b7436285ff15ae19945a986af024e143437880790b46339c40b8cfb14f62a045328d77065a29bc4d980c9159a2eac35540d3857e11a402c834f13d2153c531897501be039409a818a80cb0afc4a9848d08d225140ad859900ca1544066864303da213c08240978ba22fb463b8b6108661adc5e087050ffa162c32a895512a6121c681848d00a225144cb8da10b32336c4238097191602fc361894315da204c4f180dd0dba17fc5a98ab90c82205c6bb80d31aee174466d80970d862fb463b8b6108661adc5e087050ffa162c645881312a6255405f8aed01ba1b742ff8b531572190440b85991286278c2438757108e1954681848d00a211a44a2815b1b4210041b68039016631fc4b68227150213bc09d854515ae06cc5d586ab159a164c459805b07a106ce63b895508d200e40598c7f12da1c146818da117da3514532872f1a9229bc4598593159a2eac35540d3929e350c30580d3129e1cac4848955090e12340ac842b00b60542069cd5701a6151456b86650d5e049c286896d044e0f444598593159a2eac35540d397da10cc06e86dd0bfe2d4c63b86b717821c143fe858b19161b0c40987571a0626a405e87310352034c0d0c6c7020200ca0a8c8470c161d5c32a89a9093a02f43ed886910ba00cc2c28969075104ee4a2849d017a1f743ef8779008a064c2dc409792aa254c24280510b3206841218955057e0dcc234894502b60164483834f132627a4531897511320b7416c830f062614dc1d2813b012e05440c641a1928602fc4aa4105848610644a2815b151a0db432181050a5a27c20a8c96b0402101209cc7690e210316491851280a325540a8895100a2254c2468485018a04e44358599129a0cf44a9894502b6101c15f804b0aa2195456c80cd03aa2934060809d02ee04b422c845101960bbc15d8081000a1d5c33e895b0d0e10f209cc955128a0a3c062ccdb12a62d844a28d5500a203146a18951129e183c0a88c77129a25542cc81a11756073c0d9823306fe1c8423684870aa2123415f86550dfa1ae4435875710ae1e8c4d788b7027207ac3344139883e056c09c85aa839f2fb421986b7033a187c2c58955090e1544681848d129a17446638da1191621ac3618a2b10262b5c2d1836f102e261c53d8b5310a22ae40918ce719f62a045328d5f1ade35dc48e41b392a6107c5b0843302a225344aa8599128a265c4a88d5500a203140d08bab033a11b463b84870aa2123415f894f02b62fb432a86fd15b203344d4855d0d72124456b8987176a2d4c0e786ef18fe21ac2b78acf0166049c3d1890b0cf226bc22c8a910c360eb445b820713c606ca103c8bb057223ec57582fd027207ca0e7c951018a253c3078d551a8625544a984871a0605444a685d119b6331c5f68c7716c210cc35b80511756067430f858b091a1954248898716a61bc42d1881714f621446d081cf19ce33ec5408a651abe35bc6bb891c83eb255423682bf05160a3458b8300827304e451841cf8d86048a0d0cc7712aa121c681848d129a1744663894f0c1e350c5b084330d6e36845f68cdb17821c1432a87fd0922162c36e85ff16a61bc42d1881714f621440b4807919ce33ec5408a651abe35bc6bb891c82d306a45d58bb482cf0d5c25b415180a2254c05f8954818b01444aa8953090e1544246894502b603144a682bf0b32195437e88b50c8607b4427856e819b195437e88b4818b25544a98051017f123424387570afd023e4a682bf128625140ad840106da114c188854b143208a4295864303260fac06280be80a31c9c6818b6108662bb406e86dd0b32250c4f18d5512a225144cb8da112aa2fb466d848d00a2253c6a1860f011e253466385d102ce151456b86650c021abc093819b019a2d4c0a88d7708c1059e4aa808f129a1744663895100a2253c3078d43091a19543938d0316c210cc35b8aed01ba1b7430f85991286278c6aa8945132e36845f68cdb0e62066c5a984e3023a059c4a2808f1b421c9c6818955091a01445b0899715da16644a189e30caa1cc408e828f0199059e6bb846082a325541478944819b350c4a685d119b6331c5f68b6108662bb406e86dd03362d4c35b861f09c606f42d1881714f6) (q (ReplayFast.packedGroup 6 0x2a842a98545068a07ea05eca65198a02f208ac19f00b619a2072c45313d20f6205ecb270e5d025e3328545155901961478944805b24d44888188802b039400a80bd12aa12344a984870aa215bc3ab845d10d6025c0328051175600b44a780c51a8631dc1b9846916c2336c26f84230f5204546ab89a3039e09144ce85670c4a075a08ac94f02b2179c082c7690eda1c42072c015017a25542468953090e15442b7886b0eae025c0328051175600b46a1894f18ee0dcc234894516c2166466d80e512aa21ac3ab894f12a601441b98159070a137c30d832308461624452813881cb355c4d187b3039e09146b480df13a6189c21140df8f621ebc1f086ac802b00b46a1895512a6121c6818097129a174466d8cc717da31dc5b084330d6e2eac0ce861f0b1602f464586c31026168c40b8a7b128a265c6d08aed01ba261c5da8b531572048c6738cfb1502299400a85450cca049c63f896d136629bc6bb832c802b2fb45b0843312aa025c4a689531756067457680dd130e2d4c2e88cdb198e31dc35b861f0b1602f464586c31026168c40b84871a0612344a289971b4203940168d4312aa254c2438d03012e25342e88cdb017a1b0c6638c7719162fb45b08433057e01940288bab033a2bb406e898716a62ae40918ce719f62a045328bb50b32250c163809104161adc30f858b1026168c40b8a7b091a25144cb8da1002a092451586651aee049c06f89b481cb195408e8d7703d1037e63f8a6f12da26ca00ac94f02b21d5c0628953002a19544d488a3114a22fc45088c1006614ec37f86d8817b255404b894d12a60194028802d129e121c2468373083225140ad85990e521ba41de80a70eee1544463875703ea15bc4e687110e421dd438081e702cd00564aa8373002a09940db812d0e961ef204bc02d129e01944aa8953090e340c2468c7700a22d8421986b7128a36842cc8bed012e322c36180bf12862bb44f180dd0dba187c2c58813017a151456b86650d5e066c5a98ab90c82037c4a1820b0aa60fac4a9837302b60b1c136805501ca1d5c1a181b702621de43a740e5855e016c1ba40df998a35dc06f8c7f128a265c5d585fa81bf1b0c0918c8b129e324c02d8752817b211c24e87cb0f9219a204bc953017e1ba2016c06512aa254c243848d00a225140ad859908be037c03280970d86322c4a9894502b601444aa845f0b320db420084871a06123463b8b6108661adc4cb8da117da336c05f894315da278c105809101ba1b7430f858b102600b42a9854507d62b5c3328a4f0d5e066c5a98ab90c82205c05e811501ca31fc4b68227020a250c105894508be11a416389e90a5a152c5794105998a333c6718cf71aee016c1e840e592a625140ad859906da01944aa8097017e250c1058051091a121c22f8091005a154c1f58a4f19b61b0c6458bed18ee2d8421986b715da037436e861f0b16204c4f1854515ae1abc0cd8b531572190440b8d031a8a29ec3328373132e368408a8c7f12da089c5408a6501ca250c234845313d2281c0f082e114f903966628ccf19c633dc5378d491aee27ea06fc94d08a61aa40478551129a2b4432d82bf0ade213c06f81fd0e8d023e4a1820b011d02f616684a50d7900b64a188470eae11a44ae80bd15320924056802c812f254c4a2805112aa166437480bf129a0afc3c884a680cb31dc5f6859912a62554032894d012e02fc4a189e316c22bb406e848701ca151456b86af191610cc36e85ff16a62ae466d8cc50d6e2f0438287fd0b161b0c40985a30246339c40d8d031796199424681051aee016c25e410598ee2fb42cc895312aa01944a68097017e250c4f18b6115da037424380e50a8a2b5c35781a918fe322c21986dd0bfe2d4c55c896d044e336c66286b717821c143fe858b0d86204c2d1812319ce206c6818a8109de12346bb8c7717da2d8406e86af035231fc4b68ccf0e0a36840f18593159a2eac35540e592a62554032894d090e211c246849d0f961f24334409792aa0144032894d12a602fc1218953129a211c1b98419128a056c4a18059069e025c4a7872b123203940ef8881068629dc35040e592a6121c423848d093a1f24334409792860d3c2cc8953128a241c4238483090a0dcc234841902b6100405b80970aa6136c0698a63036a2a344b581291101034e223815709ed025e4a98487091a20d43e587c90cd101965f68c7716c210cc35b8bc10e0a1ff42c5865512aa254c2438d03091a25146d0859919b6174415f8097198e019464586c31026168c40b80d30aa20334248856f0dba213c2ff8b531572048c6738cfb150213bc06f8d4314ca039463f896d136629bc6bb832c81a7174466d8097198e2fb463b8b6108661adc5e087050ffa162c0328c8b0d86204c2d1881712aa254c2438d03128a265c6d0859912862bb44f180dd0dba17fc5a98ab90246339c67d8a8109de034c6a18a65020a151456b86650d5e049c286896d136629bc6bb832c820b25544a984871a06174466d80650d86025c6638c7719162fb45b0843315da037436e85ff16a62ae40918ce719f62a040698d4314ca1adc5e087050ffa162c40985a3102e13bc2cc894313c619542468da10e6206a463f896d136629bc6bb832c81cb06a45d58bb481bf25140ad864303d9034e4aa8953090e340c2e88cdb00ca1b0c04b8cc718ee) (ReplayFast.packedGroup 6 0x204a0b2c4f119f205920b0ccf709c905663e28d6c82af286c42d4153943635820a8ca6510b505265328d60828f33a467e413b99ce206a09ccce719f9002e00587fc826b002c30f41339b4221ea098cda10fcd04b66d087e4801b003417d41278caa0b9a092c4911295048629c894c823b0da44aa40e981d2250a08dc1530bc90406300894a81ff121c4aa40fd8a32252a02fc40900bd03c606981a681bf0d2419f40d386de1aba064c5411311030611488bc806300c44a940a382c22d3204fc5a31031021e205827a810710d450740318062121c4aa406382b6082c031407b923617dc59a403192a6005401883570c6e255452c8489124e021c00a8031124e020c374807a812f19542d940878a921932041c6370bb61d5c34e82e480f70054018863706ae29644aa84d30df624bc2448927096500c600a89270062154439a89550f9e1f4424480a2806303f404b807b12aa254420c813f02b6250c518818f041601644838373127208e411f8759006222f404387b9161a05bc1438a8e80f700544aa865500f6154449387350f9e1f44244808280f71bec32a8015018a034c4f3855700f6185c30c85eb0c3624bc167860d0a6610c4431873b0f4d01ee06989e7002a0364576860701fa034c2d0854515ae1a2c36e894313c619544f38a3b16c21abc0cd80c117da06a400a8955012e0a3c63b8257198e01e42a981f7129a2acc6d08601037a31fc37a80f11aee1bdc37d80590e0a25440ad80c51a061214241809f17561aac56680c9199e01ec674867106da208c1468101167d036647e853281a7255449384890caa1bec00a8a3d079e17ac16288630e39027e6b380ff079608040c88007031a1a9c58c409792a2106407e801510c6095c3ab894d023a15442a9894312aa0dcc04b813f08d60dec298820b058e18bc12285950f62037c1f080d30eae0054431895106e6106429882450b2a04fc235862f1286082c1bd815b018a188430888fd0a5216d429283470eb20aec02a809f133e0dd415740d38f36138408d4097802a095c6638c8b0d8604744f3855101fa16842a28ad70c02204c2d18aed0c0e265c4a189e302c22d3436e85570eae03646bb895517da154c4a68d03178217fc382865503ee1afc51d8b531b4206a45b0833f012e14344b68ccf19d22ad441183d1091e04844a88373129a10640ad804b080e0e2c242848302ee05fc06941218b262b345d58712823b0054493875712aa1a7406c848916cd046e156875882331fdc3fc8690822b230c082410192a210846ab8ce9157e27f41af8d4281ff1b1c080835b07a503f64a2895310d90396489894881b324bc30c861b0ad9034e4a6862f04560ca421c843f05d501ee6a18ccf00f60f541a7839e8197249c57740c786e2253a060cbc10e0a1d5200ac953002a12244aa40bd80fe0c544bf408f86d61ee2041c92f0ae1019642783370add015e4a289430cda0b1c04740518d8e040424b86ca808331dc64586c3026500561e3895512a6015c0288015008225141b9886f090e1d8c4938551051e21ac41b877109be108a020c05100ae04fc00a895312aa0dcc23485991286082c0488041010625544a98483090a16644a2815b00a211a41b980151286010402b8091041604fc2038927009625cc32a8065129e21bc12f88bd03ba1a9c12e80810a1602f416684a50876049454b812d018e07f41d08661032a0cec13582710666257c27d823b029102f6020895504be22f42418485080e012c1b9815b0f7a0fcc0a3850304ca04b406381fd0742198419d87fe8107253415f8a23058e22f415781dd0f7a195413286a708b204b4342867d01021e02032c95509061214020840706e6056c1b1806504be087a032c95506c6117c048820b027e11a445e82af0f7a07741f9808308b21a9c04081db0cfd015e4aa8953128a014400a89270b32015c56c8065090a254c4a2815b080e249c2a880cd129a0afc0608459009602740ea852d067a293409681770dfa195423480bd128a012c203815b02ee02740ea8487124e11a427588570afe12944a680c109322a7a05ec451019622641778005047603fc04089f10b060482032c487124e0dcc43787630afd015e5f68b6108662bb406e86dd128a265c4a98955002a121c32a8927012e2ccc0cd8b530b3214fc0d481bd0e0a2f045d58713159a320437a80f100ca350c4a78d031b42336c6bb828f191616f4649822700ae2a046738a65103629ec1968a6f1366034c0288945002a254c4aa837310de2fb43828b61090e19540ad8407124e025c4cb8bc10b32250c5d58713159a0a3c6d08aed01ba2ccc0d48c810b7a35dc0328cdb08661b740cd8b530a7e06f437a80f100ae339c40d8d030096253c6a182271502299453d832d14de26cc123826f04ea120c2428973017a253c395890902b20454215855702a102f615e83cd07a6036405e40d3998a246408a8766817b0d1407e406592a625540288945002a121c6818bed0b322eac5b08aed01ba2ed40d48705132e2f0432a848d012e1c4c5668c81086606742ff8b5300ca322c21485bd044e2a040ad8483080e12144a1836d03021bac02080d30a7e06f427583731b42336c36188470c82205c6bb886f04ea09cc13783e109de02f40728cc51232333c6718cf7022a0f4205ecd031b42255466d8d45017a11a44a2813b0a86))) (q (ReplayFast.packedGroup 6 0xb964a1886b08e5017e02f8a2482ef0d5c0bb416b807e05aa170c4cb0bf10b56423845a8587211c28287ec857b046c3b7410f821e02aa15cc80d113a1c945a48a51094a05ea013c0a5004e022a15bccdb0ba22c92159c6c31655009e56b802715d90ac652483b3028d0ab639e8aba817b0f7405e88c484ff09fc4aa428999de33c433382c90d82209c41088f105110a3e4b38139132a260467188e3051d0a1e5b98b61050e2512155cc8b085209aa154cce3028e2a042778a7502ae1724098427199b62ae409181e314f6214409983a7025a08e45698a8112ce04e44ca898119c6238c1388b2a851f2cac2648b30851b04b40b48238850f29d45178cef19e226543da8827113a028a13fc94712a62504104410b8df623e408541938326351209ac055026909f624f813480ab0154376421d843a1bb213dc1b104eb131c076427184e226aa139c2b10f1909c628f832e84df2194381426d9756091a135c6c3039109766458b3104b9099e101846281db322c07642658cb216b2126cad310e604cc1d3812d047208fc6b4899d049a263a0c6c25b0c0904c611c81310319098e53a820308c6338a12ec6c30a79096636181a8833717440cd424b825a263c11f4249847204b210fc2cb043d078643a81e1131d091e23a84c7190211f202ac69300aa029210ec08b0c0e087211fcd710db504c66b78130847335bc36d422f99021bd2099cd77026508ae6bb83528277190409d41e38b4604ea0e4c641102d066e383881881a7034c0cd41a996863342051c79d019101be051806e829327ac0a440e981d2250a031c6550351005e00b806282d7078c4a2401383922542006c0130019049e093894a823705ac08d40a381461d22113c4e302cd088e14f8166841f0b14107422184b6105c3c38211925a1812107c8630ec220ca105cb871442180c2348779037614b41a78a570f35082624684890339081e3cb86288403253448487c913a106ae5c28b87035619ba0fdc6390c7a1c5a051c0a3014907d6493848715dd07b627085a483d308240ed41e388020e4c0ba41e1932a29d20eec26703ba1cca0efccdb0ba2259a0eec09906ed03c637d894303ce03c20edccdb0d990766011852c83af105c54940dd95da250c51680dc83ab034c5e541cf84961a120e4c46f04ce1ccc09e8376836b2eac597406f8bf615a45848b6100dd06ce28b86a30d2d06a648d85cb0df627b20d3ccdb0ba211e20cec94b0df61b120cac4cd1289064e0568d4283231efc570418f8ba229220c0c8f705a905fe46e835c82ef067c1104165856a198c2e282ce82c32a24561415b99c61b0c595410982ca13a466285d102c1041e6b38d6907ba23141f181070211007e4aa848d1a8a254c6bb8487003e340c551415382a6254a024c2a10091054e20b8a8c82930e5c2c6413f959a080a084c10912bd01260248086823b122c323849a8217250c0ec81e7046903c6297822081d301443b5886101d103b61768cce81bb042c26340cd9a96054a064cc8b05d102c60a888730c1e355a056c59714f1029634980ec81130abc0e48ae480f7250c57689e301e101ce08b85a680df03c455440598f8e141a02bc49705f101560c7836e8063164c3df401f9a8a05244a74015802a007c12b8955090e254a00fc031129e007c08e8952803f25544a98927002a007c24484870e6a1f443e7892f0709007e00f86e900ad007e02a80150e12064402b894300b2015400a89450062253c4aa895302b610041b68907083e02dc493801f09f21cfc03d806f0aaa2db4049828d01e501be00b819112862554018894f128a121c4a680150b3e120c22985f5109e01bc05682bf00e501ee4a980570062253c0c8894512aa10044a18907003e1cfc131815b06da13e44a6845300b2015400a82bb0ae60f84523827d01e6024c5b6401f929e25342298945003e01ec2b984f280e7253403f89450802056c4a180590abe1674114807306620cac3dc812912d61ffc1aa820f161901ee4a6894f045e032202bc75700aa005423d81910062253c4a6875712a6255402b8055002a1d0c4318595002a195402a86fb00f50156018894f12a201541b0895280ab01542a88191128a00c44a7808912a6056c3218927019902260c88945006225444aa894f002a0154433855112a610640ad8401124e1c541fb850f0ec612942fa884f03d901564a88031129e01541b0895280df00745ae4063803a007c05889e080ab250c4a88191128a2534018894f12aa114c02a842112a6056c2008483120e018c00b83e1008a064c2b982a9055625cc27983ef030219e452387b9090a01a41e0806f0775018e4a689510062253c4a1895500aa10844a8835f08d21c2c1a78243167a0224319405592aa25440c8894512a6056c018894f0802249c4a68a1d083200544318c8b0ac22d8457680dd1286278c2cb8d57132e331c6a286c30eae35dc38a83f71a062bbc2448ad70cca2fb40698101032a2d4c40985a302ee04fc2358063014a1b4c0bf805507f505de5e081a90e0a143419f896d199e1d320a4c14909021acc0968177074d01564a1820b036e22f452380550559065630386dd0336195435f419192a6255424483c6831f133c486418d825a0e9a0c0c263139505fe49389e08147037426780a282ef11540b7c87302a2165c6aa41699a9205220b3cc8b0d86) (q (ReplayFast.packedGroup 6 0x13e40604013890e11b4026848306ca0a844a5895106e6009c4a88373090e0afc048846d058e01341b282a112960d3c48383b10026105c121808d062a04dc09e8b3d05a20b5c2d587bb0ab600043ab869d0329009e0658d57090e013401881610542252c3ab8863002a17b42f582c50892213456b8bed16e62eac24f8027130e2d4c11182c10682177c5b08257198e322c68185d1057e278c326869d0e3a2bb449786c902621c8439d8c77008212bc2ca82b3013e063c54084ef01c2350c229888711160c4433d893b010214942ad835913c100c6150894b002a2dcc5d5849f17da052456b80a5130e2d4c1508bed129600545b98bab04fa11dc0b3848704ae331c2e889e315ae0584242838515da24a4037833f013e00c45b083c680630a844a58015070a2bb456b804d08da121c12b8cc710c61d5c64589511756355c68182bf058e278c5b98bed0062350c0c9845300720c440db81c118ee0acc0c78a8109de2144099831f025a08e42e481910b26131c47181c70f1100c6150894b002a2dcc56b838512522fb44a88bab13c60134576806f06ca12cc2ac855308da121c12b8cc710c6355c6818091058e29ec021894b04ae331c43187571a062fb42b48893098e197450780ed058a1cec0c784490b2a2a043b88030808703840258407067a288c49681310686197428182af01fa19445478023008607f406d8281013a091459e40cb8eae218c12b894f0ac2287401c80cb09f21eec32d869d112203042f5892f058a19340008b5713c2005c17388bd009e07e41c180f505fe0d140e5814e8183196c22982a1129612cc36a855303fa2acc446852b007e03020cac92f096505260fa894a82631564431875714b20b1439d84490ee21652070cc8b18ee0acc0c78a8115a604c443987bf0266164c18f84c7096a0922018c0310261021e4a5859f0a8a1d6c58340678802012c28182f1010e0d54070806680b30d5c3b7404d86ca0a844a58945053a177c37080fd0cba197c3068059012211b4150894b128a177c1b286e101fa197c32e865b15a2243c15f894f0cf20ff40ca811b06da0af402682b5069e25441d880010486023409b813d167a0b4c16d89dc80b3253442387c703aa253c1b488d308921fcc0bd871f14b20ad42598923129a211c4a2847f098a01640f6823308b2240c291814886db218c30689450dc2177c08d85b7058a0ad4224873b0aee16521b2c2a112961bea197c0df0f82048a063c4bb065d01264a7840108a60da419e825b046210bc2a18049018e13cc1c34225882e096c1124363940a2caa1b0c7571296113c2a2841d1489050e4a78401090a120c22982bf06d20a844a5804b067a150c1f68503010e050c3d889b105be033c3c0865285fb1d5c42189d882430cf409088e282832bb4150894b002a2dcc0a0892916c20bf456b422988021214150894b06e6114c3dd8ad108da0abc044829706ca08a40fe86e107ea0de42958045148205f2146c31f056e0a321afcc7704e50d763df801e86b7024420741c18802253424182bf06e6012c19e850305e20d541088313061e070415743558bc223843d883da84e701e4139433992860d3c1658951168e0ec41e5813d09ee291c2c042739356259c5958a8119c60ce2058c9671502355c1398ad31ace02c21a9ccef00ba0bd45b1433192a2355c2cb833080af23a402b40b181620cb21a4ccef149e0bd41d7433994ea0ce2197c851085a0cba139cd5712a2259c5408ad310e604cc18f812d047208fc6b4899d131e0f5c13943298266172419442218442254a02ec94500ba2d5219dcce31502007a125c24b063d09be492826e867313bc2e4833782ae0cb2199ca7b15020cc6428832f95a60cb6099832880cf25144b8806712590a5e57a8b1311790a4e58b829705260c02195ca8115a60ca611c812d063f05841d342fd85fa252a159c14100de26ac15943198542252c00a8b731252250c4f18aed17da2eac037431592a224dc46f4309965a2ca4420868885fb1d142a284c1083903ee4d580fa85ef2554048846d05ee26ba17dc5530a8a280217bc2dd0cf1093667181610552183c00f4235929608d41c241c1881a0702098c24d15a6359c058813085472cc413382a316550bbe663833e85db1d5c47987ad14d500164a182f90e8200142708b0a85d7254454e85b10fc105ce07682b68143254409b8983076a02840b940578b1e015a16ac86b082215ba0eac5b7129a239c423872b03aa141a075c0eb0b960c22150c2eb12a507b616a894c82b716540f687a0827302940458ad715da21242bd40fb99b633140ad8138808f011c15080fa843f097c10f405980b22532175c48912a90ba64a8863306c2164446d83b6840f1e6410342e795662782170c0f901ee030a0eac2e11289039644e80e51659040e0528b73143e040a0c1c9e908d20afc51681b116521de438787a91539043e4a1818b14c50436576808b16e624a4081c1d513ea2c8a055cb73028208f40c1810280ff359c6b483dd054e0f8c03f8315021e02ac086895e85c7067c3e1417f91f21d5c06285cb0caa1bec2388a430d6207bc29087370d4a1a7c17c8441006622fc0bf40f192861d5c47c80f110d6137c292897d0f4d06262e18265126a1834488845d031103460c0865514a6183422e8abd0bda0b8c28a88f101a1043e03f832b021d) (ReplayFast.packedGroup 6 0x2442368cdb0482087c182841516c631dc1398cf11302068c5278b550fb2208427c800303fe13540034083810606e404286a9001a0e241c880810cfa085c44e84c701da0aa40d184a9026e0552041c2a117da252c00a8b73043a2d840698b53143e01bc6458597080212cc2a986c3125a0abc01f817d02ea068c1c7827318ee140c34c863f09c20a0451485d480ef3514036c21d01a62d4c0088c8b143e336c5d5806f067e10a409d8a7b090612141988a8112ce0ac4677898104f5013e150894b0caa0a841c289510026120c242808705422fb44f1894b002a0e145768b73043a0d94259854515ae224c5b080d316a603f40fe86f7003a253c48480c51a86004c4a88027009a154c2438d03026a287c04587570d86355c6628847012211b46458227009e129416682cb066a24f456d85f1125a00940d08bab04e231dc0258407023d013e150894b002a2dcc1b284b30a8a2b5c09a89e3070a2bb410e889316c2034c5f68b53044e322c00e894f12121cac6a1801319b6009c0268553090e340c50f85590d86355c662807b030e16bc02781b9010a00345d5808100de19f419f8429042e04ec43a889d14f6131c42880ed02660ac4195404f803a0a844a583650966156400a8013004e278c02689510aa6121c4a7807b030e0d0c4178b730a8a2b5c09a838515da08744498b6101a62fb45a982271916121424180fd03fa24243958d431a06287c04587570d860dcc6ab8cc5108e11b402788d900ee0904041806d18ee2eac138407783fa2b5c4f182a1129600545b98bed055e24b401f808d01ee01da046c135043a034c5a982271916350c4a78cc519b621d444e86b5067e10a409d8a7b10a204cc18f812d04722b4c54080fb12ce31dc0d184070741013e150894b002a2dcc09a89e315da08740698bed16a6089c6a1894f08da336c677827714ae1c3c40583450b2a090411d8a7b0f521ebc1578b290d6a0cfc4b38a8115a621cc099831f025a08e46b38b1507a60f2c02781ff01e902261588ce315022b4c4398133063e04b411c81e1047d021e19c8ab080db254412081fd0542252c2a285530096101c12f875f00da02840a682790dce0aea03dc6f71212252c06284b30aa61d5c423809108da0cd449e8adb0be20c0413b8081048a2094152807a8107267443a85250f0601b203dc0331052135c441404d928a0f1a013c1610542252c00a8b73002600742438365009a021c3ab846d004e2eac24f88f90d86322c2418d030ba20b1c0488cdb13c62fb4259838502720d840a0855300b62bb414f898715ae253c6a2881316a601bc01c82ab0852196c0db848514f603f4449814303fa2d8463b89ab0a7a077c540801f19c606a42c984c7170a2e1c5108113031624c40e681c709c203d4582839508ad009e0b082a1003a121c3ab82bf012211b44a5807b0cb61974013829a80f70a844a583650966154c0098487009a0d844a889e906e61d5c24182bf058e024423680fd112607f4559848500f6020c1a181b702ba1d3c1be87788107254404482af05b2062c1208a6907e226fa03dc95102c600fc4468a0b09f20f2c1f481370a8d013615f809108da252c4a286e101fa1d5c32d865d05360584013c2dd060e1d3a00ec757002625342438d030ba20afc1638cc7012211b466d836513c60a844a5801516e62fb402680830906021c645808d0d86114c01c84010f760c4432d81b7004e12cc1c280fd13be224c5d58019003a2884560812b0aa62bb40fe8ad716c202cc24f84c700f6231408080d301da12c44098ce301be202c0a3842d055213bc6aa801f078a0d5c3468229125a00fc505408d82c20a844a58015009a1b0c645894f0c1e0d5c6a18365002611b44a682bf0106121c68185d1198e336c4f18b7317da12cc1c2854514b22bb456b86770e7a022c10e8a1f02022eac417898700de204c2ca8b5301be202c3d481df14f62a040a88133063e04b411c8ad302d2355415b89e901da2ca4018408780260b1c048846d06ca241c0f8834f03e607441c0892d025e19ac0b082a1129612cc1c28553097d020e4a589450dc203f432d865f15a219e44a7811b0b6e23ec041404d80262534163846d06ca0a844a8837313d201340438453007210043dd865b01fa224c0fe8027143a10541bc8241117a24b40b5408786ca004c4a684871a06254405386c31756355c66389e3129e350c0b082a1129600545b9849f1916174466d8bed09660e142a28aed15ae022c0808a1f00de261c4098b531016037c53d81df15022b4c4398133063e04b411c823f096a263c15b803101d9009e150865b13be009c4a64067847e08ac18f80e71ad6056425a81e8809b25141e3401380262534150894b090e095a021c97700632dcc5f684c716c20f1a009c04d06ca278c150894b002a2dcc5f682c708da0afc2e884871a06004c01882a11296004c243836506ae18dc52c8161096617b416288630e3900c64a78d4508a600e43dd865b036e224c448808f17562d840598087191612e424f8ad70d861d5c43182570e862bb408080d310261a7466383110b2a2d4c3d4833f1652027c2638a7b01da063c54080310bd6083c098859306b900c6663846d129e00e4150894b06ca0afc3dd865b112602cc16381b7011e03b43ab85d109661b542a981fd00620da419e80668063164c3df801e804f)))) (q (q (ReplayFast.packedGroup 6 0x322c2ef8b61128a336c4f185dd15da040440984871a0620fc4348bab17da2dcc02a80d316a6065c484821b198a01bc19f81e314f602240768043098e262c2f18308801325441b982a11296004c00185eb0bda061c1a588470eae177c4a2809108da0afc243848312ea084c4f4827712de2ba416e82d905be1eec14d803b106a22f417d8383026e12141dc400782c2004c4a684871a0617446638d43129e1d5c3618c8b0542252c00a80030bbe2d8466d89e316e62fb40068bab093e001c30788f900120a844a5801511f22dcc24f85eb0ba21b0c64585df16c2336c5f685450aa229644178ad715da1994080825301a601bc409856716a60cfc155860303be29ec5c38a81006205440768133051900265568ad7014a065c4c38b530446202c53d802710d60c8c2b784df14d60b5463b82711aaa06644528104800f270c150894b002a2dcc009894d00062eac24f84871a06174415f8cc7129e03146a187570d86322c2ef8b61128a17bc048846d19b60d944f18bed12a2355c4f480070542252c5f685450aa2007456b8aed0cca01ba003c2fd116a1b5c55686df15ae02940cb898716a6088c4058a7b000e21ac2b784df001225444a2840714461dc41c582eb148d002663b82711ace35a43b584e710e2002452b880501c6062a013c197057e2bb4037833f03be2a040a88133063e04b411c8ad302d2355415b80ed0043037410584c6800f065c576806f000d00764a685d1198e350c3618c8b19b60a844a5801516e62fb42a2855115ae040457f8006801b004c4a684871a060a844a580150006177c4a284830ba20afc6638d43129e1d5c3618c8b16c217ac048846d19b6278c5b98bed148a215c56b866515da015408080d310262d4c4058a7b090a2eac037833f03be2a04003860f0cee054452c8133034a0c7c183831b025a06c411c84c702e605a2003c94d00aa2bb40698b53198e0cfc0ef8a810ba2350c4a78c8b19b6355c5698873000e04cc058831f166204b406e84c70472262c58a4007998e25346a1894f191631dc15982b7131e019a001c1610542252c001836509661564013801d002a1d5c020804f002601041a781f10542252c00a800311f20d942598553070a001c00e809108da241c45e80eb041a0034252861d052619e424182950506112c4c2805f01dd00365ba88bd0aa6211c2f882070b9a171c0108a590d52003438f804c809f251410a88930cba283c4698187107e1c7c5ad88690f3205ec280859b103e07ea026c0810c450106150894b0caa0a844a5801506ca004c66d801d004e000c5b983850966151456b8929009a1b0c0808c8b10261d5c6a28aed043a33144f18bed01fa224c37b86e516c2034c5a98041120601845d58d0300de0cfc214813b14f6013c25285f116b621a44648b2d098e03b41588ce315020544099831f025a08e40b48a750511013e0268d450542252c00183650966004c003836908da010422c80611a061b0c5f689e3002a0e145768b73043a151456b889316c2034c5a98c8b1252336c00e80270202204c02780fd175601bc2148cc5067e04ec53d86a912061b940fe86f70eae15642ab85530cf2120c24281b700e220bc3eb89ad19e213844b380831502007c67180ed0566131c0218c770882140c1a3814d11c501c633c80610542252c47c875701220d2c2f8830110d209142ba815b039901061508bed13c6252c00a838515da2dcc10e83650966151456b889316c2034c5a980fd0dca07f4003801319b6007401380031252013436181011916204c027840111f235142a98369198a121c24184851a0601ec25282cd059617c4434804110d224b41508bed129600545b9821d16c2034c5a98401191623e43ab8d45198a211c66d873d0e3e00ac10d811d00e2202c270878b175629ec3c1806f02ea0cfc0948082808329641a185c709ee18c41348bab0d32191c0378041101629ec041407b85422fb44f1894b002a0e145768b73043a12cc2a28ad711262d840698b530d860404645881311f21d5c6a289290ab2155c2a98cc5012211b466d8bab00de0cfc214813b14f601ec4178187135a171c27084d70c6202144b38a81003e338c07682b3098e010c63b8a2108821a8c4c283470a120d14471867d035608b40a2408599e2122c3ec85a901a9020e1508bed129600545b98b61198a336c49682af13ae00fc130817d18ee068c15980fb067501ee3ab82a1129612cc2a98015070a0244236834b060209dc1228ac7005601c42708077812211b4150894b069609dc4c28359049d013e4a283c6809b0a844a583650966000c02d801c800f05841508365003a000c4a5894f00b612ca001c1610542252c32a80130d860a844a58015070a0d94259854515ae040402780111916204c4f1801d004e01342438d0316e62bb46628bed11262d8403b82a106ca03f40fe894b1126004c00e8027009a013c20084b30aa62544423809108da242400184a5059a0b2c1a5893d15b624b4012808108be0d6c01f811e80070074484872b05422fb44f1894b002a0e145768b73043a0d94259854515ae224c5b080d316a603f40fe80130d86040402780111916204c4a8859719b6009c02684010aa6121c6818a1f0ab20dcc6ab8cc508da2eac037833f085204ec241848500f6061c41783430b5e020c4a880111916165c36183731aae) (q (ReplayFast.packedGroup 6 0x23e40f28359132214941564011929a000c00382a1129600044a187010aa222e44a289510762090c09b848510d6003e15f846d0906000c150894b0002250c2a8870115c6137c58b882d135e19ac14c8285008a29040394007854200044a589430ad6146c0b0894b0aa215245488487041d000e150894b0002250c05f8002800b252c2a8854915221772001c003129a001432d8ad0800b000c4a68cc70002250c150894b002a137c43587570d86322c5b98aeb043a022c2a8870117da22e423680390ba21eec059854915222eac28889870446340c2b788570c9a2d4c0f58cdb046a264415589511aae094c2cb82730b2a1dc463b400380060a844a5865480070a8400081611296250c3808551129e031417284df10d61d5c38d848710ae15bc17e81eb1322094c12a88710b2a0414468852480030a844a586550542252c00185df128a004c000890703a200141b4801108022b4449384870542252c2f585ed129a061c42381d1069e177c4a285ef012211b43ab844d0f861274322871f0aa605ec25f8007087613dc012812f09f20aec07782951691001e236861d05260a2c4b240058002004c150894b0006177c4a289070bd617b44a78005108e061c0038919127a24bc040800f0e7a0a42007c34f12a20ec409e835a800b2534009846d0122000c150894b0bbe25140008483069e26dc48382c707020afc5308313061e17bc0e881f10b5604bc296801b09f2014c02280048013211c2a88683107215e404a400783a20afc17b40058506169c24281ac80030584150894b0026005400185df128a1d5c0038009003a23e40008cc50bd617b40c3834b108e0da43618c8b16c2024466d89e316e62fb42ee800d004e2bb43768ad70202034c4098b53004635542438d030f86127438f873d033e154c0bd802b1a8a00a40078019087600945d58319067e078c53d8aed0542252c00a88f90eae336c4f18b7317da008417a8cef12ce2a0412680ed0086131c5108b29030a001200cc09108da09dc05a8327003220a2014c7570542252c00a801d11f2000c2f680090bd6001c2ef85dd090e1f0c39e802b108e061c24e86c90aa6067c009834b128a10041b485ef01220a5c014843b09ee04a44f7812f073a25ac05484f9005e03cc1a384e10b820012014c7570542252c00a801d11f2000c2f680090bd6001c2ef85dd090e1f0c39e802b030e000438f817b108e12743648553090a120c00985ef128a0d2c200846d06ca09dc33c8827064a0c74410882908b206b417c804500ee28e427081ce804b02a4190839901720c0a011c2a11296000c2f685eb0bba004c2f785df128a1d5c47c8001030e0d2c423840106d20244236848708be1f0c24e871f0e7a067c364817b0056009401083ab12ca008c01480f909f220a401e843b04ed008e150894b052e0d6c27b804d0c590086048846d06022d242b184f706b20e0a00ec1611756004c150894b002a000c2f785df000e00242f585ed030e0d2c00085dd001a2d840138c8b0d862b5c080881317da278c5b986ed15da034c5a9894512a2121c3e1809108da1c7c0bd8025063212142418cc519b60cfc0f18847093a154c681845f0b2e355c20083690eae007416684f7007e00844a885971aae177c4a2840116c217bc281869912ca008c270841b06921b8c1548b2904e9008663b835304e5007600982a11296005400185ef0bbe001c00485eb0bda061c1a580010bba00345b0802719161b0c56b810110262fb44f18b730dda2bb40698b53128a254424387c3012211b438f817b004a0c642428483198a336c19f81e3108e1274364883f10d2340c22f85971aae10041b4875704ee24fc03681b102da3514263888b110a0314484893d01da1a143be8081055214a41f9805d0f0a10342818a6c803300641c140018542252c00980030bd617b40c3834b108e177c4a2840106d217bc048846d057e121c01c8975042609dc57487bb05b20b7c3e1849d007600042a9855b05f622f44ed82e9007e016c0bc40098542252c00a80030bbe251400384010eae1b0c64585eb0bde004c048846d19b60d945b98bed129a331c16382bf0ba2121c22980390906340c3dd8311036e02cc5d5849f001a261c5a98223067e0aac00e88f9090a009c56b80090aa221ac191806509be0b5445a824514aa31dc4db830f1356038c5958021017a175c0fc8ab2804301d4154803f04523552004c01308da2534150894b002a23e40ef84871a062a0427780391756000c2ef80b3057e114c18885d1198e322c5b08cdb13c62dcc5f68aed0062004c236894d00722eac150894b002a000c2ef80b3036e121c681894509060b1c663875716c217ac2f7809113c62dcc5f685970452008400480ed0b260adc0ed8157019a0cb2018cd55049a03b415984c7024231da013cb391295008657682bf00410076150894b0006177c009846d129a00e405981b7090e340c4a284830ba20b1c66386c3191617ac2f7809119b625446ab859704e608a40048c76801b022c0928aec801302bc4a68453057e10041b4833d0462140c178837903b1001e150894b000617ac2f68013129e001c0c3872b12120d2c004819f125e246416182bf062e09da004c161000e004c048846d0542252c00a80030bd617b40c3834b12a2253c395800902f60094423885515ae355c0628d430d86) (ReplayFast.packedGroup 6 0x2db426982cf004a254c150894b0002004437d865509a6003c00d85ed0bd60b143068003198e211c465844880070a844a58015000200443848943078e2514001890709a6006c00b894f04122b5c01180211aaa2d842198bed15da022c3048b73043a17fc5a9870513c62f040868aa9037a06fc24184850bd618342f682c5124e351432a891b0366052c37d85cb059e1a9c5b68093001e340c465807f107a004c423804918ed00964a5894d108e1f1c01285eb125e183438f84490fe205ea012c94d0f8e211c34f894b04de1bec32a80fd0dca19cc33a80370ea2128c0e240238542252c00a800100221c244a189e315da1c145e08bed159a2eac11e40218542252c00083c700221c244a18003002e253c1b4801b128a100426985eb0c1a17b4162892708a6003c2b08a1d05c20a844a58b6d01261c244a186fb0caa232c1a78b571496278200dc2a11296195437d8a5d0542252c007801b04ae331a00dc2a1129600040088709128619541e3894503ee0e6c55986fb0b960b3c00b894f08a610041b486a700361e24061401b8542252c00a800100221c244a18655078e25140fb839b15661c145f68ad716c22bb45e086fb0b960b3c5d580ab159a10cc045860916e608742ff8b5313c6043455481bd037e005c4a7840106d2351448d81b302961a9c5b6800f1a06000c6aa836b100e1e2415384d100261dfc63b841b0096096c27a8210802f1bec32a85cb059e134c5b6826f037e03141ab863700b210c4306892f14b211fc03187390fea124a008c953001e000c00082a11296195400885ed0bd60b1401182a1129600545b980010e0a2f045f683c7128a000c0088951082e0dcc2f7818d18ee17b42f582c5001e340c5b08655002e05840104017929e35142b08a1d0802249c36181d7022202dc104800d0c9a2b5c376894315da04342ff84b11552005c663801b0c75005e5b98bc10016162c3788ad712a2165c6ab80130b7e006c00b88e28047253442380bb0c1a006c22440218542252c0008003002217b42f582c5001e19540108cc7108e02ec306801b08910086150894b000200441e386550bda003c2f589450006254420b83730bde0b140108d430802075c22980b708d200e45a382bf003607741c6883d00fa28fa010c2a11296005400885ed001e17ac3268aed17da00045b983c70caa003437685ff16a625140018951082e0dcc2f7818d18ee1c140ce8ad71286278c5e0810315522d84005858b0de2355c68181bf0df60ffc38582cf01ae1a8c353878910ea22742df801280332b5c5d580a2802305841508bed0002252c00a8b7307362b5c02a85ff16a60f1c5b08433014a182432a86fb128a07dc4a88d57001e340c00181bf0e0a2f041c28a3d09660e8c4a18aed0aae278c0818aa9037a0064361859700421f1c41887cf10560b144a68cc702ca171410c80110d4631dc5d580ab159a004c6a28889110a008a010c2a11296003c012802112a20a844a586550df60dcc1e3894507360e144a183a303ee2acc2b08a1d07f2281a012c2571299008e0e989bc80430a844a580010df6195407e800300420a844a586550df600641e3839b070a250c00183a3128a07dc55989510eae218c00b8633168d00864a68847127a19cc1ff82ce803b06a415440198542252c00a8001078e2d842198bed07362b5c052860916e601542ff8b530e0a0e144a189e317822bb40818aa9037a1bec25985570caa000c1d18a3d128a07dc6ab8951001e340c0df894f1a8600643e388310f9e20ac162894d198e059432b80110d4631dc0a58bab01562b340098d69142a21f443f81d280370ffc40088030d21006600082a11296195400a86fb129e350c1e38b6108662fb41cd8ad7014a18245b980550bfe2d4c38283851286278c5e08aed02062aa40de8003074603f4372894503ee355c4a8800f1a061b0c3ab886304ae20f44a68cc710862acc00b83d5002231dc00985bf01b20392009c22f0246080c133819b031e0cca008c373009613d4112400f890e254a001c2a10002254c2438757129606fc37d8003002217b42f5800f058a13f434e85d305e6248c492884311e6185404b40118006218c3ab894b037e1bec32a80fd16ce1b7c372892500222754479801b002223cc4ea88630eae06fc32a801308fe14d40d989130fee0c2a009c7d110c61d5c32a8013058a1eac2e280188037174c421896912c2244c0d986970a6a14743ae8012803304642ca400390c61d5c4a586fb0caa279c2ab8559001e049c07e86e5000623f4479801310861eac41e8595058a1fe43fb85d8802706fc37d865512d225840b289130e7606cc58f401190c61d5c0df865505e605c40c281b309b2244c2ba897b0b2a137439d8680801f218c3ab86fb0caa24bc39d85950d0e0b3c30a86130ad9000e2ac855713ce218c3ab81bf0caa0bcc29981b30a2e1a8c48989cf0aea2832000c9530542252c32a82a1129600044a180bf0005001e548857d0d05000e150894b0002250c380855111722514001894d000e0da420080ff02c212cc2a48a910c9a11b415f8ad10faa0a4c4b2400782c2253400880070002250c243848510d60a844a580011286154438e8549129e1c043ab856b09be0b942b788f9001e079412288fb16e204543d3400f8542252c00089430e02154445c89450eae15ac26f82e5001e))) (q (q (ReplayFast.packedGroup 6 0x2dcc37685ff16a606f451e835705c6331c40586c3033a278c00c8d550c1e340c1a78ad7057e1c145e0802103be0aa45408b2b09de2144099831f025a08e45698d4308a60c4400d402195ae048c0da822e803b23e41ab85cb0df60d9c52187950f261cf4209892f14b2079438e401b857e25d4471826c803303141a785cb057e1bec32a84690486298c180809311d61a4434a869f116222bc4518917086211144ad875709ae2dc4315864b0065005e1508bed0002252c00a8b73078e195400686ed0bfe2d4c6458705001e042c4f1819d15ae2f0400b810d155210a400185d10016089c66d82ab15da2d844a2801b129e351400e8d55090e340c53d802103be2a04569887302660c7c0968239047e359c6b4898f119a0f9415b8b290b7e00645988258804309745668bab0479007600d8d45129e0a845f68001129600545b983c70caa003437685ff16a6322c382800f0216278c0ce8ad71782005c0868aa90852000c2e8800b044e336c1558aed0d8625142418b610022165c2df801904ba2cc40d481df034e12ec0a880611a060adc0b48239045604b418f401b85422fb4000894b002a2dcc1e38655001a1bb42ff8b5319161c14007810b13c6067456b8bc1002e0434554842900061744005822719b60aac57688f90eae1b0c2e582bf16c20314307817f003a0a844a580150002003c1ab860f17da2dcc1e38655001a1bb42ff8b5319161c1408589e3033a2b5c5e08017021a2aa421480030ba2002c1138cdb05562bb451e894509062d840cc84870022340c00985bf0032331c12e80ed03b606440ef81a7003500766aa84871a0600745c28b87145a288432786490a5a295c2fe8911122e14ea00dc0cd09de0cda00bc8f912961bec11a8265088500465168010802712b43e1400f82c2000c0078b470762026c150894b002617bc4a88469057e0f1c4a28483033a008c007895108d22d1c1d8809b0486120c00d82a11296005400083c7128a000c15f80130bde17b42f5800f17da2f04382895108d21954006802106e6105c0c68c7716e61bb42ff8b53061a002c2c581bd033a2b5c2438d030762090c1ff8d570ba2336c5b086fb13c61e1c4f4834f155e238c18086c30126072434d86a310ea005c0ef8a8109de2144099831f025a08e45698d43007202640474023929e00e40a983bf090a0774034806b019e26ba00dc2a11296250c2a88003057e0f1c4a286fb0ad62b8c04989f30cd626dc0228117069a0a641428b5e802f0c3403c853d198e080c0c380090be5003e0b086c319160a844a58015002617ac2f680030ba2336c00083c716c210cc32a870517822dcc5f6800d0dda18242ff881316a60084155800f12861774663833f03be005c150894b002a000432a800f128615443a386e5002617ac2f685dd198e26a437d81e7125e137c43580030ba21b0c64583c716c210cc5f6800d0c12204c5b986ed0bfe2d4c66d8bc10e0a008415587571aae121c681815f0ade25f447e859501d21dc41af4017929e351425d806108ca0cc2007cc8b05422fb4000894b002a2dcc1e38655001a1bb42ff8b5317821c140018951004210a42e886c316c210cc304881319b60aac0ce80130bd617b46ab89450906278c0138951000627a44f18c8b05422fb4000894b002a2dcc1e38655001a1bb42ff8b5317821c1401084290ba21b0c5b084330c12204c66d82ab033a004c2f585ed0bde355c4a28483090e340c01284871a06278c64582a117da00044a5801516e60f1c32a800d0dda17fc5a98bc10e0a000c4a88021085217443618b61086618244098cdb0556067456b8757002617ac6ab894509061bec45a800f175615440c98aed01561214566825d16620aa40d480230191003e4f182a117da00044a5801516e60f1c32a800d0dda17fc5a986c319162d8421986091026067456b8d570006174466d89450df61c145e081fd116a2eac2a88a5912b22bb455480ab055610a45668a7b04ba2cc40078cc712121f243868017011228b400d40258052350c0c98401090a009400e8aed0bba331c1398c77043e2b9c523838a8053340c4a580c5033a1d5c3618c8b1aae174466d83c716c2251432a870517da0aac53d802915da15442ee84df08ba26a4663833f03be2a04569887302660c7c0968239047e1dac4c788fd056e0b541b14029991610a46818ad70eae355c0078cc7108e061c41a80170aa62aca013c94f1a8a165c03084851a06009453d801d06622bb454085dd05de077a00ecad7191616fc00c825d16620072012c757004728840c140218c6a2aa200dc0c90351005e56b86c3191625442348d57057e00442df801904ba2cc40d481df034e0adc569898f10e608fc115831f01ce35ac0ac83d503b60d2c4ba40138006254423482bf0542252c1e389450df619541cd81f700260ec45a3809b02c2252c1c283a3021d004e0b086c30542252c00a8b7300021c145e0800b07362b5c02a85ff17da2d4c1138c8b0caa0f1c4a281f71aae254400185d10906336c5b086fb070a12cc4a18aed0aa6278c0818ab3155210a413584871a0600442df801904ba2cc40d481df034e0adc27785c910e60aa40998193049500463ab8a2103060d440dd400f867e077c5408ad310e604cc18f812d047208fc25a898f0b7e05ca001c2a11296005400086fb0caa06fc00780110b96) (ReplayFast.packedGroup 6 0x233c46683e707ca035c5948723049a2cac12380bf15d9004e00582a11296005400083c7128a00144a78d45001e33144a6800319b62d8421986550e0a2f045b98bed12a20ec45a3848701360f0c681816109061214104800d15ae1bb430481970bfe2d4c0de801118ee01e45d584f905422fb40f18a7b06622a044b382b119de33c44ca81a3149e06c44138425008e1c4c5958c77027d00461b4821f0441002e2438d03000a35140078cc50d86322c150894b002a00041e38b6108662fb432a8161001a1824409800319b6278c5b986ed129a02fc576820915ae034c3828bc1021a12c419f81e314f6002c5d586c3191635144a78b61128a0a844a5801516e62fb4055828f159a2a040768ce3003e0a1c6778cf1132a05a4413816f054e0cb2005c00f0542252c4a680bf15da082456b8bab001e33141508bed0002252c00a8b73093e17fc5a987051782002c27181bd0006336c19f81e3000a253c4a885971aae278c1e38019090e340a002c00f0542252c00a80010e0a2f045f6891900262b5c052800515522eac4ac40058542252c0028943001e02fc4a640058542252c00a800f123225340bb82a112960054000800f003605840088aed00060d3c32a8a3d002e121c68184850906278c1e38b6108662fb448c801315ae02943048b7300aa17fc5a981bd128a00142008369015a33144a68cdb178225446ab8b4708d2090c3c3838d071e0ae41bf85bf125a0884117896b18ee0cbc0d1826703c60aa200dc2a112960054000800f090e340c4f183c716c210cc5f6891900262b5c052860916e601542ff8b53037a00140568cc5129a000c66d870517820cfc0bb80bf03c6355c5768bab00331b0c6458cc5129a2d844a282a1129600545b98bed01560a3c5668a8101da13bc6718851050e0ca2002c2a112960054000800f1232004c56b80a50e0a2f045f6800515522eac4ac4005801e24644a682a1129619540b08487147a0064150894b002a003c48c894d02ee0014001834f13c60a844a580150002003c32a8161147a005c2438d03078e2d842198bed1232004c56b80a50c122dcc02a85ff16a606f46a18cc5129a336c4a28bc112a2355c23482430572004457685bf045e0cbc0f18a7b175633145f6891900262b5c02a85ff16a61c145e083c716c2065c3898acd045e0cbc4a58655147a005c4a6801101122bb415182470f822caa00cc94313222a443ad8abc802324644a6894b0caa264454887c9090e0022002c2a112960054000800f1232004c56b80a50e0a2f045f6800515522eac4ac40058d86322c150894b002a00041e38b6108662fb4007891900262b5c05286091026000c4a681771aae350c5b980550bfe2d4c48480c5198a336c4a286fb0caa1c145e0833f03c600146a1816117560042002c94315d61544176800515c624940288bab01562b3407682b119c6031c6778cf10592199c410825100ad005e4a689090e5624644238217124214243e48403040a273a009c94b0736080449740118542252c00a800f0002195466286c319160f1c5b0843317da003430488130006336c5b986ed0bfe1c144f1819d15ae2f044a68005021a12c419f81e315da2514055828f159a12ec0768b310006336c67180010e0a0a845f6894b002a0f1c5b08945178202ac56689e3001e253448c81771aae1b0c484872b108e33145b98011090e340c04480b111b233ba008cc8b18ee164c3da842715a621cc099831f025a08e411f84b50212263a007c161001e0a844a580150002195400889430aa21d1c37284871286060426185510b961bec32a88f909be0bf4078802d0c55004600b80010542252c00a819d15ae003c00182bf0e0a2f045f689e3090e0d3c00c894f06d2114c1b5801d00220a844a58015078e25144a78401033a1bec32a855115221d1c45a89330dca03441888035025604a401082ba80232bb40868aa90d86003c00c894f1a8a121c681848300220a844a5801500020f1c5b0843317da1954006860916e61bb42ff8b53037a278c0ce8ad70b96000c2e88cdb128a1bec3828bc108e211a41b384670d6207bc6aa80930d4e1e2403f889d0b7e08bc0e48a7b10a204cc18f812d04722b4c54081df0a7a2eac12340118542252c00a8001078e2d842198bed0caa00343048b730dda17fc5a981bd0006005c00c8d45090e340c1a7894513c6067456b82bf0ba2336c3828bc1175602ac566822f039229ec0088a8103be14f400d823713c9004600180170032253c1b582a11296005400083c7128a2eac1b48d45069e278c0ce8ad70ba2120c66d8b610e0a2f045b98bed003e338c00880030542252c00a8001001e005c00c894f090a0d3c15f8975078e251424389e3033a2b5c32a8a3d0b96120c5b086fb0e0a2f045b98bed1ace35a446282a7020e0f9402984c303de06bc00d889f011e2cac1a18013198d00460a88133063e04b411c8ad31aaa27a41108011003631dc25081a88043291c559401d8542252c32a89750f1211c435386b080330a844a5801500021954006870517822fb400c8aa91756256200cc2a11296003c00a8357018a005c24380010b960afc37d86550eae23e400e801915da1544261818110d6137c0c485250f4e1cdc2a682f90386161a00cc2a1129600540008003001e005c243801d19b617441e38b6108662fb432a800d0c12)) (q (ReplayFast.packedGroup 4 0xc554894b002a2f040528bab12b1000e007894d0542252c32a80031286294c0b08487000e0e12001cbab0542252c00a8001078e2d842198bed0caa0584006860916e61bb42ff8b53037a082456b84871a06121424180130016278c0028d45129e003c662894d0006336c4a287051782005c1508bed0002252c00a8b73078e19540b0800d0dda17fc5a98b6104122b5c0cb84871a061214241800b000a253c0078cc5129a000c66d89450e0a2f040088c7700f200245408967056233bc4c0826703621a3a004c4871a0600146a2800f198a0a844a5801500020f1c5b0843317da19540b0800d0c122dcc37685ff16a606f40018cdb128a253c005801118ee01e40f18a7b0f0e165c1048ad7090a120c0098401129a1c145e0815102660c7c096823902d200642f785eb0afa075c004873315da04a4055896b159a068c131401982c20a844a58015078e2d844a286fb0caa1c145f680fd070a049c3728aed01562b341338ce3003e0a2443488f50df1005e6aa801705422fb4000894b002a2dcc1e3865502c2003437685ff16a6082456b800f198a25345b089450e0a2f04197822f159a02fc57680aa802f005c5408967056233bc67889951302209c0d884251656091c05f8aec802f2b4c2438d0303c629ec0b78133063e04b411c8d671ad2) (ReplayFast.packedGroup 0 0x25544a3827f12a600041048ad68003000438282a117da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008080000000000008000000008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008080000000000008000000008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008080000000000008000000008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 123, 175, 183, 205, 207, 219, 234, 242] 0x404000800a000008080000000000008000000008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j6.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232462889)) (.fork (leaf 0xd619c32863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2b452825) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcd593242)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c234466891)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x6d05a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23a473869)) (.fork (leaf 0x1021f42e83d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11d80a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd219c32863)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e634c59873)) (.fork (leaf 0x1a62cc49883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdbdb035e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3446688d)) (.fork (leaf 0x1ca1b432863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb5563234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x114a27)) (.fork (leaf 0x12223c46889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd4da2246)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d638c5586b)) (.fork (leaf 0x19224444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11f88e)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21d439865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2c4578ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe0dba372)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a2334658c5)) (.fork (leaf 0xe619431823) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422744a88d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43a869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb155b2b4)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d61ec35863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee19c1b827)) (.fork (leaf 0x1111a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2444788b) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd159b244)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239454869)) (.fork (leaf 0x12622c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11e88c)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdedb624c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1b432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x87)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c728c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb956b236)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xd85a9248)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19623c45883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x120890)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22644a889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc024e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac32863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee19c2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1de3ac738e3)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d61bc35863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xda19416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xcf597242)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233448851)) (.fork (leaf 0xde1a433863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a472869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc05792f0)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b45288d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdcdb2362)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 12 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1da3346284d)) (.fork (leaf 0x1ca19431845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023f460881)) (.fork (leaf 0x14227c4d897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11b806)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43282d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc568ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xd65a5348)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xde13c1780f)) (.fork (leaf 0x14e29451883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc758730c)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1e63ac738e3)) (.fork (leaf 0xea1cc32855) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1622bc568ab)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xe619c31843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e42c839) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb355f2bc)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x13e23c4580f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18624c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc3d802fe)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2744a815) (leaf 0x145683504))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xdfdb836e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca1b432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x5a034)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23a4738a9)) (.fork (leaf 0x102a03) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbc5712e0)) (leaf 0x360300588ae1582a048030)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62bc558a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1a625449883) (leaf 0x142854))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12581a)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21c434865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcb58f240)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x128820)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 4 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d234464889)) (.fork (leaf 0xce19431843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x112a23)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1d239c728e3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c69857)) (.fork (leaf 0x1d61b43584b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xce595242)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x73066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3785f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xbf57723a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2644a893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdc5b1360)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1d432863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb6565234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646b859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1942a845)) (.fork (leaf 0x1d22e454889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd5da4246)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19226444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc6d8623e)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1de2c4578ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba334658c5)) (.fork (leaf 0xd619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ba2744a81d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e43a839) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb255d2b8)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x131832))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a453889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23bc758af)) (.fork (leaf 0x15e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd1d9c336)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x18622c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc357f23c)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613425843) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x5602c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c72869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x125643274))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba56d236)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62b45588b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd95ab248)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b235c69857)) (.fork (leaf 0x1d21a433829) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19626c45883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xca58d240)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc33857) (leaf 0x13683c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ba354668c5)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c124e)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xd619431823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744d895) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f63cc758e3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x122894)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1bc33863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f89d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043e879) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xc157b2f4)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021c437831) (leaf 0x134838))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b45288d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdd5b3364)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3344684d)) (.fork (leaf 0xea1b434865) (leaf 0x12b826))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x85)) (.fork (leaf 0x17e2844f88f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb8569236)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b42682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1a224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x124898)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629c51883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19623445883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc8589310)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1de3ac578ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf24e)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32c4684d)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb4561234)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x123896)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba354698c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1322240c809)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13224444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b9370)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e2344668c9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x6704e)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021f43a85d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x16626c49883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdb5af24a)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c63857)) (.fork (leaf 0x1d21a432849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x121812)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1da3ac668cb)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe5dc4250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0xe619c32863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1762744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d61b435863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcdd94242)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c234466851)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c64869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11d88a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62ec558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdc5b124a)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da374668c5)) (.fork (leaf 0xea19431825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb5d64234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x107607262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x20230440841)) (.fork (leaf 0x1d22c454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c4748b1)) (.fork (leaf 0x14224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd55a3246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235462895)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227448821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15226444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d639471863)) (.fork (leaf 0xf21d439855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc5588f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x117197) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23346588d)) (.fork (leaf 0xe61ac33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17a2744a81d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e43a859) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d61ac3184b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x620bc1682b)) (.fork (leaf 0x15229c52889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15e2444788b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f899) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63b47586b)) (.fork (leaf 0x14622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc2d7e23c)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1b432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x4f01e)) (.fork (leaf 0x17e2844f81f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb9d6c236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3382f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd8daa248)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a433849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15626c45883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc9d8c240)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x115623444))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722844c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe3dc037e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d6334658c3)) (.fork (leaf 0xd619431843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17627c4d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee3cc738e3)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d61ec3786b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x122814)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1a433863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2022043f841) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc0d7a2f2)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437869) (leaf 0x10e615428))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2c45682d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdd5b324a)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a3144684d)) (.fork (leaf 0x1ca19431825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5)) (.fork (leaf 0x14227c4b88f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61cc3585b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb7d68236)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646b859)) (.fork (leaf 0xda1942682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2b45588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x124818)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13a2540e815)) (.fork (leaf 0x15629451883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc7d8830e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d432855) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3ac568ab)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe37a)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11a804)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e27c4780f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x123816)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63bc758cb)) (.fork (leaf 0x18628c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc4581300)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10215d) (leaf 0xe05b924c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1d432845) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x5b036)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23a473869)) (.fork (leaf 0x1021f43d83d) (leaf 0x126645274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbcd722e2)) (leaf 0x1121b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1b23542c855)) (.fork (leaf 0x1762bc5588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc69873)) (.fork (leaf 0x1a625c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12589a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d21e434865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x10210418821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a2444688b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1dc39857) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee39c6b8c7)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e2744d893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1288a0)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d236464889)) (.fork (leaf 0xce19431823) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1181f7)) (.fork (leaf 0x17627c4d893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da3ac728e3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61b43582b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744888d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xced96242)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e440879)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdcdb224a)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3346288d)) (.fork (leaf 0xca18c22825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb6d66234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b43282d) (leaf 0x132834))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f63d479873)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xd5da4346)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc758723e)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de39c578a7)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422644b889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da334658c5)) (.fork (leaf 0xd619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17a2744681d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e434839) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb2d5e2ba)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a453889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd259d338)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635469853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14624c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61d439863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdfdb824c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda19422825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x5702e)) (.fork (leaf 0x1be27c4d88f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbbd702de)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3384f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762bc558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63cc71873)) (.fork (leaf 0x12e25449883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd9dac248)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a432829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1962ac45883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcad8e240)) (leaf 0x1111b9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc33837) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1da394668c5)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe45c1380)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(bitC h 27 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d63346584b)) (.fork (leaf 0xe619431843) (leaf 0x129822))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e46c8b9)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c17827)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd0d9a244)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c31847) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239464869)) (.fork (leaf 0x2022043e841) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11e80c)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c428831) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12681c)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1a432845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7)) (.fork (leaf 0x14227c4781f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13a844))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb8d6a236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2b45582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd7da8248)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21c434867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1662ac51883) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x120810)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f63ac5d8ab)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722644a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf37c)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da344668c5)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb4d62234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3ac5786f)) (.fork (leaf 0x11318f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd45a1246)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea35469855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x15222414809)) (.fork (leaf 0x1822844e891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x15224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc558a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233464851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021f43a83d) (leaf 0x13b846))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbdd742e6)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa212422809) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc5588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e638c69873)) (.fork (leaf 0x1a626c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d21a432829) (leaf 0x130830))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x121892)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33857) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1b235c6a8d3)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5250)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb2e3a189e113890b260af86750d6219c2163c3870706055a0dac1b5146d0b1647788f102a90afe44c82be85870d241a581528583048c43682bf913a056215ec84b109e055215dc347068a054a105ca3b041e2a441054123947e21a4091886c85730cd41988152856f0cec19c8152856b0c4c18c815685473b547724225844a34b214dc2251a550a461128d28851b0894693428b844a34920d3c1a7188d0a260d38c44850f069c6214285834e3102141c1a7187d05460a88c388503054461b427f82a230d213ec151186509ee0a88c30835706ac60d42798356306213bc1ab182d09d60d58c1484e706ac60942718016302a134c2071769097e1038bb284b3081c5d84251840e2eba127c0a9172507d60fa8b82849707d45c041fd83fa2dd2108c1fd16e507565b2821103aa2d5a124c21116a5091e1e88a40848b27842eb876284830d040a9423d8d121c4a11bca3d096e0acc18242358e2e19e436c423194861f944988902845b1f9449888088097012c0a9422b9a7e3504114c2b51479089669080011a45082660e8681183d07fe420884514a106c60d88a3683e7266451b8057147907b647988f502a9075e5c58b8d035b176451c4095812a28ea0d5cc0f02be30420a8cc2d185e053e0a7868d14760544522414f946e053c51d41a9983a2a2c60f41779892312c0bb8183146a1abc51b41a79876058c61e40f197f62fe45428bce81572f8c0788be48017002c5fa8be317ca03cc00581dd040e2fd40558ba5176a2f1c005820701522fd40558bf717b62f745e78bc3176608945d140f395022eea055cbe517c62e6c5388b9c801708a40558207176e07745d481ff173207d45c480f3035206ac0d681d7034e002c7718ee11631002e0058b26834f069c59a41d783da2cfa0d6c1d7169906ae0d68b5c835306a45b640f383e62dea055c20703ba02a40fa81fd17962f345dd8bb5174a2e9c5cd8b9d172a2e0c5ba80f303aa06ac5aa8b5716a22d140558b4281e72d945af8b6101e60822114c20703ba02a45ef8be1179e08845e38bb5174e08965c98b8b14d62e32110cbcf14f62eea108c2111682056c5a1421183562d12104c6351465081e5d581611759077605481ff172d02a6103820903ba07540d58b6716d22d845aa8b5716a22d140548b42841307f45bb420783ea2e120ffc1ff03fa07cc5bc41ff83ea2e1a0fecb6f00062dc20facb7d02ba2dfa0f9c1a903ba2daa0d4c1ad03522d6a0d6c1d7035a2d2a0ebc1ed03ae2cf20f6c1ed03e63b8476f8b1683e7002c59241ed834e2cca0eec1a903aa2d620d4c1ad03522d220d6c1d7035a2cea0ebc1d703ba3b7c76e8b1483bb002c59141d7834e2cc20eac1a903562d1a0d4c1ad03522ce20d6c1ad03aa3b7476d8b1283ab002c59041ad834e2cba0d5c1a9166e06ac0d68ed91dae2c3a0d6c00b163906ae0d38b2a835306a40d58edb1db22c420d5c00b163d06a659681a7945e2ca2005ca2b163500260048acb001506660048ac9001506360048ac70015062e0048ac5001505a60048abf0015001e0048aa3001500160028a61000d058e0028a5f000d05860028a5d000d000e0028a5b000d00060008a590005057e0008a57000505760008a550005056e0008a53000505665188a2d1499055e5178a2b149505565168a311491054e5158a2f148d04be506800a825b268c005412b900e001a094c805000d049e4018006824b200400341238ffe001a090c7fd000d047e3fd8006823b1fe4003411b8fee001a08cc7f5000d045e3e98002822b1f4400141118f9e000a087c7cb000504363e3800a82171a9400341098d46001a083c6a1000d041634f800682071a7400341018d36001a07fc697000d03f634a800681f71a4c00340f98cde000a07bc66d000503b6335800281d719a400140e98bee001a073c5f5000d03962f9800681c717bc00340e18bda001a06fc5eb000d03762f3800681b7170400140d98b7a000a06bc5bb000503562db800281a716cc00340c38b62001a05fc5ad000d02e62d58006816f16a400340b58b46001a059c5a1000d02be2b98002815b15b400140ab8ad6000a054c5690005029e00385670009029600385650009028e00385630009028600385610009027e003855f00090276003855d0009026e001855b0001026600185590001025e00185570001023e00185550001023600185530001022600185510001021e004854d0015021629e80088107144c004408187f2002203fc2c9000901f6163800480f70b1400240798586001203bc2bf000901d615e800480e70ae40024071856e0012037c28d000101b6145800080d70a240004069850a0002033c2830001019613f800080c70584002406182be001202fc15d000901760ad800480a70564002405182ae0012026c12f0001012e0968000809304ac0004047824e0002021c0a9000901060518004807f0284002403d813e001201dc09d000900e604d8004806f01e4000403580ee0002019c073000100c60378004805f01a4002402d80ce0012015c063000900a60308004804f00cc000402580620002011c02d000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x190451941fd80121522079ca350d5a261c36b40b184ee02c460180f117f22fec602865114662f945f48bd303fa031c5dd40b18b6209645f28be301e609645f185b1016207f45ea8bbd04a215ac0eb824b0422164c1248b4f14c62d42079cbcf17a603cc0fe40b181622eea217cde3085e37920cdc19b14690b9616e82e502a517165228509148a05340ee45c18f36175c31045bf98fe1c7c6404307860e290a2dec40d02a5149e00485270a9108f651b8717047916ee45888b714a116e64cc85b792e22bf44b445938b262d8a12cc25917d90d461a88ea88b670d4475345b184b22fba0ebc1d7171d15ae2b58b9e8b5f28ec049826d040916ae7428e870b56131452245ad898212c452745ab9d0a266c743431b9b220c6c6c945a99bc6227c6f245a78e5607840ac85a5800a055a2d1cd0704ce34122d0ccdd1976330a2cfc8b314a116760488a3a8af3290453c83bc837306e451b451393b62754528445b9136225c52843df8a1208121cfca4107820f7c1de4327897a05ac24b430b8d621ad40aa426784ce28ea0f8c1f103de054a138c0b7018620ba12fc39f113e28fa127c30b1479088636186c502a9081e22d8a4483bb130c28941ab82b615e20d4c6bf0d7205520d3ca390ec22b943ae41519472277c33b875881df25fc471851681570e141c08a4e815336441938d92801706a42ce81a702a207d461581ab04be093c00580a903ba081c6058bf9181a08840558bbb17f618345c640ab97262e9c0558bbb17f62fe45cd8b9d01de18a451940ab976a2e8c5d98bc917b602ac5f8424f849e2f0c13880f117ad097e13880f104be2f6c5f9800b181916760bb8c54835331a4633859d18ae06a462c459d83ea309c140828904f305dc62941f584f2167412c8bf303ea097c5ee459d981209645f68be317ca301c5fd8a8717f109660fa8bd917ae08840fec1d5177d07d60ea824f1789075612c859d0b3e07d40fe859303a9167e0eb8b908b3b15ac5d04593947a16742c98a3316c2166c5af459d946e2d8402d8b5e8b272d7c02c8b60800f344c0038d148b1f35340028d4e8aef28f46ad8a4105c635722bace17076e38622b9ce7b131239f21a8c3511d4a1354751435186a2290a2b8cec503323b1a134cecd00123b3a12fc24f179209a42b581dd1749093e12f857103ae093a2b8c56b174508161028a3a8adf28e44ef867f0eb115b60a181bf037115ae5cd8095173915a65fc8bfb0cc619740ac456782c2055a2b2c2ab05ba0a3a2b1c6890e210b5600082d5052a0a3a2b0c5d10ec5157e3af8a38884719fc3af43d187a20f1c21186208abb397c23c8e608ab723744c0896e8ab328fc2ea88bb0a81155e2fe857f0af1155642a85cd0b85154e2fd85fd02a915464bf896e8a9f174c0ae88550bb60e322a6ca3913c21d6a2a5ce5f08de39822a3c11d023215022a2ca3901fe03ec3ad4541947e14f4580886e8a7f290c4818af9120914f64338a3e8a771d5c51c40fd946e10f407e870e8a73022c0ab4521999a333c3b98a388a37378c6f283e3117228fa28cc9c31602272a120c33d0481083e1078a3a8a2f25ac57689728a2b27f447489c28a270acc22b451191be23840aa44f58daa28d226ac9ef14710376519864101ba133e3258158848f0f3c1238622899b052c10244cb94861284205843e88d311a42358156897f107c20e81528947126c2518a4e896728f41db830e892320fc4248158890f277424240dd9466190406e863c890b21a451f447789d2102426f446791fe290a232c65f0cc22942226c933125e24b449881590cb2196c528444b9cbe24d47304375857e0dd4224c8b511760562222c97f101625aa21ec70d146d10ee1598a3c80b3016451e421b999a086c66744359d56143c75643519d463a941a889e3147d10be45688a702b110b654681b6884f23b447581548847174c51f43fd901620c2184c30914790fee6428c9a87f3193432783b287ef175c51f411790e228fa088c111022e20c21f9c7f307e50e6e1cd8a3487eb1a2c48f43d990760f621f9ca4513fa0b1449143ed9d1e062c74843e39bc60e246f243db9cbe39844a1894502b10f6632788d287ab05643f1887087a71ab44b743cb9b6a372a1e2ce2302d238921ddceaf07750efe1948a3e869f0d3c75c43bb869e3ada1b0c361147d0ee6497892d14a10ede1f98a3c876b1a9c34582ea876727e44f98a50875f249452243a38746190a1d5c125025220ba1d3c119023620ba1d1cad30c890a8615083a2874b29141ce891f127e27e452843a38fda290a080ca350daa0404369436f86de28d21ceca4512422c2c492439b820e040c36843958d66286c4b8434b869628d21c6c5fb0b850dc62978a4086df042408286d086c719ec0ac436186d22a941b5435d92de2c344b643579cbe11b473043519d4613bc752434f9d66063475a4335866a28ca1a5c0fb01fa1b421a0c7490e8e055218ec85b06390cee50b8a26866b18f456e863e865f1e7c2ff861c86471ab44ba431d90b205520ddc1bb146d0396072810302b10c5630e8add0c350c4e51a86d315d21b42186c443154a1112109cccd0426333a183c7e913ba23fa160c2c1147d0c0e1868a3c8603063428d42fd946a1e7c35982fb946a162c4c386d285a70b4c166815285ef28dc0a684b903610bae0af87430cea19c216cc14d08ad) (ReplayFast.packedGroup 6 0x236446d81548e2b1f7c3194713947e175431e80e90c1d073e281850f138507260e481cf058d1c460f181308e1f24c449981588e1b176c2e1470793be2712107ca3b041a29cc107442d946e10b40da46fd8d6626044ba45bd881616f209cc13903411bd614b86128dd706fc0e182c68dcf051c30646e5883610640a946e3837e070c0ab46e1882213be27484de89ab13542778a4285d3277446e89c485cf0b9c17481528db7239447381548db337c46f983e31bae36e46e146d7948a14240a584568dab38fc72a468d9c7e3942146ce331c1e0a32335cde91bf519a66df8dd88ccf36fc6e946659b2e36b2331c0071b0119866b68d808aef35b46c3428b851615da32fccd319c9196e6698cea8cb30f6465f4657995632fa32accab19890a0e1418c9a82ef05dc63b45a798ba31da2d1c17718e1163e62e8c708ae709f43358dfc84fb09f43348dea84fb092c3338dd48497092c3328dc0849708ac3318dae845708ac2d18d988457001c2c78d82800f08ac125827d000e34da115c22b1add092e2b8824b0cc233f22b8c3ed0cbe339a1f6c3ed0cb633521f6c3d90cb233021ecc3d90cae32b21ecc2830caa3272141c27b0506321a13dc17704f631ca0bbc27302ee317a0b4c8c102d20f621c6c72503b2169a0aec85b0b9605743a285df071907560ea868c842307545f482110ae63002139c1d504e615c45f5435187da0d42338c3ed0ce119b633686708da7397473646d19cb639b2366ce5d1cd51b2e72d8e6a8d9338e472546c79c723922357ce0705351aae6f08df68d4f377c6fb46a59bc237d2351cddf1be91a866da8dcc8d3f36dc6e5469d9b1a368a34dcd8f1b491a661438d78844b33c4112469799e6089234acccb19bd1a4e6518cb68d23329465c400b8016324a347c00b19211a365f4827283ab1a340ea8bc08d1b2ef45ea42699d7a09a2144cebb04d10a0675e8ec084f33aec76040b1816231ea124c0b118f1002e058800b18f907d61248c6081631a3413c8289050202c40fa8c288d1b092463246838492318a134cebf04d10d3e758834e86a33a841a846719d3e0d422d9ce9d0b6519be74d85b287db39e41f6466d9cee0fb22c9ce750b2515d673985928ad739c42b5429b9c2a0a6a148ce1305210f1670883c50aea38721e2c3c51c5119ae6f386699ba2199e6de86659b56198e6ca85a39afe163e1158d6a850f34f414342859a760a1213fcd3904fd15de69a827c8457001c2bb858f1a6608ac6a1458f8b1e35422bbc5771abd0896681822484eb340413a425199fe0942145ccfb0495001e330828b000e33e42d18d08800f001c68b466199c6197e668865b997a1966654865799321956641828398de09ee0bb8c5a84e72ffc10841778ae605dc141827b18422ff4139417782ee31322b9cbe70ae32ef45e841d796a2075a151cb4f03ad09a615182690ae23b2a134c2691da50a8e15185730ae23b222b9c2691da10fb61f68e8d0ae63a0a1f6c3ed1d2d164e2c98e8b0ae63a022c9c3ed1d2915ae2b58e890ae639fa2b5c3ed1d250a6e14d85751c410a6e1e28e2c85230a442ba8e1e85230f14715428d851a15d470d428d878a389a143c287051a08ac6a5428d8b1e3562143c5771acd0a16142828704563522143c58f1aad0a162bb8d6484ff09fc142822b1a8d0a162c78d5484ff15dc6b1427d84fa09fc1158d4484ff163c6a9427d8aee3582112c22504fa168c688427d800e347a13ac29b04ea168c6874275800e3472128c29104a2168c6864251800e346a125c28d0496168c685424b800e3462124c249050e02c4612827e849305dc628421184220a1413e8275184508460bb8c4e83af09442b581d70496084412485928b931a0c51c459f91ce19dc3a185f68263057c0be81470261146e6f18de50a36167a2e1c15d0b92170a2b1ca370e2e158a0ccc199142628822b2c971098a28f22abc0010ac915560af8407026a04c2232c15d0aa911860ae85fb0aa9056e0ad855688772664522899f08761182226c92d125e1194226428f80020a54202828e8677057c0bd814902610026004833a8ca705741c6464793fa29144ff82d9147519161558a3c846b08d451a422d800a08b2321cbfb0ca22fe22a4c37915560dea292c4bb00120fac29285488c83187c56b86248c7f28e43b08ad90ebd0c361868a42876b23c41da445788ae291231ec75d147118ee3ad8a388c731c4451b46378e2628da31ac6db14690d961b28a3e8c6700043ea46319202290a317c921148918b64948a448c53248c522418d831a2842313c91f148918664938a448a8706642a143bd877a29022fcc1610bf1185e4378a3e8c2b21ac51f461380020a3a307c86d147d16d600185b4887f10fc521460d82be04c21b3c367147d0da61b48a3e86db0db451f43ff82d20ffa1b5c36b147d06de0db8a36888f111c52144438886290a220c4411485182622c8a448c0f1184522445f88be291222ec45d148913460c584d0836706cc51b41a3834628d20cec19d1469067e0cf8a348343068451a45f782be19c2106c20d147517d64818a428be7241452145f18da228d22f7c6d9146917b63698a348bd7241c52145e983322882187c30f14790c161828a3c8bcf1d6451c45e591fa290a2f1c643146517860ae85c28bb3191c51945cf8c7a28ca2d8c645146509de31f8a3284b3))) (q (q (ReplayFast.packedGroup 6 0xa8c45f85ab0f71267e15187aa8d5f22fc357428d8b5622fc146456b854615aa1e2c8bf07891a0e104868285171f34145400784121f340eb80071b0d09fe3e6827e87db08240eb83ed19d50a163e682848d331f3434c4249841209220fac20903e905de0eb820902ed02c610480b08497075c3e682090496374a331c1d704121f3433146598412075c32c422b83ae08243e6822b1b59168e0eb82090b4515c610481d70ae1266e0eb820907da3392141c20903ae0a0a13dc20903ae09ea139c20903ae09ca078c20903ae03c21ecc20903ae0f64662469380161a4a348c00b0d2119b6151866c86a30a8c1a84671854619c22c9c2a30b2515d615185748d9316ac36446c78b561b1a148c8bf05210a6e45f8e09053526362d58e34931716ac71b47eb919617a2150c7eb054228fa4bcc14b0c1925860a9824105620dca490c79b124100b60cd802d034105fe0bd817f02a525665228955829a083249ec24d150524de51f815512321f74242492f8bfa1afc35d4189830e06240a9492b8e8228ec1308a83049924a62d08ca7195d249e4bb897d14a1249651980a10b2a0372491c7710eda0562490c7b70d7a1e4a48fc61515ea183a48cc85310aa0552422c9dd10890d8651f8329058e0d822b2c56512e22664522465197f619445fc49158c022eea108ca3f1b760f8c108490791ae1c3c2f949058302240e130824c9203399c734844b1c9e394a47fc7a90bd923f672f88a71cc123e60eb820904f60fec14185bf18d923ce51b826111e305340dc48ef9afa28f46cf8da111cf0c6c6c288e59ad235c246dc5ab117e38f45218d7d147a35cc6c28da11b66371c6ed8df11c060a4471b8e4511b6390471a83c51bfe37b46eb8dc31b62238e6cd8d9d063635a433048db8546396441086d30ce215d445ec34f0cde0eec45e47bd930e1ef2469c93508ea2912464c3e506520dca45cc97f12e51a3e52189dd0fc2119a005c2090d1e232463587cf1172002a464c24900151f3e4028c568b5738bc47b8e30841330742d58c1d183e1f3c1048a388f9f04ec51a45ab9486172460f42a38b5628f20ebc1d70b1a0a8a3e6c7cd0f9e28fa45fce0d119a382a45ecec304d122e60fa80b08c2f185c51f48b782ea22ce25b8496915b16fc62c48ab947e175445d853c83bb077452248a99afa3612453c951129e056209cc1bf02711f5e3eb88a58fde18ca08fc11f0c31228e521867d113f1f7c233489585660f941be40f3946a1c6c35680f2816b178c05a85ce9123290c0ac87230fca04a441c436b835a175c1b5488f8c96161c3b5888995aa187a43fc64d0c9e294243dc83d12f220e243bca3f0fd6175c242411795ae045a438c1ad0bae0d82437c3e5147921b65218a39013e028c33e87230216157a435c4b9092d21a63d4858b06290c8e4c3832290cf28d44c7867f0625218e32688618f4a189242fca350b16261c185810090bb260c0cc4833852e2142090c833024220c242bca3700aa28dc261814d02fe06c23e1ca350d5a18d2342c15503521a143e141038bce040c31e4851855a184a14cca43053225fc233411f823e189a270c4f109c2137a427ca4105be15e61f285788553115c22f82a900c2055a424cdb10f7337246ed87b8908b235c4e3431f863e055a420c50109bd18d651a87170cf208d45688634907f1c5c0ac483b9cb21b4c3d588219cce39a41ab8e4d1ca5207e7298e6283a731fc0e98c80902f16fc636858e89db13b42a142119b8607566eb8dec81e307540788210901f31fc3978c80848b1ea4122480992ce25844e248079cbe2544730480598fe071c64048039bc60e646f248018a120acc1b98abd06fd1f0e0f687c28fff28dc3448619021218da3fece411ca5038e51c8a3f01c617542a647fb84f20a223fccc7f0e5632023fbc22906f91f6647987d88893378c2248de481c703a4071860e8feb261c4b547ed948623743f4897f0f0d1f663ee86328fab0b8416d81528fa7078c0f281528fa331fc3928c808f9f34bc1508d308a1b27f42868a448f9b34bc3f58d308f97290c46e897f0cfa0c1a3e4c9c9161a271a3dcc6ab0db21abc70186c705221ee23e3c67d126617923e2c1050abd1f0e0aa86730bed1f066ed8df0855f0abc30940b98bda02e42f747bf92f6261452847bd861625aa079c0f315c213d23dcc6cb1c6e1eac3d8ce451cae399a12fc25f02ad1eae3368575069e19bc13c83bb05111e9e1358a4e8f3b32bc66147978e6617c23cac98710651d2e2c388330e96030c56a86228f17172c2f0478788ce04142f5457d8b1220cc06984f4835715f40d547858bb22b6c12c477792fe1dd63f48773906202fc41c43d5947e0b0415f85d507a91dae2c3864b0c45185e15f81590fc6185a3b3ca4312fe23541e8476589420c9a3b0ca3f0fd227b4242475f8b16263c41844af895e125a3aec8c50b161d5a3adc64b01c91d5e2eb87a90c391aa63cf86a88ea7053c31345af947614240a685ae89ab27c426a8a3e8e97030c05f861e8e7f179c071855e8e7719242e8862087a3290c3878722879f0f3c32483d08e7325e44b946a98d521e4a39bca35033a2a240d14735830e062412046bb8b0206aa35bc6bb0d6e05520b8c17102a51cc604a80930b9d1cb6203840502a51c9e2e986490c411c8e52185eb0be61f9433e81588e4317cc09284668e3f) (ReplayFast.packedGroup 6 0x31fc3998c80914f336465386568bdf234c45340b9817228a42f74ac9948a189c582862e958f398c732844b1c7a1a32559ce5f1cc22514559431f9b22364c054831e8ee727743b94ac5887e04ee09d8a388c2f02840528616914f27fc4534a8f80a2181a02ec05d088d226651f8899151d2806522814d1401159625b856495831d0c3a28154892336442488d9285b30b645224abf898a12044b84abd898628f216cc4c305b12ae654a89c2956f29f45668726931733dc3d78cf48163262c0588a9b18e902c60588c8c953731fc6408c6d153631aa55acda9152a369a559ce5f08da3982262c4c514792ac651c89df0bcd1aee30286ba8bcb28e43a089e10bae04ec3cd85e681f31794582846681b3036407c815489a7135426989ca955f237452142d9948a140416c4631948618c457b85f2955b28dc0b581b0838b07140e08a4e955717342f04aa992e62bac4b44aa7948a077426182b315821822535ca3913c21ea43a18a6a954707c4525860c9543371c7338ddb1cae37c45318a08953f290419483e515152a5e62c85a7146a3224645880518d6163a545ca41059e2a2a38bc49b095d16a66f68def0b52373c333405b946a1c5c33d85ee80b3016c02c8a3283e707cc0d84a9586862902547c7e7022d056e047815a8b3316641824a8d879a293a545c3c707791d7e3ef875e950f031448f8a3294fb174c324862283a3105420b84c88397072c0e882c682b70c2c0ad4a6f94fa09320c6c9e503191a5634a8cbb198d298652189df08cd211e51c89df0e7d038630f80e10c39003e007801504820aac1f283728d9328cc5f1891501e11b1e6c888471b250a6e14d86c884ff0a6c363425184a209fa124c2491919262e0588c8e8d93262c36445739316391a1e2c3c51bd23802143c28d0f9a075c1048572850b0a143e682871af5297e1428d76931b0a146ba43c5878a2632148ce05052113260648a5e898b13145228999099228da300c0c70c0228ca262c4c514791ebe3d78a388c17031c3058a3285530aa45224a5b813e296a009c01314c11f6e3f787da86472664474832292430b940a985bd1419241e4838a428fff17fc49047138ffe29121bbc7131471082e51d85090116082c0218376933b0f94520483385b60cc44194959918a29ba004c99d0011212629b88488a1b28ec4fe850d12b104e609c8a34924b027c4924a659332291451e82b3098a115a033c06700ca0d4c1be47d990161f62505c3e514790a6614b8298925f277446b89c485bb0b74532491f901a24ba19cc4190671152e72f8e610a96282a236c47f08d90cae205832b052e155a22cc91f147d0b56202833d05620b52039ca4500e601f422c45a78d06169a542c32911292a063f0887294ff0ee422687a50c4129ee4fe89cc94f3261c0904a778fd225fc4184313946a162c4c3831294eb105420b815294e31d044e24a6f8bae29b63f489ed10e529ae33a85e6908b21344fe884494cf28e42eb87a90add299620a885094c7380c14848f591ea0b2a07eca37133203f252dca5b14852986372885094bf032c0a94a5d94820fac29483bc94b71c3c33e863094b328d42bf890094af19dc2fb492f8b2e24ba52ac5970d75294e2e68652949b079c4204a4b881e10440a94a4989de1b842078152943b28d45218a1d12021ad42884a47943a290a05ec0bd0182054a357c6af0d8d28c62258a448b3709ec14183fb100a31aa02dc05b0b3628da517cded145b26346ff83c4929325247304a2b8c422b34311483f8e3620fa514c10902b1044e5fd8bf9022619445194a2786ae0f6c52243259b220c946c947db8e3e1f6c31943219b2636441908a3c864b0c9451e466b8cd60a32512ca4f096a07140da48139026364a502ca3703022812298c5311481135626a8a3894471ae44cc88ed12e128860b7817302a5287e4cc81a912d1287633f898108cd0b8e1718a3c866f36a419b8da6943301ec0ab48ff9986335a3d8ca350b1623fa173c0c905cd15b60638bba88bf262c3d8421b8ada28da004c7bb0011084e10d8213149d01d622b807508bd0ce619c8293059a2142508c32d0a0611da507ca4511ae1c3c30c4309947a093c553830887470e8c5194a0d85560cac37a4a0b88e2293a266ca3b0a121332340cccd1246333a09dc13b0d0228d2236c46d08fa29140ab894313c528264c58e44940f024c4fb4a05897a06c2501c09513ed1d4e3a9860c9403291425c845693ff11cc49a8a4493ef0de455383768fef1fcc3fb49f1948a18b4573862893df1e6c2eb861c914f229c001815693d722ec38789e980060e4c0ab49e7916a05624f1c00302b1274e3f9863283bf277c4e741db83b6077c055489f92fe224236dca4302aa1b6c44f45c98b9228e24d8c26d03611dce46b89fd139d04de51c8137026a179c4ef8a428b931d042b7413b82761724521412790721dcc09349a58fd225fc41c8777024f049c0ac41e983d228ea24cc499095d078646288cd147e0ca41de41d998fe32040ec81e102ad0fc61f889a381260dca267c649099d014e0cd80530339268603f8156920328d433f89810bd9016e02d8a3c917f180431048498a5e0ba241dc16302b11eae46088cb14a1185651f89e110ed045e51f81170c290a8e3d582a310751eae52182a31cb21b4c48087aa8b570a8c45f85ab1b4236cc6cd88488f73)) (q (ReplayFast.packedGroup 6 0x139433784bd147919be51b8a87158e26cc09189290f5e0934133866f098a1fec52288c513c2175c51b8a87158e123424488e913661164281848f091627f451e88c5018a28cc38b84bb0aae293c264838f02be27dc5ab89368cdf19bc4e7893712ce153c389815896af025423049b3936619bc48c4ac78e861d1449b466f948a057c345866f09912ad65608581123e0c5451b87af1255262e0ae8a328ff712dc51e425384a6096c12647cd84a60974126466f8c4e08a430941d78cd6075c2cdc3e31b7110d61a783bb0ff50a8e5228e4d1ca62b1a146c66f077509f630585e51472088c3cd84811482123c05d82758bae1d743b0819a806f184c01b8152823310d415140c78232031c2cd4209956a031c08c827483af2ad4063811913160a343e681d7041209f46fd4225956a10d411245ab956a10d42d548db886a2ad446d48f98232031c47c47b9886a1ee2332cab50cc9001e08c80c71316001a1f6c0c702320fb2350cab50d410f2e55a83ca82ef031c0bb424b956a031c08c898b0495198e06381190cc5196606381190cb1168e06385a28ae3031c08c85709337031c08c899a8507031c08c828284f7031c13d40f1818e03c21fdc11907f50f6608c80c707b11a4e08c8692801704640058ca319710d3e21a834e877710d41dd4b55956a36c25a9c11919412d4608c8c9e969f2ad46d94b4d844225d23b0c8c50b1a187231fc8c50ec1069e0d3863e969718743054b49824603925a3ca450d1224cc57d4a8d84a62a32562c1350c1918fe31e863f09aa2b12505c123141623341de413f827e1832115c119156a031c6be822a917b10d433888bc968b23dc474886b14892d0e05d8a4096832604359896a967f234c3044a018a12280259ec67714c12cee08c80c70b460fec3e782828b7323a42dc41ab8b2206aa32dc65b04a12ce64ef8a70966f28d409a84ab03352cd64bf88dd12d50fbe1f781fc966728ec0a6820e9637237445c4ad18a1228ea21ac43514751a4608c8ca10d21168666485a093731744494c0e511491e4e50d88e91395072e4c38394839307240e580aa8d6f1adc3db8792914b188456786248f8b042c3e24837843228ea061c27101862bf441b416d8d8205b451b40e58bce039431e482f826a1b9a3f7ca3f0fc62c9208ccc9503d2325a07bccbb198e24a206dc0db147e29144cc811f01ee046448c878d94822a1a376c50703f9046606d811d0232045a191c6e90dda047a06dca41023203145418b33146635a458d8e9908be229451e832305be078406d878c864726e459a8a450b7206a43f783231471036e51c874301b51e3652281190236290441780c90196047441b883915a2160451a8a39158200043f784c913e208b44a18a430b7a1e32452cb35023229144cc891f023e03dc59188a4966b1d1451c4b3394822a0c54f8a3c966314dc29789cc965f282472b48a5914a05521e9c98707a52cb6163836696571af42dc482f931220bc2c58a35094205e652189310bd505c60bc8170922b197c14548ff94860a7c27484468f1b04d4186406380a2018c10746df8cce19aa1bdc37b14e60df208dc11b025227c2364cccd042a333a2b6c219194e333c65788fe823b047409589f088bf0f9451e4337818e28cc5f1865104f5036e4b28b2301b62732139c273018f2eec48a80c714650c8e52083371bf229144cc811f01ee32ec3c68e6f13e204ac6f280a501421c3c71e81e9192a0f6c7268ead0e8a2c8c59589b90b72287c19186f70dbe214c42c8c59017631ac6408dbb1b9e07d45e78c751912092464f8ca10d2232d434a8cc715d624a434c8ced15e6263422f825119d204941fd858f0d9215b41394b2b94821f5c5608a86824b32c466188a68233046409289f09637291458d8a391332047c07b8b2b13821d145608b230c651e36670878d0f1216e2595ca41150d2ca64c68d88964b28fc4628b24964f28fc1de88c7164b175c29e478d8f1a3382591c80b101a055258dcb1b14712c860a98b1f81220dca58eca4312fe17aa58dca45014a02843b38a3b0fde04740f48ac1138226f43a2880d143e14b4508811686ab0d541be4b19948214ac54f427384e603c43288be4962f266446a896e962b29041de8a829627205440c861c96231b0c2fb4afb875e2bec30c4a8d87862a3241dc393116a20ea4d1c50913450fc6159850907e12c3e1288cd719d12c1602f815695f301241024ae795ce270a57ac21114592a8609a843e80830d94020836c933f28fc2eb8ae8850f052c2aa42519316094213ac98b050d08964c586951992089466d869919da1a7413a83cb131a1a8c6c486af1b3e1b2c6d98aa1133d0a2e4c5828a95e7262c13a469793161a5a575c98b0449198e4c586628457262c1154ae9947e27842424ae795e227324e8c9d110fd133626681e3147520ee41d815695c716f424f84968547393452285731cae0a8c3698e41133e38f42258e6694d728e42eb8a6a95c3138c27381c48a87139c2a14ad98c621c840858158806700cc01a820488c705342314037806600dc1b94ad780b2165c0d8403b86fa00ec1b9450b89fe142c4e54acd918a162c30e469f93c221344e3445f9ae2362c565869b1b661a7c6e386a31bb61abc6f886cb14c6117c4cf4acb9b1623ba514c5ff0f361e4a4ffc8e114ad234e4ff88d302ad248e4918a388e67) (ReplayFast.packedGroup 6 0x20646c98a7d07b6089238bc9dd0e2d282e3f48b1c87b331fc64081d902c21c92112cc5903ea02c45a98273152e2d4465a85a119da2bcc4c68d890d221a5457586990d3a0f2c6e78a35044a16ac40183931b0a07646b883d9161d25de00285688a73373c6e4897686f30df41bc82a50a7127a64ee89ce936733a4128497d86fa00ec4d04659979e28cc5f186510cb125de6ed86ab0db21abc45eca630d96282472b8e670aea22f24afc2ab0c2509d63cd827492af235445c480980760ad22b8c57105151bf623e847f02ad16a650d88dd0df9166e6e28dd70b52166c6f6463f8fd225fc31f46879012290a339c6730d0e2c42497c1eb105d20264f687668ff7290c3f4897f13da119a3f3c6630456199438dc31b1ad118fe33e89088c73198433246378fba274a315c89d08b1155e3f3890889bb2784538448f999a20dc66740cf819e18021bbc37702b1033e0678a35091e1ea451c448f948228e42eb80cf146a2b3405d448d8b0a122e325864088f708a423d83ae820328d42c589870201016e51a86ad1302016a240c76914a1117e3f4853c887b2914344894515f50ba651a871b0b0a13d2067c0cf148104de6358137146d09f605b8620834f28e42eb8150826f168c4af41178b2622f2068c5d70c7d033e06780c51465033e0d38137146e03442408a950c72045c52189dd067e2024300827d14aa0ba44a98a1b11ba271c51c80cb01761224247848b098a249451d80cf06520cf412087af0fa60934183813b04ce057c306814f0c5610f20d3ca45096e28f209bc117148618e406880cb152a277446e848909021234247848b10d6291451d8a390bae069c2eb8a9514361e6c17482bb026e1c420d3c45f09ba0b0c48281a70e21117e4978953067a24943e980cf0f5e24120d3c7af026d033e51c89ed0bae18040d385e70eb604ec33f80cf1149034622f80d1148a12dc51e445f818a28ca07ec83702ad034624480cb147603443e985571479034608b8a43147227b406880a1014a1d9a068c63901a2032c4f4811701fa133c51c80bb091e117c3d785d70902290c46e8637027626ca31bc6010ff5117e52188dd147227b42eb86010912123424784c51562229409d864b0c92133c387892512a625f44bb877307f218b430c851908be08a40a785030c1a00da07eca37148628e44f685d7091e122c2628689120e19f408189570a9a1e6c07e810715a618da4f4c4b71479034625e8a3c819f034406749b392fe0c1a21ac3510b6610d24d6c80302ae0e4e6f183931bc91dce426877292bf0fec45680c691c735f451e8d731b0a238a067c0cf033523d60b086e28e57378c6f2880313d2112238bc7e9090918e606280bb11ea180451c8117148a28cc52189dd0bae1c5a07eca39146e19f434480fd0c72099c083872b0499241e521809f014619f4483492594861f9c0bc48f5896e28f2395c7af0a751c96392872b02b120f626789250b2a1d4e56d85d88e2f2314337ca4311aa25fc3f4876b08ce0f443a6873a8b2f333466b44e5899e188208bca41022d09f64af89651389045e51e8117152a031451984890902123424583270aae28dc264815f123e246208bc1171476078c38b8a3c822f09f408b8a3c84fb26cc522411794761c5c09a848b091e09f4246848909020c9c51b88b311d228e42eb89e1018a28cc06580bb0c021394262859712ca259c08b824d0f5e1d4c12083290c1a29540a7883d0bae27844d688c5111e19ba41ec7c90c4e2b0408788c515d11d4e13e848f0916045c12687af0b2e254c509896509ca28e4244848d090222cc1938a3707ca23a42eb89e1018a28cc05d8601098a155c1de84c9119a183445f8727029e192c3a9864b07ca0ef446689ad07f20394505883d0fc62a7c41c47538f92036c30c8a0f099e251422147178196122426483758482155a08bc59712ce284c4b284e514721224247848b091a12044598327146e1d4c1f288e90bae27840628a33019602ec30084c504ce08741ba82410652057c3068a55029e0804101843d0b2a18ac3e487130c4e2b04114810f022d0dd610e826707ca22cc19380c5146602ec30085570ff61324306814f0402080c31b83730452189c1ce812d07f1045e1ba81168c57175c4f089ad118a24dc322862b08c1165e2728a390912122c2468481064e28dc47485d713c2031451989c511ea1d142cb8329118a2d6a2cbc27d091e122c2cb824d04ae23a451c89e109ca273428789c50912123438b848109760c9c51b825307ca175c0628a330176231448f8ac716ae2ad25adc91f126d2d5e05587f70fb1165e4748a3913c213944e689c50e8a23d4244848f0916123424088b3064e28dc3a985d7018a28cc06584c504ce2d5c12083290c1a053c2cb85d713c21afc5ac4597887a165c5ac4b5784ce143c1f2848b091e12342448481064e28dc0628a33019613142ab8b57099208a4306814f16b61f640d44b5b887a165c3ec815496b3231449b4b57806e0dcc100860c8ea723a44f080c51466122424784c513fa1f243a9891f15811d4e00087f30ea613224d9c4b714791fee46286459456188c2c6819a89cb290427284dd03de122424684c90c8a184a272c33f09c919be091892889cb28ec262848b091e1234244827d0ff629144748a390bae278446280c51466180405d888f09c2140c1298a1109be)))) (q (q (ReplayFast.packedGroup 6 0x2a42a280a50e7629f42a786810f4a160432f828b1ae62b2c6c58b4f0d361a840768a3d0a1e27cc1f286c701d238f41f280c91bf2373c7378329153e35a42bb85ab1cc2244c3ec815502be15342644545947a131451c8a45148223144478a35175228ec6fc8cbb035e329c50b8a130596037c74c89e1138e143c05482131c7a0f6c4f98c5903ea02c45a98cb3179e09cc54b8b51195e16846708ced15e6330c0628b9b114e33a41288a5f0cae1a4434a8697050a39346e78e6f0a8a197c1458d731596362c5a7869b0d421ee44718b548e2b28cc062470d8a6e14bc4f089c4820b0ca41f287d5077a13241ac81048c672b1c56083290fba18cc4398229174919be6fc8e6f07b6084c5d046638a421512076ca3915d2038c49b882701d915363ea82ab077a0d641bd40e99472175c462871712b20ca455d80e906fa153411486770e2a05522e1cbcf04e62a5c5a88caf19862e6c4538ce904a2195c32f828b1ae639bc62c81f501621a445a98cb30d2a168434b8ced15e60a1452f8d8b0d362b2c5a786a11bf2373c3dc88e316a915162eb88c5199a333c34087690fc6048c4398a9f115e21ec528421393c2175c462871712b21c3c194863f10de26945458a3c815327842628a3517521944462888f0bae28f41f280a914fa153c40c8b23133e21cc0af832915761324082c2ab06f902a662c81f501621a445a98cb30d2a2f3c1398a9716a232bc2d0869719c233b45798285198628d40628b9b114e33a41288a5f1afa362434d88ef169e1a8451e82e313c2195c5f18df90bae23147268a451b9e39bc1ed80a9147a2bf44f085d7118a1fa438b89590e1e0ca455d890913ee19dc5b040a99c7a1ee45aa88e3051602a432f816704c2131c25a8681049a048c12b8329073e084a054cc5903ea02c43488b5319661a541398a9716a232bc2d0869719da2bcc1428a5f1afa362434d88ef169e1a8451a8c6b015233346678681106e00140ec899a81bf28e42eb89af137a0414281833f148a285c50982cb13c2231444780c901962924574812308b21f7449487af01be03240658a4b067e23141718963103228f44af8b8f14fa13241268159125e099c38940df82b229f406f80e30b861604413815501db03b44b74105947227842a28619020a042c2a642cb948625fc33141af98b207d40588b53194e32cc5e78273152e2d4465785a119c233b45798cc3146a131451c8ba9018a2e6c4538ce904a2297c32b8be30d221a5434b82850bae23142db816d13c20b2c51c89e10bae23146e7833f035e1d1455a87431646023c3ee8633126e28f4439822907ca2e920d7c503067e28e42628a450cde39340d786e109de103c26441af9472278426285b70ca223144478ce10bae2f3c6538e6f0e2e2ba40918e3d0fba1a04494865f0f5e0a2c1268d73035e09845658d8b146e2d3c34d81a90d421c341ed81590fa22d8a165cb6d059627145918ab5011e1f743198a3d174e2b1a337c5b7118a223c2eb8a430d0e25fc3f4895713da256406f8467101620343378aab17452d8e51e8d7d11c61f9c5b14bab8f5e00b25d4c5d7118a14dc29785b716da0b2c0b689e11646271451d81e9156a023c3ee8633147a24dc5d3c87304520f941948ba595760dea5d1c0ed02a9198e2eb88c514861fa44f689590bd624b422688a50c461e942c385bb0d0d058e0b1831e823321fc45240e794861a1c0738958815323bc5a78d7d147a31ac51b8e4d148a197c1458d7311c604645aa80a90ace1ee208cce4d148a316451a8d851b3616ac5aa8e5f1cc237244a1847d1bb60f6408c45679cbe39841ed847f08fa159a08cc6630d561b6408c4ba19c7a1ee208cc6af02312e7e4bf8b1683471cdc0d1813b08cd2e763d788be81fb3334667821501f92e6e5e78c59146a28cc5f18651018d2e66114837a972f05944974b8f82de05cc5c78a20971b32ec66b88a7171a1a025cacccd199e1a0410c82150b492e4e2b98e56972303145204b6396aa37242cd8ddb145a1aac36c8e410d5e298c72986cb16c504665318118971f0aec4af4b8d8ff20fea49cc93910fd2e2e26783a284fb09f430e446d928a11b25c4cd8516dd2e1e171857914792af650d84c511ba16dc35e8abc970b14445774b839bc637941c7c38f072e293a5c0c32901560df20d7cc6d035e31aa5bfc1ed16fb06a42db4b7b99da2bca5bcce5f11a6398241dc17302de2c821ccc39910752af655e8a3696ef00ec018c03114312dd66448b50960f25b4583896896e705bc1434b2184822c82009c2d300252dc6159824110a22c8258fc38d19010d1e1a38b1e80270aec009815296df366c5aa4b6d93c21d144e24b6b8b1e0fea5b4ca41067e15e62bc8a4085c70b8c52048db9b86375a29cce3d11de2d3c6e38dcf1bb61aac3578e4d148a238c46d8b551bc63794401853911762aca577c96f15de25ca5b3c97f11aa255c577896e96c32d845914b658dfa39825b1ca091cc6395c2b58e670aea10d25b0c09515552d7e1fd8cb096bb08a43134b5b87f6195a5abc32916230b1c1bc484387f21902363cd911b261b1c4218a50959b378c6f288031075046608c86650b3628b2538c5b3077529566b98d8480c7018c4be483b917620ea40dcd9b16aa370a112c8c5044a121440d8d689023003c26442259b7223143288bcf1c9a29143b584851022) (q (ReplayFast.packedGroup 6 0x2c963e78b749293252472f46658afe1902330c6610cc92c7e27d8a4e961713ec1f74aff93da1c7a57eca3b0a0205341024afb8a02118a4aaca3b0a02255203bc07100ee12ca40bc4a5064d1dce2d38b75102e20ea162c2c513a50c663b98e5e8613013c18c830882fb05f40a948318b16261c59188308af32a542bc4af392fe23545a649c993922c2c4e24aeb99ae20f2073c80d0442039a495c98d125524ee2c3864b0c3d1816302893a957f09cc55f4ac7926618fa4b4c9bf137625a24b9caff1649092e6cf86a083af092c0eb482d905a25ca55fc5a716e914e629c8a42957714cc5204ab585b6257a3f7c31f02c212423edc8b50fdd1ca651e8d7d06362e222a8cb230aa1116e15f872908b5173616d87da850317344ee87e9118a121419487e913ba11942e680950e2e0a044394549918a267a140c3890a9109a614082689547140c15d84de9337266c51c4a9783d60a1a545ccbb04a118ae114887d06f917562ea862a87db027c1f642919bda0a42544c4cf1149296e06c82909403297c6c449ef9bde0a420b1c1630921266e2eb879b020522762e9889d10e509c62c382710c451c7e0aa871f0cee119a144c7e113a509e613c8288868f140c1a345978b9a12120fcc1f90b2d260e2c08154927723142c089ee925f03c42c7492b9b12244e6cf886a86930d2426448e39c86394c734857506a209e447182889207059c48148ef9c86394c734857506a20a0413488e394e215ac7318e6506ae38ec34648bd9ad20892454cddd1be1229e4548b6e844b15dc11286619afa19820fcccbb14762e340fc88a691772c7c63f45ef9cbe17bc730472598fe1c9464047db8692214239ec01500222a8a0f0c1e1148119ce476873d0ce51a5e04780990fb50a1634b8284915f2bac14246998d2e1a621a7caeb0d310a061a7828084f30d3c13c46a1969e1a82437cb4f1b9121ae5a78dc6849309245a940b181622d4a41eccef15e520ee6458b508a1f143c51d483795e22b1a342cac10d091c5e38b8a3e906728045224617814e185a0adc08902b520be0518a5a90130e1c284832907ca022c159837e900307a449547d9880205ac250886a8b8710445cb40d181a228fa061cafb148902de05b80c28b67262455f459b880a20ca108c8530fb103662cd8210815f02bc06c41af850e06bc4bc428b8b660a2a213c4270b851ee61108b2312d91e464cd828a8f1f2d9472f4773927639823a9c6af1be222f238ac20500720832348ccd70cb519be65d81248cc7286c3b943ed9466028441e425187da094232fc82d103a0d72319c68b0b3d180e51980dd899e1d4c06e4481999a333c29084808b872c8c31b815487f70fec32a45b3994e266a2d5cac10d3d10d62ba856b0869073e2ba81ce8adb1a2c52b41d583aa0a422a2c7af0e6d113e1f28800860f2a5c5a842259b3a2d52109c97f0d861b145918b84815302a41098a37098628f2109ca4104260f9451e4213947608940f181e5147202a452080cb09920904158837b0426290c39684ef14790896520822507ca28f2112ca35015228ec1838a39148228f40b781730482142415984ef107608942028a42860f290418383e514790c1e0628a33123e142451c856d02be0a1c521897f11ba034418383290a8a04ec22789788adb032c0648a390a12132412082b106fa084c521872d09de28f21bbca3902462b1c081837689df142415983e509de2dc22a2c8c50bae27841b9837d012a2aec43987dd02aa2b0452944ef85b62c82223ca3718da2014115444196ee0df21eeca1313061eb43f543bb899e154c31142cb85662022112c213112a28f2109c0d1157625620fcc3fb000a15b40ec41cf86a215ac1a785b305020eec13441af827617ca082c3dd149d03b6521844715121102074c165105d02a652080a90175037e26a84e9169102a60548a45098a037c3c886050f1e180c07340df948a23a40548a41146a131406f8a330189039e21385b681bf28e406f8a45118a17043cd85d70c3a161c5d48a3b03ce1d0451c80e70f36175c46289e114362d244e281cf065a1b84277840f0991037e50d84dc8153180452288e914821c546538bcf04e62a5c5a88caf19c228e42eb88c5148239345228a35098a2ea451d8cbb015207a40f381e503c63a644f089c7138a27e428780df13c2078c2eb88c505c628f41f280cb0992090415583bd06f60d6438b84591c7a22ec51e83e51afa0b8c406880b03ce278474c81e303d223144478df90bae39bc06280cb09922f8c12082ab001e0ef41bd809503f20d645558ccd024608940ac868518d9037e06f8a7d0a9e160407681051479037e5098a39146a2ea4462888f07b6084c71e8a3d147227846538663018a170a054cca7179e09cc54b8b51195e32ec6618a3b098a28d451c8a4514822ea4462888f1bf231640fa80b10d222d4c65986950b421a5c6708ced15e60a142eb8e4d1b9e03145cd8657114e33a41288a5f035e278450b8a1301be3a6405487450e862c8c51e8d7d07ca198c6c4865f0d3623bc1458b4f11c61a845aa866f14fa160431940a99476131451a8a41147229145d48df9197606bc06f89e1138e143c74c8a1714260b2c62c81f501622d4c6538cb3179e09cc54b8b51195e16846708ced15e6330c0628b9b114e33a41288a5f0cae231444786910d2a1a5c14285d71c9a) (ReplayFast.packedGroup 6 0x29a2469c46911a62c725e2c32d058e0dfa15dca4b02a60aec4afc29512bd2ece5208add817603343ae46a98eba1ea42eb8add0d512e9646b8b3890cf28d42c5886691d71a0451d80030d92055a293c2650976149a31bc8eb0c6d29a651b81b914d206ea5c4c6ad16e323a44cc897096432374590425f885e000c12f4b6b947227842eb863c96c722840a18156918728d4521867f13022c0c18588c283df07bc5624b2193be264254cc98f15312c7e0a985bd1589132e521829709952bb60b684c515da2172581ca430cfe26043904abb89aa27744208333147d211e133820c8173211c33f80b912f921862e8886095332dc45214a1593fa29ec57889c293d328b41f18dec91f3213446e89e88bff17fc3ae48f18a122c8241cca3d054a0c0c03d87eb86f628ea2f0ca37097223c22edc7eb10710f9e1f381fc89e313c458f44dd9232137228ac31d0a29171e2e385db0bc104de1398136818f23e40638a3484932e3423b41f5849231fc05881f518b2315c54c8c808503215414049db942a28da292c525146d1c7e38f8a4284a30a0c12849d385be2eca141c28315751aee1418b888afb15f451a42c581320b1231fc9ed0c7d181e3a086068ceb026c33a408981121aea4becba51485217642e8a3691df2d8c51b48d985be25f23d1c8d913a51aae46587a289eb130c355413d8bfe13d2006c00d0279205e168881686130c2451e47c78f8e290a2eac5d5147d15262a48a3e839f23bc0e74637909618da0f5c41b03d625e24c8c9cb16062712147c2cd051d11c64c8847084ef09dc51943dd93b60f722e6c4190b99097e12f8de28ee72dac1aa43078ee60c1a5e1c1e704a504160828b809783006c00b8078977f008400e8078977b28dc0b388f29777099c102473993261ce2322c6210f5e19125dcc2c706f52e3e16d82e10fa60b6c3ea8a21050d0c164c386ad06b9012e46e8b8e804f01b4013804a80570c3c0158304976f28dc0e48b4c8ddb290c46b89df07a1121e37680aa85270a841498487147d2be634484ce809b013457c49d7947219fc56087a915610b2e1658a3c93a3275c4e842cb85960acc1874a8f860a06c40358049099104de09b8a8e960b01ac1814a91856a0c0a450c1b900522c12181ca3d060629a4187436393020d8a2dac2af07e905a645088cf02d107fe0ff85b48c0f286c3ff41179cc63a6408b445d948a181c548845c8ecb16f43b24ad58e9e1d344524675946a0c2c4c386748c772b5431d43c187920f040e2425f9bca200c12f4bb59466133c0ac85dd0b612ece29981d111650fd61fa8a4497631d044ef89ca8c3f055459185530b020484267861e9747013c0da49018d0a056241aca350f52240233ac6750f611726200853305be17223f5cacf10691aee40682210d751e463f58790969b28dc0c084bd04c22852549cba31489285621681b9009e2852014c1b9005206c24b6cb4d12d906ce54981b2958f23545634baf8f36187c31085870ba21c3a5d6c8dd16810d561aa830697530104018836c974f290c33f89df0e41211e51c8741147219fc3cc8846974b19fc4ef85f2851f0ab41474ba3854e0b623fac6b30fe92e860ba8253149e128c25743658c82189430f81ad119a0d925cbc0c514812e3e4bf851696d72dd42df8306951f31ac51b8a3518ae16fc5b548ed951e115a1fac8ed13320fd24e9c7df13a52e362958a4085530bdc0dc802905512e2655d89b2970b08a437a4b779bde28b20efc74103bd2dc633f8a6096cb0f641454b63837e05040dc4aa19542290a5b0ca3702d612f442e4b55898a12dc25e86270d1628da0e7ce4d1c86394c1518e69039d1f1639f87c502b12d36584896a84ab1ebc12a861c8f4328dc0b387a086ab1a0c51b8c6d18ea2d32021c043007e0d9a1a6c34d06a92b7e2eb88c510e5268e12089a2955f0f94159803a9417282c521497d85c62cd2285c97d08d22abc2854abb84e61a0c63a8b750cdd105652282b1082a20ca03aca37037201d4371489d918a227243fce4d122e393a0d3c1a712311e4643f861e83b308a45c041d399761e4203ccc7f1902076451a85bf146e074c03c485d8386013c21647a38f46275c42e44a9895213b245bc333157118ee51c89df0c751ede25288b68b93128445b45798af20b7c52045798b9215e4205840d099229022bccabb1472286c3db873d0c1615e43ae47b78b8a28ea354c8c50b16186a02ac3e5009e0154120897c87bf28ec0a683de89eb1edc354443f8b1613d2213c2bd084d017602e843e95772b7c55d85ff0eba28e255dca3314820312293c3eb09fa149a2e4ca3914861e642eb85c88af32aec2bc4b5391ae29125a8c34113892ad619e8ab4969f02542d8453f9486260446a853e95bf29042958b68942b05040ab47a1838a06e2238c7a108e119ee407873302b114fe521867b126614fa3d3c26f1615097612e87a68513236414449d993c20f524e4c7e1148d0d8e521870f0be624941b148c3817217ca3a9c50707dd1cf63a089e113911aae28486aa84ef16c456f82768d570acc23141cd83020732292c17d02a6015417b41cd8a66125a03cc1cd02ad01c603c807088e3230c292446f88e211bc527407180e218222f4cd711596362c435869b1bb61a8435587528a4b28544ec85e8830b14141378524827b04cc09e873c82fb06140be4b4d8ee6))) (q (q (ReplayFast.packedGroup 6 0x23dc1718aef098a290c3ff896b03621e0c02c8139110a222c19a413985c623dc59c86e5148a1e8c11085df0f1501a6036803d047e08bc3058223148202ec06284c9075a286c024804702be124c47b8a4300d2106c590406994860b8c5a081a1146a28cc3ff8a37037e066c0168a4504ea28fc03482e30d8a25fc4b540698a2a291452182e30f3625fc5b387390b1a28f44b684c5132e1e0c0d8805905fe04e45198a430bbe172c2e785d9062a218c46786490c96232c034413982aa1e8c51d88850e62140c5e2406994a227941e84061898a07ca01ec03d0192290201ec03d0c1608bc0308a41019602ec06282170b7a216442d82211466286c525872d148a23dc11f8b2b0b6e13144cb899300d20ea446683a1151e0164044831d0682264451c8a1b0f3619cc39d8a29111e05643d981690a2501a6520806111ee032c2de8a1b048600f410b885910b6088451e8a9500d226244b582e307ca0ef2034c0611482032c01e82230486085c51e884d147e2a54276806902be1f541f283bc80d3018452080cb0b7a286c47b803d044608bc12180c5042e216442d8221047e1cb452285b7098a2cac51b8a3d109a28fc54a8a33063a2c8c04487f500b22b5c51a8139036a012426487d500d201ac1cf8a5d049e07142758ba8842f1cb45228a1b149623dc50a8a38809b26645a3403d807a1d0451c403f809a132201ec23f045e00fc35986bd146a28dc01e81bf147a29a40a08a3a807b290401f86b3146a1af436286c3019601840648243047e08bc1118a3d07ca00f451e8a37146a0324030823f045e088c0e1873714d200bc02484c912ee2c1201eca3b147a292c50d88f7007a28fc50d84dd147104f603d8302807b0f9451b8a4b11ee0ca40e582c70a1e13e4283837b0a3201ac152815302ae012453483c109520d841de81c5007a0bcc1ff403f948202ec0628a33019601840648a1b0e5a29142de88f7047e08ec117860b044616cc01f8a35042e143c51d8b2b0b6e13144c98a3d0c0a072c51f813d1471085e52080cb00c203243968a4514961e4c47b8a1b0a3228fc55c80bb179e09cc34180b1018a2f8c519865102ee1dcc65a803f173632c42d08c59146a088c117823b047e16f46fc85b300161a5474c8e4d1cde373c121860b165616dc51b8c6d098a265c4c98805147a19bc54f8605107a35a41638285131a085c51e83e5054a1faa10bc157197628e432c8a29091e277c4ea87b30cb638f43d585e9111e159a0e5c3e516ad04f646283dd07f2170201fc223045e08ec11f8061148202ec06480cb0b7a1cb452580c5146616cc50d8a4511ee182c01f801b0396286c09e8a37147a0f943fa85b705c6264c23883bf1071072e28c8793157228fc26a82c7053a0db41b388cd035a0cba01fca41018a28cc05d80cb00c203245258223045e08ec11f85bd0e5a16cc52288f7048600fc02484c912ee090403581cb147a0f945a1802a839728ec50d815701162b2c51e403f943604f451b8a3b0f3e083c0e584c5005206e44508a3d0116086410b803f0ea628e41028b6b0b16143c51f83610f2623341e08b4b0eaa0bf2197c58b065d11c62c5879f08e2210a548ca3d059e2a425a1c4c503952b2e1f2800f06f6143c1638519147d16ce50d85b3027a28ec51b8141041e017c5348a3c8b67291409c8a370c0e28e209cca35143623dc09c89890b662dc44778a3a95572284107497780da00940a945a58d9216943404061847625dc5208061019228f43ea82df05c6286c47487f5146a2cac51b80e91475266e2e888a48f63263c33f87b092ef29040628a3312ee28ec2e28a3c92ef28dc3038a3880c3018451980c51481203e24f88b28ec3044c407897700f1018651e8061147117fe0e489da81cb127c25e849680c3290407280610c0e28dc11d823f087203a451d443985fa04ec21c40618bfe28fa028c06100a229a2302ca3703862e8a2ffc4c90bdb0a5c55a45e587ca0782072c0e5146603145204431893e033c24b420b8b1617b2072c0e51686090c11f823b0c16088c1058a41019628ec51c8607146e03a42648607146e03a42f28aa304ea10c455a8a3c8a7302cc320420b9686082a128c0c7194e195c13983070cde28e432d8251091e1a04002807888731b9c51d420b946a17fc51c40e59482039451a8add147104fe1f283bc81cb29040628a3301ca181c51c40e5968629045a8823b047e179451b813f019609046b48bcf04e61a0c0628be3146619440bb8773016232d407b8cbb11ea049441e898d099200044028c6d00161a5434c88c5143608bc30582231472329c4f08add04ea18143a0879b0bae223c2e0899b18b2128455580e50e4e1d841288e6f000a124439b8d71147a35f434e86e31596362c55a82ab091e1a8421c8297041615c474c8a3f1b7237e429c4bc98b0229da5a8c5e514820314519823f047628f45e4813f146e181c51c4aab909a286c1a08b5103da177c5554bcb91d229ea5e4c0cb0482257c264413f8dce28ea099c133027d2cee2eb88be91eb31b451b8bcf0ca22cea369c0fb0da50e366408c7f199a333c24787710719068e2c3858d02b223d40d1489f913e290a475ca33172d1b4e07f855e882b1dc455941cf8da6073a154c48f11d505f651b8a45029a12e420a808b02fa0aa24b0c50912c117a651f8dbb07c617a25e3ca370dd6) (ReplayFast.packedGroup 6 0xb8c01e8a43126224cc121860b148228f405d80c507ca28cc0f084cf175e28e2030c03d1486286c05988f709b22ec451c403191ee25fc4ab897509122ab43c18138801f00f45218a1b11ee003c26c8bb11471003e0188049147a131401e8a43126224cc002823f045e182c52080c9018a0f9426487d514662a3c00784cf00b22d3a018c03d148624b4520822f047e01842628219146e07cc4cb88f7007a290c01884d904ed017e520803d016623dc1978a3f01d608b451b80050192017c0248455099225dc1ce862900d613142878a3d14760f940a080fa80bf00f452186ab016623dc1978a3f01d608b451b823f045e017c2628993132e07cc10c81b909b209da0dcc0c5146608ec305803107f2096202fc005047e08ec117839d08a2114c0dc80291476083c51e805f039503ee01581ca81d708b450d80b3007a290c11f823b045e182c14c8275054e290406280eb13be28e2075ca33148625fc0a788f70be617ac07d80eb0fca1f7c267825900b206c424487b90b6e2bbc11887831626035606a85e2865f290c4ee8a0a854f02ec5204275829e28dc11f822f098a264c4cb8061123a07cc10c8a410063182c11d822f047e286c47b8005007a290c13a82a7147a0f940dc878311b228ec050820f00be22841bc82a500610a9e2e780950409096612c85b1012a2eea13ac8f709b60d0c13a4299816623dc01e8a4309b209de50d850f176228e2018c031061d09d651989cd138627443c08258845b29040628a330c0e28e201fc00f007d02ce0598a37148203145198607147102ce0598a408173290c51c89df146a260458187990171077e26284bd072902ce51e803d148602cc51a897f147617140ef8a3b007a290c2e288d512fe031451980bb0c16277446289250fda133c2e08a3883bf28fc0ef8a39120e090c0028a1b007a290c2e288d5018a28cc05d823f045e182c51c8741075a0474267822d065217141f2800304ea2c442f2814102360b7c532822284eb223c51c422d87fe06f20efc03d1486277c51c41bd9486235438781590fca2c720c8c4d50a06290c2e2897f1472181c1d689070236133c0e583ff13c5047628785031395046e0a081bf14d102ce0628a33017628f401e82430c1602cc2e28a3a8167290c2c5879f0d66260450d88d90bca038449d86ed1471028651d808b040a28e42878503176102260a481b90322183203ac6ed0c920ffa012ca450fe2047408d822c800b28ec26e8089029a009401e8a43048608fc11d822f143623745208a3d098600143c486c30d8a1acc35e831d146a01d40594005814228cc0028607147101de02781c30379001651e803d1486290450d88d90112137405d80a1147605341978025048608fc11d822f0c160e8402c827503be28f42618a3311ba286c00282a700ee133c30184b30c8e1e043bc807d00f623e405988a508c62a540d684d306cd077e0ef8741147109d6117823f14761374044814d147a0e8402c803d1486286c0508a33065e08ec13a878103be00142678277012a2bf45908a3884eb28cc51c87411451077e2618039164228e201cca3b029a00a44aa8afd00722d8a0d5c04503860672059c9c31576273a050c0c5148102265208a39011200f452189df0142291405287668143182c05d832f02b2031451984cf07fd022604487411471022650d803d1486028404480c5146602ec305888f147102865908a38811328f404e84dd148a00f452188d50142182c12180c51436077c4d4885b10b228e43cd88c31466181c11088cd13fa22dc11f822f11b20e7c52e808915c229a40a789ff03560c72044c03d1486216c42c80a11352291446a879b018a28cc32580bb0c1602240628a33017600f4521860b016616441b2831d02be19dc13a40898f36290c4bf858701120a6438f41ab901a06aa14cc2a106c909d614c84c883bf27f401e8a4303be28e2050c471014228fc522803d1486182c52080bb018a09d43314471947e0cbc15f803d08e228fc52189dd147e290c426889888e305642388a4289bb28dc52080c51466181c51c4471947e174c3f488c513ba14f21ffc79b13350f0609485da87430e8451b420b841628d21dfc2251b850eb605280a10ecd0ea602b8a3702920e8626181b0868328d42c585f0866b248c29d4075946e143c4fe850d040a00e403a432f807a290c46e803d148625fc51c879b13be1d04436404d809a291217fc1c70e5e28d217ec059029e1c145024025804a28e214ec581062909d6519864b013e1e043bd85390c05093e591896a84631df43bf85b684470b8c5b34219898a2664014421794361d1c3a4834116462bcc04484c50b31084e591804a804b1d0401241f380b2131438581b0836b17ac57285f482d319fc36e406d994e2a2a012c03d1486290406580c9004a074425f8a4513be27f43c94025807a290c4bf802480d31e1451940258c1600f40128a41017603145198a1b0ffe03240658a4316421b940368a450f3623dc45285cb0ba201a44b585b7164619cc52b8677121e08c42fa8159102a24ea034c0c5146600f4521823f045e182c3c182210426000426284c900d2012456d81b10273016412c406d8c96192452189df0ece2912034c0c5047e08bc30585e30bb20edc02c8a8e804b00f411f822f0c1601b401280691312290406480c50992012450d8a330926)) (q (ReplayFast.packedGroup 6 0x8c52288d5047e08ec305807514760ca4281819109bd01d651a86b3017100c601e8a430062277c51c4031946e003c5208a1b1d3231b40fa80bb179e09cc1aa8cb5018a2f8c51988f5196216840058695000a090c09b8a9f1ad21a6401e8a430046291446a80c91bf239346e7823f0476182c65d8125107a263403a85e505c60b7c3ea8e6f0fea10e462c8805006101d601e8a43148225fc0628a330176008c522860b1472223c03a4137948200f45218a3f13ba02ec0628a330046291446a860b12fe23143f68925099e170451c40bd826e195a050c4c7161501be08d8a3680d70aac037837a801f01ac26288f7007a290c0118a45001e0edc121860b148202ec0628a33014208c4111897f03c224ec03a8a3881431224035407b835628d2035c06b01922902035c07b00d602f40a0807b054a286c47b8049014228e20a0ca33018a290205ec4c91481028601e8a43047e08ec117860701422aaa044ca430fca05e203dca1b00f6143c47b84d9007a290c5d88a3880f701ec0628a4080f7290403d879b147101ee519800f076e001411f823b045e01ec044803d12fe290a044c03d1486277405d8a3311ee008c522860b124a00fa03dca3f06520df41c1807b0c0e28e203dca3b007628dc55589db009206940a0844112ee0c4201fca43118a1fa4393893b0f0e0562011ca1b00f6008c2648a408047004400783b7017a008c117823f053228dc261803f007a08ec52089d301120a9a05ec22f047e0a6451b814914d2057c01e8a43007e235c05e8a3309860014159800f076e182c17b82e3061e2904153821b10162c8c10b8281147e0ca413b844085ef0edc51b8a43175a28d40a488d70566290458d8911065e28fc1948bc70fd50a9e52188d7146a1acc05c40bd946e0ea405e42998532181c51c429994660314520403f807e29040628a330c0e28e201fc03f007a290c51b88dd04ee07740a484c9148109de01e8a430a1e13fc5d88a3880f7290400782db000a0cf411f823b045e01ec52080c51466181c51c407b95a20acc1db803b00f60df213acb3d1485096612b851f095a150a11bc69b1afa3622116c2730b1d08860a683a0843328dc0a689b0836b290c3f28931036907e62e5831483bf07e44d941b998ea2dd20dac1b51485050e0af82eb0b3e17dc0a98a350276132a059ca3d003e0084059413d83ce240a09cc5230f4d04565278301126a11bc52240f993fa21344e740eb84b6099452740d781f2290a05aca450c522c24317407f8b1629e203ec2d1101d01ce4c3843e807f00fc0628a40807f291401f80731466181c51c4073946e130c51e403f807e2902011ca3d082e29d41728023046d00fe5228005147a28cc00783b7047e08ec1178a3b0a1200fc04580730c0e28e2039ca451476142451e82b3146e2ccc0a688a100fe01cc1d8830e80f728f41598a370606130c03d802b02ae28dc01081431555003e52080c51466003c3038a3880bf0f841c0837a801f28ec5208a3d000a0f9402f807d007a290c46b8a37001e08a4121822f14361acc4c088d903be0c0c3a980b507ca28dc2bc8a3f06520dec1de807b070e0f245db40b592e224344be8a3880c30ca45dc405f80be0314520405f946601f40078061148228dc51e80050a0608bc11f8a35023600f452182290486182c05d83e5067e0dec01d80b512fe035c52189dd00bd035e51f82c7000601d451c40b5947a28dc5b082df027a055a030c22f047e28dc51a8a3d023601f401e8a4311ae003c114800500c228e43a089df14362e9408e8a95148228f451b82df07ca0c0c01d883908822d32030ca39143601f401e8a4311ae003c3058ba51762045448d80610b6d02ce1f28a9080c3290c4ef8a330f06088406b80b500c2178a02fca4311aa282c486805f170e2d9a02fc8d5118a08c4393805e80fb290451b8a4500fa003c11481d1106628ea044c089146d01f60078229007a290c11f823b045e182c52080c5148a2af451b8a3b16660f7c284814d0116025430488a1027201f41718a3d07ca0c0a007c03d148602cc47b8a1b001e136c54a8b391471003e117823f001e29140758a3b146e08ec00283df011605342848b33148201fc51e413994362c6c59a81f30f06173a03fca37148a0acc26188950c1201fc45040fb94ea008c17b40eb81d6031452040eb9466181c51c403f800a08bc01f40e787c628fa06ac2df0bc90186324876680bf24ec3874031948625fc3288bcf089638ec51c8ca7151617a45058925118a2b1c2678bae801f003c05d8a40801f003c02f890b0a1e00f45218931126608b40598031147a29041718a1b11ee090c11f822f0c1603141f28a33099e018402c8a8f0912202c07385e50b6e08c4310878301a9018606280050476182c12c85b100920182018c00f00be242c287822d016628f401880c5148100c601e8a43126224cc50d88f7047608bc3058a33099e00c402480fb000a182c3c180ea81f725fc4ba4031840a096404a80590bc6281401840eb8bc62904030c095102100c63c18b06801f00f4521805f126224cc1168a37016608fc11d822f0c160184007845108aa06c451e80571466133c07d400f807a290c059822d00be003c564814f01d616a451a89311266286c117860b0062031452040319466133c01840eb81d6017a07dc45108aa06c402c825881d7) (ReplayFast.packedGroup 6 0xca426c892102e2057c0998135029e28e41bf814f043a0804101802d16220b1c11f437f927a1ebc12b80ab06fe13e41cf8a4e86ff0dfc00180170bca247c39d83ab13fa057431387f702a90eae5c08229075e11b4387830c86ff28cc58889fd0186189c1148887111a224c1bf8ae700120e8c0458a13089a1bf4186423f93fa2d741bf4065850628d405d853302ea0324065818905be16f424b8a3f019e1d9451b80c5146617241f285e5123e28e41508a3f146e28cc4f0899f047e215454a885300c90e9e51f88550b2d0e0e1418a35017614cc2e483e505be078c0f28a39018a28cc06584c90eca16f41208921000228dc55a8a3f05422784462899f123e08fc42a806580ca2462141c283147e2b7451c43138a66141c13284bb07cd0a0e51c832b050610342644283930e14cc54f83910312073451b83b501761ea429982df0bca162c06280cd1466085c30e85cb0d5a2c8c0908283099d073616f84bd0399062629982df0722127c2508ac31312127451a80c50196033405d80c914661794269832b065224840c487d314722b74434888f035a17441c18a350f52162c4cc8313027619e4306897902b2053c1d583a707390e0e51b84bd04c21c443a98383086610dc1b344d3894228d451f8add14710e4652282b3096e136c200839109a611a452083e50055136e16f8a4089b3079c14c44d39482134c52285c9146a290456e8a3889ab2d7c456835489a7291451f88091481132e2968409092d082e51a898f041512ce48b8b3e84e709cc5ba883b153608b2256c4c5085905e60bc8a368753329c1d48cbb16b512160ac870f0aad0e0e1c18a3688e328b412f8dec88bf28cc5f186510b45006e1f2801b054a018222ec2e316290e0e1c383830bfd11565ad87cf072906fe0e181bf03950e4652284b708b90e2e371838b07220712229c3a101ed11465df87ee88831ea4433443f845a2d6a21dc8ff00ba268214ec29d148910e65ac8a3e81e303c45ba883b153624ba158c2b118ea20ec03a8c59125d0ffe1ff8a3e884728d462b85bf157d105e2c18510854f0d545af8c590b7e0a9c62b43ff8fd227b44b980d0807b1a4c01e432f80160e8434a80f7065d068e0d18a3482871d0c0a14177856205da1fecda110d50f866d0886e87bf3684350423794be08da1ebca5f1b150ede4c682368763336441e43a999b226ca0fac1f5196902c60588cb2874302c465a400b8162002a063c0c70ca90e56063865686ab031c658427384e6169a169c2730d0503c607885a68507028c1aa4039807228da036c28300d905f6048817c8437288410d40e585a2039215dc2d305750c061418a8a859b0c0451f4139898e04e2162c2cd12bd07be20881ee82cb2a64521414982ca0522133c08f058903d6133809501ea176212cc3d704b10e06405863686fb025c33a428990960a22006c17b0019069604f81a486ab20fc33c86dc86872464386433d8a6e290201ec69500790cbe5bd88ae807b00f445742b181e21a0a14ec14d154d08662478bc10e6616920ddc0b1001632d434a4065948214cc0ba81a902be13240468b15119a18040328a450c6628e2032ca430942125c06782a106be019451d8a3906f61a14447855913ce2c9a08ec11d0a122d4a040c8eb010228f4002408382ca051c0dd40819472020c040829d02be29042978219138221345808a95147a0f945b48b150c02132446685d70556223c51d813d06f61ebc1ac87db1251021646688be8107290414e815f01921f5451e408184320ac414e815f1482213454a8a3d07ca0b7c06480cb09922c5425f82ab14760b7c1f2852f03ce149c1bd8aa30102020c0428ba0856328dc14e8a41138226ec4268b0110aa214c54a81a9065e13fc1a1832f056228dc0d485b8856313fc51b815f011a29041718b7f098a032406584c9147a1b9415883e5155e0cf421d434392d228f41f28aaf05660dcc1a18a3d05660f9426284ff02be100c21d8469005616743ea43438096290a19ec8ed0056142a197ca37035216e4522429d853a28ea0a4c1490aa90c4645a84ce860f23142c08254853b0864520830703ce2464297829d123e246214eca3712061ebc51c85d7118a0a72183ca410175086651a885310aa26ec4df8a3d060e23ac10c86a914710c1e3de8a6b164509b6521897f14c10866520833f171a213a0fec14f158905c60b88b1e836714140fe4057946e130c0a6821904da015c0d9430193da117a162c09b063a0b1217bca4313be235c376815915ee20ba16cc587016e186a153c805146d0a665c68a1085272c8c3ca426f857a2272050c26f01410a0626081fc843328dc02b84c3043109de150829704e9090e13a8b22847f28fc42686148463291415682d8845f0b5c295849684470b440c080e4840f29140a2846b040d086e3e9828702a5085e4448622836319343d28b3a835709e429a8268834b029c491419194721ea42114179836606c20b5cd7d147a08dc34e871b131905060158a19061d049651f8125019d04de09b8c590f5228e209bc30704e62f3c52080ba824b0a84242411b82d62d1425088dd148502e614a8293148501d651b8c6b0b7e06e201ec0f716f500c651b81670235008e4bf87df07f9003e40587a2800b29040628a33000a181c51c4005848608bc0028a370062290405d80c5146604dc01e8a43001e))))) (q (q (q (ReplayFast.packedGroup 6 0x32406586a68d8b39345228dcf1c7a1b1452146cd96b622b42b4443f946a315c2df843e8d8b08046e18dd70bd11b0e6e782010b32174a336ce4d1c7a2cbc5228a43159a159c5178e671c8238f45218a451c9a159c33646b3976a1802263ce41098e1b542258e628a37146c51746939c821a4a358c39300f117a63578a63165e1b442e985911cbe398413c847f128a0a3439585e88d5728cc06246a785aa086a350ce4f0ba515a65e7856916b5045e73381168457194411545698fa20e541ef80a50ad11a7e5ad88ad0729173e72185a7098e112c2b985ce8d3728bc2364699945e11b45c98e3b0ce617d22e0ce430b4d11b672085a70d0611b42e046959b8619ba236ce67089611b2349c5a70bc715cc2f1468d93021ab44b844c7898e291232cce670cb11a0e2d286d10896393a263ce4f098d19d632488a48cb3162473186588ce70d5c51846719bf2174a337c3e30bfd01d616980748177290405d41f583ea03da336ce53022d198e0d485b88b67394c1348e690b65045e2d281168bcf261c4b58ae70d621952294c5330fb107b60ae891f03d90fae6e783e30bcd06ce1f585290365196e5218a470fc2230a32cc593051a06aa039ca350f5201ca004c9fb0011183636885f50b22397c730827908fe18341464657930e2c8c28b465590b6216459187bc8c8735c41f082010ba5179e35185e68c7b298c31bcb93053617d2263c6d111c50f4e4cc83d2890b19fc4c0848484d7131c135462f8d5a2e7a1f7c0c7161d07260e48ba3058d09ae13583ee8c472e0c0c5851a837306e413944759cde15d220bce670b250ac651a8a47082e287207ccbbf0561034e4f088e9158203e205fc0bf01a511b67278a451cce39a472f8e61100e394c23a846c8bcf1abc2f3460d84be17a22f1c5910bc517fe35288a90ba506e63e781b881e303c43e781768beb1b442e745c18b2217022f3c7c10bcd17ce14682788bd71b442d283571c9917a651785751c8220822d1ce410b45179e3658a630b222cbc2f1c2691cce16ca2efc7c10ba71abc53186cb165e173e2c88e670b8309e42d9c57505190f166f683c48b531a3473245738ae61b322d3c5731cb1169650486cc8b47282472c459d9bba37ca2cccddb0d4d165e6ed8df28017002c34a45919d3219b22c4ce990ce10a3674c828c8347162c0d14535944a28da259c50f09650626567818882fb29cc0be4083810628da286c0f10a190e0e29a8a388443088451b417982f228da010c383147d006e010801a80fb100403e40b3816628f210ec21d14650dfe1bf8a32818f0d5406341ef82de07ba288c51114790d56139835480e701cc51a417782ee2dd226ec70f09ba056220cc787112108c65228419046115e614588bc8ad728d42c4879681a7034c2f8444783c6101c07444118822290a1e3cc6d088e0a2c6668ccf034a18e43b8849086a323f428f888e854719dc4c140d99c9a29146e780d90cce28b47208e53104215d41a8827914e215ac73182a31cbe39842c8866a808b0b4c63a85790b460f1c022451d856623c2100cdcf040111a652083cd0a3a0ef21bcca6903860de21c5c46909e90de61c58378888b237c22244ad8a1e280a100c6d90402376a1f0cdcf0d4e1a8c6ed83e31b7213fa100c20107c10c7e4a4831f14a1016602c84ac8b23251423f872a854b022c1c389f681670a9405945198a5e14622c7c5711179069666781a51999007e010801f0561160e04e809f0921029e05280a70921005e00b8019056115e659282728aef35a445e857707c10c4e1898a2c8aaf28fc6dd83e30dbd15563d78b368a7b13cc26f453b8c621c843e245398b96154229ac76d0cf214ea28cc4030a31148e4fe869e89bb1f9448444db87f60ea206ac0d5148110b651e8004877f24541df41c780b21bbc0e3842c88d7027c05183d0887732ec23543c786aa1f3c5af4363948623541b1429f8da61cfc0ac405d96be1372022ccc3043101065218a3f09d212ac14f83c709b60104167805d056a10ec02282f08a3f397c7308949129a1eaa193c2df064d146619984e9149914565b783e0889b28fc426844c8a27290c3f48afe89bb32ec66184dd0761010614f84e90081144650083fc84332c3c10c83a889ff35c427f450d96be1d841aa446b96be11aa14eca450a120a720bcc14d098605e2285c1130561141e20785ec8a0b0b7c3b244ff87ae080a276ccbb198628ec57583b1043213766538b5a841728d433f820a8823104455044db947e0a7c274836c89ab207441642f7813e028c05382f689a7001467044a590a62774540449d9312128428b421d843a0dfa238c5190102273a1bfcc6b146e2f8c5e786510b460dfa236c4711c810ff648988e707f911ae66183a888c71ca445e444d93b228fa072c40901c90926196824887cf0b1c1b541cf8ae6395c0e743df872a2d6c08988ba875f18f42f3875b11490eae25c84628707231438b437f94662f8c32184d4863f397c4a68e60845f129411743139b9e0362158c31f14790a0e10083de847f2914235823e80eb09cc03a8c58847f0514304421d98d60ac2101c3fd040335f46c24065948201940024189947228fc2eb89e10b0e16041bb40cd8b0210e2032c533050628d40ba8383018a28cc12980bb072223a42e4831303120f9416f80cb019a03243b285bd146e266424c80650656) (q (ReplayFast.packedGroup 6 0xb7c199852b073e1db40e442b1958205442a941c982ea149c16f83330a56003425184af149e0f2412b8542800b1d840278005147d0036271853c800b0f9429580d5146e060425e82df066628e41cf876d162a0f240028a3506fa21a410985cb148620c423b84e90e4e1264270836709f6003412e81c8842728d43c08602800b0ccc1f282df162a0f243b681cd0a560e7c00281810f9a126c278826b09be138c193420b946a0c2c30141cf888228d2027ca3f1472013c51d8a410a060cb429780ed1486141c37084c881db14bc51a89870b161ea41be820b0cfe23744ef86b5018a180406480cb146629244be86db174e0dbc2e58a88809f290451f832d0a5e013c52185071476140c37084c8809f03b41f2842d0a5e013c51f83e3065a373c6708e6f1b7628e46b48bcf05a625fc51d80c50a060a9400d8a3317c6277c46e80790ca2145c0bb880b0ee6117430083a11afa0324065888f001629241a78139148a39343318b8914461bb40da846b0b96316439d82a907760d543d788130b42240c34e8b7b18d60f2c59486bb19761a8c65389131ae20a2c11588bd039d04e628183e50a5e0cb415986e5069a2932041c7731646172c434404f948210b451b816701da28fc29783e50f9a28ec281813904c201bc0e581bf1206013c42e808304ae12d426482ab170103b65208a3f0426290c2748a3901da28dc51d8519148a23a42dc86ad0d72031451a8a3302ba06a4591800104ce127415084110991093e0ac85d1062903b6216852f147e0ccc1098a4309d228e41b2824f02ce1f3451d851904c2170c4818a450192032c264825713fa23a42dc87d51492292c14b85b7073e13f427980ed055e131452782b10f41093e2228a350f520bec09d815d049e23dc4748a450b360cec2644445946603121b2c42d147e0ccc1098a4309d228e40c180c51466057451d851904c2291430080c9019624f44fe88e914961ebc1b2852f01920ccc52180cb149213cc27e8a4b0306098449e851909d203a43e6825709921f540008297073e06a407682af038a293c1588a6886cb28d41be858b0d5a261c18586551646000413387d709920a84373814706ca04ec53484cf0e5e0d02158c479029e02d2127ca3506fa261c1274213948228e44ef88dd12fe10b4297844511ba10b451f8a391476084c51b82b1018a2914519815d0f1636ec2168ce11ad22f3c1698a391476084c51b8c6d03720e84005834f030603145f18a330ca2082415385a116f60edc1e58df902ba098449e87af147e0ac4522852f0c02277c46e83dd12fe20140188ca709b635c427f84e7146e14bc06580c9147e13a42e18a4b1545139e71d82f7036a097c3f784cf114a17440de888f118232ec3a384e71016203440a871e8f1728d41be8655001e0c2a222c4450c062cd42db880d018a2b04519815d164619dc2cf878b147228cc0ae8b23147e28ec28c87828f1729142dc890f146e28ec48489030fca20543d7829f0f13180444744e7948a23747378dbb147e35a458d8739132e35f42408d85122a2dbc6e186390d4a19a453183c484271ae410980c513150ac628c852f0666277c46e897f0306098426180c50192032c3c1893d036628cc37287af02ba210410984e709c623cc3c28a3505621f7c1854785866607140c7839f03d61f523c1c15f04ea132415085cc8df7166c0a484c88c071ec451a404d948a235437d86f9009a180a3c0c58b10d2008c2e5830a8eff223c3b34463979e2dbc231811305151df63398e3a8ee319a44f446a587c622a22cec3e30d490f16522844b1c9a2cbc73386a5145e1abc2b98770836f06dc51b4021947e020401041cf9b86375c2ce82910536199c1e281ce8ef7231446f88e102aa1de65918bc8836f070c02781b68ee70b8c2f28a3c864f0b7c1cf84a3064d0876519865117c62f3c65780f104391dc621a8e410eb51db620e841f09911d862008a328eb72914726844b103d1d26467888d077227c239ac4cf127e1cd23a3cbcf17c6082422a473f889210c635186fc852b0a5420584308dfb38f45218a2709221bf239ac939099d1cce2cd84c88e6335a46b883d7013e06941ed89150e530894321472786561322161c3e30d4a039a147c0cb09920b0c1474671867a19c2285c5110a151c6e1ed85de8d4f1dac0ac451d837e29a21bac0cb099216f41ba443d948203120b1ce4d148a38f45218ab302c6206c2ff42d59afa28f451f8dbb0879088e29684090445004616a80110d4d0b561f282d50a391c464268a7a8e1702c4005465d9c9e0faa285cd710f8236145318b6f11b619720c3cd691ae236140c34401948203121b3c2a1035a21941b341878a1622f203ec40100fa061c39a82c509911a4e11586688a172dbc28581d281b308ac06c46238c461f02213c91f084d183659183048aeb0e04331443f98d610fc51b443d9bf238f45218a451c9a23a44cc866f1cbe398421e847f0fde097c35286af0c1a15d4334422b979e28cc5f1822a8cbb1a9451786af0d2518362ce8a631c7a290c726866f1cbe2cbc21e860c88bf22343134209979e117a089cbfb17f2044c32e8162839f08240e746fd9226177a358c8030d6117a61258283063623922bac639153e35a2073ce3d148639345318b2f05361b442c88279051a15d44108e41148a17a40738a2e8ddf247c10881548db3) (ReplayFast.packedGroup 6 0x8444db89a701960324050891f009a05343c186e503ba003c0aa40a1800a14c451d890304ae1ebc52080c9019618040508261148625fc51c81d5018a28cc4db89bd134e00c409c8a4501120ebc2e881d9088a06f20ecca390ba206b40028a41147614c4064860114860754199897f136e26ec4d383c10546000c46685e5058e0da41b587d509ae0a84373813b04d904e65208333029a1b94534800d0f0903b60028a41147614c451c8503067e03b40028a3b137a26ec2988a39027228f452083e503b228fc462832d0a9228fc3ee88c5018a28cc0b48a370c0211042e38a7d13320f1209cc139147903b61f780ed03a90fbe52183ef146a290451c8adc87df28fc0ec8a3c878b06a4124c819104e0d720ecca41067e140c3708507099105a619f850304de032c0648a488273290c4bf8a3903aa28ec00285311482031451989b7137a26ec0b4816702da05cc0b78a3703b229041f2833f056623c41a382db02722c520ecca45133218cc58b8551088a18042e386ec82d333846b48bcf05a628ec0028531148203145f18a330ca228e452181d50036140c19f82a500f205dc1d0800b069e0f8c71d8dcf1bf2285c1ee8e6f135e26dc4de89bb134e07640b480050a6226bc51d8a41148628e40ea81d90036140c19f82a500f20f941f1897f1c7603145198dcf1bf239bc4db89bd134e338413089030c02032c06487af194e32ec1248503029a1b9415984c315f601dc0314249948a022401f82a9075e36ec2e881bd088a013c3178c5882d331ac1bf82090b422dec1db8cbb087635c41eb82830d461abc0b487a918b218041458577117a1f045318249148a0f146eb8dc31b7623141f74169948625fc0ea8a3307ba119c62c858b174e19fc3568169099e20fc38e87190ba2158430d876f0f55119e6fc8e3b1b9e0f8c35186af1482006c281833f054a01e4521897f146619445f18ce11ad22f3c1458577117a1f045318249148a0f140448dd705523714653822a87df223c1f7424997c628cc3288bcf19c2006c281833f054a01e414583e31c76290c6e78d69112a0e244ac8dbb15ea39042d38683049219ac33384671ad2333466785210ed21b1c6be863888cf329c115404f9ad22f3c1698be3146619440bb83a100160d3c07b8b7b076e087419b856909b635c41eb8283122a13fc45e804e83b3094c1f28503067e0a9400d8a3704c2240c05081bf04ae276c53484c5098612d40a781d91591113651a8a430c62263c1b740e181c21d2c0ac42499c821b542638248841728d452181650fbe082a222c7730f11110651f85490bae23143f186a685471d2c0ac870f0fca048434b82a3121110d62e886748783290c39181590fca0f0220cc0c9097d093e2c587a900fe093a1c6c915071a0a2a208cdbb09fd0f4e1e98a3681a7290c4bf89ed01a5100e1e4825709510fbe46a85d713da282c4ac8687116229fa094c4db0b7e0e3462c83ee809b291446a897f036a28cc23584cf120618043d7804d114a2e7c2e887730efd034e46287e914ee1dd43fd8a0b0bb6160409480d2856322942fe82b087f7290c31d853a86ef28fc462844c86cf1ebc51f85d7118a02044f0830706ed06262978519147e175c46280810d5228d448187af03120c52137ca3f0bae231404089e10d52048c51a84cf173a240a124ce690869075651f85d7004100160028a3c824b329c1fd40d99b9e0f8c0ea40d38fd227b433b867d04de0562002c42d1482034c51a800514721aa451980c481a7290412480d9000a28e44f08081147623142eb852f01a612840ba82df0996094c09281c881a70314519815d0a5e175c20183810aea034c51b85fd06cd100e0628a3313c202042eb8a450a32152422c87dd13c2220414e8a37123e07b4560847086cf0c1c481424981b200145208a3901020314519815d0423290c3f488dd12fe090c1b340d9948228e40028a3b0422290c28189e1010223142eb80d9094205d412482df0821036619f852f1472001451d82111486140c06c85070dc2132206ccdf91cde2f3c51d80c517c628cc328800514721aa462c83550102084452188c5133a0cb465d8cc319c235a416982730742002c1a785a116f60edc2978e3d13c2175c6dc85490c2a048c1e587dd0806393430080c90196223c5258681156a329c58784c9072a35c41f085c3122a0f5c3578a3718d622f448f866304022b042a78a630e4a289c59785a501b1104609284ca88070acc2e683470436032a196c081148a146420182b30c2a0d1c55a821b01950846040899d0a0623142eb871714da0cb41c4837b05560844520852f0dc21322108c081133a23142eb8717065a29b41c4837b0566291428189f7012a281c519862b05ee235c3f488c50bae25fc108826d04ea06d42a983bb099e160456a8a530a250d9e4628a4313da1fa44bf87770ef6227420c40d794861fa44f688c50bae25fc46a8381036a035c3e386770776161c2c0826f0ecd0d966be8d84857b05d425080cf099502de3f489ed118a175c4bf80b70ef6119c3c38677057e2c8c4398a770b020af21a6cbcf00ea32ec67087af0f5229bc62c837f066e0bee66181de800b001452040b78b0e02dc10b404f8f82370c5318dd7078900160028a33172d001651d804f147e0bec51d804f000a28e43038a3f0a56073c0ba825303910bee14c8a428393))) (q (q (ReplayFast.packedGroup 6 0x23042f2860112ee009c0248063078202942e8864910c217e4452851f12461dbc3d48751025a1eac2298c590c62329c635834d125a2dec0e98d711c9e0edc07a41dd99c235a45e782d3148629040628be31466194400288f70392202403c81770742002c1a7838907c637e44ef8e3b1976114c5bd83b7021a227c12780a50ba2192462c82a90bf20cdc491843b1ae20f5c14186a30d5e04b4635828b0aee08943e08a63025e22fa0c5ca451c9a112c0da84cf07b20aa40b687730c02085c2c5810598b20cdc082416d8392290400d8a4312fe29140da82a9039e0f642258e4d146619445f18e6f1c762f3c3178c59066e04166708d6905a605dc1d0800b069e0d542d08b7b076e37e465d843b1ae20f5c1418643117a2454653869e81eb08941eb82830c85018e12982b30a12232404a8329112a0e241c2805f07ca031451980030c9616540e585d901ea1ed4423828100c6093410a8257020a16b40c5860914a20ee41d9818c825f07241f18a431ad21d443fd8dbb15ea329c2e7822b0dbd04b61308b32821b223c30040e18b0e223c01185528057285c521897f11ee29044ef8a3b01c228dc1308ce11ad22f3c1698c6d03720e84005834f000a23dc0e483e31b9e20140b380c5120628cc5f182090f5e329c3008651054e03dc26d8b7b1ae20edc1eb82830d4600ac0f58a3c81c328d410586030f52162c33f8b0312fa1d142e589630be204b43b18601025e04343d580e08057290c4bf89df1ad2291401581b50f8200fc208402b9c76290c5228e4d089619c2006c00511ee07241f18a410652373c7378a4312fe37e44ef8e3b19c235a45e782d303ba012c0e782e3101a202c3b98a3d1afa2b041f28b97073e272c4e28601077a28cc5f1850f079219444478a3b00360a9403c81770742002c1a781fd1b7600ac6708d69179e0b4c519865117c605dc1d0800b069e37e40028a4313be38ec48187af194e14ec0068caf01ee19fc24885ef16f6316434e83370796136c285402b98d60dfc10485a116f60edc59483cb04de21fc14b850f147a2a141c2802b0aca16b40b68252852f291422583eb08760ff20eec8f70392290452189df03ba36ec51d8297146e09846708d69179e0b4c63681b90742002c1a78a431bf2290471d8005100a059c0628a3317c608246538651054e03dc26d8b7b1ae213fc1db83d705060a6452081eb14790a665228e4d08960faa14bca3504161ea458185cb018a18045448a32805728f415983290a1e0a941f2802b03960514259426f9016290c4bf86310e462c7433b80a50ba220641dd41fd94861fec33b891883d728dc0a685090a3907766708d69179e0b4c51b8c6d03720e84005834f000a0724521897f1bf2290471d85d7118a1fa45d98a3518b2201411680c516be28cc5f185a10ca2017435d83b71ae20f5c1418a3b1976240c14587af0c0215dc16c873b11fa1bb432e41d98ef224620e4ca4313be28fc06885d7118a1fec42a8677164603360668a76838b28dc5e782d318da06e41048a330ca22f8c1538cc30d22329c3a3400d813a02944dc4005801a286c00241bd98b20a2a076ca4312fe24ec44881590e46256c3908947129619dc29c811881c711f44a18b64801b003400289bd134e28e40de8a39000a14c44d389bd136e28ec0068a4101c603b419980cb0192140c52440ed801a027c51c80050a62269c4de89b7147629040628a3301c626bc4dd8a3f0a9218042eb88c50fba11640768367120503b651b891f0d0a05743298095147a0cfc28183e5089e0dcc1968229133203b20deca350f52162c33c89870736157a0b4c15d0fe61a12076c6890c4d038e051809f148619f44bf8ad907f5003652080ed01c628d451c800d14760a6451f8adc81db00140068a3901c6290c4b3860281c7003451d8005137a26ec4d38531147203b426c84a102ea28fc2eb88c502d228fc2a487e3118a175c30084cf0882191409d80e282d328cc53786010f5e09f41b340ed9472290c0ea8a3b000a14c4006817504a628f452081c8809b28d44c387a90afa093a006ca39000a26dc52080ed001a01341be8a3514760314519815d0d522c8c51f8519148a0f4c0028a41001a28e451d8531018a28cc4db80ed02d2013610580c51315003651e804d147203b451d800514820314519815d135e26ec4d3800d02ce05cc0b78a370692247c0de85190192132452587d500020a5c2da8154837b04e4300400d809a28e40768a3b000a14c452080c5146605744d789b71376269c006891f0c02032c0648a4b027214641998a45133206240aa815f07ea13243ea8b848313291400087f3099207f431341398baa1102006c253148203145198a3704c2240c2e1826f0312032c0648257056e13243ea8a4b14920a5c1cf86f5055e003427e81c5149e14d453484a7096a0be40a784d108f218a2026c04d1479028600781a90379013651c8a4301da28ec0028a41018a28cc0ae89b7009a059c0b6816f146e247c09c84c9148a00040de404d9472290c0768a3b000a29040628a3302ba26dc4dd804d146e247c0508139148a003c0dec63302a904e606480cb0a06290c4bf87830dca15440aa8a650002052c26440a19482290c4bf89bb134e258c35c81a90db600043d1813b148a07ac264404d9476140c521897f147200144dd80ed0a6229040628a3302ba) (ReplayFast.packedGroup 6 0x2c2d086bb069e2dec65d8d71076e0a2c1eb8283044a1a8c10086af14c61b2c5978e670b1209e414685930eb639041898ca70455005e0028a4311ba07245208a3b003625fc0628a330ca22f8c4ef8e3b179e39bc01f81cf020a290c01f81cf14820f9446e81c9065228ec006850905662324048801702e605bc51087d501b213ba00bca41148623740628a3312fe277c00b808905ee133c3008005148623740e48a411476006c4ef897f007e073c00b8089055233845e782d3018a2f8c5198651101201e40bb832f1ad2114c5bd83b7056614244648095150a0e2465d8e6f07c6373c6fc8e3b025e0acc5208509119202540e783dd018a28cc0018595021a072c2ec88c1028a1eec031412f8ece174421a85f90f5e1ea43a8890318b2329c3fd8c6b069a08ac0e98dbb1ae2199c11283cb07ae19ac1008af50d4609fc53185ce820b291472682f70896022415484cf07b218040978773042e162c082412f948623740b640eb81d6121a06cc0670779005e6708bcf05a6290c5208a3b018a2f8c5198651000a23740e4801b101201e40bb832f1ad2114c5bd83b7056614244648095150a0e2465d8e6f07c6373c0068df91c76393c2e28c6b041210ec6b883d705061a8c3578601030e397c73085ef16f2253c2e88649086a17e400b82a90f523164653800704562dbc6e2820101b204ba0c3cdcf0d4635a46b883d71c76190c2e988bd0f820a2c27f8c59176636ea01fccbb1cde001452188dd0392290451d801b07c625fc6e780c5146619445f1800d1bf2277c71d8ce11ad22f3c1698a3718da09840ab80f10b8a07d449e83ad065e0bdc2258b7b0c021ebc154803f00920edc6dd81c503d60f2c1f084ff1c9a177a0abc18302ce180a006ca41001a2a0a092ca4313be25fc48f88a30d0904266708d69179e0b4c0028a4313be19f43188109190229040628a330ca22f8c0bb83a100160d3c636820916be16845bd83b7146e011c6b883d705060bdc7278a45100e06946fc8e3b1cde1f2c1058dbb12062ef427f8ca7032e19bc62c8dc31976163a006c00d11ee290c4ef867d0c62290451d80c512a20bdc07c8a450a1228dc0a680ef147903e652188f713be19f43188a330216027c4bf891f11462b041fd404782ee2d7c67083a90d76011c62b40ef948a0acc261860881a729040e8409d8bae0c1c2d54047900a0492012ca33004a133c52280d5111e05642ee873b07461e943d688d10e91003651e8a43148228ec0628a33008e057400688f7013a247c0e88a450142216418e81a9158215b204eca41018a28cc0ae8a3701aa03b2023ca3d148223dc0e48329148628ec0628a33009200342498483092a25fc4ef80d500360f9430081d1021a0ef452283c9036a0f4426781610ba21cec322821710d21ebc023858d049a0674264805304ca01ac0ed81568093290c4ef8a3504161ea458185cb0bf62a22006ca3d000a290c0068a4114760314519815d0092247c65d88f7041639bc0e4897f1bf238ec6708d69179e0b4c06988c5004e36ec07780f5142e393c0b28c6b00ea0dfc10481f5065e330c0ef8b7b1ae213fc1db83d70506180407c809d0b060fb43da83510cde370c1b28b6e81f323146dd8acf17c628cc52189df1c760f0421781610c92218421a851f0f5217fc62c8d7d1b86361407c40d39486003452080c51466057447b897f13be034c591867704ea1c8440c84cf042e1802069cd691486290451d80c511ee28cc002800d02ba03b46358209041601245e78075123e338465d837f1986077c6b882d3065e07d45bd83b717c639bc4bf83dd1bf2277c71d80ef01a6285c6dd84ff079603d4727860100561d2c3d487a5113e10bc62c81610c9217741d188cf1afa0c7c6c285ff01f2370a0b2ca331486277c48187af0c0210d41e083ed0df21c244b740f988c603e45b740f581422e7c35c831c81db082c52189df12061ebc300802a809328f46708bcf05a628dc63681b90742290451d80c5146619445f18209054e16845bd800d11ee32ec51b8bcf05a631b40dc8261148625fc00289df19c228cc5f182090ca20574153820b19862014481803107521ebc65386010056009c076815d1486277c01588cd1bf238ec0e48d69179e0b4c51b8c6d03720e84005834f076e35c41eb82830fde02dc6dd89130b3a1abc10586511cde2904001864b114a03d4150804881eb097c51b880518da07245218e3b1ad22f3c0b28c591afa0f1c0c38dc50ee219a4352829108d903b621a83c080930ca41f3402b948625fc39d893b113e056459186770e41009e521897f102a090a006ca3d148639bc006802b039e290451d80c5146619445f1800511ee07244bf8e3b179e006c0c588f70392290451d801b07ca290c737800d0056073c0628a33142e0f8c1948dcf0a1220241598895119201e41c48095004e258c3b9845d0c0235f408683591b7601242e886490e7617e410b8751103209b2024cce11ad22f3c1698be3146619440bb83a100160d3c0028a171cde290c4bf83dd13be38ec24883d10bde03b434e8e4f0f5e1ea41e5890318b21a8c635837f066e19c435d85a10f82017427f402799c235a45e782d31486073c52080c517c628cc328800511ee072400d880900f205dc1d0800b069e0acc28488c90122025419488950712373c4bf83dd1bf2277c71d81dd159e)) (q (ReplayFast.packedGroup 6 0x223c01e83e30046005c04c85cb10d23164139833706aa0e8400585a1069e2dec1db8b29008629147268b9f1976330c0ef8d710bd236141f0803f148a26640628a33111e084c1ee89df001a240c37b87af056210d455883af0c9e193450788fb10f60eca01fcc6b009600fa06bca3f01a2214c05040cd947e0ca451b815704c20a740a3893d14d21ebc21a80cd146a19fc1a0856b05fe1372066ca37028e28fc0748bc7084a10a41b640b792320d6423084ad138d02864bf83e513be28fc06885d70fd22a5448c8855059a057c33b868509922424155812b06f615640ac404b92fe1fa448c854f12b21c3c31f81268087166c10d40239482057c35c87330c66291200bca41000a28ec0628a33004a00f419483e30c02223c06480cb123e084c737865117c628f41f28d7d1b9e00343398df919c235a45e782d302aa00043af80230992086c5108c590b1a29147268273066e0d544cc8b9f0742002c2d0834f16f60edc5948cbb1986077c6b885e91b0a0f8400b8135018a28cc48180e90dee1ebc2108435033e283c28781be802f31ac01f891f02aa175c37784a50452005a01fcdbb09fe1f04531829b0bea2e4c57a80d90fa2118a01ec04b142e247c4bf83dd147e03442eb81b110a621541668685035226944b789950b7500be1ac8b990ddd00965208a3b018a28cc1098e6f0ca22f8c6be8a3d1b9e00144ef800d0ce637e46708d69179e0b4c51b8c6d02ae0984481829d100a03c4104806f0c02032c3d78257194e011c1d0803d111e1cec07b8d7100ba1c3c1eb8d85076e17a41f0803b1c9a00fc171880d10162b0405b8cbb004a25fc51e83e502be19dc01784c8804b2c8c2e588690206316406c83c704020c4c012403f801a290451e8a3b018a28cc1098a3702ae032c4818257007639345e782d30ca22f8c07883a1194e03dc6368209100a01740238d6919c200f41db8d7107ae17a41f087af12fe39bc6e786731bf2001465d8b5b01421d0c3a2803f07c60ca400d8043011e160430f8a77034a36ec48a80cc814300140068a3d148228ec0628a33042628dc0ab829d04c201bc300888f12061ebc6b48bcf18da08245f18651100a011c6b882d301e20e8465380f700ba0f5c6be8d8519c200f41db85e907c232ec1ee8e6f07ca373c4ef8df90142285c07680990b9621a408182b1156224a462c87ef0c9e23ec43d80d9078e1204100831314b6075c06b40ed948228ec0628c6d041228cc1098a37194e2014002800d147a055c48187af1ad22f3c5f18651008e35c416980f1074203dc02e83d719c200f41db85e907c232ec5ad80cb04ae00ec726897f1cde373c3398df901da023404785810c3e29dc0d28a3f1b7624541f180cc81db003451e8a37053a031451981570c02084c48187af0e76223c38780c904c201bc4bf83e513be02dc194801b0086057c33b84c90faa00ba01fc9df147e175c01f40d78536173a066c4ff044a1f0457a863c805f242450682ab00d60c0c3f2842108560184375802f053e0b240cf4043801a28dc14e80c51466055c30089030f5e1cec447870f04c2277c0aa80010fbe132448480e9028e19f4212842914d2083c15186e31232010a05bca3f034e0342050c97f07ba277c4e289cb023a25b439c88b9152a27cc4fc8aed02322c441fb403b946e098403783e5088e1424159814d048209ac01d837880c70b7c3b28212807f033451f402594b618da00bc38906f500365208a831482290c0628a33002e003452282f713fa235c0318a3d007e18040124063947a290c5208a3b018a28cc51b800d148a235c00b82f702ba03b406a8d69179e29045218a3b018a28cc3288c6d04122f8c51b8005001a291446b801702ba082c40280471ae2338416980f10742002c1a782a70b422dec1db80d71b760f2c27f82f702ae098449e87af0c0210d4248844b1c9a0ffc6fc8e3b1cde19bc4538dc28093057448f80a110b202dc18e403f82ba247c07a400d947a290c01f81cf148228ec0628a33002e05741ff800d13be018c0ba897f11ba247c024810581960ae42648001020a0b72031ca43007e29040628a33002e057448f80f51c9e018a082c27702a903d607a880b164602de0d4863280c700145218017148228ec0628a3302ba35f46b4806318d608240e78bcf00ea338465d837f1986077c6b88d8505a60cbc0fa8b7b076e237409283dd1cde0ffc5f18df91c76180405b8dbb09fe0f2c04486490bba10d41d187a90f4a23444678c59063e19bc6e180d996de1144231408994860ffc5198e3b09222dbc6e1866f11fa0fb444787bb0f6a147a031ca4311ba28cc0ae812512fe073c076802702c900fe51e8a43002e0ffc520800d1476031451b815704c224f4519815d0c022374105803f0f5e03240a689df098629a4084818f00560cec3ea85e4802f005c51e404982be25e409d86da807f290c46e80c51466277c51b826102ae24142f087af007e12e40ca818f092e0cec173403f946a01242c586790899005e0028a4311ba07241f18a41065225fc6e78a3b018a28cc3288be3001a37e44ef8e3b19c235a45e782d307ca006c00b82df01aa0ef4300839f0426223c1e4817504a600fc0ba82df07ca142425b88b3150a126c1c280ea807f291472682f7089602243b382a9099e05842e8843500f228ac3d7813718b224141d0835518d6) (ReplayFast.packedGroup 6 0x3243d789990a0a39bc02283e5098605240a689610e5a01dc01d4045808a31641da8083060901167268d69179e0b4c32880f10742002c1a78ca701ee2dec1db8caf086a0a7471e8df904f604a46b883d70506011465d83df0e6212445b78d7d1b0901166b483e11ae20f5c7268dcf1c7a080432180e7144e375c2c3864b1b8619046dd403b81160e2a014ca41150628f451d8a41001a017451a80a10d5200ec73780cb019200a201dc03b1476017404e8059146a1ea40ae808f00ba28d43d48a3b0c0210d452080c9019603145f1837d000a00ec0ae8b230d5202744fe8059001e38f40068ce1092200a40228a170bcd011651a87a9086a1aa451f83dd14820ca40228e5f1cc20c645138ab312820464028888e808b28d43548dbb1ad22f3c1698a3718da06e41d0800b069e315c116850d0b422dec1db83cb147e194472680051bf232ec0228d7109fe19bc4538dc28143290451980c4811f28d44c3858b0696217c1b7808f07e5016651a800d01421aa402c8a3e813b027451d40a1948228cc062409d801a0a7451b405d946e28ec130803b19c235a45e782d318da06e41d0800b069e003c71e8a41001a00140b38805018a240c0188a3317c6082465387af0c02032c064865102ba011c07b85051ae22dec73783d7076e17a402e80c90196180426186fb04361cb451f8001055a191c04e405d948a393402e8dbb09fe02646e188bd03a631642c58987032e29a40a78147099235f40008d8506162dbc17587ef1646055433c896f02b61b7426281c6813337e451f8435148219bc51380030c96223c45288cd035a0d8202ec5d70a460e041838ac080a323341c388708077290401d8a8280972914727835707d500ee0078a41001a28ec01d8a350096031406580c915ba28cc0148a3c8097012c51e4029947e0ca42de8a370302098425e80d5124207344348147026204cc0d68029086610dc596404b9cde31b45e7800f147600ec62b822d146a261c3d48dcf19c235a41698a3703720e84005834f1bf229040068005009628cc5f186510d520a9c51f8dbb0b420f8c5bd83b707961a8c02c8e4d00a2060c0bd81011afa2ca430080c9086a1f5437e85e5111d01460068a350d5228fc02c8e4d1b7633846b48bcf05a628dc63681b90742002c1a7865118ae08b415385a116f60edc1e58261000a18040288219194e031a028ca350d5228fc1f18dcf0d4636ec2c587a91c7a37e46b48d7109fe0f5c3e085d31cbe3984028836f002d016651b826114820534261803f1012101c0bd8029071500ee51b8bcf05a631b40dc83a1148200340028805018a240c5198be304121ebc12b80cb0192194402380f700ba00ec7378505147900ee3008a41019628f46b48ce1179e0b4c51b8c6d03720e84005834f076e35c41eb828307c210d45208ca7100a059c1308dcf1c7a37e4018829d0076393402c8dbb09fe005c51f809f07c61c6a00bc4351b9e37e4520801707c60ca437e80030b0e192c44782c70c4a233443840599ad235c41eb8651179e175c46286a90ed631641ed81d30e51012e52080c4802f28fc6dc85d7118a1dac39f400f947a005c520800d001e03145198049148a073c1ff804b02de00fa025c017001e29040068a3b018a28cc0248a45039e0ffc143803f9482166c264400f94822a0c51e8ce11ad22f3c1698a3718da06e41d0800b069e055c52080c5146619441048be3054e16845bd83b71476098449e87af0c0210d4002801702ba0324065897f07fe277c6fc800d07c60a7401f89fd0426018c44788050df639bc3878047194e39346b88d7d07ae0a0c0258cbb0e8e003c04c874315822c8c30f81a50c7e24546dd82250aee370c2ce86a514c60a6c34c8669078e3164185855b032e01640ad4099946625fc4e388851116221c31680b512b6053c36981f302b2187c2d881210c220542007c859001d012e21a888f0e1e27f40ae897f13be264450a874310b221d4443831d1646187c31680b50b021ce44cb80ff031a1e4200bca41002e2a0a01fc0c90c02233446285e5019a1f5201eca3f12320342012c6b90c65005e520800d147a0f9451d80c51466005c06a82df0722180406580c9111e16f40318a37039e266425085c902ea094c2578497123e12ec06b872706520e7c20180ab158a293c1bd814f09d613e411489f7073a07ec08a4017948228ec0628a330ca22f8c51e83e51afa00144ef800d0ce637e45e78e6f12fe005c46288cd0ee6179451f82db0652006c30080c9099203340e78403171e28841298a451c9a18bc62c833706aa373c51f83e31b7633846b48bcf05a609cc1d0800b069e16845bd83b707961a8c65d8cc303be35c427f8d850f82298c14d85f517262bd45b78d9106420c9405382f305ea0f641bd8463070a121c12e8c6a802f39bc5208a3b018a28cc3288be3147a0f946be8dcf000a277c00686731bf233846b48bcf05a6084c012891f002e202c56086010196032444780a107c60ca400d8023008611745918e4d0b9621a462c8cbb04e60cdc1aa8453065e330c5bd81df076e2ca46b885e91b0a0f8405b8dbb09fe1f04531829b0bea2e4c57a8b6f014e204c1ec825508c6240c6354017807a1d0c3a28016807b290451d80c51466009448f82131cde19445f18d7d147a373c00686731bf233840028d69179e0b4c30080cb0192)))) (q (q (ReplayFast.packedGroup 6 0x159c2e881c30a8a1882006c91309fe007c05383d90875001651e800f00a2290400281ed0d550016002800f11d2291446e8e3d161a014447b8df9148200346708d69179e0b4c1598a3b053a0e44284820718d601d473783a100160d3c02588e9148a0162025ca3518ae1ea42df822d0f862d7c6be87ef0b421a745bd8b2904962b7451f8dbb1226012a028ca3d146e003c47488f70b8a28ea026ccbb179e09cc5f1833706aa0bea007ca41001e2a0a01dc91f07ca175c46289e1009a291428480510e862b0441b89190fba00ec5424051948a142415983e50a660cf41a1870d012e026c54a8b7d112a2abc1b984c5012208fc5c78140809b14cc19e85b90d72247c2eb88c513c20d0c48c8b310e8a2b0441b850f0dde1f7419487f700770e2456f400f801e28f2014cbc1177e0182007c051146a1ea401d802906fa1ab43e1800f080228cc0ae8b2301aa0132007c03b00a228d40148a4100ca01440148005007633840078e3d1bf22904006835700d228cc0624065948a01940ae80c5146501a651a8d7d1cde1ab4039871d0f521f0c4c3858b01e60ddc1be83dd1ad22f3c16984230742002c1a785bf18ae05743548b230cae01946dd8305009a285c72786f1118231ac240822d16be10ec65d845309da35c427f8ca7076e2ca4141866f087e0efa028c03b14820314519815d0052003448f805100d2172452289fd05be05d44cc84a1019603242de8497031205540d4815f0d16050c5aa84c905722a941574069800a00a401d8a41018a0144519891f02ba19445f1800f001a33846b48bcf05a601e452289fd133202740328c5904e60cdc1aa83a10106168457887431582036c5bd8b23084e32ec13387f3099e36ec661862703be35c427f808b0e021c143008068811731ac3008dbb1ad22f3c1698a3302ba29140328c5904e60e84005834f0ca22f8c1aa85a116f60edc1e589991cde022c379896f0492208c10b40839482031451980290076057403c8a4500ca316404140659332019204eca45133227f434481690c4d020e01d8079148a00142918dbb19c22f3c1698a4100520314139832f1ad2114c5bd83b707960cdc65d8a330ca22f8c1aa8cc303be13fc6b8899913fa39bc028800f001a027400280290076290451d80c500a20f8c03c8a450a4636ec6708bcf05a609cc1978d6908a62dec1db83cb066e32ec519865117c60d5466181df09fe35c44cc89fd1cde0f740078df9001a240c65387af0c021b3421a80830e021eec061811f0c4e1cd4449888d074502766358601011602745198ad319021fe43e883230dd2117c359409d851622f46e182d4811736ec7268a45146619445f18e3d1bf22f3c1f6808b146619445f18d69179e089414587d101b235f46c2408b9b8619bc2b38bc105160b52041ce4d1c7a35a41f68a270cde370c1128915091e058c6be8d8480f329040068029007628ec062805116e600fa032c3b50c190146519891f02ba28fc2eb88c513c2213449b809b0d0a04e4300403b8052003401d8a3b00a228d41be806500ef162c3d48a4100ba29144cc8305018a2c8c3b981f91465017652083290b161ea428483f1007e28cc203814b14ca0c14591877303f1014651a8a41147e2b7201dca4100a20ca40068403005228ec02c8a4507ca003c4cc803b1cde0b7c0ba84a10e4e0cac1cf82530196032409a840d02e2125c1868499029e12ec0558a4f08f60dea01dcce11ad22f3c169803b00ea0e84005834f148228ec062837f0b422dec1db8c6b041200a465d8cc303be35c41eb828300a2006c19483e3000a003402c8be314660f94007805d05be05d42508727077a18042068017092e36ec1af80ce80bb00a4002800d147601646708d69179e0b4c01d80750742002c1a78a41018a0dfc2d08b7b076e31ac1048cbb1986077c6b883d70506014400d832907c6100c7268be314660f940078e3d0c02032400b8dbb00ba094c0b7854d144101763548a410192247c3288bcf00ee01743a1874504521bba03bca410192180448f8d691ae20f5c00d83290ca237e46708bcf118a2784354888f18b2017411482ab0992057c48c86ef138e153c2878a27054a190c03c8578802f373c3518d691ae20f5c7268a450ca238f46fc8bcf09fe1f042e980e71cbe39846eb847f128a250c6e1801707b222f43d481bc80bb31646b48d7107ae290400d832907ca37e4670837b00be0e1c1c2835906b601e41de828b0faa08940af86431232157405480ea80a300140068029147601645228ce11ad22f3c169803b00ea0e84005834f148203141bf85a116f60edc635820917c628cc1f2800f1bf228fc6dc85d7118a27841e58cbb1986077c0288e6f05be05d4250891f106e180406580c90b7a125c06782a10c2a15041d38a9510a6246434281a902be1a2c2fb84c902760aac322831106f501466b48d7107ae0f8451f86a918b236e47268a450ca238f45e780510d8a397c73080e31179016652080c514660f94159891f16e600fc51f85d7118a278441b860101960324264888f04821cb44b08001156a0dec04a82a108c21504455868513cd01466b483e11ae20f5c32185d3117a19446e78d69179e28fc6dc86a909fe31643e086b1051501165e788bd122a02f408988a6807700a40078a41001a33840028167018a28cc5f18a3b04c2240c14e86010196) (q (ReplayFast.packedGroup 6 0x3c51c8a350f52003451f802b0faa29144fe80c51466057404785e514720df45918a35130e1ea42c5800503d221a400f8292804f29046dd8ce11ad22f3c1698a3718da06e41d0800b069e001451d8ca701ee2dec1db83cb03ca078c007800d006e39bc51f802b0faa17940628dcf179e315c1168a3514720df46b48a3317c619441098869018e17442e58219164635c427f807f00a619ec0e988bd1b86375c6fc82c2803f093c03380bf02221d543e4400f800a28ec0f181e514821f542f28ce1179e0b4c51b8c6d03720e840028a3b194e03dc5bd8d691b7600dc51c8a41147e03141048a330ca220145f1804709fe35c4006802b1c9a29146fc800b069e0edc1e58167153a01bc00f8e3d1cde18044478029197601b448a88bd1b8619bc04c8a270f521924007401f800a290451d81e303ca1f542f28005147e00340f48a39006e290451d802b1c9a36ec6708d69179e0b4c51b8c6d03720e84005834f194e03dc5bd83b7079603141048a330ca220145f1804709fe16746b88df913be25fc3398e6f197601b400f81a50cfa245445e8dc30d4a012c3b8822b18b2162c3d481910f02041c36e401f948228ec0628cbb001a37e40028ca700da36ec6708d69179e0b4c51b8c6d03720e84005834f01ee2dec1db83cb147e08245198651100a2f8c02384ff0b3a35c40f28a9d0ce6059c01b8e6f14721804065888f008639340148915004e22f400f402b8b36021a014ca37199a2e540fb81c314d1009e5198a391ad22454115802718b21ea421a40279ad21244330400d947200140f48a4311ba003451a820b0f52172c2b7400d8c0229040628037148628e4002802900c637e452088dd12fe33847378dbb147e28cc48f815d024a28ec6be81e3194e0034013803500021322006cd69179e0b4c385834f016208742d08b7b076e0f2c5948a39146605745218cbb0092393c46e81250ca200140f48b21142e277c71d83dd111e00ac3d487a5026e316419b804d00e600346b88d85011202942ee86490d020e8c48a88cf117a0c7c34a40359466057452189df11ba05540d4867706ba167c39086ff0e060372014ca41000a00a417082db0fa628ea014ca4107ca28fc19483e31b9e018c6fc8a39148600dc71d83dd19c239bc6dd80051ad22f3c16980c50bca2c545198be3006a032c328888f1476078c3e98ca7055632ec058870b043a00a41bd834f0b42330c1a9838916f6184c1db80f907961a8c3578079014a174432484350d0221a43d28b0f18b235c427f804f072a014c4b0891514c6025445e85f915ea1dbc2e7805900d2285c3638d7d0c7101e6521897f1ad2124403c8d7d1256014a031ca41000a018c17082db0fa628ea031c6011bf236ec6708d69179e0b4c51b8c6d03720e84005834f100a290451f80c504122d7c2d08b7b076e0f2c519865117c628ec02384ff0b3a35c40b38005153a01bc03180371cde32ec2f28e3b0d5e329c51c8a3302ba19445f18a4313be23744bf8d69179e223c04187a918b20a2c45e8dc30d4a298c03c80a3014a097c34086930d35020e521897f147200140f4886d0055018e6708d69179e0b4c51b8c6d03720e84005834f100a059c6fc8a411c76290c01b8e6f1b7628fc0028a3b153a329c0f58caf01ee291472680c516f6112c10483b709b60f2c1f0806280f338ec52188fd0dda1a82033c98714721ea42c583150b96187a01bc037000a079c51d4037806e2902031c5d309fe014e6e783e30f8100de51f80371486001439381e3147500de0318a37147e00dc0298037148a018c0628a331472012451b40538a660b7c0628a3307ca078451c83290c02223c58a83c9000a087c0658227148a235c0e7817512fe28ec0f187d30e4e0aac0da82f70dda0dec26785d106a6085c4348ab50b1a12242418053033a1d4c0ed8060806f0b7c51f8005006e28e451f80c5146605740318a3712fe001446e891f1476078c082403781a60ca41f282b3162a032c01b8a3a80c710b403c880500ce291446b844b1c9a36ec5e782d3194e1c2c6b48ce1069e02c429982df147e0314519865117c603c407b8b7b076e0f2c51c897f1bf2277c002806300f2019c52288d7018a28e44bf89df000a07a44c889fd12ba1f240418a3a80c7373c1f183e503c21a8c01a80cb00c6043471d81b50ece1a0435785d10d9621a462c8337018e0ea46b884ff0f82298c5978e670b1206ac14685930eb6390457a88bd122a32ec5ad40838a660b7c54e81e501061d940654083948a27f4519846b036a133c4458885110e18042d882fd0c4d01e629980c500f228ca033c2df147e00140338a390a660b7c51f80c514660574041811b12fe0014045891f1476078c082408b9472277c00282df0a66020c08d8a3f02ae014451d406781a60ca41f282b3162a032c51d803783c61f4c2848067006d021e54e88570fa5014616f85290a6612f454e88f3030a078c0f288570a4a070453a82b9055a0144193839f0542021c27b8b1d08de0eaa041c533018a28cc03cca3905be17941094073979e28cc5f18651072901b66368a37146619443a340699b9e155a002c0050859019612887f900d9016672085a70bc61a0c22585911c9e16ca00fcdc50d4a298c14d801e80a30cc416e4005800a28e200fc771003d012e531829b003f2e4c2fa833d0bc5003e10b858d144e) (ReplayFast.packedGroup 6 0x45228a43148228ec36c4029947228cc3548001001a28fa007c00f14720ffc0068000802f28d43d489e1109a231431a83d500520ba2007ca41018a003c51a8a39002e1aa4519400f801e2914521800114761b62014c00110521522011c57f0ead003e5208a3d148a003c15980c10045009e42a8b6c80470fa451d809304c613344d1401f81e201d2007ca3d001e008c51c80011476005c0078a45001a1b6451989dd003d008e0e78a38803f1fa446283a70bae23744ee87e912fe247c13a843880370b443db4017947a290451f800b0001003e2168a39147a28dc0078a43053a28ea007ca371476003c14e8a3c801f006c2eb800f161a277c0158e3b004e28ec51b8a45029a14241308205002e39bc63685af041228cc38a812d19c22f3c16981b903ea2dec197801f1b72006c0078b0d13be0cf46e7880502ce1f34481843b0f5e180411b83cb005200146b983d70406166451e8a37148a05342848a41067a000426182cf0ea601bc53482b51142008c0c9819500e20bc2015ca350f5219fc4c0868f0eb22b0435a8a588053175c33f8b03091a0cd2013ca3703d2006c51d8a67146a290413081e302ce28f451b8a45029a1424159822101de01bc02a40239482285c5098dcf1c9e291400083c3079a23342a581b10c4619c200fc00f067a000454f8a3c8037003c19e8001147e2a7c51e4017812228dc1308a45030205f407d400f947a28dc52280010566130c00781e915e21d0c3a28b2314760a74284814d04c217145218715040a182442b88f702ae2aac048820b036e11cc53a88d30c622cd4412882b0fbe1d343a780af0c39003e0078a3714860a7451d400f946e291426182b3000223743838a9514820b3c1f2830f05da2c52006ca4100172a7c5414001800228f2002ca35146e20146368a330ca22f8c62c8ce1179e329c0e94001800228e40068a350eba1802000c005047629040008a33018900060028a3b03ce00040068a3913c207a442687c913ea27ec1ee800b0bae231448f815d001e001451d800d1472079c000884d02ba08444f081e90f9227f45228a4103c61cca007c6170a92183c3ee8685057e133c2c385950c361e9422d81fe800329040138a39001a23140118005147200340058a3b03d2079c0f281e314821f5400780171b7233846b48bcf05a6329c385834f01621aa462c827301ee2dec1db83cb003e247c3288cbb1bf20f944f088c50036031406584c9005214241f287d513c2231430080cb09922584120872d0002214404a88950542119445587db120100a6039804d048200041558d7107c20dec1eb87db0d02245445e86c51cde0dd415083a70ab22402013ca330189008e4478600803f001411c401b91ba035a00bca4107ca07940f187d506522c541ac837b05561322007ca4107ca278452187e912fe237413a81c900460ca44248b97077a28cc54380b7005d002e0068a39000a07a451b8a3b03ce2784005884d0f92143c4fe8a45010e015c261814d055a28cc22b815d080a0842005c0050472001451c800d003e28ec0138a45197628dc0b3800f03ce29046fc8e4d1b9e33846b48bcf05a631b40dc83a100160d3c65380f716f60edc6578a9d1cde201421e8a3317c6082432886a909b631646b8828b07ae0a0c45e857707c2080400b8bcf05a628dc63681b9074203dc5bd8caf100a082426d8d691ae20f5c519865117c6003451c86a918b20a2c45e820100160d3c1db828307c237e42eb88c5000a19cc025860106261dac014822a802f38f436280e70d8636e46eb8e5f1cc2006c00b8dc4801f00340028a3911d229044f08a370bae231452187cb0392282c3f4897f001e006c300893104e2087c51986ed034629f2013ca9d0062078c51b8167010e130c0bc8509056623cc52081bf00aa13d447b84050391008e462885503b1007e0028a3b03ca007c5208a370a66032c282401f947629040068a430fd228e400281e713c2078c54e8a3702ce12f44778b610bae23140f4897f003e28dc0f281e305ca14cc08d816700a2072200fca45108a0f9421e8a330c02032c264876b04820aac376806111560dea006ca41001a2a0a00bc943055208aa006c00d04760012006c005001a079c51d400d801a003e52080c4801b001451d81e31466005c51c800f03da057448f801f000a28ec0f1800d007e28fa00fca45013a27f45228999148228cc30084c90002055434583f5023e22344498b8a802f28ec007800d006e28fc51c802b148236ec6708d69179e0b4c0028a3b194e1c2c1a780b1043a16845bd83b7079628fc1f18a330ca22f8c0f281e3001e003401b8e6f1472006c3ea83e50bca005c0028a3b03c607943ea85e507ca28fc1f18dcf1b7633846b48bcf05a6329c385834f016208742d08b7b076e0f2c3518a330ca22f8c007800d006e39bc51c8673004603846fc803f00ee08cc10f84c91976393462c85ed009a1084215806b1ae213fc01681a100a62e54375804b008a2bd200bc01f148a393465d8df90c0208cc10f84c90bda01ac0138c59006a01343758c6b002d00d65198a39111e32ec71e8d69179e0b4c385834f016208742d08b7b076e0f2c6e7865118b21cdc02680730b1a35c410b83d70c921cc4218402b946a0df402e8a45004f00dc51f8a39076a01da00fc1e30b361322007ca41004e001451d81e503c6))) (q (q (ReplayFast.packedGroup 6 0x1abc5318029165e28bc3688dd7008e206c13c8007051a3334667848f082a0142026c2a9007d00ee52080c4807328fc0408013146e28d451d80011482032c06480d11486170c15d8a3c8027004c5198b90802728fc3548012805f27245214013801e28fc00989e111d2290401785370e2228d401c8a3b007628f2017ca3f118a017c01c8a41147628d451f801313c2003c47489990bae000402687bb142e27e401789cb10a621540f4874303521a1450f85530db202b438982551205013651f805f009a214c42a891f0d0901366708bcf18b209cc169845316f6194451a8a3f0bae278451d805f00ce013452081a500c201241978237001e1a2401c8df911d226646dc80010c1e28f418d891300ae27f443e86270db1015e000831b147e175c009899f146a36e46e780431afa295440d8dd70b2e298c14d83dd0fd220ac71e831500ad019e52080c480c332ec62c8ce100cd017e3008a3f0002017c54a8061118e008c51e4061946a28fc02f80010072290451d89e10bae1b640308a3f10aa214c007891f0cc624dc4d5854707e901860008a3f00be215442981a9001e2664267865f042d017e51f88c500bd00a62d185eb008e09e4014828c80bf267c0008a3f0bae278409184cf1056085a02dc12309c9015e00780010f4a1b64726804b8b2e298c59785eb008e09e4146805100ae0c6428d87fc806728bc0238b93006500e651f800f1486009401c891f123100e60688a42806701442f9402f91d2285c4fc89cc8027004c51d402980a2015c1ab8e4d0ff9008e0148a408027004c2978a408043158c569823c802b003c4748a3f14820cfc00789990bae000404089e113fa28f416783e5162a233422c812310f2220c43e83a315f2189a009ca41002a00840098601001e23a419f8a3f0002020401188c7005228f2011ca3f13c21ea4356800f1332175c515802315d2048c327864d099e19e43448235130a25ec1fc83a50c32043c0858ac104890086520800f11d20cfc3008a3f002a004c0008021118e28f4014c2cf027d008651f89e101021ea400789990bae1d5c51581230d9e133c5c481990d12285c4d787350c3100563008a410052003c47485030026266451e8015147e175c0104015802a28fc2eb864b007100561f28001059e28d4255833f147e278404085d7001e2c5406480cb119a116415d8a4b0c2a048c00a81ef026a05bc0a78443005e133c4a2839d0c3218ac4da803280730f9400082cf067e28d458a80c90196233412382bb04fa16340b7855480670f9400082cf146a12ac19f8a3f162a00bc26488cd08b22d2409a8bab073100be1f28001059e12ac19f8b150992233409a8644805328fc52185d70041004e019802f002600260008a3f148228f416789e1010200243d486ad0bae0cfc1f28b15119a116401481b1112e226c3df402f806628d4009c009147a28fc52083e500020b3c19f89e10102003c47481e70bae2c5406480cb0db2233422c86e50026290c0d88897113605bc0178927125a06ba019c601147e175c00780010102278401989bd14820cfc01c87a900c628f415982cf07ca0d1c58a80cb119a0f3c3728a2b06c6037c52640399482000451a86d903aa290a019c00f11d22664019868d1552290c51e899d14820b8c3d48a3f13c202042eb833f147a14040f3800100722c54147825b119a052c1068a2b02460e0c2674033946a00cc51f85d7004100ce5218a4100021b62016c04b1cc5005e335803f0ccd003e02d8a4100d6003c51d8033005a1af400b86ad146a000402f8a3c8073290419f8501147a0acc16783e5112a018401c806880d728e45208033005a1af43568a3514761b0400781e70a5e094c00b833f147e27842eb86bf0d7224645228501000228f415982cf07ca2254030803900d311a41c7845880cf24546538072805b003c016852f1481016e1b8800e807328f42588317061d00b651c800f147629140008a4100ce003c5228017147a0acc51d8a4107ca0d1c280833f112a0004167803314722e44519860713be00e402f8a3f0bae020458a84690786233422c80cb10ee0e5c37284ef005a05bc02d40679486146451f86d9172228cc3548a3480bf291415983e5068e140419f88950672096402f84c9070a288420d86d700b72f0c2d640399472277c51e8a4107ca0004167800f067e18040198b91146628d441a87a900162c542c2805b079e28fc46681590bae0204091402f93be294449387ad0331005e0078a450072290c52080331476000451e80170d5a1b0451a8a97051d005e522800f1476290401c8a43000228f400b802f051d005e0198a391482003c5228a3b0072290c28c8017147d00e651e8a3900720ffa031c7a9091900e6520800b000100ce0078a41148a28ec2808a37029a098401980cb0dca28f451d8a3704c2079c52284c304622a4c0bf8038800f0c040e98d73000d018626082650365017616981b900e90166734858880af39a423a40559cd2164a029ce670b1101467338474809f390c729404b9c821b52024cd7307ad011e7378590808b092c2cc40438796166201fc7e7147900de0628a40803714b400d403588aa02f2017c1e316e5002646880088027054c05c8012805b291447682ca8037104c00d402b82ea08ba007ca3d1482003c0624029947e175c11a82e90581003e0148a35001e) (ReplayFast.packedGroup 6 0x1e51b8a39000628cc00380091469001e51c8a37147a001a005c2bf08b1001e00080050036000c51986010029000e52080c5147228f40008003001a28fc520800f11d228cc0058007006d002e5198a390006290400080b3000a28f425e82d1061228ec07e8cbb001a28fc0078a3518b220140088a43002e31b4012800a802300140c08533005200aa005c91f0079000e5198a39000228f40018c59001a1aa451f40039afa2f3c5f18a330ca2007c6538cbb0f3a0b4c1d080f718d6082401a83b11476000c364869114022efc00e801903760a140b58df9000228f418d8dcf0ae2295428a8045001632ec6358a3b00061b245df8019002d002e5218e3d0f1e1abc6fc8a41146619445f18001147a0c6c6be800b1b9e00145e7800d0a6601f451f8db90022393440d86cb1bae165c0108a630071005e007844b1b9e35f45e78be31466194400f8ca70f3a0b4c1d080f7041200d41d88691140206ec142816b000228f418d857114aa14540228df91472003451f8db90022206c01f8dd70cce165c01089ef0536005c3358acd118a1e2200bc573000a29042998a3d001600042e08053004606ac726828d00fa00b2001ca331472000451e8003001a1aa451f4003979e0b4c5f18a330ca2007c1d08ca701ee06ec65d879d18d6082401a83b1050a05ac51b8df9148228e40008a3d063635f40058dcf000a003c51a8c5900ca000c19e8a9f147e36e4288804300220e3452a881b1bae165c0108a630536005c51b8a3d0002000c19e8a9f147200ca00bca431c7a01f42d18e4d0bd6008c3fe805903560a3402a8e631cbe39844a1847d128a0f64154872b002d004651e84d280072f3c6358be3197628cc3288a3718b2019451a82d3003e0e8465380f703761e74104803507620a140b58df9148228e40008a3d063635f40058dcf000a003c0068533147e36e447480270a223384021838d14aa206c6eb85970042298c14d804100062f0401d8a431c7a01f42d18e4d00221ff408b8e5f1cc2250c4a286810892005a020cdcf1afa2f3c6358be3197628cc3288a3718b2019400f8ca70f3a0b4c1d080f7041200d41d88a3d0002002c51c800d1b72144418d8a35001e0014520853311d228fc0138ce1071a295440d8dd70b2e06ec142816b008637e4531829b004226b401d8a431c7a01f42d18e4d0cda00443fe87f90cd6045c333878f091e00fa01dca37147a000451c800d00671e34019402d882e38ec0164029800a0a5400040278016009c0144039965e1ff432c40378002001424f81cd081a102c2644011809e1b4402c801104d100ae26481470055008e36880228067003c012803c8057032c06487d302e100a6005800f0c161cf43cd874110a61ada010cca7004228e2011c04f00b209e4008c28d00aa398c00885a8804328bc358802880231df471e400b948200142958001172228cc0088021147a088c58c8023147e23343008ab7001628e2010c011000a29042958001146a28f440b80cb083100460008b9114662904002852b001e28dc51c899900561ea43568021147a2c6451f85d713c20042015c005006e290c2048001093e290419f82d70a5628d40ba802b147a008c0198041093212ec06584c9057a07c409a82ef09c22a340cd40379482001451e8601000214ac01188cd16322e4401b8a3f001e28cc55b8a3713321ab40108a3913ba003c46b8063090900de0008a41000a14ac51a8a3d1632008c51f88cd0192032c25f802b019e28e44f6808110ed001651c8004806315ec245402394820cfc0114005800a10b2005c00f00c600c2002ca41000a00040058a3c8067103c1a282c48063290c4f68362805f0004520833f010a008a002ca41000a28cc0624005947e1aa40024013948627b400788d50f52196c1b185fb00c5001651f8005002628dc51a802f1482003c474852302ce20043008a3f0bae23141838836805f29040028a3f109a278400788e913fa2cc40098a37146a28f451d80c5027a28cc30087af148228fc42689e1001e23a44fe8b310bae004404f8366802329040008a3f067e02040118601119a016a002ca41001e23a45418a3f00221aa4002400793c21ea40078a430a7e2c0c01784cf000e17f43324011946600da003c5d713ad001651f88c519c22f3c0098c6d00ba0b4c2298b7b146e28d44028c59045a10ec5208001147600ec0028049146628fc01c832f046e373c6fc85d71b72012c01c8a3f19c22f3c0098c6d00ba0b4c2298b7b146e28d44028c59045a10ec5208001147600ec0028049065e08dc1308dcf1bf2175c6dc800f089628f418d80310196244c02180070022393416680470f8200cc6be8a54800f00e4003803b147e214c51989e10bae003c0fe897f0fda02342c081b50775012e5218e3d147a0c6c06580111226180402181b10d5e0f743b5804b1bae206c6be8a548097393451a8001148612ac71e81671b9e003c2cb804b14c6265c50b866d09aa095403d403394c60a6c40d86cb1bae00ca023cde310061cac4f5863e8053373c5178b771bc637941c98667116a0132003cce1179e004c636805d05a6114c5bd8a37146a201462c822d087629040008a3b007600140248a330ca22f8c51f832f046e329c0b382611976373c6fc8db9001e185405488ef01a2290c71e8a3d063618140658011122626b472680430f82)) (q (ReplayFast.packedGroup 2 0x1f245e588e90a6620044a989650c021ebc06580c915c6290c48382890b5600c4004400b9472001c51e8a33000a0604000852d01ca290451f85d7001628d43d480130c9200ba005c0050a5a000440b841d083e1322004ca3f0016000a003c003147e001c4268a3913c228cc0ae800f13fa28dc3e48743084d) (ReplayFast.packedGroup 1 0x2ec51e8003001a0002001c00314820312001ca391466001c0058005147a12f400082d1000628fc42689e1001e27f40c085d71482))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080004006000004000002000000000000000008000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080004006000004000002000000000000000008000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080004006000004000002000000000000000008000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 87, 157, 182, 205, 206, 218, 235, 243] 0x8080004006000004000002000000000000000008000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

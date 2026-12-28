import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15e6b5294)) (leaf 0x1722dc4c839)) (.fork (leaf 0xda1a432845) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1b22e44c889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762b4558a3) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1857032aa)) (leaf 0x1a631461883)) (.fork (leaf 0xe21b435865) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca31452865)) (.fork (leaf 0x14227c4c821) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1aa34c62855)) (.fork (leaf 0x15e27c4888f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c456891) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14f86e)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21a433865) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2844e895) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c64851)) (.fork (leaf 0x10ea1b) (leaf 0x123816))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d479875)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a232463889)) (.fork (leaf 0x1e61cc29833) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2644a893) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x72064)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x164ec2582)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b627c4d88b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e31c4784f)) (.fork (leaf 0x1f61ec3983b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622bc5388f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2bd)) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c629451883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c698c7)) (.fork (leaf 0x16224446889) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62dc59893) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x152874)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde1b435863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718a3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b6354698c3)) (.fork (leaf 0x15a2444688b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ea1d439835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da394668ad)) (.fork (leaf 0x1ce2dc53827) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd619431843) (leaf 0x15222414809)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1616bb574)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d432825) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b62744d893) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3446788f)) (.fork (leaf 0x1021e43b839) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f63d479873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x18bf102ae)) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1822844e891) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea35462855)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762d459893) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1736df2a0)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c234466851)) (.fork (leaf 0x11e23445883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d236464889)) (.fork (leaf 0xf21d439865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23a472869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2744a815) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x168eca592)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x17a2844e89b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x122814))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1de2c45782f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61d439863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c63897)) (.fork (leaf 0x16625449883) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7)) (.fork (leaf 0x17a2d459895) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e6f55e8)) (leaf 0x2023045f8b9)) (.fork (leaf 0xde1ac2582b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e22c457891) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da344668c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1722c454889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f636c698cb)) (.fork (leaf 0x1422644b889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 52 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 58 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14b866)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762bc5582b) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1887092ac)) (leaf 0x1a632c61883)) (.fork (leaf 0x1da1b435865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844f821) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3646a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215429845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2d4598a3) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1706d929e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d21a433865) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023846e8d9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c2344668c9)) (.fork (leaf 0x19224444809) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e29c4782f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b232462889)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1161a5) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c6a899)) (.fork (leaf 0x16a2744c895) (leaf 0x12a824))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 61 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x165ec4586)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1a433827) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1b62ec4d893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ae324638c3)) (.fork (leaf 0xde19c2782f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x108139) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c62ac51883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be3646b897)) (.fork (leaf 0x1a22c448889) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc60881)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x153876)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf61b43582b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239471865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e6354698c3)) (.fork (leaf 0x19a2b44688b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c4578a9) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1d432855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3345686d)) (.fork (leaf 0x1d22a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63746d89b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe619431823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1626bd578)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62744d81b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2b5)) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c71867)) (.fork (leaf 0x10e1a1) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14224447889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762dc598a3) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e6394718c3)) (.fork (leaf 0x17e2844f897) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19623c45883) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e3346588b)) (.fork (leaf 0xea1cc32855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1111e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646b859)) (.fork (leaf 0x16e2644b893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 50 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(start h 2 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14e8ec)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c66891)) (.fork (leaf 0x18622c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61cc29833) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16626c49883) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x5602c)) (.fork (leaf 0x17a2e45a895) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x181efc2a8)) (leaf 0x2023045c8a1)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1c22844f89d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c69853)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da374668c5)) (.fork (leaf 0xf21dc33837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1722644a889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822e45b839) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15eeb6294)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca1b434865) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc33837) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15687c)) (leaf 0x19631c61883)) (.fork (leaf 0xfa1b435865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c22844f891) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x108153) (leaf 0x2023e4748d9)) (.fork (leaf 0x1e22c456831) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16f6d729e)) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0xd219c32849) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234467891)) (.fork (leaf 0x13224444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d232463889)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c64869)) (.fork (leaf 0x1ca2b452825) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x7506a)) (.fork (leaf 0x1ea2e45a835) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 54 5 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1656c3584)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xee1a433827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x107131) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4d81b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x102a03) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc5382f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x63e)) (leaf 0x1ca33462845)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c629c51883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c69897)) (.fork (leaf 0x16228448889) (leaf 0x128820))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a6ed2a4)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1b43582b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce38c51863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635469893)) (.fork (leaf 0x15a2744688b) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da344668cb)) (.fork (leaf 0xf21d432835) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3945686d)) (.fork (leaf 0x1622a453889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(finish h)⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x161ebc576)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b62744d88b) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x18ff1862e)) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x14227448821) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10d18f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x151872)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e234466851)) (.fork (leaf 0x13623c45883) (leaf 0x124818))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e334658c3)) (.fork (leaf 0xf21d439835) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b235c64859)) (.fork (leaf 0x10e195) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11620c05803)) (.fork (leaf 0x1722dc53897) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1696cb594)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2744d895) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678cd)) (.fork (leaf 0x12622c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61dc39853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13625c49883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x4e01c)) (.fork (leaf 0x16a2cc4a835) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1548f8)) (leaf 0x2023045f8a1)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239462865)) (.fork (leaf 0x14227c4e891) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2744680d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c457831) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1da374688cd)) (.fork (leaf 0xf21dc39867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d22e454889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c6589b)) (.fork (leaf 0x1b22644b889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xea1541a815)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 52 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x160eba296)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ca1b432845) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2744d81b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a233c6384f)) (.fork (leaf 0x104177) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2ac4682d) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x15787e)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1c22844e899) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235462855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1508f0)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21a433829) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x720d419825) (leaf 0x202384688a1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233464851)) (.fork (leaf 0x19226444809) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e23a472869)) (.fork (leaf 0x16e2a4538a3) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2944a835) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1686c929a)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3785f) (leaf 0xced96242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1de2c45788f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ae33c648c7)) (.fork (leaf 0x108a0f) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235c63897)) (.fork (leaf 0x12e25449883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x5)) (.fork (leaf 0x1111b3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17def42a6)) (leaf 0x10d1bf)) (.fork (leaf 0xf61bc35863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2744888d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc54831) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1d42a835) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1121ed)) (.fork (leaf 0x1722a452889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xde13c1780f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 52 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 58 6 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x14c8e8)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b627c4d893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b9)) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ce38c63867)) (.fork (leaf 0x15629451883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a224447889) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10ea1b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1776e72a2)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e639471863)) (.fork (leaf 0x1be2844f81f) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1962ac45883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1d439865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16e27c4c897) (leaf 0x12b826))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16c6d129c)) (leaf 0x17a2d45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c2344678c9)) (.fork (leaf 0x18624c41803) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1e61cc31853) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13a2644a893) (leaf 0x1298a2))) (.fork (.fork (leaf 0x109159) (leaf 0x6a054)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1558fa)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f899) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0x15e2444788b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822c456891) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc39837) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2b45588b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1722844c889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722dc54839) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 53 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5568)) (leaf 0x1f22e45b839)) (.fork (leaf 0xda1a432825) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1762b45588b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x185703604)) (leaf 0x1c631461883)) (.fork (leaf 0xe21b43582d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1822844f891) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19e27c4888f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x103153) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1622b448831) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14f8ee)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21a433865) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2844e895) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234467891)) (.fork (leaf 0x112a23) (leaf 0x123896))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2bc5388f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b232463889)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x73066)) (.fork (leaf 0x1722d44a835) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 60 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 8 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1656c3298)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c6784f)) (.fork (leaf 0x1f61ec3583b) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63cc59873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x2bf)) (leaf 0x1aa33462845)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15629c51883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1a224446889) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc59833) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1528f4)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c71863)) (.fork (leaf 0x1be27c4b81f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12581a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622bc56891) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b633c6584b)) (.fork (leaf 0xf21d432855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3946686d)) (.fork (leaf 0x15229c52889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0x16e27c4b893) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd619431823) (leaf 0x19222424809)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(start h 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x161ebc296)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca19422825) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1762744d88b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e42c839) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x18c7112ae)) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c71867)) (.fork (leaf 0x1c22844e891) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x173ee02a0)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433829) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce394718c3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e234466891)) (.fork (leaf 0x13623445883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d439855) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc59897) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1696cb29a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1422744d81d) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c668c9)) (.fork (leaf 0x20220438841) (leaf 0x122894))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e2bc558a7) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61d439853) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1a625449883) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x87)) (.fork (leaf 0x16a2cc52895) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x154878)) (leaf 0x2023045f8b1)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227c4e899) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0x15a2744680d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc48831) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a23346288d)) (.fork (leaf 0x1ea1d432835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22c454889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f636c6989b)) (.fork (leaf 0x1722644b889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a2540e815)) (.fork (leaf 0x1722dc5a839) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 52 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b8e6)) (leaf 0x1f22e45a899)) (.fork (leaf 0xda19422825) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a233c6388f)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x188f0a2ac)) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1822844e899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235462895)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2d459893) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x150870)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a433849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023846c8a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e2344668c9)) (.fork (leaf 0x15226444809) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2bc5382f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d232462889)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2744c895) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10615f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2d452895) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 61 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14d8ea)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0xce595242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ce324638c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x10a139) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c62cc51883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023f460881)) (.fork (leaf 0x10d1b3) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1538f6)) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0xda1ac2582b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da39471865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e635469893)) (.fork (leaf 0x15a2744888d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1d432835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1622a452889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12c828))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x14c868)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17627c4d893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1ec3983b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2b7)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c71867)) (.fork (leaf 0x14e29451883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16224447889) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1762dc59893) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x176ee65ca)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a432849) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x15626c45883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1cc32835) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2644b893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x18620c21803)) (.fork (leaf 0x16e29c4b837) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(start h 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16bed029c)) (leaf 0x1822f45689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4681d) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c66851)) (.fork (leaf 0x14624c41803) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2bc5588f) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129822))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x5702e)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15587a)) (leaf 0x202304588a1)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da39452865)) (.fork (leaf 0x14227c4e821) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0x11518d) (leaf 0x12689c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x112a23)) (.fork (leaf 0x1622b454831) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1dc39867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1b22644a889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd219431845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 53 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb656a)) (leaf 0x1822e45a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1568fc)) (leaf 0x1c631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14227c48821) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3646a895)) (.fork (leaf 0x15e27c4788b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x16fed829e)) (leaf 0x10e1bd)) (.fork (leaf 0xd219c32829) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x116a2b)) (.fork (leaf 0x13a2544681d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c48851)) (.fork (leaf 0x15224444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a232462889)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c54869)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x79072)) (.fork (leaf 0x17a2d44a835) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x165ec4298)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2bc1f82f))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4d81b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x104a07) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c45788f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x102139) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1a228448889) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec59893) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17aeee2a4)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d2394718c5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635469853)) (.fork (leaf 0x19a2744688b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc56831) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346588d)) (.fork (leaf 0xf21d42a835) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722a453889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe619431843) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [23, 31, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 57 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1626bd296)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2b3)) (leaf 0x19a31461845)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c718a7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1e62d459893) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1518f2)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a433849) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce39471863)) (.fork (leaf 0x14227c4b88f) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233448851)) (.fork (leaf 0x15623c45883) (leaf 0x124898))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1d439855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc4b837) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(start h 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14e86c)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2744d895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x14622c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a29451825) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16625c49883) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x4f01e)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1816fb2a8)) (leaf 0x2023045e8a1)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1822844f89d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2b44680d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21dc39837) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1422644a889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822e45b899) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 59 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1616bb296)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1762744d893) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be3446788f)) (.fork (leaf 0x10a177) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1da2b45582d) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1578fe)) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422744c821) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3646a855)) (.fork (leaf 0x19e27c4780f) (leaf 0x12781e))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762d4598a3) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x172ede2a0)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21c434867) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c234466891)) (.fork (leaf 0x1922a444809) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d234464889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2d44e895) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2d452835) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x168eca29a)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc37867) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744d895) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13625449883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x85)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e6f52a6)) (leaf 0x2023045f8bd)) (.fork (leaf 0xde1ac3184b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c62865)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2b44888d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822c457831) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba344668c5)) (.fork (leaf 0xea1942a835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13225c4a889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722dc5a899) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 52 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 58 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x164ec2298)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x17627c4d88b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61cc3583b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63cc71873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bb)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x16629451883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14224446889) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1121fb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1776e75cc)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21a432829) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae35469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2bc53827) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1322240c809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 56 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x16ced229c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2744d81d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e2344678c9)) (.fork (leaf 0x18628c41803) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19231c62889)) (.fork (leaf 0x1e61cc31833) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a452825) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16a2644a893) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x6b056)) (.fork (leaf 0x1722d452835) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x184f022aa)) (leaf 0x18e31461883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea39452865)) (.fork (leaf 0x1c22844f899) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1aa34c62895)) (.fork (leaf 0x19e2444788b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c456831) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2b45582b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1b22844c889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f22e45b899) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 53 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 60 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9452e8bc086cb2ef44ca820513310d8684a90a4859f0b3c773435b859e3b921acc2cf1dc50d5e1678ee086ab0b3c76f427f84fe37da1a9c27f1be90d4613f8df2869f09fc6f8434d84fe37ba154c2a91bd10d2e1548de686930aa46f243378552378a19ac2a91bc10ab61568dc686670ab46e24331855a370a197c2ad1b810cb61568dbe8657002c6db4329857a357a192c2bd1ab90c8e15e8d5a86430af46ac431f8556354218ec0f91a750c6e07c8d3885670acc69443198566349a15ac2b51a350b0615a8d18851f342c160828f19f90c461608cf883072ec40c14169975a05a2052cbb1014901265d68048861f27e465089fc86072d242e787d085ff2f0c5b488bb15450bee4b78a2b13ed0bc63ad8c610eb10b96369875885c31d7c35d871880d301a411d42d182322eda167cedb00023b72165c7eb0fda1fbc3f882450593253c4a98bd2858f0c5436e87de80632edc08a803102350afe5dc871918ae1c5a15dcd311a66025e2e8809717790abe2f58bbe855b36ec1258dbc855337746ef86de851b37246068dca851337e46fd81ad835a2ee437f427f9bd6097c6f641079b4e36946bc8c051af503de6c780f71b21002e0058da11b1e364413e800b05560af46d081071a9e357c6b8800b057a03e46d081071b46361c6c48d791af635b46ae82c71a9509f66b18c031ac9041e6c88d8f1a822fe46a1400b8592041c15e8d610556354c15d8d3f056634bc144827f051a0aa4156827d0016428c8508cbe8017002c666427d84fa336a156c2ad19c90aa61548cf2851b0a34681427f84fe344a144c2af1a41041e15e82ab01f20acc15a8d751aee358c6b28d5f1a9e35446a08d431a7634a468d8107051e0a2467d8cfd19ee33ac07d8ce8820f342c6828d07020e0afa164c2bd055603e46c58d8d1af235ec1618d711abe3544163cd391a622fcc69942c39af635e46b18bff1ac90b061608ce7048e33a2160c28919d50afe32f8bb6857b355412e8d56855703e415d8d3c81f30af415f82ab051e0a246868d0f1a0e33ec67e8cf719d603e467442bf856a347215ec2b31a550aee15d82b5055e347a15dc2b31a590ad668a80031a2d0ace69182491a490abe13f82ab1a2109fe146827f1a010a36154828d19e10aa615682a919c50ab615682af2142427c65e42af8016332a156c27d19b10aae13f828f19fd09fe146827f19dd0a36154828d19c10aa615482ab213e427465d42ab80163322154c27d19ad0a3e13f828919d909fe146827f19bd0a36146828f213a426c65c428f8016331a146c27d19a90a2613f8cdd05120a3484c909719690a360058cc2851309f4668427f84fe0a2484d9099196d0a260058cc484ff334c13ecbb1199d002e5d68cc08013002462a800a84f30024629800a84ef0024628800a84e70024627800a84df0024621800a800f002461b800a800b00145f1800684bf00145f0800684bb00145ef8006800700145ee8006800300045ed8002849700045ec8002849300045eb8002848f00045ea8002848b2ecc5d78bce84872ec45d68bcc84832ebc5d98bca84772eb45d88bc88473002c5d48008846b2dfc005422d96fa002a10ccb050015085646880068423233c003420d919a001a104c8cb000d0816464800683ff231c00341fd918a001a0fdc8c3000d07e6460800683ef22fc00341f5910e000a0f9c885000507be441800283bb220400141db90fe000a0eac8710015074e37a800683a31bcc00341cf8de2001a0e6c6ef000d071e3768006838b1bac00341bd8dd2001a0dcc6e7000d06d6372800683671b8c003419f8d56000a0cdc6a9000506663538002832f1a9400141958d42000a0c9c69f0005064634d8002831f1804003418d8bfe001a0c5c5fd000d06262fd8006830f17e400341818bee001a0bfc5f5000d05de2f9800682e317c4003416f8bde001a0b5c5b9000505562da800282a316bc001414f8b5a000a0a6c5a9000d052e2d380068293169400341478b46001a08bc59d000d043e2cd80068217166400341098b2e001a082c55b000504062ab800281ff155400140fb8aa6000a07cc551000503d6003854f0009038e003854d00090386003854b0009037600385490009031e00385470009031600385450009030e001853f00010306001853d000102fe001853b000102f60018539000102ee0018537000102e60018535000102de0048533001502d629780088167144c00440b18a220022057c3d1001102b61e7800881530d6400240a786ae0012051c355000902761a9800481370d440024099869a0012044c33500010216199800081070cc40004081865e000203fc329000101f60cd800480f706640024079832e001203bc195000901d60c9800480e70644002406f831a0012036c18b000901ae0c4800480d305440004067829e0002032c14b0001018e060800480c302ec002405f816a001202dc0770001015e0378004809701b4002403980d6001201bc069000900d6033800480670194002403180c60012017c035000100b60198000805700c40004029805e0002013c02d00010096002802b000d008e0028029000d00860028027000d007e0028025000d00760028023000d00660028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x14e629c866a8a93082410888fc8a8f2ee439087350e2909c62e184a48323059c0c886b509822f04113827109de09922a2c2d718560b4a2a1cbb5106a1824326454190ba14ca29ccc5d0cd90d061a085388a7f18d4320866a8a7b140c122889d178214ee1eb84728a7322945e041c597721c540e287128a5b14b45dc453797862a946598aa8886b062421a4535839e071c3884435886a09120dac1b51771132e5df84cb0f3e0f4a286cb690a1914ce522858d09b114be30285ba8a5b07440e68710893f13144da410d821a2f1a21ac435041a23f2218c61711ae193448081810719043601f802b007a00a40208bb7080604340168247093e2f145df8bb50862284c2644431976a284c21882d318560b5a24fc52d178a2efc24f84c88a5b2edc086802b005214b401f8bb9007a0104215452d85a630ac16b452b8c2e2e544fe43a7874a30e41d3443197722efc51e848d08b6140c5da8003106a1bec2518715038a10d421888ad048a060430b864c881f13ec7558ea71d7a3aec7658ec91db23b5c167835b1dee3bd47828f031e263c447908ea31e3e3ccc75c8f2f1d3e3d1c7638f431d6a3d7476a8f591d8a0d647ba8ed31de63e241ab8f011f3e3bbc7878fb31dfe3c747e18f0d1e563f4478d8f3f1fba3c9c7aa8fe91e763dc47fa8f511f0a40147b68f9b202e3e047d790271f2e3efc8198fab1f9e40fc7dd8fdb20923f347f390531fb23fcc7f290011fe2404c7fe9023201e40bc80f903d205a411c81d9051208a417c827906720b6103a21ac1890869149e122838d11aa223c48144c397721d7c357871a893f00f45098bb4891b2efc5e1849f11762da424684c28a431d843b28bd28a3709cc28d451fa036112480e451b8902110424784ae8a332ee4393873b0e29145683084f120c5144e58084728a2324bc630892c8a1b22ec4da45099216245c480450391fe327447e44ff93ae2f4a27dd07304ee41d226fc8db12f6223c44644d38ea61c2c3a844b3977e2db425989bb07aa134a128c03d176a025c1288bb7055e137c27d886509fd140636e8aa289ff2edc51a84d90b1913ee0148027005600f40208035007e2ee41f584fb17690fae1f58bb489bf2f1c26f8251176e13fc5e244d989b22eda265cbbf098a2db426544ff807a2ed42918a130c1628e44fe896f177d06d60d981b50e2113f636b84c489f72f1427bc5231426235c25f44d7976e163426b44f58f4e1e9412044e3871e2c9a270cb6b0dba1f72262c9770989137e1288bb7055e00f45da8097007e2ee4020802b00522914509842b0c1611bc42182d710ca19942c644dd926e2b7448044db977e25bc1e98b6d07aa1f8c0dc824489b31994637866689af2edc42b86090cc908b626087dd045a13565b38bd289a7133c1e987e3037213460c78244899f1e843cf8240881f41bc832840e899b40dc574903888df11bc5da44cb8fba26d43d0879f11660902128c251178902ae308864a8037006c05544c389862efa264c523096b235c2054251978e094420186d70969131e5df8a2b137912d601e8bb5012e091c0068bbf16da1034515896f096609021f5ca13096a20d41f544c592ea0902261c6d916d222ec12089751369109e4808427094513063f38c8d0fbd12fe3058a3513f512f63a88c830ea512ee49a893717a512de46a8893096e23fa25ccbc316d62be43ee87a10f3e0e3c12088b5154512de574888d06ce11d225acbb505ae0b44258c84308df192c637864884a32f1c2588bbf08de00f45da82510a46284c51584b484a32efc5b68403005600a4123825110c20f4c3d0879f048225d451584b2896b2efc4b788d7140112ce5df88b313690946169825105ad12c6237803d176a025c01f8bb9006a0104015802700522fdc5df84b10a462f1c509896f0956192c30582d11462235c50044b197ee11bc0158029044e0b4a255c843079d129e0c68244894b2ee425186b30d76090412288db111e23fa251cbb90e26320c388449f977e2f0c57c88bb16d21044246c977136911be01e8041007e2ee45da8097085511ae5ad8b6517a511a6459892488c3106c61c841c88b72ba41f48c4908e910d6102824488632efc4de8cab136d10be10a8244885b249c64e892488572ed441a83ea884f071c1c643e995c22ba41f48bc0884b22845a18a84884731e4211436586ca2ef2211c6b504822354209c89511fd10465e1838f05fd103e83c906d210241dc845907f212642248488360881b25f43d086110b75102e4b78a2b1401101e4bd8240880b1e745e3416782ce1b145e044038bda2efa200c30d05b90fe63ce83d287ef0f9417f8bc687eb23541f9c89311fd0fae5da8a130c2e192a052cbbf0bda02921f4c3d708f10f9e122838d115a24b21efcbc1082e107c03b844504850f665dc856f0ec61c6a1eac9b503f626ea1e9cb6d0fb90f4612587950d661ab21e7c22705b90f2e5df88b713690f264de8c9b13750dd637c8374877b2e2c59f8ae717450eee0048b8f15ea2d8c5d343b7978e2ce45ac8394876b20141c643ad925232644964395978e2cbc6568b2a87232ed404982e901d50e3e52f8a6104810e3649c893304890e2e5b48bc6871315bc49c890286ff193c5da437d944628b45e9437b938a0dea1b2c36513320dee4e4824486eb1b6453086ac86e31d6c63f875486d70484091824286cf)) (q (ReplayFast.packedGroup 6 0x21841fc85e7177210c422d854b048222cc185826f048e044c1b986d1177e2db4014802d0056010401f803d176a00d4013810d176e047c43083f90bce2ee4218845b093e14b48058a3d1faa2f1480e8e71006e38c47038df91b4a0cac1568d631a0a0a3c15a82b3063a0c7c1948d711af2361c15d8d371a9a0c946b68d831b3e36cc1998ddb055209fc7028e1919ee0c4468482c1063234d46a483231ad235fc6cd8daf066237641a583531c0638547178e431a8235141908d671afa365c6d5832f1baa0d241a88e011c2238b471f8e5b1b22364c6d4832d1ba20cdc1a78dff1c1a38a471d8e571cde3a0476080b5211a41ac7c6875f20f6133479180391e96007c783801d1e2a004477d81c70f3a1e7c3c687a30fa6133c74d84c51cba391c16a8e870dee14d41808e691ca2210c1758e970d7e1af470e8ecd1cfa3994758908517823fe47118e931cf20f5c28d84b3098e38dc8158e8f1fd6144c79b8e4d2086398473a8e8b09ae02b40578fb71f8e3e8c5098503096e225c20744d797820f5c5e8844309ca106444b8a130a05071e123811306e61b445df8b6d005200b40158041007e00f45da8035004e04345db811f10c20fe42f38bb90862116c51e80b50ebe135c3f2883b1082071c3fd87170a6a1be412088d50af22bcc57f8bd309762864480457991aa116c3a98579122a284c480457991aa24bc29984ba8ac321742f187a109c11576308897d13fd152e5dc875f0df21abc38b452d871e22ec57c8aae893f2ee429681d3106a210c3f287a305a910c65b686d1005600b41238bc3071e10c426788b7093e2a8c55b854a88632f0c5b686d1048e003c3f281c703a60dd4218454b95fa11cc5e04431893e22dc12043f996da1b445dc87dd0fbe0fe43d087a3099e071c0e982d51086128c22d8bc3116e127a1b9c11306e6091c001843089971b5c3ee44318a9621745df85e909950dce089810d007e2ee401a8003005600b40138029048e2edc08f886106e62ba422d8bc508ea11dc5e1836715fa1b745b58aab154607f41228bbf0bc215741e9437382262efc01580350052009c01e8bb500820434123802d00062edc08f8861178a28f421884cb0bc209141c688ad06e6235c288455d916e133a26acb5d09a9153e2de840c8a772ed40c581870c9113f6509854e881f3ba47bc840e86e70dcc509853c89972efc29d84fd099510c65df84b90bce10c22adcbc316d60e3c2accaa719322aaa29dcbbf16da0f544dd89b5048a22cc0c784cf0fc514d65db830d023d135e5dc81b50a6a1f92239cbc508e6311c23b44c7978a125c29d44ab88e62f1224fcbc316d20e3c553430ba09609cc8264113805200ac01e8bb5007e2ee42a0810d006a01040168027048e127c5dc8bb50006131c2a5811317722ed4185845b0ab10c2e5dc86fb038a16342a588570c1215542ac8bc5177e156c5808a130a79044e089845b0919044e2518bb9178a152c2c6848d02261d7c0da86bd17820f5c2a28513060a0c2c3a941138a9612345e2858d022612ac580853d0c6e190c2a28307061619a2255c54b091a2efc5e2858d09ae3124509853c893f00fc5dc803d176a00ac014849f0aba210c2a184aa8abb00a40138035021a131c01e8bb50082284c2374541906a210c2a184aa897f284c25f411382de150408985448ab716342a588570c12155412288ad071a235c49845598a9612322aac16f030219c22a1cc2f05a9135e12288ad085a0dcc239448d977e12342f28430898f2edc183811e893f00fc5dc803d008210aa22dc45b178910c65df8bc3091a2be445d8b69071e104455686d90da613144df842f82fe10ba213c8d713fd09ee80d901d158a2b1c1224271977e22ec5b4849e84a32edc18b811e845b047c5db4191848a226c4ce410d84f600fc01580350052009c01e8041080609440868bb9000600b412381910052009c01a810d02321634016802b007e2ee4123803d008209ec2aa8bc508b62ed42018a13045a2f1c2018bb50a8609c4201865d091909c651a84d6845b15145fb830b09b228ec5df419183222f145e3845b0ab612e20c8cbc7176a284c46b8901126a2ee426e83eb0a8a218420181911076210c42082d5046e08b4368838d030e15643f1419188062ed41f5854510c22ee45098503094609c42188bbd11ae240421384c103221b4421a838d0b7a09044bd81db098d156e42e886105a115665ae8b670975109e0c384268863140c2e5843082332edc5fb81188aab0fac2018bb50a8a2fdc5db858d09620c2c26c44b194762efa218c5c507ea226c12086af048909c650985c904e10fae5da8a13177220d437d81c5086109ee01f802b006a00a4013803d176a01041238003021a15545098bb907d609ec430840309622f1a25ccbc30dba12e22a8cf731f1112ce83084f320c512c62a884b283df07bc120427b976a2fdc13d8bb709620b52137cfdf04de3f822a6d06d0a99155e4508bc08aab00f4020803f08562ee22a9cbb7061a046225fc60b11ae27fc65684be8aa328ac5df454f8c2e2e5446b89fa89672efc4b784b289f713ec83c454d89f641da1d3c5230c1625bc4fe4111874e2ef2086cbc5021a152c088803d09ee2ed22a5ca41177d0f4637c86d907a114ce5c78ba68223043401e802b00520442157caa9178504465da82af0222135c29988690a89) (ReplayFast.packedGroup 6 0x38c43b38e32884b10945e0463787c608ea298c0090a3a14c208dc11b176d157e12388d90b16157a172c75f05c917f62fe8d0886470c8c6cc437586ea419a31ac37520c918c61918d9a85770aec69a45eb8bd63512317cbbd1142287c4ca462d84ce303c135461f82c201f4134461b9d0a1fcc7434619978a121c21b83d708f5183e7d189cb1f49182674287f91d0d181e509843113f223741204605920e241457085751772011c5da460391c627e2300c773043e091400282428bff3b041568ebe8b5b3a4c7428c351d0d13567a5893b1e99126e47189f6886f2bec24d8bc286f30e342d6824486572f1c26a8bd316722cb2192c9c713862f4a18dcb2d12ba2ef218ac1ab05ce0b6a161c5e907a50af62b488fe855b0c544328bb685570bb416a42a98bd21992146c6dd0ea109fe0d582d482cf0ecc4e58bbc82cb10dc5e140f9848e157a07bc16502ce2ee2079c6d50fda1f8206dcf4b06f23d32005c28d0bfe09fc15482b31bb60ab4192831b001603e415582bd1b6e36946dc8d63058603cc6b28d631b4e36946988d3301b618bc5da40f39a72354407b8d651ac6369c6d28d411a8603cc32a8bb681ef357c6a58d5d1ae6361c07b8d9c86370c6c6b6832b020e360a192c32b020e0c946c38d9f001636e22ffc2891c090a3670d8e190bfe381c1468e088bff0acc6eb834b06a60cce1448e0285670ccc2ff83231b3e0acc1928d888bff36d41918d991b1e36446d98da7180e3692191c2b31b0a360c16182b5851e35a2159c28f063635ba147c3230bfe180415982b50bfa0a3a300c2bb1a6d17fe2f58d468bfb34142c88d068bf73b340038ece8bf33c1c0028f088bef3c544718f1686e73f541b98fd28beb17d45e0903915c640da2fad037091240e21bac37520c6164c830437597820dd45e345f3a10a09e48434329a11a00248474325863635cc19485eb0556353a18dc3250be60aec18d45f38bd6352a15dcd3105762ed404a8d328be32efc77c88bd1df517be203824111be27da2f6cbc107ae0f7a2f5cd410806350a2edcda51b4e1a5434782448bab2f1c59389f911ba133a2e9cbc7165e2cc44bd84ce8ba315c42deca130a0516e612e82428b6f0f8419e84208b6b284c2b888db11fd16ce2b5871a8b631b4c3ab45af978207f40fb8a828b5b226c48345a99202241c2b781f70489169e3f787ed071916962e487d08b472b14556444fa036113c80e414d829a09122d0c59d100e12ea2cfc22117a11676404880b0719166e42e86d70ea116665e38b27194e2cba2cbc5931781165638a8bb88b272d1c5e3458f8cea09122bfcb4314a22cc22bdc8bb137d15e63288bb48ab7139c14b82668aab2f0424383e1082d15062228447048514fe06780d1047514f64a68957048914ee5de88a11412258c5a184d68a5b2edc33481710cc914565e1806f00fa10e226bc9951779134e5428bc0899b2efc4df842f13690a5614a82428983024c07344b7a0362ae480e44b393fe31d4500448989122f120afc15f08c112c65e2847b187a11d224fcbc1088e057c20e448d944a28cc5e9436786ce11d2237c11f048a00141b5440792fa101a015c02b178d116e46d8240886b2b0455d8bd2886325ec46d89f8885b18444be89f886eb4184831851516962ef201ec38d048a223c482402b978a00f45da802b14260dd21d3c6dd17850dd62648bbe86e728c45df431f92de2efa086c9db13aa091205aca13074d01063ff8bd2807f2ed429d84c102de05c4324402b80562f1a01cc9b9177d00ae0148027006a043401c811d005a00f45da8a13007e2ee402080030056091c006885d016a116c2c68bc50a060c7c28983d71782227444a8a350c1610b4122854b0d7a090425185e308620dd218fc041004e00b401c80b5005200f45da8a13005600fc5dc845b0a062f1401a810d023a163442e8247001a0c7c3af86d10a961d4c24c847317821af444a84a30482178c1b98374863f00a40138035021a00e408e802d016a1634015803f1772116c42e803d176a284c0208003063e10d431a8a3511ae15541f54435805600f45da803f177200a4013802d0006010401c8035021a047405a845b063e284c5e28247001a0dd421a85030b1a217424c849709a61b5c12088d503b628d449244358a7a19cc305865088631904338442d976a19cc2aa865087d70e3448043758bc6103218fcbb514260c7c23740b597862be41238bc3016a00a40138035021a00e408e8561071e1b745b5885d007e2ee4001800f15462aac0fe84b9116a177412084cf048a1abc1ba42999c6e39320dace8505323a1a05ac03d008200a40138035021a00e408e802d176a284c015803f17721504237858d085a116c25183eb0a8a0c1443480b50ebe06d435e875317822c04239442d8052009c01a810d007204740018247096212321b9c83510860b5c186886506e5103e2ee87e287f32f0c36d855a86e7190431a853f18be19ba18fc435177e25bc2f48b6d147626ea08ec11d176d00e601c8bc6863b26745de41dd95fa11ca0e3c8bb15f210b2089c499095502d65da88d70c1624043268673071902be4df8c6d137902b65df888f03ba09142f089b480730dcc089803d176a00fc020802b005a00a41238bbf007221742f483f88073091c0898bbf005200b40158041007e00f45da8373006a009c0868bb7023e))) (q (q (ReplayFast.packedGroup 6 0xcd41a68e38866b0a2419a8e2485130cb41448e0e87d30fa45e245258eda086c30044ad92ee170c12487970bca14ba1fcc0bf01760fe21e6c2490bb2153a1bacb7b15b101361e6804c844b12b4112416d895a05b2153c525054d0a3e147870885830a3c6ca82c10bea36b2196c28f065a17cc6cb430b86160dd2380c30b0e011bde37b87008ebb405c8144751a032409a3a7d017204d1d267fa90068e8b3fd4802473f9f860d6a39ccf9f1f691cde7d08fb28e6b3e7c7d947339ee63e2a398cf471eb91c967a48f5c8e473d247af471b86a23cca167ceab059d1c6675682ce8e2f3a0c74b47159d023a5a389ce831d311c4672c8e6c8017002c722470b8016390a384cd9506590a3e384828f1ad51c266b38d80865341f41944353a0f60ca21a5d07d21010cce83d9080819b03347164311819a38aa005c0cd001638ba159c3111c210336384833306a60d2c06682b31bb11c261888e168e070c447094329a0fe0ca227dd06f09f50dd682f83748e0341741ba4635a0b618d237fd0590c690c2e81a830a8def40cc18545eba06217aa2b9d02f0bd50dce816857286b73f441ad43599f9e0d62137cfcd04de0dcc7ec426f84de3f9237acf910de73dec378cf650ddf3d3c2ffcf390bf317c479243519dee0d421a7cef5069d0d2677983488bef3bbc19b45f186aa17dc2fc8eed0be23bf22fcc5f91e1517de2fb8f18859f3af4167432f9d760cba190ceb9064117ee75a831886ab1bb41aa85fb1d6617fc76145fb8bf63b42376ce9d0dd73a24374ce730dcf397c372ce4b0bfb38d41a6ce21066b0a24705432d9b560b02144c5f505120d3419a8dcd1b520cb2144c2891bf917d66c985f39ace35f215dccf705750d8667a82ba86530d8419485f321150ca6194909286c30d842fa85f3211117d6194909086170c2c82485f5207d0c2e18590528bd717ac82385f5207917ae18590508ae715cc82285f5207515ce185904e86b70d6c1b98fdc86b709bc7f4435986b20dcc7ed435984de3f9a1abc35706e63f5a1abc26f1fc50d461a883570be23c121abc5f91e250d462fb8f20869f0d3c1a885f11e050d462fc8f10869f17dc78f434986920d3c2f88f00869f17e478743498bee3c7219bc337069217c477f43498bf23c3219bc5f71e350b3e16783370bfe3b2a19bc5fb1db10cbe1ad832f0bfe3b22197c5fb1dad0c861ac83210bfe3b1a190c5fb1da90c661ab83190bfe3b1218cc5fb1da50c461888351019a374c1a4431185123802160c2c1069e0cdc1978dce85830a246ff42bb864217ac15d831905820c442fe43f18ae6011c5da43e587e22f0c1f28a57178111f68208437208511de51e8bbe88df17a45db84030bc211ba056c1db01590c6e27984ef063501a65e28b9708ee11f40e080688b830b9c0b182688b472f0c45785a28b77000446f88b5111916ce0d582aa8b6309242e085ba82b31d7c2d8415384960f740ac81528aff2ee43b185b282bf2f04223815e836315fc5e34179849606c40bc815289bf000426f4533849214ba1fbc3d707ed1036124840c8013002429942e185c22ee2163c307058d1b8e17483ce84232f1c5a28a591651047e1048211056a1522019cbb7009600cc08f46e193f231cc50046cf85aa307416c46cd90ce002457f8a43174d046608c811c87ab0f545df446188c22f021e8ca6107a110ce2198bc2800f001c43e46cb8e362ee21d0c3a117791b26000888c84e709cc58446c7954a2f0a362caad17851afe5538bc28d6f2a8c5e146b195562f0a294c2790a5103ae0758bb48c97192c5da46498c922ed2326c64d17691ab64db8bbe8d5726fc5df46a9932e2ef21ddca330775060e36f81828673000419c46a793322ef22d5c0030b55105e20b8bc08d4b092c0a9439f873e2ef21d1c3a317790e961d28bbc87530ea45de46a384be1bda072c0e5176903be0778bb481cf039c5da40e981d22ed2076c0ed176900ee123803a883f107c5e04415882a2f0220dc41b1781106620c8bc0883b10745e0443d887a2f0a21dc43b178510e621c8bc2833b097c0ce44af84e612ba0f5c1eb177107960f28bb880e3000c03841e183c22ee20f3c1e7177107a60f48bb888f711ec5e2447588ea2f1223cc47917891a8623b8bc48d3f092c3564327800e0c9a34ec47d17891a6e5448bc08d332a2c5e046978e2e2ee2349c71117711a4638c8bb88cff1c4c5dc467d951a2f02337c9bb177d19b64da8bbe8cd72cac5e34669965e2f1a333c009174d19965938bc68cbf2a0c5e0465d96622f1a32dcb2d178d19665948bc6822b04545db46578cd62eda1e4c3c9177d18c612485ba8aef19945db44518cda2eda225c667176d0cc63348bb68647112c2288bd0856b327c4814047808e15dc5dc40cd866203346d78db11b4e36940838323019a36bc0838da51b4e36c433d8bb71b2236546bf82b51ac603646b24323976a04a45db8d8f1b2a35fc15a827d9ac6189c6b240cd8c620c8c6c88d8f04fa0c8c6c786570c62033415a8d811ace0c842f582bb06320b042fe831119ea2f9c67b46578646363c3188bb51af635fc06682b484fb35e46bf827d056903366b180cd1ac9194e1138651860e0b7a327cfa3021a3e920f1c1e31771191e5068617061d19161ae835f0475190e5e38b6b0f3a1662320c9f7193e27f224dcbc508f611e45cc849a8c7b) (ReplayFast.packedGroup 6 0x3fb223ecdc901ee372a1b0c47d17890aee15d8927176a15d41b0489f913e22a45de48a59f923f1c4528a211769274e15980cc8bc718742f186309187032c18688c2939b032c0d489a0939706ac24b847e938f18842c387c2938b2ed406882ed0086039a4dfc63d1c1126f624b843293772ee4021848702c6078a4dcc1a913390146028802b007526de56a8ad3048926d61df83c117a126c650a86e08f832ed43e088ca935f18842c380f8935b369c0948da483fb07f435849ab912a134a4d4c15101f609024d3c0d313f126965db89a38c3a188412049a180b22672102c20503ee1aaa0fcc20d03f21aaa4cec0430075266e50a89fe9333195c0858576902b2ed433a856d102a318c32649978cee19e45e94815902a2ed24cac5cf09ad264e48289070aea26240f145338bc614ca4c8c8bb155d262e0db830d0a8926265718984930f2ee457086c3094526162448bc083ff24040ff88fe930715d42b8803b03522ee219cc347067113665db85e909b106e60dc875283fb07f435b498185da06ac16b497f978a06ac243847490e70e34439824492f301ec12149778ebe1b44178488f871a223a4b3c4871781255e1c68245113a241a4a9ca510cd52236446890686ef0ddc121494f97721d7c35d82e118b61b2a4a6c48117a121f6182887c928b1d7c122417f8cda21ec355817f0489250e5df8b6d127f17a433648f3a046409428f9009201d169e04988f2881f403c80f42c19d0a1ff4743428f871a169c2074107851e041c160493d808e15c4073492786c2011c15d49239e563cfa490ce310ef638ca181c6bb107a0c0a48dd01b15aa407201ac0eb006a039a48cce31041638ca221c443177d245e2f2824082cb2f0c0b28c3b087524567fe900e92270ccc1a9410f851a1b7408749119c621dcc71948fb9cba39923acc6d10eb2073c3f348f98da21f940e7875891e7058c13148ed82462eda475c30d05ad23a674288011d0d239e0b1841c91cb1f8c0dc87dc83130c740c484d691a7224c36448d186020c4c22048cf847a08fc11d48cd86020b5a465c231046608ea464c929192e24aa463c583125123162b78ae910c9230e17681a105ad23067cb88bf9ef23e0245cce310eda38ca455cbc32016147c3a79013204621ba454cee906823baa283cb690a0e2f0a422c845177d22967e387ab1f91227e77488a31dd5110e2f0866f031e1f8a220c4430881225e355817f0cd922462f082448d5f1abc34f488796da17a416181b90fc5043e08787588fd71fac443488f848a0de444d888d98b624123fac58d176d05063f687f48277369c6d2813b0282090a445c69f0481222645689c0910f1fc45e948859f363eba441cfaf1f7d22062f3824090ff0c3443ec1b705a521ee5df88ad0d5608344974845908a21e61bd866e90ef0e341228875915a24ba422cbbf18da17844224873913a240a438c167048521be37b857309f61bfc199854d06a521b61918242888311045e8486b8fde0912434c307176d219e37c86fd048116a67328e788a2724e406280c70a2216144948bc51602144c34e81ab17722ba42d448659202324448148618b8e18c23ffcbc509321ffa42dc8ef0a2121462c681c6894f2efc5db85e90cde0f542538656909317344cf48478fde17843f1483f976e28ec41f4845977e0dec12288ad0d5520fe5db85e90b1a15da41bc5c30c6120ce26981cd0cf920ae1698c1905b1158e2b180f8904b1b443f687e4902f074c0de87e486cb22840a3c8ff028e241a0c8cbbd06ca0dec2e68190902b15b433a857890272f140d5880b978a121c25848098ae22b8447f48078bca18c2402cbb5143a15c45da85cf107a192a3ffcbc5036e12aa3fdc6dd0bd22dd43ee4597906a1f6a279c4f30b2d1eee5de85cd0f7518be5de8b550c5d1fe63f287e30da217741c647f58daa1f923edc6fb10511e665da8045028203a2089c1a3022505161c687fb0f31050e0a2814317a11f562ee86730ce11f4e57c828c8fa3159c07c47058e0e1c1412047c7834e08ea296c52d0662052c3d745598ab22f0a3e1c56901f10f6e1ee83db04751f0602184c08f7f2ef42e38b550f772ef445083bc8f6f09141c688af125d1ed634c820909a51ec644985ba8c6f294c31b44f189e2196a3d7cab5156e09123d6c3e507ae2f045a28658812f025c5da4637913216ea2c9c3e10c6d13065da82f30981080e1018207048513c62c984f117811eae1e18a1f17791ea662c8bb5008e285450480e70f47024c5de479b94b2296c120479989761fd41c6479194b21e3e45986c8877b2ef450484d684f3284413c883f07791e065da80ef17e203a23becbb502761de604780ea8eef3fec80847719ff640321abcfef1f960d5a3b5cfa71f711da62f88f988e133df47cc46f59efa3e4a379cf511ecd1bc67938f3a8bf73c9c7a045f78bf617da377ce8b1d3d1bb67458ea48dd7153c73a46e99cc239d2373ce611cf50d361a68e4c85130a2471446e59c1a38a2300c2891c4517fe7068e228bfb17e437a8fa88bf317c43798f948be317c43788f7e8be30d543778f6886ab0cdc2ff8f52866f0c642fc8f3c863317c418c833706aa3bc22f8c5f11e510c662fe83190dda3ada2fec5f50dd63a822fac5f30dd23a322f9c54f0dce39da2a7c54f0dca398a2a7c34d0bfa393a297c001116a24bc478888c869b)) (q (ReplayFast.packedGroup 6 0x207611b81ad103a0b4a3bfc77f1c651b9638186e4881b17142f3840c96fb2ed4090839093fb283430589fc8ef31de45da4b7b8cb62dde2918bc482372edc04f811a96df2da432e4b659692196a5b1cb6d0cb52d861f683ef04752d7e3c986588e0b1c144144b5987de2d625aec4cf14892d661f283ed07ae08ec5e08bc7048e2d0c5abc4cf0cd52d4e5e38b490f2a0e525a8c56d12092d3e5a18bc6969b1e6c3354b4b84c2058c5dc4b478c2e2d06429879d0b2d02be0578bbe9663238c50489fe965f2f1c4ae8b6912a52cb65b4839496573efc1ac4b29977e25745b6866e964f1d8c3ab475b8292042c3ad4b258832107c07b84890cfd2c8e0768bfd01c9035e06a80d704752c864508808963f1cfc3a24b1b896e2f0a58cc33514da0a6448c8e1c96132c245df860f17792c565db811b17d608b2589cfab162329a47dd826e961b28243014553976e01742a9437f976a0dfc62b8578928b1d8c4a24b099f460ee47d24b07804600846d38da5027604b45da867b176d220e4418358960b147c13d8bc296073d2c49d8f4c95fb3d2c61f8f4c8ed71dac1ab497392e62efa22dc8dd08b52bee51a858d125121d6515887495ef2edc51a857695eb17844008af18fc631f43f04aef9786111c0ba816494932edc183811a900718442e1878b100506a60d281a9047504fe5248bb48273110409c813f0a812ba6053824295c7098c030826895bf39c430d8adb9cf23a3a512cbb90ae2289256cc4ef012609b2454cbb51af622a256aca35176d2b4e17d8c7108152b46022820703d92b365008c7113ed2b2601688ca932b2d244ca429585260a52562cbb501960e4255fc99911ca129a55dc5e70f420f4a55cc96d12e20902401c9710bce18c2304ce851d0e18244018bd2956b2ed406581030f0117b65e084ef067e17b2191c125024e0c8c1b54ab38c462ab24a6c485129916b674a85ad1ce239e2502ca0912c62814218824095630b6c5fe82d2955b25bc51786409557089c2ad45398a722eda3d1cbb5107a1e8a554c477063e1902553c0d7007527ce4b189f28acb08ec29f803a81f3162c37e856501f12a9616088e90489115622a8bd08abf1bf42af47a3976a284c2b8864c89a323943f184d1007110ae04a842b14121e8a551cfaf20463efc80983591543228c80044f5886227e446e84f4953f024c29d4a9d9786126421d445788ae2ae45e14a9b8c5618a41204a97977a0cfc1d141f983f214421dec093012a0ef254ac4030cd90e9650a8a0907490ea6515866c87472ef41d48bf107452a4e19f82428d7f2f0c3628c7f0d7d025e02a8118812b025404b4a91936e000c1214a8d916e1b222f7c2fb145623842f74a8b9456071a544c157150f0bcc1314a8588060472541caf905fd15ee515857a93572f04120879b13552a0650a8a09074129fe120838f116e236c36448ed855a1f92193c125064d10ae5da85710855229e30b862311da2ed2403c8a709bd017e168805f022919ce3158406841b241c0a3820d0489141e30e8806843f2f1c2838bbf12de196a10dce311c66086c10f82428b1f19cc2c741e583c601cc0f24a7b976e0cc4634845093f7235c50989fa94ef098c03a8266924f04940938bd0915706a40f144e3978e2dac27143c38786235c25948a9820e0cb44d68d8e90db28d431189f68867285423b8a0080db2f0c219843d00da21b2452c34113a61b22300caf3126e23221a6c47d1c3a2ed44938d7b0c020a644df834c86c30d84455486f86c221ba39fc8a50e7d0d5e45488a506ad0dce1b0837284df2294137470388fa1c0a2fbc89f0bed0c6623e889f05760c647a04349913e0d222fac47d057617d4752434f913e0d3a38dc89f0e350c4623e8310856711f41594289857611f414440cd88fa03322f8c2bb113e11f42f88f92866f11f444f82bb066d1bae23e82bb0dd517ce23e82bb0be517e615d889f08fa17e21aac2bb08fa227c1aa8f6694eb0aec23e860094e30aec23e85f51d3d29b623e82bb06990cd623e82bb06690cb623e82bb0659041e23e82bb020d153e23e82bb0a9e39ea388c00b0e211da623e889f05761da237bc3610ded0c2e1b0830a8e030d8438045eb86c217aa2b9c3610ae51d2645487488e8b22a43a24359914a0d621adc8a51f8a0d6a534c8a91fe1228e4548ff28683228c1a08bbc94cb2ed4091804501dd298e0bd86a494bb0c1c3714a579782090c2a0833f083129560f1803703d1141e2838bbe89af2ef41208a471126135a527c1bf038208ea526c47918421a72525cbb905da06ac0f14a4981da2f9407546a9916a234a353c6a919221a9a523c96912d60902522cb6b12a72d0c4a941bb978a12840dd84aa932b28344ca4a438b1a2be44924a419d0a0a8c7434a3f977a024c277839e947b2f1c3ce8b6d0cc928e62f080388d9f0ba43674a37834a0aaa518cb6b0dba1f9233dcda70cf6369234cca510f5e1a62514c1b7060a0b6a512c83d0cfd288680d89b72039287e18380cb05b1286e15d847d066a0a6431e4a19941a18544fc4a1788ea31243504a0f85da06ac16e4a0b9456280a502c8dd13e728244fc45a789de169a4f8cf3f1e463caa3bfce3112321dfc5dc49eb8fbe321c3ee49d391aa2364120470b957211645e1400b88fa1c2c4f58e1d13b6274c00549eb8622002a4edc9191c0d22a65e28feb07ca) (ReplayFast.packedGroup 6 0x1ca44518357113e0aec23e85fd1f710d3606c87290699286e39480d914350d86601836090df300c43746f392e61bca18cc72901b2228c18c45f581b21ca42fa473392e61cca2a8c9730aa10a2606c82888be325cc06c8729114617c2375c0d90e521baa2f9c0d90e5217ca2fcc9730e52036445185f894eb036453a4a7181b21ca45384a6d81b21ca4536433581b20cd2083c0d9020d0a6639482988a9f1ca406c854e8e231ca4388400b8e52002c72c8e6e8ed325cc39480d911461da227dcc0309f51536601854c983f25cc7b54c1d8e52395260cc7291ca1305e4b98f6e98270e344644c119476162449245a191761b121dac5a1076a12ea027c04f007521ae5e186d303a60aba1aac7ed10d50cde394897301b20cdc3798c0506a9303e0da8e70936f115c12e89b6981b3a4472e86e896f32c9c5a1809317791ae635c8b7896bf2f1432284c68ddb1bb4190486d91ae21b2574cbc7168a2d7a031c15b17ad015e031805715d1301e6068c0684d701e41354bf791422fda606cbc712c62d92604c16317ad301e5e389630b32196c2798cb104c6058c5e04c0595fa3cda601d0690c4e41aa4b9cf6112e63d8a2d6ce7f0b590a8e151829f04851ca672382371c91106e20f8c0f0835012e02582428e3f1c7c39481fc98032a848094bff91be238412047c7835e1f1a5eac6ef0bed20ae18380d7105503e630a88e101f121f637a876a8d7f036431e8bb904362c1c58c41fb83f6085435f422f845e323c291887c8d5b2efc01c8ca90d5922a64c486a0865b090455c86c884fb036419688a881b3358c6b2827d01b22eda104ce671cf22f520fbc1f704121afa5fec58d147624c25fdc7911e85239e5e0848711cd19ee0b08264865b0cb4083867b1b212fe65e186dd15f207f25fbcbbd14120c724e3c8dd138d2fd65e084ef090e058c5ee859308390cc649381430661203617a880d16fd0abe1578c9b0d611fee42e87fa91572ee402188aa823b164408e43df9782090c19f83de97e72ed40918be88fa318543e8499586423a3c75143cf85ce0f3a0bdc9951779054e0bd81528643228c19045f7914617da197c8a3065d1c664518718859f228c167433791460cda1aac8a306a92fc65e084ef02c61054622841697df2db43c686649407182c5098a0297db13cc32e4beb860a0b4a5f4cbb5008a1e025f3cbc507ae11e624384788db72f0c5b586db03f92f8e4c4848703fe15c45dc4be1995a27fa25fca35097d2f7e5e38b4912ba19aa5eec16305ce232c045826297b72f1c5ca896f0cc92f665e08161088e107247dc60f1f1d23b674985ad0c3623ea432c2d70a8623b21bcc38d06f215bc4324bd789de098a593c4f3168a098a22bc4570e16090a1f2c3e5178923e62c28b2690fb28a45fe887c8eb31d6463688f88f0738c43c18e32928f3d2c4a38f4c97ab06d47474a918e162a4241fc83f10ba2eda5e7c8e10b16249235bcbc30d6e32bc36344b39412235c2594bcd945e2eea5e5c85d0dba1fa25e4d01f204212dc7fc877086ef07fc4a240db9e963d3406d83769777268c12088dd13fd2ece1568aba8d231b2c62d86909763282414b4baf8db210423aac5850ec61d525d6cb95017602e431585ee8ecb1d843b2837c972300141224a9188ae2a4221fc497087d0f265df837b172217841e4464981962eda1bfc37f0c920be417a82d8937b0ab414646b5937a2f0a343c0bb017e1be435a86d70d0d2ace5ca8ab2852f28ac2134291852e0a445e84bab813e2c523cac7950f2e090229ecf4b0a7a3d325d4c6bb0fda1d7c351486990d220aa5d3c6211705228e75882f51d5d033645180cd1116389a066c0cd1c7d222e7188e33184a3872309c6130fa11a1e3cd888a8d031a04343824483330cfc20a416b82d6066412043ef84520fbc5314ba5985209820f5cbb9008e0bcc0f54ba3886e125c3584855855a21542a243a58bd226621d0cbc714a2269204eca09142a0e9404e83a0934306bc4d04b71977e19b465186ac8a87150c16b4a3390be28cc5b8866697430b9c46582d4973f2dac3c6814110d61f925cecbbf12ea0f2a5cdcb1117333eac7d6860f1f1e1bd25c9c2e90a7e0b5227fc9cf09fd22f645e8bbe97232efc1bd824511621aaa5c6c0950af12e2644a8808970f2edc51d84d8970b09a45fa826a8e2f258c38b4b8392de28bc4fb4b819d0a0a7c74344ed89da14a25bfc2d518020b6a38bcb4313491c4e38b87131d0a3a1c73e8c351ce12de65e08b4509a52c965098bb514d30ba43d44a458c9a060432549a5978e1964646865c92ab25542918bc492ab2e5416a417982b605e23a4cf4b12aa3d323a2cb2517811cfe39f874886b70d6c3a4434986b61d12190c32106910c461888e3e91470334720474991461d221a8c8a3200509be1378fa71f790d3e1a7889f06a23cd2421c34f1e611e461a78f2e84df09bc53443599f820d62306c0d90c1a2eda313cb79177d0be606c8627176d0bd617a8bb905f2210c5da462581b218945db41db83b61e42069ca9b01a60b5c18689a489eb323c27a46998d322f0226fca5f1162137a4e3c6fd138d268606489a08d532354354495392a62f1a4b0ca45178d044e0898bc48f6325d43c8455f92c21ec2283c9710a0d11562b4855e889f406c80e844f08a91a9e3538bbc937303444dc4a4d949a2f1231bc9610c6d)))) (q (q (q (ReplayFast.packedGroup 6 0x2ee417681ab13762e82662c59307c20f8c11982aa9987232c5c94cc185ce232c5bf47f58fea2bda328c0cb0ca104c65db8d9102611086243816309de108265fc79b13490d2e552800316310ca61a58328950b2a143364aa385f220fa01cc66f192e00e2437c86f1f3a2a8a65ec10704fa36446bd8ad5941a2b5265dc2f9019620fa32bc58f0cae1f9a65cc64910c932de3b98752996b214c3c38c6c9193238c23a410992722324084890490a328ec4284a43917628ec521462f924e18ba616c61b0dd9184e2c586128b9b173461641878bc227240c387e2995f0624106831c995306e43f24ca79f560d6232bc37b0cad329616085da9947210c7a14ca19f5a0d6264dc8d7141230965158c2518db1b443f68c9a984b1f9c424c9c910911f9e1c688770b0a232233ecc6d0fcd134e4c484870cfa134c0e6820c826339c472e8e1d1c1235e413e85ff176a04c20abc1a702ad04c61ab86e90261194617c865095ab182c612465195aa27fa2d0c2e70ca10d4e5e18b690b410cce199835298e32f0c36e8c70993b1b4c363465181ae194264dc7e718da209256fcadf187d32666d386811b4928e664b8a3895231ba45ea8a41152104c65ea82c114822a446d38da50bb604c40028b18992b041c2ff4c919e86321e7ac8afe99073e3437a4c81934620fa0a1cda7028636925c3cbb70b1a21745c347719ffe403c812857306160d2c1948c5106e6407c810851f1fee1dc260ccf2318312e6e3848b9a8c5f03bc0748781012a18ba259ca2b096531c65e18b7511761ada62bce5d1cca1b9c6384c3797722ed44d68e091af6036472e82b31c4e09f42ff8abd1cce1b9c6388c3f1e463caa60ecf9d1f5d0876718821d1c6530662fd84d518c9305e80f854c97bb04a407545f79cba17cc5ea8c0f0bed2a467048bb917aa17dc47485e38bc638c238cd01b152240721f7ce3107de38ca0f9c015001a2f720edc1f312ea076a343c0c30f3e1a1a0bcc3dd046205e21a7c719069d0b3e167834e8e371c6438d44fb859e1c6a1a5c4fb06950cce27d83328e67305c3994c0d982e3e1a57fcc171f090c461888c1c819b033460e432f9d520cba55ece3d18311d1660587448b3b16745dc4a33986e2ef23c7c95b0f1d159e2b38bb48aaf262424385570a0522961f2852308f5203657f8a328e2f1c5c5e345ed8046007c2f647d18182030c45245c792ca171a2e5c237101915f646e87d082d303dc0b44209841230320b5c10502d501c60228123040e014c0384097976e048c04b45638afa158a2bccabd2039062e5da85cb0bc215e40c587e280ab015409882d094e33ebc7c68f9a90c3179c43045f794e217da441cc5720351a9e74786ec8cf33e7444145f59f1a3e5a190c5f5064119de30886150481195e2f089c0830f061c353458f92721614498443585321b9a157cbb717862dd436e885d0bd207f432b8bc30cee163c33c86d3086a0aba451c57306e6228a63fc5730a992f965ba85e910ba1b744f541e783d22f940f34c1f9eae307a0d4c1a90ca131ee30d8e8e922713ec4894635871a2bea2eccda70262369209dcda71b4a176409d454d86160dcc27d8635069615341944c0b9782107c605841898f316142d54149913624cc482410b8292042c3a946ef8dde17da2dcd01b203a09ec22f845d0b7131de0d482d498cf0d4480946ef92a21bba1abcd791c12319c14c800506ad251e082824092833d2c7a6894712810aae29f82aa98eb3cfc6324c73976e0f3e18383ce98e330340da8e8e827b04f409c4c6f9d4e0cba22bd01b08ae4072635ce3b183131a64888aa498cf35e45da8e0917720a6406c81a59172176a0a9c1a502a5178e2928e328b8f171c2f14c659eaa307a2ecc25f0d010476201811c8b6317642d84c5b9d1e316a631c5ff0531317e50486e098bb011c47f45e38f16178a52ec0cb14b9316e79f8ea306423caa62bcc3b2039315614c8e6698a7089c2e0495185321ba23a4cf4b1e9a1d244a88bd29227244c1b98c518c6a1532627cf2d1e7d31367cb8c4b9eaa307c7c04c45963200145524c0d9cce3032621c0050bb530367388adf1cf23032620cf97162530fe7518320987b0a647338e789877117422f8242987315b44804c3791422d0c0c449b7a03626dc80e459d8ebe1af434b43b58b3a0ed261acbc30daa2b1c363465381960ba43294c338de21bca618c89315191e263c4878b048130b64e486a69853073c5e046c5837a1b12613c15b0d491c7e38f89448d3f1b5c34f441b88362f0235dcbb90ebe1aec3654a39977e272451c456b97721d8c2b585948edb38743b64c25946a27fa44cc2370f3a0b9c16a476d94ea1db2422c95910891e3e44c878e9807089c51448a3861618d4451476d853226fc06c45c583120e32299c5c50a650fbe3b687730489055e0ab83ee979322643d84b199d0a0a8c74348af97861ebc3628559115e1b54122417582ea06720e7c16308f906e60e781b8809f287426b402b8056013a561c2e305fa0b6a55ecabd15862f4a2b3c6150ace192a495c92b18be24ba44fc89f177d25064a0824492e7256451589fe919b0b8c466489f9176227a451c4fb0a9a244a44fcbbf147617a45ba8b708e532f0c804900f17911bfe37f854c8d7f28344ac85fd8c1628bc4ff447d89e62d0c20b43578e521afa06cc72901b22c6215dc97301b2) (ReplayFast.packedGroup 6 0x1efa0c5cbbf145e062a10dc21b177218f2330c4030cc20452418c83109de024417a883516952aa65db805d061a2aa41684be1978e2da45ed4a1f84661b3a10bc2170b2926ee5dc82f3137527ee5f089fa8ddb0ba41138a1e864335ec5da8bb71b2226b42fb429984fa1c0c7138c6b0bfe0a6462b8e5d0be60c8460786ec90f32efc472887892971fac4a582ca98532b842ee4be78a820d1421e4bab978e2d0c5d54a0388b6280a543c163150d2eae3cd865895b72f1c1c78ada971b282422d86e089672564259429f82c20a7c13040c987aa0d5201dc0c9007500de01b820096e7154439a44a79332129a5b2c9a1047519f60e9867d102d2d8e490878304892d4e6d386891b492c863b1869683232d240c84b01943a2c8257bc9890d392b6e5b485988a0728742b88502953b2f1c5a18cbe95232f1c3ce8b6294f72f0c0be8a9c949711dc2954a2d978e1e4c5b24a05962231347d549bd83462f9a15ec8dd057901de03b8260934f0a84130494792b22122494c51f203d11e60d18478881f2f0c805851f081d242622d820c915f262434e42a185420a74121486fa05615ca435c17304010fc63ef8c8b0fc101261f880488fb3399456d8c3e8f1f0e3c5464759917a19b235fcbb702422eaa0b2cbc302e6111c0b246a994be1aa2321c65b19661962236ce8f065d0a8e3fe8b910545118e3c88c90881310247fc445d84fa1afa21bc5e90fc5052e2f0838c82132f145e3810912ba2efa084cbc7021212645e18b6b054e052c3ce8bb912a62f042438b950c850a9e21b8bc4829704240a58499178907c67ac873282972f0c5e38b6b177204240d08963178a052c231846d0a46066c32e81b116f6297c5308bc1046e1e8426782af17fe28640f88bb5141e28244d3414b82122f1c4b18bc509422f0c5dc81a102962ee408481a1055e07c4153845c82972f0431b896114a20a9c3d0879f099e2264156830d17fe0be45db8a350b12052a379cbd50c3617da36dc5f70dd6186c5ea445d978a2ee45e084870212068417382af02c607c40f183150a8a08cc17c80290b2625fc5988a2b177d0abe5dc8487055d052e22e8929029629ea35fc6e518d50abe5dc82e7055d0a9e5dc8961178e08dc5a18a51134a148c18a42a5854e0a92358c963178d195e4c485dd914223fa29ec8a1121111765db8af70bba1f644574109821225645df43bd94d623fa17fc7dd05fe1f921b0c0cb13010d5e79b84d518650d365e18b6b0dba1384518810f05ff05dc66442af82c607a2104c8e91482178a06dc0db04ba14f20edcbb9090e058c52541cf8b1610420c5c5e90cdd061e1568544821728b45b9885f0ccd04265dc8109178a2efc21b8bc7077a061c5e0848717862dd40858b9708da073c5bd865d0f421e7c52f838f08b628644de8bb482172ee45e08bc7077a08245dc8bc1090e2f1c1de81ab17861b745ba840d03b6238c22d88dd12fe0d9c3cf8b5307c21ac433584f302c6105422e84e31772121c0d582e702c6078c52a8bc311c60d9c206845b0db61e7c1258a090dba2dd45c58b8f13ea27b415780d7198e33042a28865004e260c156886b03160a8c122826102162e320edcbc7081a28245e186dd03b60bfa104cbb50412238c4bf83e107c614fc663420997722f1c1de82ed1782121c0d589bb198a2f045e18b751016106c51588bb186a195a0edc38f0c2a25ca0c3c1ab178e10dc5e186dd16ea06c459786b7172e08dc3d0879f03b6226412082f905ce0c545bf82ad176e17a42c38a2f0aed04265e38bbf17720ef470482b31c3a389c0848d7904fa17fc55e8bbf178a2ed45068497189212d48158f37177206ac82a8e711c120acc0668e6b1cfa23b400587131d3631bc1a78bb5081a2db45068fb7172e235c35f8973030e2d0c5b68a0d140a25cc3c7866b0c2a133a0c3cd9105f218545e083571132121c10481cf187e19ac421838f1e861c8c5e084871e6e183c26a8f590e663c8c7fc8bc11e563cfc6328c0d0e6e2c7c1b08aa116563ebc7ce8f8117e23dda084cbbf177204241de8bc682132efc5dc8109030e0d345e243bd972a1e745b68a3d0cb60f945a18bc1039e121c5e2434d978e2db462484631412102c47088df099e2dec0cdcb431851061e5e3810917722efc5e28b6d189206ac65d88990cb62d0c5e08487039d04261a68bc502122f045dc8b01177e125c62481ab090e2f1c0e78b6d145632ec4bf889911c619ac5d88bb913020ab40d5889916da2f042438bf1198e061c00087e70da21d6455d819b128d0d365cb8bc682132c045df8bb9178e41545e28b6d172e2d0c24b8c49035632ec4c08899055a2cbc335900b14b629641a68a091762228446b8557021203ec4d4879b133e2aec368837a869b296452d8bb9178a2e5c65d81ab11322d0c815847511c628145d889e913462edc6c88e9b1c120acc70e8e2711c632f42ff8abd1ce203347358e7d11da31bc4d6834d041230fc421800b0e260d3c79b8f430e4635ec5dc8cbb13020ab41768fb70c1e228426a8c9b1eb2397461b873319962a441de8f3f1fee29946328f230212303437889b70e6e1bcc58f8f830e9e21ba502ca0d081a25cc30a879a937b2ee426787a1046e281417c816b01fe26f45074ccb977229ac0b18c5d1495332635881fd102e0912321cbc70f3a25845e08b6b0c86196c1f281ce998f)) (q (ReplayFast.packedGroup 6 0x2034574472b8e562efc4b78bc6901b2f1c4b78bbe8fa7240464989048e572f044138cd5177d1b162438b4a8bdf24e41d64589903e18a45e3862b071e2f845df4537978e258c5d5419b8d622f1c291859916f60f942798cb10336028c47344559272231a228c33f02ce0e7a1e9c9d311a50afe11b866483872da45b78c890cc906ce17488cb05b90566156830d0fa5040657c896f14562f143628451175a162447088bb16d202e405d8101038604044b78a2b178a16245da8451175a238445d8b69171e2e2c5cb82bf035606dc5dc858b12621f4c0ac893703650afe06582bf0196262a15fc58b0fa60ab42a241c3974e17bc50080ff1422281c5048931124a2ef40e18937117628ac0d581b717721f4c0ac880d0365070e1e9810b0dba2ed40e18bb51176032c186805d057e04840918a2b12de1d1c49b88bb16d21cac4268bd3031e0e340a2825f15821a8c557853701ee0f945288a5709de2f021e9ca2b117624c4499893712de28045048bbd14222ed40658b690fa6203436e82ad109a1d5c0c7838d128a097c0e88bb9155e14dc1768a0f17e62a341f28a51046e008c27889788387032c5b482e9080208dc3f283d30bc205120d9c84d071a063e2f084ff138104064b78a2b178a11445d68589176a238445d8b69020a04040e182fb052e24c45cb88ef11ea063c45d892508a9063e5e081b3019617844e0818f058e0ba416b41b394a206cc1c6445588aa1b745dc83f710251b165e2896f0b122ed45d68a5d08a116265098615052d114647088bb14562da44b780bd017202ec5db8ba713462eec2c48b9708a22be45db85891176304449888ef11ea0e346118bc511762da42ef81b310260f5c36283f698472ee422a469b99063eb20d9cbc1156e2abc0d9869a8bbf0f945288813178111465db8c8b0bbe06342284bf799a22f02594cb790cb92bae11b87930bad2a5617c881f05b929763768c2114b928e65df85e113922db44ae8a3916512a364fb8acd14020be450a8a1a92f32f04121854112f129b6084847a83772f141af81ba87b70f6c6134317862e01741004a539782121c0af4a1b976a0dac63f82428c63316448345d785e6169a2dfc5bf0bae18c23b6c27d0ed9036650d80d9177126f607180e1135a32645db431b86362f1a4c9c403152a2efa188c3111c6203341598e091c0e308c719422397721d9c111450b977e2f1c5b6850a87032f1c5df896f070112265e0848915d501260248bb8833306645e047c388b61f0a4b4cc2d0531168611385a092bf22344c9495b94da31ea3fbca6d18a11e3e060878e884b121c212423984721fda35dc6bb177121865298a8c8cfb06f433e4707893226f223cc4791789184e38386128ee3257c43045cd8b9a2ef2394c7710e5120064ad8c308cd32fdc5de4659978e19a465586588cc30ab433042a390020a8a354c9690d5126861af89a090e321c47d14b6f96de2f1a675c01f0032086a674c0250042086a41bc97d106d339e02380e68c332be430c8bc28273107409c81e899cb2f142558c1b0d39138e5e384cf09c50d661ac8fab1f5a183c7bc86f498c729445b7475b8eb6091249fcbbf16ea24fa61dc25f0c9d1db63b68c62982b25141784c0b99621992321c643178d20d617a883505b1252e5e084ef17820cf44a542178892085a21ecbc3087a305421c44ed891613b2115c08b0456098a4bcc33f1815066661d8199048510861eb82430a820cfc21048719f4a2c24438413d82ce086a09cca5512f104de09c813d026e1502671c79f055a0c1c1e986d6944b2ee43598a2499c304843bc4c5998b2240a10bc0f708c1081e103821699bf0c1c46782d299bb232c18a4cdb867a106266accd5178d33665e38bdb12de32c454845778aee04a433847b597821b0c5a287b499af2f1c5ca896f19ab2a446588a3c99a71e6c5e34cd1968a19aa323cb950c8d2b965df8a2b16d222ec4b78896930b2b944c24ccf931211d218fc477063e2b32666c1ad08e918d646b863498c738745dc8e070c7a318a665c48f092a249a15fc22d05a22efc201847716da25bc33641cd83a2073415f4cc993a227645e946bb907a1aea662c0bd017202ec5e64a8d912a2a32652c6db194a2f5265fc9c707a2090240acbb51426205265ec23707292ff657c8bfc8be32f1c3c68b6b07290aee2f8876b0576183c7bc4be797862f9c12146b797862be435b4c5198f630fa057cbbf145602ba494ca4104350dce62887290eee24a41b94a959456143242dca9504591b2646b8a2b096a22cc42d86c888d328ac2344cb39f5a2c42076c04701d915ee2bd8bbe879728bc1e549fd92c627f22ddc38f0482101c2dd464792c6191a63fc08f027d29fe4b78a7e96cb19145b2417b977a258c0bd4b33968a1e6c599494b9782058c2aa4729a0123ffc8078729204a31fa1bcc8d706f10b2e4a58949059523b67328e7f11d931c65e18af918e11f0e12089a30f8505d62a08243052a05d24d3c4e5134d31ee13e87031c4e31ac733854f18f60a62212c9890849326e5dc86fb129d044e0898bc299232f141f6811296a324e45a84c2d8be630b22bcc5792035322e51d85df1381079e0f38bb898af0f943354c49810e2a1a61bcbb71b2226b453a4c3597820f5c2a088e6981f12641f447f78fee05125a5cbc507ae126423d49659e460d5a3dfcbbd12ca) (ReplayFast.packedGroup 6 0x236611b8a948a5314a45e3478f96462ed23c5c0bd0f1d14ce4b58532857f0f9415f47078e0e2f12309c8d90c251dc63c587709a2b22ec0bf4b6f8df625145b7486191b625b44304a0b91ae282a286c50d177d344e2f88bc29a2329442f84d0f8bc219ba167c713059d25f6176897c8b7f2ab45df42cf8b7e0b3a686c1070e052f2e738861b159d1e762f48b75179519ce5ca882f0f0e026c1e88673172a1e745b58a9b14be1992349c69317711eae5e183d717f91bce2f986f28d231a445dc43f7976a1eac07541bd87ae06f41fb48f995f223e20dec1bd06a511fe36c8a8285a3121c3e3847e823304645d982d082ff24940bf475595f21d54172824490b70b4423b885a8793038406283c89a172e0440f4a8981262a222abc1eb0aae079a1b9cbc11ff23ff4479857306160dcc1944a81871a223209cc90312020d0454040a3814604e25ccc7091731336e66d8bc08147028c20b4d099072001a683cbb701960c1c35f4c9d9076001a0acc58b01f205645da80cb193934165db80cb012d324e5ca8c928f1f030c262878e9a07165407b8989082d34062f48a2f0cd92b660b0829515b11a6e7bc87090d3524be065898a924b24bc4924cff91ae1f9a522cbb50ae229123b9ce311c6633ac4db8772906720cc6574bd781262f5a60fc2f90c2e0b4a5cbcb95172e300c5e2469f84821acc34f46f198ca307c60286f099fb2f5467dcceb0f06311267cc347149d33de42e86d7058533d65df8cf3976e28bc15445338f4214ca5a8ca1d16a133c657088728d271a4c34b410d821a2efa1d6c38d075a2be42c287b6884f28d42134cef91662efa405c593101516f61c78bc68aeb15d42de455b8126156a676c4cf0cc931f63aa8c7d11f131de17a882f05b114c6199852306510f1e1838497078e14142984a2d978e257451640458246011407844378b0216aa1b3cb6d086d044e0d183e506ce121c5e08a5102252ebe0d084008fab21743ea497d8356150a3eac58d146a1f523a9ce1d0c7a2fb22dfc8ed18dd16ee1738c768adb2f0c5d785ba885b123c24a8bd084d3284c216414d92fa16fa03acbb902ba01d41344117818a15b40a688fd022e1d4a3b6c76d0dd11ae635c8bc0865b22dc1964c3b987621c25e7c8bb15f22f3a1ffc3ff1f450ea65df88bb075130e6042807f15012ff65e18345088a10f2392c96f177d10ce23b8433159a04fa391c7230e4a30147a147059426185c5ca8431085a1c122ffc8bb17f908e65e284a11571051613e85fe808324dc49a823900820512160ca1311ae0b044748c07871a30e44ab4605980e181266ccb51127215b46034bed9c4e31aa54fc60b1af51f6e1538c1084cf024c1338bec8137214c3ed405780ae0dac04d839e8613025454f42fd85fa0c245e84cc99b2212fc6bd422184421d9c5dc4cab844e327617482d89037206440d89f699272a6c17d4c8b945622cc3364c89941a25ca4f5c85d0bd227aa567ce7d1d252b2e5658acf17a532162ec8c4497531b445d44c759e6e135463a42a9976e21741544c8385f225645d8459b90ce166a63fcc31177d31ee7188e330ede1dd45e94c5987ca11d24d7c003154917be3d78aae8b07160c2f741e991ba26ba03ac07500f207a2621c96f178d30c63128c31176a310c628ca13052d310e4b78bc698631894065883e925f045c49748bf8bd228bc1ea44fd945613f23bdc60f117d082e105877b17711cae120845b0e550ebe7d183af1f492dbe361871c87ff33247d243fd87fa0ffc13146b782c6295220fcbc316de1b4c35b841e87e728741f947d194be22d43e84c2d985a2edc0658bb5177e28ac27e8bc6985b2efc5598bc694c72c1c4908c430435024660484ef02c6024452a825a88a70a8c3f241c3871e070a226c15b14c50c8e191844d08a6249a611cbff14562492608c1ad0955301e64989008d3f219c34f4be997c22f0a349cc850d2513b61e084ec82bf057c12d80231435278631289f6863b062418e89e1048905de3f281770fb92eb65e281ab0c311d5e07b8163094515261228945022e1d5a0a6c1d111fa15240a64bab8ad230a25d3cbb90ae2261a1b8c5810ec60dc25b7cac7193901ee2c880591515012e03d804a939317844e489c095732f1432284aa8d8f2f0c5ba88bb0d8d0f2e5df85e916ea0f2a507cbb70b1a28ec42e85e9089514a64b781c285df0bbc294403980722efa40fc64f000621c216bc2ad10a60b5a32cc989054e11ea057cbbf06f622b44ac80ae8b132efc5e38b6d0cb22f0c2c4881f0c4a209c311861712de2f6c66c8bb715220f942798a5312f2008c50d8a15096914de29b8bc691df1e6c57448d3908e0e32463c989096120365b68bc68cb319645e3472b95722182358c38f17c119665df881f17c2297c5308a9a8b831a1c12045898c2e18945da82ed114e2fa229bc79b168a196224fc38d0a2101860d5858917861cac24380611695096e0af8978833713cc54840618b122f0c39583d7090e207c41381ab056e0b345e38617176a14dc40686b1177e2a445b684f31692301c2e0849f00c2096c0cd8ad1048520365e38bbd101a25bc5df480d8b122f0c39583d70a6e121c0af82b70c4a185c3118bb717e6209c38388e3177e2a442798979004628ac54645a78c4e13c229bc617176a18ac3148bc7059a0adc395881f104e14dc3cd8bbd0b4e))) (q (q (ReplayFast.packedGroup 6 0x2efc3e78cb50fce0f64348872d07cd24fe6a28902922f1cdc60e8d8292271c5437a83491942360242dc8bb127d0ee64ed8bec8513041c4ed828882232ef4355889710b6244c48b8bbd011e0ee408840ed811e04840768138922f1644496838d04be090c1d98a9684e328ec48b82709afb1d746bf4d759ffa0d446ba88f30dee35f26c9c6ff06650c2e1858d8d8eba2a8428f90089b172c4c2b98ffd11e536267fe8d749b0f3cdc26a87309b0b22cc4a14d6f8d661ef46b74c759e4631d26c1cb1f165636063a78c011aff1bdc8118d7d86661d462b986fe84df3eac137435186a21d426bbc35120292a8655087509aeb2a8480a47399f3a3ec238acf9b0e711b9e37387148017002c38a47118e221c52389c6e70e2535ce00587129ae31c4438946f7a0aa1bda380d0550e011bfe82a86fe99db2e545e341598dfa0562048c09117810cb6196824095b3007456c4b6f905e2dba364c9750d91298e6768bc68d8b068c3624a17820e298a0d7c1af178920de30888368a0314045e143db801e0f6a2a7c6e50a9d0f0628b83c080a30d7c02848bf942e2f1206cc6e501b111fe23f8bc287bb22fc5df414d8f2e0532114c3dd045102be06e80ae8dcb09f437247599312118221dc759087535be2628a9092272edc091805310b512a62b98ffd0616103c4894165978612a40b2478796ea1e1a635cbf302bd0a261448c6a951f1ebc54782449adb154439b47839e461e0a516cc191f0121de22a88768eb3189c3ac843c91a72f1c5b68a2c82832dd40a088d29ad72efc66b4c759e5631d47c04c079426301a336c5e70cd93386738861b19c113a64c4847a89271204249847a8783121427482ef87820bba2d3cbc317820f7c2d38be69ad30d0420c437993120de2231cf231e6e135423146c18d82205c32f437994120de2490cd7b186d1e0e7958c748ddf39c4377421b92421e0c10d47f38fe61f9269bc8431a6e3032651cda70d2a369209dc13b06692e4679b8ca31721359e74387fd1d09359606280c712812e4626a8c868187030c120421b9722086a2fdcf23183217ec60647878282198407943f18f0e17843f783f09a37249c42d49ed96ea179c68d420d93da27941064d198c5234624fccb95080e27e2547c89d151d358e21a8b109ac31bc47c04d299c4e34a20a0cb750281357e56e85948b4b0d542d242df98620b7a6aec61b08d9356e4b28f829ab33de464345a58b4a09126abcc651819282e30b8a0a83232ef44ae819094172e54505416582ca2f9a57fcca315fd34e67958d3894c7315453186e49aab315421a4d538bb61b6a69ccb471a7135464c48d009a773cac5958b471a75353e5708d00813f2edc04f81210459235650a8a008f6323543d84a0b92de282a3e3cbb904761f1c4dd4abd9782150455e47479c3a322c53a87469a5734ac7fe4aff93e22bfa588c1b5132901f603e8b109a9b28ac1e147ab9786125c3d54be987ca0f5c5f446b197b20f7a0d3cbc50026003c0d386b0832306445de48ef91de2f1a2eecbb501de0fdc02385dc9a972f2c72e88ec9a9331fc2a94b239e562c8a568c2f302c6121c0d18ad08d272ee44a282450ade1a4a53cca7914fa241a6a3c60b155935161a08744835f121c0d78a1699372ee44178c9a9a8726245a54b998bc22bc249fcbbf147624fa1f5ca4507d5282e5098a0a8d373cb42fd417f82fe2efa280cb6b0a0101f65cc869a80ef01f403b48eb819623aa16cc2dd18420b623d8c8950f6135060f88d370e6534fe13e87531c1134f631e8c9512a119ee149867a991738746454d3b9f5e3e6c69ccc8715fe34de6028f3e8d6f2ee417386b69a6b06ac17382de8b4306ac2d04d3385ea20bc16a43f388b60fcc1204051838201422feca130bf91d1e62a89bf0dc90fc63f1874707e12af65e083d7083509f613e8c6b157a222c0a24d1f977e17a468f417f945605fa698cbd504362542676cb6b19d92106420883b17a534be21a899512d234b60da8d169a572c4440f8faa975f0acc68687031c0e363c6bc82f3175d34a663589db020d349e5e1849708791a761bc888f0d3a31f2692c14f08b5348e15687549a4329445e34d1f977e28ec5b84ba7907a2e9a68ec14512a127064508a09120d25c651589711381346e5df897107513466515897113ed33fe5158cfe8d471ff43514d179ce22542680c57114262402498caf9117624c2670ce7908d9013e0278bbc820f041c6358abd11163252645cd0d1c4e2af43a98c639c12325222ecbb91c0e18f422e4c3f8dca3154704863c859f1c44167409181222ee2144cd0d05112bfe7ad8afe981b3d6c60647339eb61cca421cf5918191c8e4218722968f210c7a247918f221c8a591c7911e890cbe748832e92d33a4461f4311862239a2405c3111cd5002e188800a819b03347344789819a39aa373c0cd0015036606c86e68dd3036437446e581b2399a13ec27d0dc91c0e13e8702820f041c372469d93120a9c34e41bd87ca06f20e1c1c3178d1a7e3c4869e8d63202c5e244518d622f1a1e9c45117790c7618e8bbc8187030c1e943db80260f6a4adc95b12d1212e5ca8b46905b1bec425882d105111fe530847e952b34045df47d58c161f52541cc63178d22fe4b68c8a829b18740a6444d917e2efa114c229089913b66708bb4815f03d405742f785ee13b24b5ca831785) (ReplayFast.packedGroup 6 0x148c2a282ad1ef2135479b8f231af21c0c72e80cd0e2619b4476871b0e62154474d8c6f08c638747038145177218f47328d2f0f063e048158b6d035e2be436e8abb02ee12f42c5838f132219f467f41af9ce2148c7db82ba82bf2f0c57c86dd1576073c25e414b8356148c4a58ba1048e0b9c16b8bc1175a057c5b681ab0a46252c5d082e705ae2f040b1848707ae2fc40d788c9068200b40f18a1317162e3c2e8895f0e1e01044bb814b15e1057e5e184b90dba179c20840979ef21c2439c8b2b1ff230045e08f8d02be1c5480d8b1f158e025a1b9cbc10a3e3de472e8b2b02bf13547fc8bc11f1a1c5437a8b1f19662a847fe8d7711e6228c80f87770ed6193c61d8d670bb2057a15dcbc10a3e3e348058ff91782397438a8f97163e1ce43a78b2b1802408c451840f1ffa2c4c0748d671a1509ee46b8bb515a62efa01bcbbf1f1a00da137c4d51e463fe45e08f791e6e39745958c010576406c2dc827b08be2b1c2ec88e9103e17e439b826f0ed60d243ae872885772cac0a284d51e463fe47bc8f370726193c7c68d670e2a1bd4074834906a23fe46598ffd1aee0dcc3b5864f1876359c2ec82ba806f3de423187831f023e5c39c8bc11786147c8058ff9177a39743968b2b0ece3e8c7d28c0100060ecc8118b19006d1d9e7bc84630f063e0439c8bc11786147c8058ff91cba1cb4595864f18023e346b39023006d1d1672e8bd5190a1bca396cc1d165617d41c946bf9f1a1c547cb87391b0519ce0208864841339c473c8995041234ba336c7031a7d194e5e3878d0b4d189e595835b06a2319c37b90230ea214c2311c0f90d3d08465e3897b042117ae5e3896f17dd169e5e3896f16da2dea282cbc716da14122a6cbc716da2f7a282c95d0cb5127e0838cc904f9126e0a28cc91929124e3818cc91a1911be8058bc317823fe428f8d8088b328ec43b443b9ffa408c20787010bd6100637f853087e31b4443240978eba35f437b901b203a0ccc22f80970dfd0f7e11e8bea87b32efc5b6866c8797268c5c143b992b20ada1d2c85d0fe90e4e60090230ae61cdc5898b1f1ffa0d448078c16862f28bc1d24007909e001a15bcb7502e5084e0658400841f0ee413e4207977e25b41e54203909e218c5e94201934619020d1c8bd152905f65df8a2b123e2dc20b9c8bb145627220b2c4d51085057e7918f8d177e3cdc37482bb17aa33ac4b28c3b10f904461d583b117a100de2b98bc30a3e402c38a80e9006d03b68058bc32046409480d901d1236403c22c8d2a81d33de45de8b1319663e8c7d28b090dea0ecc6988964803300642598bbe813f2f1c5ca88d2812f207c6c5401991ae00645df8bc7172a25bc08080ec803335ac5e08bc300320f5c5e24019977e025c5178623178600645dc8d6b17822f1c4b78bc50932068c243849a812f2f0c6b58bc1012e0f5c5e24097978e00646b58bc117862ee45e28ad1176e2e545df896f1456126400c8bb9034635ac5e08487012e2ef41e1809f0c2e126a04fcbc1090e2efc0cd815e812f0be424d405f840621ac1214019977e2f1c4b78b9510da0062019c3e5147900665e38673176e00645e284a11ad62f045df8bc70f262fa44b78bbd1786017c182817d186206dc1e083c7062e027c04b8213006611dc1e28403088210ea04fc6bf17fa2f0c5db805d02ca1504121862709f210f410788bd1a35017e5db801900ba2f145e38793172a20bc5df8b6d185a0c341f8809f0242017c29a8aa908ee100c315882300c220643f184db07b235ba04fcbbf176e006402e8bc716da2f1425081b707e20c346b58bc1185a25bc5de8b9503362f0c3c98be9105e1bec65a885301d22edc186805d013d03a62a080e8813f000c00e8123013d03a607489850b4e11840b98073040103a646b84b5071a2c9449f409f88de352423b84da80a70b2c4464037963e3ff43a7840f0a9900665df8bc712de2e5446b8019020203b200ccbc5036e2f1c5ca882f0e5a0c145df8a2b176e25bc46b89e114162ef41e18d6b17822f0c01b80190042008c12e808f02421de404f8a1b0f1e0adc2c882fb008e350c411867f038a1acc1c68c9319de24b201bc0530e5a2f0c0be8bc5093235ac5e08bbd078206dc5e38793172a20bc1828bbf14562edc4b788d713c2282c1e18be913ee208c088851d056e00dc5e184991782150421e8a7b117a189c27c889709e20f7c240892701d203ac02383930e8904465db8bc50e5a06dc32940ed9a32070a029cbc3178a35ac5e08bbd036e2f1c3c98b95105e2efc5158bb712de235c4f08a0b078627dc411806100a6097404781210ef21e3c15b80471a862db40e284f1071a03b2029c8d7178e2e545df896f145635ac5e08793178a2fa45de83c314162edc4f0872d060a27dc5e1817d093206dc029851d056e00dc5e18499176e2ef45e08541087a29ec45e862709f2225c2788111024e04944a683de80a72f1446b8bc7172a2efc4b78a2b1ad62f043c98be9177a0f0c5db89e10e5a20bc18289f700c2208c25a8bc302fa12641e081b71a86124c02982010ece081c34888f71035124e5e1849911ae2edc5de8541087a29ec45e862709f214142788493124e044201bc8a700a600dc07443df87be097c24f481b8d6614444598c928e5b2f1c5df8a2b12de2e5446b8793178a20bc5b68a9113ee206c4118061108e)) (q (ReplayFast.packedGroup 6 0xd6c5898c670c4e1d7428f86f71fee14c40768750831f28ac3d88a1311ae157411a40eda04612dc07640918412078c6b189bf01b100de5e28bb5006e12fc5db40378122089c46b8bb5060e00dc18a852315a62efa01bc091060e089c46b8bb5142600dc0c782f505b218344fd8a2b177d08d607c85c0831f2ed45dc80f90ae22b8446b8a1309461af4211861107d502460488bbe829739746bc866d1cca39c473c8e1d176a08244ca814505822b84704409196da25bc51580370f62052c0d582e71ce2235c5da8a1319b23de46bc87031cba033433688ed1d3631bc23182cf1b0e15447328e1d1f6e12fc5668c510aba3644815852317162e3c17c861511320b5c12084430d0e1b5c5108e0910ca051402082090a221e0c45688bb1f022a9480580908297235c01b8bb514262ee407c86871712101c1208611052e2efa062c0e3018a2efc5b684c50bc2110c64b84d0812335e45da818f029602420deca6f07790696343827a8333147c58d418f92a202467bc8bd512ca1c2439c8f8d0e2a03a43134037978e024401b87a70f4a2ffc5da8c8f15a62efa0a5c1a50dd1043e5e18b6911762be40de841e806f2f145da80370a46235c5698bbe82172f0c45a82ba806f0e4c0488237006e025e173827e806f35e43818e5d019a19b44768e9b18de3de423182cf1b0e15440488237177a399470e8bb51772381c31e81451a5e1e0c7c08fb7097e235c5db8d9120562efc515803703320c1c04b8545106a207457c88bb0296144417289330bb617cc07c879f080e133c3d08c8d0ae2235c50984dd046e2ef45e084ef1ef228ac5c388b30a2224cc49c8aa517aa2594384873905760f5c28f810b021e2e2c5c78b1d15f205fc3e8852f089210643ab85cb107620d40d6818f1a45042e45988d71456144449a80f90ae22ef45e084ef07ae147c0878af9071e05fc3e8852f02161974224823504de106215dcbc3071e0dca137c8410ead043e7fc8f792016043a01bc0911af22ed47388b87006e2c741fc8e1d1c0e05145dc863d1cba25447bc866d1cca3a6c69787831f021c0c06688ed18de118c1678d870aa20aec17881af1b221d144b2826e87f32f0c36e896a86e72f0c57c850084df3de43818e5d019a19b44768e9b18de118c7328e1d1c0e05145dc863d1a5e1e0c7c087090e720b3c6c3855106e606bc15d4037977239743368e651ef21c0c0668e9b059e23b46378d870aa218f470e8e07028a39c401b82f11b222edc36e8af912a234bc3c18f8108c606bc3a289650e121ce41b9900904de1b1a048cbc7176a024430688d7142627ec5158bbe83c72c441044029978213bc5dc848702c6252c0d582e703e61adc0f180290b262fd446584170c3e2b8c5494393976a284c46b860d13f628ac5df430b9ff22f047fe8d7711e615cc37f830b0a610bc636e8af90b1a217425e427b879a090210bcaf90dba10420bfcb6d15f222ec36e838f155d02465e38bc5176a02440bf827b042e13f45df427b978a2ef40bf894b178202445da81cf09fa2efa10bc4f7184231ca0e7c4ef044e07cc2dd417f978a2ed40bf852311ae2b4c5df417f812205fc0ccc199177d071e3ea86348333089c5e18af9176a2ee42b888bb10a22edc183883511ae284c07c8a2b151614442ae856d082223c42a3417f976a06640bf41af8b0a28ac0e3419989fa2efa0bfcbc5176a05fc29188d715a62efa0bfcf791c3a35e470381451cba19b47328bb90c7a10d404881b51d3626541138bc50e060334476846d09aa3cdc79187130e361cc42a88bbd176a025c0bf82ad0a8a20d40a58bbe82ff2efc57c8b69117621445db83070a8a06b417288d7188605fa0a5c1ad15f22f041eb8bb90ae22da446b8a1301f228ac545855d0e861c9c28c838f0d96261410b8990812f3de43c18f8108c62ef480582271782147c5dc85711ff2025c0d68545060e2e1c5df409782960ab4426885f106a40ac5df8097038a2b9c56e83ff1f6e245a0a5cbb912ee025c5df410f9f1a244a04bc22717820f5c5dc84ef1ff22e1c183883502961cdc60e8349205611bc6538f8d1f2d02465e28bbd176a025c0878b950121043e5da809710962ee2048c2e71782058c24385890356184c2778b4114aa0244166807515c6066461a88d714260fe44fc40919782058c1738487035616245a08a55055e214c5d6809117861b745b58a3102ee043c407815f05fe0f944648704821f1b744298829021e0bc415188310a49057e2c28cb681232f040b181ab05ce121c0f1894b07ae0244564897e82972ee4327881f0ad626145ec40379cba34bc01b4097978a2ef45da827b012e052c5df4097977e3de472e8d790cda399474d8bb90c7a387470381451a5e1e0c7c08e7112a22f1413d85230e0603344768c6f08c6135479b8f230e261c6c3988551176a2e1c815815f035a025c0d68bb5170e3de472e8d790cda39945dc863d1c3a381c0a28d2f0f063e0473889510a461c0c06688ed18de118c26a8f371e461c4c38d87310aa206bc36e87fb11f236443a289650e121ce47db8372835f3de472e8d790cda39945dc863d1c3a381c0a28d2f0f063e0473885230e0603344768c6f08c6135479b8f230e261c6c39885511f6e0aea04bcbc320122be436e87fb11f21b1c6c8874512ca3edc04b415f97722f1413d85230a8a0ab40af8bc504f6) (q (ReplayFast.packedGroup 6 0x256509896f0c2e13d45f44055978a2ed406180ed176e0c1c02a808b8df606b42a24055976a00dc5e280c301da15c45e18a13176e0c1c11388351a6a2efc4b78b69178213bc0978037178a2edc1838095149e028408b8037176e0c1c5e28095149e028458a8bb5018603b42b88227106a34d45e18bc109de022c02a8bc5012a293c5df896b176a2f1406180ed177e09245e18b690db21c8422d857d065a07dc5728944825f151460f84b109ea29144c4818703f61652045c08b044e2f0427786910b2a073c07b88af067e08ac132849d09220a54175812f052102565e080c3067a2ed401b8bc501da089c5db83071a6a20d45df896f17862da427783931782030c19e8001176a00dc5e280ed176e0c1c11388351a6a2f0c5df8b6909de06b45098571039e01541de86d90e4215f41208611148a192c4a2814f01290ef64b58bbe8727151460f86fb142615c427a8a45039e061c0fdc0550e3d025645881fb0d5901565da857114262efc4b78b69176e29841ba8a450c9a192c4a28095000a19ec02a847707aa34944ff43758c2a0dd20e7cd030d2103b65e084ef1772073c01481f3129603b430b8b950b7e2eda08dcbc110262ee202ac11b00aa090a0becd3702e71c546c186bf0ef62212061c0c3178d045e1b7836d0229030e5da84bf176a2ef408b8bbf081a05f410c8bc1006e030c5e283d716da204c703902b0ae228344b1851f092e3fe425a8c8311ae03e426e812d07ea2e2c1208a4d049605cc322417d822e2f0401b80c3178a0f5c5df88131c0e40ac5db851f092e3fe44c48add15ce22bc258835d035a06fc52780d702e7238c5b68bb50ae236445db8bbd141a258c7db8037096a28ac07c814906da0dbc5c7817d1af21c0c72e80cd0cda23b45da884b1d3631bc7bb8f231cca18f470e81451a5e34e47958bbd081a183c16787910aa20ab418381731ce2402c197839282fb045420180a1007205f41ee8a39064a31f4267884d09b50e4e5168916825b15c450e88d7145603e448083f3121a152c4e4837882372edc096811a8187045c5e180c3177a2efc4ae8bb501f22ec41bac611071d030e5de8bbf12ba045c5da8bb10c2225745e1847f01f222ec06142e5916e140210cc5710dfa0b920fec5211abe2f4a08bcbbf022e2e1c5da4117978a2f045dc8487177a00dc5da811707ae07f40d582e713962dfc1af835d119507f64b183d7090e2e5430b8b0d1395045e5e186dd16d62ee45e08037034e2f142438bbd176a204c2ef81ab05ce0dcc1f080d711320b5c2cc8b95141a25541ca8b8b198208cc59b835f00d207745d1810903fa0bfc40b834107f6045c10c848915ae0dd45764373834e204c1f085a086af1e7c67b427b9c3a09ea104ce5d0cda399470e8bb91c12051410440ed844e03b2197ce5d1af205144a88373176900de01b8bc6835339746bc866d1cca39e438180cd11da2ed4236832f07261db2076c2e7035100de01b8bb50c8e03b215bc46d1a5a0cba13fc39917e109ee5dc8e070c7a34720c3c617172a165a095c12b088103b60768bc48297161436e88f9026206b40c3413195f21b7425e40ed806e2ed44b183eb04f606ac17383bd205600dc5da89631f6e148c15b8d790e063974066866d1d360b3c4768c6f1b0e09fc7bb855116fe08dc11389611786402c46b8b0115aa3c8c231814b02620d5c3c18f810e121ce45df860f0e6e03b21f5cbb711ae2b5213dcbb9176a00dc13d82b6877b2ed45df88d715a508a60df8228856f2f1415b8bc315f200dc5da86dd177e2f0c080840d08210e4e6518c84856f35e43818e5d019a19b474d82cf11da31bc6c3827f1eee15447c68037177e183c39a8a2b077a0b9c0d58bc10a3e258c7fc8bb508c6235c442902b06923edc5668c831656148c2a1846f056e0e4a185cb2b1ff21cdc589834906150ef68158bc10a3e0faa15bc0f912c628ac20682b707790fae13f8f771cba35e43368e65177218f474d8e1d1c0e051469787831f02235c38180cd11da31bc5c88bb501f200dc5068ff9059e361c2a88bbf1f1a28e43078a2b081a1c547cb8885194e0d2455083bd201630048118ff917823edc2058b130a4612a21dec8d70dba0e3c2af83ad10ce090426786ae84ff09fc5e243939af21c0c72e80cd0cda23b46378f371e462fec7328e1d1c1205145dc82090f0605941678d8709aa07c401b889f072604c46ad43939ff22f045df8f8d0c1e1cd44428f97163e2cac5898d74839f2f045dc80291296073a1b9cca501ba1d12172c6f907e505ce5b689630d5205cc433875484ff2ed413f84bf176d0b065e08ff90a3e10ea13fcbbf04fe2f0c5b48af9006e25745da8a2b0af62f3c4c6856d0c222ec213fcbbf006e2ed450e84c9006e2efc6bc8e9b176a25747db8bb1097e184430a902b1b223e345df860f09aa1c0c72e80cd0cda0b3c4768c6f1b0e3cdc7918bfb03e21cd44ae8e651c3a2db451c80af07de09fc5df8b6d12ba1aa42bd838f099e263c335427fa01609fc5a187b10f362d5a13fc4d517823fe415d851f1b0634bc13f888485772f041eb84ef028a29d47038b070bb2121c358427f8f06210a13dc8a115c2140a01bcbc7006e2ed45058bbe84df2d9c36642359ffe35da03ac1ab05ce13bc2438075046900de01b8bc6846b06ac17381630d6e2b8c21041e38bb2328c61d40ed9656) (ReplayFast.packedGroup 6 0x12d209ec13d176a2f1c5df896f18a104f65e38bbf16da1e34168830b176a200c4b78615178a0cbc5dc813d0dba0dd406183d10be21a7c5bb8a7f09be0d044a281cf07ae25aa0e7c4f3177215c441e81f70f1a073c0d68c1f09620ab44c4822b146104f674d8f231ce235e4381861b0dce13ec197845d0f122f2c6378791176a07dc7fc8bb9178e381c5df861520562f143068b6d0f1a0b4418580b51b220aec5e1900b0a3e0f5c7db837316ee27d443f8e1d028a285c56f8f2b168e35040f78f791a723e3409e41ef977215c441e8803178e1e34509854d043205244c48945096206b44a78691111e06540f78b5086e72ed45e38a1309690cbe5df8bb510062f145e3896f06160cbc36e837501862ddc40983d712d50cbe5df8bb5178a0c2c24381ab178e284c5e183d709622ddc25a41e39af238740f140c3978e00fc0e140b5978e2db43c68bb51006284c30588150bd202d45dc883d0ae209e43d18a4519ee2bc44e384a501861fc456e8b8f132d0aee5df8bc7176a2edc305896f18a102d65178bc7178a02d43c6881307ae2f0c3fd429196ee204c0d38bc507c220aa0bdcbb514262ee441e857101561e345de817b0b9e2d2444d88930ace135c433869f032a253c2bf85a483c70aec14841738dca39e209ec7151af22ed40b98d83183222145ea8fa31f4a2c240f1813d0dd50c2e5e38bbf176a2f040fb8b450ca62f140d58b8705ce2dfa17fc247178a06ac24b84ab198a0d746608bb685d71834305886885cb2f1c5a28d10815b02b412042e19b221db2168c5e10fde2bc210ccbb90ae20fcc10c8a24852335e43368bb50e8e31546d38da5160e1a3c2f14265896e2f02115c7bd094508a60d48b2a842f12442408a4c83f72ee42b8883d1006304445782e1144a15ac22d81ff06aa2e6412241f7974e2ee2055cbb50b8602aa0ccc1991fed073655289490c1106a62fa873883173e3438a417d9c121b9472e809081af035c5df415f9cba381c73886e9177233f42fb408b90ce2ecc045414f977e27b42714135977e28ec4ba8d848267284c46b84b514562ddc4fd860d131504b63628bc48237216c5df40ed960e0362014cbb5005212fc5e34029978e2ed45098029096a2efa014c029178a06dc5db830d176a2ddc5ca8cad0a8a18346288bbe80bf0084012805e81af25bc5b6818a81ab3974703827d1cca2ee406c8335132a290472e8d2f132a23a410d40c3945e25bc5014095978a12840db811a80eb19d43b1843680532f1c0148bc4807f02ec05c86150c0d00a65df8bb50052284c29184b480532f1c01484bf176900a601b8bc1178a030c5db8029007e2ed45e38f8d1cba35e438180cd0cda23b470e8d910576399403a863d086a0adc389834f012a1c8c7918f2b168e35045df83c707ae13bc7db80d520161eac0af80d71b4e369458385d9026a04cc3588243129a13e457740d78c7a2ed442580ec81ab00dc5e08bc5176e00a401f8229060e03541ae864501ae028408b40d5976a00dc5e280c3176e00a403a8bc1007e2f1c1148a13044e03540d6837307ae125c457814f14990356392830707ae125c55c8c1f098e003400a80d50c062e5466f403f806e2f14061802900ea2f1c6c88bb71ce206a46bc87031cba033433688ed0e260d3c732863d1c3a030c5e2802905762ed44258e9b1a5e1c8c09681ab1c0e0cbc7968b471a822efc7c6803f20163edc0af407597820f5c24b84ef177201d40f9894b05a208c4322415f9782147c7fc902b183205f2096c03f201636445db8e71035235e43818e5d019a19b44768713069e399431e8e1d01862f1401482bb176a212c74d8d2f0e462f0401b8f231e562d1c6a083d70a3e3fe481588130962381c7db8989065e30642fd8bbf0d7e20344b78f811ef21034096403f9b222edc73881a91af21c0c72e80cd0cda23b4389834f1cca18f470e80c3178a00a415d8bb510963a6c697872317820f5c01b8b6b0dba204c7918e071e560cbc5a38d41183217ec01f81ad037e2efc4b7815f06ba191406b824901f215ec1d488f906de0db40bf842f0cc225da0afc03717822f140618bb70052364473881a91af21c0c72e80cd0cda23b4389834f1cca18f470e82bb176a212c74d8d2f0e463c8c7958b471a820f5c4098e07065e30642fd803f035a284c24b8a4d115e053e5df86dd13da235c07c8ae515f22f8c680817f039a152201fcbc107ae204c81586dd176a212c2b88a1309de131c2588fb711c60d7c1ae8989090a2f8c46588ff16fe0d0417a8757083210a41ed8b5f01ae09247c68545055a234401f83af128a22140e7830b04322302014c029178d046e322847280ab21745e186dd097a160417f402980522ed40878bbe805301545e186dd16d62f0406184ef178a00dc5dc802903e606ac17385df11320abc16b811b07c619140ee815f05fd04be5e186150c220dd41728240821f2f0c4f680f9042d03b674d82271c3a35e42fb8e0718a609d418a40958c7a34bc4258e9a80ab2ed425f8bb5177e25bc02a860d18a101565db8307178a2f0402a83e1176a030c5df80950a8a293c11384ef04922f0c0768c4707ca022c69a883512de043c5e18bbf0ebe11fc4b58a2b15ca274c1c687211261043e34880f708fe28ac07c8ae513a6043c3e88240821f2f0c57c896b16d22f0420a810f071a168c3aa87431261)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ba024c04d00910bfe81586f683e307c438a42eb8e661c52171c5510e290b4e0f88734858b1ccc39a42c18e661cda15dcc550b590ae63788c0c85231bc47c1428998ca3e0a138cce7176907f62798a7d1ad102ae40980aa83ef07f45dc409183ee02420bec17d1771017e00e805e84a709c45df422b804a2b6210cc3a5176d084618b8bb683f727b45df41f7821e30fa0f7c2cf1b0d078e7188e33043a167a0ebcbc7166a2d6c32e41cf8f1a1fb418141c785c22f520c6cbc70f1a33420c5cbc716921e34282417b91be2f220b2cbc716da1e34056410f851219b2014c029177e2f1c27e8bb481872f1c5ca821081572f1424381ab08f60a9c67f405b9172071a014cbb5178e00a45bb8bbf0063284c25a40298062089c0148bb500b62ee40c58bc7018620145a480aa80b7062c0188bbf00b600a40878bb481872efc5e3818b178a2f0c061805b005200c45df818b176a043a061cbb500522ee4402860d03ee00c411b8b6d05a2016c206817b01f2030a087cbc5035608dc5e38b6d05a22d24641810f17822eb467f8c6d055a1512087c237178e2db4168810f02c9062e5e3805b005200c411b8bb51426235c0c58bbf096a28ac45d8101171e2e2c2ae838f076e144425d8227028321340a0418b8062089c5da8bbf00b62f1c4b78c510c2a183446b8a13145615748158bc5178612fc6c88bb71f6e3de45de8e9b09aa3cdc0148031046e3c8c6bc87031ce2186c5b686e705a213ec398855102e22f040618bb91c121b1413e81e30f12352c670846303160632061cbc107ae235c0e78c6d175211240eb80c310ce1cf439d846883af2f040d5848705ae075c23041cf9456235c3f3838d175a340406181ad0cb105c60b88bc6831b2f1c56f8b6d0f063e040d48b2b06b611bc0b8cb450f360e52087c237021d05961ca8cff02660f9432c413391ae301a097cb6d11762be452886dd035e17ba087cc6d04a60b5a05ac49707d102ae5e383750be1028629180aa80b7016c5e240678c2a158a02dc05b044e00c202dcbbf00b62ddc1b9405b805202845da8bc717722efc4b7816507a2016c1538497025e314202dcbb5178e02845dc8bbf021e00c411b8029177e2f1c5b680a1176a05c416282b900ce04cc05a8a1307ae07ec322805b022d05c6099803108e60d7c1ae88ca82cb00a40508bb5178e00c411b8bbf16da04cc5098bc3092e0f5c0fd835f06ba232a050c029177e04cc0b28bc7176a200c0508b7701561b742ef896a82cb04cc5df8bc7176a284c5e180ab16ee12d209ec4f312f104ce5da802917822efc09e813282a72f1c5288b2c826700c411b8029178e25bc5da81f7168a284c17288030ca62db45e1839507ca0bfc3cd403785822f0a014cbbf176a00a45058bc680532ed45e38bc5006e00c45e3823700522f140a48233185608c45da864502ca054a01bc133006d02b65e380ad0cc905965e2896f14262db446b818f0f6231c425a8c511772125c5c58b8f0c1a19dc67281ab0dae2d844328059154e260c020860482a700c411b8bc7044e2db44b78bb5176e182c42e8a2f0bd22afa099c133178e12fc5db4149978e25bc5b68b771816169a09ecbc7168a1e4c5ca8a1312de00fc477852b0cb626cc41b4031976a00c45e38a0b177d04ae0c686d70eb500c60188bbe822b2b8444a85b4815b32c432d4031978e2ed40568bb9006200a40c740ad977e2ed45e3896f178a06ac17380ad12aa183462840ad978e2efc5da8a13096902ae1eb881280632ed45e38bbf12de31445da8a13015a2ee441e8571015600c446b84dd178e09e45df8a2b027a25bc3058615176e0c1c08a8b77183e06b406185c906fe1a34345818d02e211ac3374115976a284c46b8bc708162efa061cbb9107a253c51588d7071a33fc2888c6111660f9c12086b30afd02b65e38bbf12de2ed4628813d11ae2f1c5df8bb514260bac5bb840a806300c45da8bc7177e25bc62840a1978e25bc0614031827a2f1c5df896f176a284c306860b0c2a18445db830700622ee441e8571022a2ddc4fa89ef05a606b44a780a116d20dd41e8832d048208145ce88b70806225c58a8945048a1a4434a837f0f9604aa050c031176a182c5db860d178a04545bb813d060e0b4c0d681bf13de27d45df86150c220c2c5e183d7178e2f1424b8bb5176e284c5b680ad115e19140508116815b2ee441e894f0ae215ac056412b8f6619aa08acbbf176a2f1c50984b4815b23fc51280ac806304f45da860b176e0c1c30886150c1a2f1c5df896f06160bac14881c31786054c5e2848705b2145c28e83d7092e235c171831f149a19140508a49022a00c41b48d270256150209ecbc7177e25bc5da8c51178e2efc5b6878d176a04f41688a2b11ae200c4b78a13061618545e281ef177220f42b8814906ea2be40d786230a5e12920a4cbc7176a284c09e8bbf06160aec0e78bc503de12d45bb8fb71e463cdc74d8d790e0619b43c48bcb18de2fec3058d911772381c70e8145142e2b7c3c1816503ee3fe431e8571107a40ac26a8e710c361b9c27d873103e22db43c682d111ae2f0c805851f07ae1afc10c8f811f0606b47bc8965129e05246a942199456235c5098c1f055a31b41c687e70cb224020f7cb6d0f1a0b4450981ab096a2ddc60f8bad055a31b467f41cf978e25bc6288a13178e18345e2887f16ee) (ReplayFast.packedGroup 6 0x235c5b6878d05a20dfc0fd88bb075a05fc2888ac1028212ea11fc6dd177e07ec0a7896a847b213464e423982462c5201ec61b1ce22f946c88215132a2ee41e8863d1c0e2db43c682d11e4638741b986db1af6284c2b886bb1006116c57c8c7d007a053c311407189aa3c8c70e8e71001613ec79b873109263de47db8bb91c0e18f43a9849b0f12352c61e8c6f132a01c210acc8b1c3a2ee4703863d192a30f20ddc85d0f1a2efc3e28366832f2be436e8b6b0f1a28ac08088bb05a226443c3858f048a201c10a869f0bce2222089c88501a72cac02ecbc5163e0c0a00cc2e9178e1e3402e8bbd16922f140db801912c62824069805d177a2f1c3c68b490226169c5df40d397862dac2f88b7b14be298449780d3084e2eda089c05d177a28245e3878d178a00644978bb70b8e06ec450811315c20af45df8b6d02e1044e02e8bbd037622845e28019125e2edc2e3849914122f1c4b181b7177204b408981af0ca22f1c5e281b7093201745de88a1177200644978bb70b8e04b4089853b0f9a2d244b186690f760ba46018a090f1a215450f86cf032e2d8412a83e5084a22aa0ddcbc5003224bc5db82e9180601745de8a09178e258c3c68b49036e2f045a5812d11ae2ee43288855177e1734443837882272f14471845b1152044c35c4197977a22845a48bc508f613a42698caf162e1b020adc3e507ae344a0a7c101071d01765df805d176e2f1c00c814f178a06dc18282e90dc62e5c17c8aac829f01745e3878d02b62f0c5db8bbf12de2db451785e9029e052411c813d11c6296452d89a313fe2afc1568bc5036e00645588093046209642a28c390a7d053e02e8bb7177e2f1c5b6878d051e01745e38bb7177e2db42f4878d178a235c1ee814f0a46169c2f583cb032e08f20a7cbc102b62f0c5e283d70ffe06ec1ae814e847b1f143f04239978e1e344b7813d02920f943ff422f97822b8434389c7135505965e3896f02c9070e34d82b8835f258c62f418d847a08fc322415b80ba2edc5df85e9178e25bc5b583a8829f2f1c3c68bc5036e0064174809309de232c16d8b93055a0f8c0ad8c2704da1b7c3f9411789aa3de462680e880e3118c214405d978a006402e80711772230c2918095177d023e33b82690c0d01c602e80cb178e2efc4b7808f00e20dfc08b807100ba2f1c5728bbf178a06dc00c852311d6230c17a8a2b15f22a2c0d788d70f6e1d044a7411783861e5c3218bc716722cfc4b78993117628ac545885111ae16443a6872f04a214441dd8129076a342425d4071811e2f1c5df896f00ba2da40388095978e25bc51581010a1a19040aa81c280e30c345e281b70032148c038823f156101c60658bc5036e2f1c00c8523045e0f7c038809507ca2fda047cbc7177e25bc02e8b6907a21b7408b8bbf00ba2f1c047852914be043a08bcaf9145622ec0fd8bff1846249443d874d173d043e5e3896f0202053a047c05d05ca2f045e284a117ca2f1c065830d036e148c239896f14561434201811680bf25142b785aa80bb2f145e380191786043c02e8bb911861e342918bbf12de1eb402f81491781017e176805e80bb2f1c5df896f17862f1402e83e507ae04f45e0405d977e023c02e413d978e2db40c6408f978e2f14065830d036e00643c681490a8901765e2801914ba0172038c0cb061a2f140db8ab107be08fc11c405d978a2f041e08bc7177e25bc087805d1786032c18681b700322db43c682e911d60b64291851d0b4e13c402f8255046208cc3e487cf0f8a19145788c0f080617a42518535008e0c8c66d856480bf2f142918bc712de017424c80cb061a06dc02f847911c601c409e8023011e04845468433145e154a038c0cb024601c45f983631a8e154a217cbc517f62bfc49184d50821108e69c8423132904f60a485a714a604f2214c92317f6104220acc5b0821043e5e2801914ba043a064cb6d0fae03220b9c44708922ea440f410f89aa235c7918bbf14562f1c4b78f3720162f0c20a8f7901960c344d68bc5036e006474d8e7116da186c3c6828f1b220ba468688eb05b21b9c291814909f63edc46a8acd17823fe43988d7b0a3e043c3c48d4b18de118c5fd8411124626540b98e0712961f02147c8d713d621743a586d1051e2bea211c49f0b51107e4d18426882b2f145df84150a46062a20acbc501960c340db80190a89104615b8b1f189608a4181440f85ce06ac5bf430398022a84181440b87ae4022203cb2b1896101a200cbc70c6e2d721fac2e31f2e221458f8b13194e09966c4826486070134181840084cb0fec1fa90090a3e0992203cf9716260d6c1fd43f586a20fd21fdcc670eba0bfc19986ff03330134185819912290fe659583eb0dfd0fd617f804d1b250fce4ca8cfb075d0fae600804c833306647fc43e9841e35ca1edc3111ae50ef64058d72841f083c40543b7862e202a1d7cd551622345c4b443a59f1a0d62196c8850352183c1964359851206a47cb8358873b13345574393932a34ea1bfca2b179d0dd61ce8f7886e71a6c6b042c1858223ec175436998f6278c1f743558a3e402448a432f89aa355a196cf7918950c7e1aa82450da21fa215bcf8d05d503566aa82b68123397404880d48633256c3798f2d0631042e05e80c10215083e381820f0cd90c5e6458d0d1a510c2e812886e8607408c380404da046)) (q (ReplayFast.packedGroup 6 0x1e3401e8bbf16da0b4201ecf230032387430d8e7100162f1c5ca8e9b09f600e4343878d168a2e3c5c58cad178a2b8431e8fb7128206245df8b6d007a06347fb82e5027a402c52c80670ade1a1c3c68b450d8608bc517885d0bd203242c085070c3a0d9c04982110aee1ee40658987027e235c4cd40679b22322c1db8d4b18de1e440c88f79031e00e45708bb7027a0f941728bc30ec615bc5e286c316ee125c03385e715e2065c4718ce518221a5a0cbc2cb120624045338a070fd62bcc139406781961d8c2b78bc515c21b0c5bb845b0482219c033856305d21c7434b89e9107206ac1b08901059212c418982770916120c0ef862e831f3cdc231818f11ae0e245fd8d7b14ce30dc80e8c3d08290646504836513ea1dc422d418d8ec615bc5b6878d168a2e3c5c58cad15c21b0c5bb8c5701561a5c37e813d02e229bc2f38af105960ad447e403d807209145e38ae1177e00f46568b6d089900f65db80cb11ae00f44394189977a1efc3348a09114224220adc8d7071a0eb44f2890082832b8436185b3130e1a5c0d68d3280972d5450488a1128d00f6534895680732ddc01e804b177e056c01e8bbf16ee00e40258bc50282326c0c48b77007a012c01c8bbf178a050400c8c9b029e256450488d70ca22ddc0d682e90a85062652e8bb682b72ee40a08bc4829f21744bb4039807a2efc025814f00722f120a7cbb9178a05062598c8312f900e601e8bbf096600f45df8959009628245e38b8b171e235c4b980390096053c01e8a09177e25645e38b4911ae05044c680d6829f29745db4039832215bc26e814f0b0a1d8c2b789390b561a0c342865508d60c9401c414f94ba2eda0a0c849150104de114805c814328ac46b8a09077222ec57c858f111d012e0258bc480a719b40b98c8a8097148c01e8a091782014c17681ab090e2f1c6568b8b171e2d243c680a111ae186432882d7026e2f0c1eb847b029e148c02981ab1782121c01e8bc7195a2e2c5c78137178622fc1eb8b4905da282446b865112aa19441768bc102c608cc118825904ae105c20e834100fe1114224888d04762ea4021838d03da09740c4804b0281053e0848341184a2efa0a0c27f01e104de5a481410143056c409405b9c3a19b46458bed1af6016c6c84053978e381c15980191c3a2ee431e8bed0f12352c5ca8e9b18de1e345c78b8b195a186c738803d1ff22f047918fb701422f0c805851f177e3e343078b6d05a2014c5db8d91135a08544ca8b23026e248c79b8e070566006470e8bb90c7a2fb43c48d4b18de3c8c30d8e71042a26545918bbf16da1e34168860f1f1a002c38d879114123edc57e88d712e602bc169894500ba2cac4428d570d361b6c6bd81cf0ae218cc1c68c79111d04de30d8e7100160acc5f687891a961c6c6378791058a017459588851aae0ae44a081370db5014e2e38b6d0f1a28241ab8a2f0bd2116c5dd805315e104de0e78d7a80a7224c02940a181422efa079c7ed05d22192050c03d169217c45b5878d11ae053c51588bb15f2179c4b8858f01e60dea01ecbc5007a2e545e3403d807a068c5e38019007a02842918cad026e2efc5e1900b04722f0428f84d51e6e3c8c74d8e1d097e35ec1f484fb0e62083c3368f791ff23edc31e818d035a06ac7038145057631bc2178b6d089a21744bb8c9914ba065a11ccbb9035606320d1ca5d176d065e6c787f6831b0ba452e8aa30a8504de2c68a8b177d02865df80a1178d03262fe84ad08b5028611c8b950a4600f465681a3195a2e5401e8bbd17820f04291801901420f5c5dc83d1032e06340d681c101922edc06583c7047a0a041428283119e2c541a38137087d08f600c8bb901922edc06583d1032e31dc4a78206834708f45e08b6d07ae068c24b81a7177221742f48a2f152a22f421e84491752297425382f9195508f652e8bb6847308fc5e141a3860e0a2c1438bb703461ad20d3c2ed0356204c0d3854307c214fa103c6dd16da28ac0808af9117607ec47c838f073903263c6885d0f3a28bc1b880c8831b131c0c68ab0832f1e341568307176e081c3ce85e9145e268c4cc80c8807b00f45e341739af617f46c8407581ee1a4a038ce1d1772381c31e849b12a100f65ca8e9b0f1a2e3c5c5861b0a463fe45e08019177e2db416880711f1a2efc79180191c3a186c738800b172a3a6c27d8b8f171632b47bc8ff917823edc03a823f1e46006470e861b1ce2002c5ca8e9b09f62efc5f28d91076e322c6a58c6f0f222edc06589ad16da1e341688f8d195a148c7bc8ff917823edc0508bb9042a265469c82e3163e05cc0d6803d03523e5c595826516263e8c5df8fa513aa2edc515850d15f231f43aa840318760ab411c4173977e2f945e08bb70196131c47181fb06de0db40a7819680eb2f0c80580a107ae147c24b8bb91c0e18f41598bed0f12352c6378791047a3c8c30d8e71001613ec159863d17da1e246a58c6f0f222f045e1851f20162efc5b6878d05a23e347fc8fb710ba27ac2f48a2f06ce2a5436f84db059622f421c856f00ea05cc6bd8b73028a017461e8392847b2edc6c889ad042a265469c8b23085e0b8c602805d11ae1044595869b110a1b6c7d18fa51af627644e88a130ae2314429084dd0c660ffc3f5823c80e305045e1900b07ae147c03882ed035602ac3f686d113d632e20a0cbbf1456) (ReplayFast.packedGroup 6 0xab442982d883eb2f045dc894b0f8d07b615683071461069e69c82ff110a069a0f0c04d06aa0c2a0e7c9f10589026e70e809a8377306c0f041a787f2068e1998b770651066e1808326832f3c8c1b9418f8886136a061c64f0185063649184d516e6118c4428406829f178416340ed81da293209ecbbf176e04f44598a94826b282446b869c82572efc5db883f025604d437c89a282572efc4b78b6d176e283c41f813510ba035c0a7844d0256268a0c5c217178906263408390830f2fec49180d39f1a2efc6ab832d056e034a0b2cb6d145625bc456811307b22ffa09ecc81176d044e45681f8807b00f45e140ed854e31f206ccf77190e2ef41608c4b177e0174307867881872884089403da01600f2051c92701e1026e5dc8e071a7900e64ca80ed0072265204aca2b1089019e33b8c8880730ebc03380d8806715bc29e4007977e001c5de8039013d002e64a83ae800f00e45df8bc712de001c3c9800b17c2298452f8a9b1456190200ccbc1090e058c05188e680172f140058bbf178e001c4b780390b1228ac320400b978a2f0c00c8039177e2f1c00380951782147c7fc8f231c3a2acc6c88c8b077a381c64a83b7177218f415d871b105e326c8058bb7135a1e4c7db8be9018604f401c8bbf178e001c04a8bc10f262fa40198bb904f220bc37d8bc3156625bc24b8d070136284c30b81870ae2292c295882d10b2341451181f700162ce410f409b8066001c01c8bbf178e02545e087ab15662edc618896f14560f0c04d413d9e6e13542598a0b0e623de46bd854f1aba118c6b6805d16563e3444240c397822ee437d864f103e15bc3b181610b2a111c3ac409b85d2089c1c8822b06d502565dc8279105e1bec3c9896f01862ba405686c314b62d6c3488a9b0eca1902019cbc301260ba45df8bc7000e326c3c98b6d10a6211c01c8bb9105e026c315862912de2ccc5e080330336212c37d8ab3176e30c446b8a2b096a0f0c1c687a916fa00d42a086b1131224fa003c007007202545df40c985f22ab45db4007800e2f12005caef17cd001e5e3878d00722efc5e380c91786001c55682f9027a0f5c46b82ed12de26c46a3861d0c4214dc529816514ba002a0b2cb6d141e13c43be879912f104f65e38039177e2ab430e8621178214dc3d887948193002c52e8bb6800f2efc5e3896f00722ee413c813d155a351c17c88d7096a16344d88a07000e2efc01c8bc700322ee409e858d155a1874517896f128604d448f859b0191001e300826f0fd60e44003878d0655001e41c87610d12001a09ec00b14ba2eda005cbbf178e25bc01c800b06ae28bc06485eb03ea250a005cbbf178e25bc5e1813d0016121c01c878d0f5a235c1768b6d09e22edc0658165145600c446a8c6a82e3048c090825a80172f1c3c68bbf16da25bc01c800b0376196a005cf231d36006470e861b1ce2002c27d8e0705662ee431e8bed1016352c6378791178604f428f8bbf178e00e48058fb7176e36444d68215132a2c8c0b2818b1ff23de469c811f0db600c46bd413d977e00e45e08164826f063c5dc40c9945e080204fca2b11ae28244ac8a0080cf26f42f1403d97823fe428f805c80732efc5e28039007a2ee45bb8bc7172a25f406582f9107d012e0648bc4807300f45dc803916ee2f140d58137177a2d545df804b12b22f1c04f813d0f1a2db41f28a5b00ce0624463865919fd056e5bb8237104216ca09bc03d17722f140d580191c3a186c738800b05da382401c8b771e463edc5e382e5172a32b43c68bc320163a6c27d81371e6e135446b849f09361cc44058d4b18de2fec5df8b6d05a204f43d88a2b00ce33fc1c683e501560a9c63086591fee11ec1f380f3138204cc2458911019623341b083131ef230f423189951246104438c844f077e13b20a6c4e9199e050603f8108826f2f1c5ca803905ca2f0c3c68cad007a2ee45e281ab16ee125c5df8b6d027a019c1f28a5914b612ac1af835d19822db45db885d0bd228bc4d184a681e72edc67983571345019e368882501e62174324405b8cda322c02d8d7b1b2219643ea8132807b00e45df8bc7195a04f45e38b9500ce2ddc0a08039178e2c5c58e8bbf007a271c3cd85e5026d05063768bb6826f03d407080c710ba0c7a08fc69b06e60adc09b4067807a2f1401c8ae116ee1fb43688bc7172a1e341748bbf16da31b44f587e1055a2edc2f38361019621940d6859d0ad205c201ec03d178e2e545bb86ed00722f1c0338bbf195a2edc4e3814d0f3604f2033cbc7172a00f45e2803916ee2efc033811e8193125c55c40678ec615bc06e8b4516da03246178cbd14b205044be836100cd050657086c3130e1a5c17a81ad10ce150c2f380cb05f2086208fcb77007200f45e38b9502822efc5a28cad15c21b0c122889d0f6a16bc32f8b1714b6047c2b489ab031a17943768bb682832f1c5ca8b77177e2f1401c803d02822f0c1eb80ab15c21b0c0ad856f0ec6261c34b82f5035a150c06582f9176e28bc2c082a882b72ddc01e8bc7177e32b45ca824502b606465b6844c82b71bb45db4141968a2e545e28ae10d862ddc5288b6910c22a3c65e856f0ec605040ad80cb05f2069c5db8697145e32fc0d685e515620ab44cc418f8ade2c820c6c3d5041a1ab2064cae1048a25142b78b6f0282032c033c2f9176e2174108403d978e))) (q (q (ReplayFast.packedGroup 6 0x1c8c10481c91e46098c5948b2309ce296408f8143011e0f2c5ea8d7b05c1082622d8bbd0052024c51582568193032c06441e38c7a2ee41738e331c6208840f182fd0a3a0b7c18a4203846e09bc05641df92de2f1a0c4c1891789076659a8bc683a309c4481418d92de2f1a0c4cbbf14562f1c1378919177206345de802905d206dc0c4830d03a223645df8bc712de196c27980ad1782235c06588d5012633a45668ac5011a0dac10d83d31a1d07465e38bbf12de19020c4cbbf1c6638c41058919177206345de8bc712de235c46a87850efe2edc0e882f904da035c0c8894316c6275c4e78a011422080c27f8189123a199a0e8cbbf12de19020dcc237029106365e3818d12c6064e50488d7140106365158bbe827709b409d417d85d2084a09dc4cf0cb5041e0d686fb05a903ce51785810bd219c2072cbc7008b00a45bb8b95008a2ef40d580e505da08bc2a140e596ee04ec5e08045177a2d0c656800104da03941f283951412056c08384ce81cb2ddc09d8bc1008a2ef45a18cad02fa2ddc00b8015195a04ec5e08045177a28245198ce5054e03945db826d035600440378c9111ae1634117885d0c6a2bec0ad80f282fb2f0c52888d70429041e470865081e706e43fc40e5972a09b45bb813b178201145de8b4305da06ac6568b8f1716032c0ad839507ca333c46b8a091142270465780b380820fc2022c04516ee05f46728b95035611d4241822b05da04ec5e080010166041c51a84bf03be03945bb817d19ca0a9c022813b178202cc51a88d708aa29445df8ae516d222ec22c87af0daa2aba072cbc3092a16345df80e501e62ad41b040e5800e024c1768b771556089c56189b5050a082419880e481672e545bb8017002a0bb40d5801100de2f0c5df8187031a08dc1428209016506365ca8bc3030e0bb40d58b770ff6089c14282090165061e0d580cb079e056c3fd404596ee2e5400b801503560044022806f047e2f0a0bec011002a2d845e1823e81672edc5178bc311ae09e2022cb7702762f04059804514562efa059c01500222d846388bbe808b06ac5bb84750906333c46b8fb71d36001c72e8d911a1a03345db892f191623b463780cb079e09b473885a903de056c1b083130456024c1768cad171e2e2c000804513d2144c0598a650cee18ec36b8673120102ce79181ab06c20ab406583cf02762f047fb8e9b188a26dc4ca812e808b024c4cd89ff008a282450983f70982249c0ec84e704c20a84059833b073d04be26a826d1e6e2efc2218187025e402a083c01711ae00a451a810716ee33941538a3511ae115401482ed0356150c0ad885504da063a09dc3e112fd041e01c82f9050d03d65bb8bb903562e8465d8bbe81c72f1c5ca8b77177208c451b8cbb177d033e00680151985030e7388c450fb100e606789e701962edc068803916c2046c5e14039977e13540498bb916ee2f1c29f813b1fee033c0fa8b951d362e3c4f281ab1f6e032c5db8a131af628247bc8c9f140e28440618bbf09aa2f1c5ca8e9b171e27944f38b771f6e032c5db8a131af628247bc8c9f140e284404984f3161630e425582a710f600e48058a428187030c47a8659125621d445d900b0071030e7c68bbf09aa032c6c78e09020e001c72e8703019a23b463f8e9b03de3cdc29f8001019e07d45e38b8f16ee31bc7db8bb71fee06348058f2308c62fec0f8803901ea037407180c282770f845048bbd09de30e44bf4039800e397438180cd1b1e382408388ed18de3cdc7918bfb03de3e3423181f117722edc01c901b203a1c2c79b80071cba363c68680cd1c12041c4768c6f059e2edc5df8f8d0276031c64c881f02f904ee7c68bbf1e6e3c8c0038e5d1b1e34340668e09020e23b463782cf027603844de864f02f904ee6c78d0d019a041c4768c6f059e1e445db824514422b2c0e8818716a638cc19a83ae807301740c38b2b0072221448c8fa31f4a0ebc1d9813a831b2efc5e3858315ca04040a986990326094a0bec33502fa0632143c9ff195a2f1a142c2f9104e0b520c7cbbf12de17a40c74209855a215c55841b59166347a01cce1d1c1232546458e5d041206d401c42838aae2ee2140c7af128a091436986a281db3334076413592ee28e409a427f8da21ff43f2419f833e132a0e1c2a70955047e0e1811e84f32be45db858d14a217fc296835284d72f1c5a18a47169901ce039826a83132edc2f4844b09b20622037cb61009501ae037806b04c109ce003802880f301cc03c426f96da2efa136cb6d177d002e0838e1d0c7a002a134ca1307ed096e06688ed159e24a45f64259978200a45e18bf1000e175c19e88ca84af2b3446a80e684ab001c1188a8884a32ee40ae81ab09de0abc03cc07904c108f609383bf01e108e64508bc5177206ac0148bc3008631745b0814d119508565e281ab12fe333c5de8a09042908be46b896314121942115c51705ed08a65bb8b95125d087e6b388e9188a0e342b7876318f1018e11880628433359c474888e80672b8449c8032842f171444642159782228441940d59cba34340668c8b11da38745dc8e070c7a325406a42119e6e06320f5c6e70e26186c72e80cc831b3c8c398818c8377011c5dc82f3037607aa107c9dd13be0fba046c08d024203aa106c38d0c0908065e084ef186907e67918d388073382401c8bb883ef) (ReplayFast.packedGroup 6 0x8a62068bc6844327cc5e3421d94622f1a10dc2c3178d08562b08bc6842710c45e3420f89c22f1a105c4b5178d00260048bc68413133c5e3420796b62f1a101ca59178d07d652f8bc683e70bec5e341e3966e2f1a0e8cb3d178d072e3cf8bc6831f1e845e3418792c62f1a0c0ca51178d05be52d8bc682cf2e3c5e3415797162f1a0a9ca61178d050662580f581ea2efa097c4ef14ad03d67c6860f1881038e04e84b481a325bc1ab8bcc819f304c3688ca88193011c2b88780803300a45dc82f30031030e7038e1d17720a644258d7a812b02545df40a3977e25dc1034097947e059c355406592ca13541d2405b977218f470382b30ea6387400583af1b222a7c0a240458c62074201cc95d177d004e04b8013172a2f1a009cbc7005218f45dc8911012e2ddc5e281ab002600e41f2804500b6030c02d803907ca18f45e2802901462ef40a182e9046201945bc80c881870aac29f8b650186016c04b8bc5007201141f280a3177a18f40148143177206ac0098b8f171614fc5b28153176e2cd45138c7a818708dc113854502a62edc1568b0b031d016e04b8bc5007201141f280a3177a18f40148143171638cc718876f0eea034402d853f091a2cd40a9405b81463de474d8029000e397444583110c7a382424f88ed18de118c7918f3717f63edc1ed84fb09aa1cc446b803907ca025c5de8bc502861dcc5dc81ab00262e3c5c58e331c621dbc4888b7719d603443e382ab0a7e3fdc11381531ce22cd462285a909762654288892301c5011631e8bb9012e02240724039812e028c5de80cf0c7a2f1401481430ee63de45dc81ab00262e3c5c58f231116001c72e83db1d3613ec70482b31c6638c43b78775117224441888b7719d6011479b84d511ae1cc4061805b01863c8c4458029000e39741ed8e9b09f6011426a8f370e62235c04b80a3177a18f45e281430ee6024c5dc81ab195a2e3c5c58e091c6638c43b7877512220c445bb8ceb002e039401c8fb7093e15144be815b02a623b41568e7109e62cd46378c450b5230e424684bb132a29e47fb812e80b7034415587c70a7e089c7fb81531ce22cd402d8c45159e16a424684bb18de26542888bfb08c6248c7db80e3978a104480588bb177d030e791888b0052001c72e83db1d3613ec02284d51e6e1cc404b80a3177a18f45e281431ef232b47048bb912220c445bb8ceb14a22f0c80580e3002e3edc24f88ed18de2fec23180f5124600e44be80c281eb18f45e2802902861dcc5dc88b9012e2ddc6748ceb08222efc7fb80ab04ba1082071c0cf0c7a025c5e2802901462ef40a18a5120163c8c44580071cba0f6c74d84fb008a135479b87310ee63de45dc81ab0026382415988b912220c445bb8ceb01a20aac3e382271fee39c402d8c45159e16a4637899517f6118c4918fb7082100e646b863d0052025c01c865081a318f45e28029012e003c07a40458c7a025c5e2802901462ef40a18bb90356004c48882e9000e2ddc6758e310962072c0228a51163a2c5c5e1804b001e005c11886a502ae33745c286df055a114a022ce310c7a2ee404b8bc503562ddc25881cb0052028c5de8013000e24441748ceb008a012c007801704621a940ab8cdd19822e1436f82ad176e09b415187df0bd22efa022c02901462ef4049863d1772025c5e281ab00262444174800716ee33ac5e180c909e62c3c585825504c2191402286dd054614fc43240c9812e18f45dc8bc50356004c014815301c614fc32280e48147028c31e8bb9012e2f140d5801300522ddc4dd84870b2611d423d822f12fa050466340a3941218f45dc8097178a06ac0098cad171e2e2c10e8e331c62088445c891100520ba45bb8bc106122d0c45080c901a2294452c8a5b014608bc01440a38b6615144be88d70472028c504841e81472edc189816f04ee0c744da822b014505be4508a091c6638c43b7877518f6123425d820f138224144cf8ccf13522cc2068cbc1168600a4117815281932f045a1863d17722f140d5801300520f940a980cb01a22d840648bb682a7025c5e2863d177200a40ad826d072903260148bc111422d0c504863d1772025c5e281ab195a2e3c5c582e916ee2f0c064826f17f103261f780c9133e06040b78bbf145e054c0c38539046e0a12067c919177218f2009c029012e2ddc00980ce83bf25545e341d784522f1a0e4c62d04c213cc11b865a812f025c04f8bbe8193083c1b4409780522efc04b8bc70c7a03244b7818881932ef40a18bc4812f2ef400380970c7a2ee47198e310ede1dd42eb8bc1177e2f1c4b780c9178e06241738a8316f2072459d8a5103ae024c1be886104ae2374531418984062f1a0a1c093000e2ee41738bc1129613bc03181f30f8d025e04b8bbe81cf1e6c2e94097978e025c50a84b4812f2ef40148093000e18f45dc82e70286077c5de8bc704062f1404b863d177200a411581ab000e0b9c2ad81e3012603240738029178e03240ef8bbd04062f1404b863d177206ac00382e71c6207245c28cd504ea0b72073c0e7047a351c5db414397823024031823303ea2f1204bcbbd03be2f1c5e281890c7a2ee4014822b000e080c2eb8ff70ee6222c72e831107b6024c80582e71ef238cc7188221122233ac7388c4504da335456780ad1d361e843cf8c6f1f6e032422d834f012e014c28e85a9132a)) (q (ReplayFast.packedGroup 6 0xe20bcc0291c3a3e3401a8e9b178a3de406589ad0176001c72e82e9002639c416c81f7058e028c18c900b030d05d605d8c51054219dc1174143805202ec17482dd0a8a2ddc0c4413f8052032c28e83130a8903ce11b81de81ab00d474d80071cba39c40058995028a016c6c88c4501e635ea061cbbf020207ec0bf40bd9b22026a05dc18d177d02e60c68bbe811b08d416f4075805202f405c80bb0b0e1f0c0f4804703b500665dc81ab003100d601a8bc119ae2efa026cb611499011617b82de8073065c03e86f506a21dac02681a2806b00d42598bbe806b00a401c813f0df6050c5db8bbd19da2f145df818d02f2030c137840510a60ba414c8cd515222fa406a8bc3145625dc2218029177e06346a68a2b09de024c67688d713c2023401a838d0d6215044c48045040a01d40fe40d5977e063401c88530df6028a061c0c319ae2efa061c029177e06345de84ef012633b40618161052603541c580070cf60ac40e440d580522ef45e184ef0126030c0b08021003a00940ba8029000e0ba403c40c3805200e470e81431b220edc09f863d062e05e47038c9505760ef45db89ad1ef2001c06a80c3069e1c8c0ca824d1e4634e20cac0291f6e06540bc8039027e18f40a18bb7135a364400380c301aa2efc7fc8b1f0072214c7c686fb1ef225dc40f81a6832b00e409f8bbf031a214c37d80a282f300a45de84ef012606540038178832b00a45e28bbf177a0a3c5f4816305e613bc049826f000e214c2eb826104fe2bd416680aa827f00a40a18bb7177a13bc5e28bb9051e2efc5f48029177e06345e28bb9177a024c6768cd5047e07cc09f84fd178d04fe6a68625027d061e5028198828708e45df40398052061c5db8143178200e4202826f04e633b45e28bbf031a2a445ed8be906360c3c31286170c5618a42288bc311ae12cc1058bbd142a10ac09f881905d220444118b7d0f5200d435885411312071433f80f7032a098c0fe8a9b044e0e240628526861f33b45df818d145619020c3c239177d050e66b8bbe807300e466b8bbe8073050c314862b080a00e45e18451177d050e6768143030e282418741438286335c5df4143977a050c5e2435580522ddc67686ec86473de40cb8c4f035201f41d283228583355c16040d181a22f1a09ac135178d028e0518bc683db07b45e3417b82f62f1a0b2cbbf02ca2f1a095c12b178d08fe11f8bc2821f043c5df403f807e2f1a0bfc17f178d046608c8bc686a7338c5e3434d95ca2f1a1a3c6c9178d0cee1a68bc6866b2c9c5e34213842609bc2ea43338a762f1a198c3cd178d0cb625c8bc6865715745e3406980d22f1a194c237044e1f7211acbfb1f1a08d2021c04300510c9e03f8a6c83431e4459181a0864b2ef47bb8d3905ed01860308bbc85973e3416542c185820932191c35b03310c7e4908bb481e719d407942cb89aa0b2a18ec04700750666633875d0332068a18acb7305c621c469c8b8113290c2e72e85a904b20ebc7428e8719d62444151430986ba0392183c75319160acc6c7840f1c0d0b4e79b8f2309aa248c16942359cba0ebc49184d505a5013611a804c860b2efc57c8d1485ef0bdc5df414584e639740a2430386ea3dda17fcff9163e3c8c69d827c8017002c5dc42fd9ce238746a58acf18d22fb217dc22716ee28a45e241e19ff22f046c48d8d03c2068a0dac1b5177d0bde3078a7083e334e46b641a1977e3e340f8417982c60bcc5d28a868283026c5ea412d85c623ec6b640619eee050201ccbc105ea2ee401c812d178a1c1c03088e3044104b65bb812c80732f045dc803916ee04b201cc2f51772068401482f7176e05f45e08179046600e411b826f0cb613cc5dc8bc102c600a45e287070f8e01fc2aa42f785ea2f045dc81af11c61c1a17acbbd02862f12170cff716560d248048bc317823fdc25b82e085bf2cac39f827c85a7355c16541f185a607c43078d5884fb3fe45e08bc32016147c170424d9ef23e3417141f391ae07ca0a2ce07177209f40a282de825f2f047428a41049a04ba14ace5d16320a5437742ed85d2018a06dc0db103e281212cc6a700262542103cbc1090e096209cc38d0271078e0f182070cb50b9e3698ab71a422642172c60f177d0b863a783eb03450b7e2d483f285b7321c208414d95c205320d1c1a305fd023e0478bc681e72174079406f80de2f12073c26f01ce2f1a128c00704a1044e0898bbe85a3061c20042cf86062f12046c08d176906be0d78bc683232efc0c88bc68287050c014419b85d2066a031c00700c50b2e1968bbe85932ddc57b42c79b22040c6c74171800e39740668311175e387209fcbc1090e05c409f41a79ff22f045e1900b0a3e1d3c79181a68017381c00540919c3a29d404841a38dfe068a003c0070051030e0618bc685872b945e3403980722f1a09dc13b178d09be1378bc6847f08fc5e342bd88462f1a038c071178d00c60188bc68117022c5e340d781ae2f1a062c0c5178d042e0858bc6856f127c5e342b586ae2f1a157c49b178d06960d28bc68557124c5e342a987962f1a150c7b1178d0a664258bc6851f2bac5e3404f809e2f1a145c47f178d0a1e3c58bc6850b14cc5e3427986122f1a13bc9fd178d09c651c8bc6820304045e3426d94fe2f1a12ac899178d094e23e8bc684732acc5e3422f8d0e2f1a115cb83178d) (ReplayFast.packedGroup 6 0x1e0201bc029006a3a6c79180071cba24bc70e83db09f6032c1748237041207dc207858b1772016c098818c806300a402384d51e6e3c8c0038e5d04de39c43028939126e010449a81cd15e2265463a8031017609bc0c0821d0cd621340ec8bd28063402c0cc8bbf00fa17a40e38c32804700a40b38157006a032c05d82e904de0a5c0ba863b0cee2ee43e986d7035619ca00fc02906122d9200dcf2304de3cdc49182db20161b7457c8bbf02ee0b9c67f40178052008c00f8f23000e2ef40498bc51ef2032c05d8e5d04de39c45df8f8d10e200e401a8e9b0036092c0078017046206fc17681b302e205f45e08ff71ae2115c05684fb031e116c02985a91a9631bc3c883150149006e014801f177e21c401c80351d363edc7c684d5000a3c8c0038bbd01262f147bc80cb017639741748e71003606b40db81ab1c3a2ee470383db06220acc27d82fd0ea6022463785a916e6027406a888516560d6c018820b145601c46bd8a1504d204a410f8bd506e63e5c5898037031205e200dc029003e2efc4388039006a3a6c7c680231e46001c5de80931ef2032c05d8e5d04de39c4053802900362f1400f8bbf007200d409f8023177a024c06580bb05d209bc27783c1067e082c46b8a2b142a09a412b83d3147e049c09280570af602641d881111786146c21083d7091e01b40248096814f2f047fb8457031202b40a1817102fa072c0c78d7108b613ec02985a91a9631bc3c88315014b00a401a8e9b019602ec0c48171177e09bc05681cb031e116c0298d4b18de3edc7c689ad05d2001c018820b054235ec134810f058e402c0488d3b00b9027673880071cba004c1598bed0b5200d474d8d39055e0fca04bc50f0a15022615980cd006a3a6c3c88c6f056e23b2013cfb72012017200dc029177e00e45de8093013a00a40088247001a2efc01c8bbd01262f1405d82e904de0e041c2816d016200a45df8039177a0cfc0718029177a0cfc5e283c100460034008801f00720e041c1801b014a0e141128035027e001c04980cb014e0e1c1d983ab076202a406b8027016e120404b830d0112175c111851b047d038e51f8a15041502c65e08189015a063c10480e719a60cd41a389a102d1027604e8029048e2ef404980bb04de02b40c780e709e6038c5e3409d978213bc04e820a811302ec13781890111025e01480bb05d209bc16c814301130afc20d40278052032c1748bd1124e0c040788027045900e60148023003e3c8c5df88710072022422b8b771f1a00145e28f790196001c72e82e91ce23edc01a81d703be3a6c16c8171081e38740d681bf1ae22ee427d83070b52352c06a8c6f0e4634e40f88195110a2cac63880971fee01740c3900a812f00a45e28497068a2ee45708301000a008c00f8007177a024c1748bd70c5a0ff42a080f7026e0a8c04b843917ce060c05882a50309025e137814f050102260148f8d177e001400f8bc51ef22ef406580bb000e39741748e7117820bd42eb8e07056607ac0668fb7006a075c0ef8e9b05b2387417e8753035a13ec63782ad0b521e4418a80d51a72221405182de807300d40148b77178a24bc74d8023003e3c8c7bc8bbd011200a40658b77178a00e40e0892f1d36025c0148023003e115c79180071cba38741ed84fb06222efc4388f8d09aa00145e28f79177a02ec1378fb713423cdc46b82ab145608fc39882fd08422dcc6378ff708c6221459581a2812f3edc00f8bbf10e23e3474d8005000e397470e83111c0e0acc17e8c6f1e463de47388bb90ea616a406a8d39110a0f6c27d8791062a008c22b823304622f140ca8b2b0c8a31c42638ff700ba061c805408985ea3edc0448201047d022600f80231782220c7fc80071cba38741ed84fb06222efc4388f8d000a39c470382b305fa1d4c63785a90f220c5406a8d39110a2cac0a0840b00b900de0148023003e2f145de80bb04de2f047fc8883067e025c5508d89117600da01cc029000e39745e28b77125e38741888e9b046608c400f8bbf10e23e340118f231ef22ef406580bb04de39c4465803911c6191404480531f6e07bc2d48d4b145608fc5b98c6f08c62214595817f08ae06542108ff7034505fe7c6801f177e21c45b98e1d00462f044a5888301aa050201cc029178a2ef45bb88cb1d363c8c0038e5d125e38741ed84fb062208cc00f8bbf10e23e3400280231ef239c40728bb91c0e0acc17e875318de16a43c8831501aa34e40d380291f1a3a6c0038bc516ee24bc0028e5d1c3a0c4446580cb01ca381c15982fd18de3c8c7bc8bbf003e39c45dc87530b52035469c888507b613ec3c88315046608dc26a80230026115c7db803916560d6c0bf8c71068605d40c3900b0422066402e849716263fdc7cb854106e610e419086df10ba086a01cc023003e115c7c68005000e397470e83111c0e0acc17e8c6f177e007c7388bb90ea616a406a8d39110a0f6c27d8791062a3edc595835b16ee1354038823f16c229340768497154a00e20d3cbc11106164c7db814083470174805830515f20b9a0cace9b1e46001c72e8e1d07b613ec7c68bbf09aa001400f8bb901aa061c0c6d00b042105067fc8bbf10e23e344428237000e39747388b2b05be01743fd83f5201236441b9812f0281061e5df826f069a2be40a582e7048905fe62383ed05c100e679b8bd51866)))) (q (q (q (ReplayFast.packedGroup 6 0x16c36b8bc11376219c60a4057805207040658017002209c400682e904de08fc01c809f16ee077c0ab816705ae070c11b8ccf1412235c02b80cf0b220c74284405b817609bc5a7826b02de19aa02bc029145600d4174826f11ae1f9c0598510808700a4515803503820ba413788e30a22027c1c68b7703be055c0b386d1046e19ca01cc0bb04de2d641eb817b178100c601480351d3628ac7db824700563cdc0038e5d1c3a0c440e080cb135a02ec174826f11c62cc40168f2309aa027c02981df02ae059c6a581ef046e31bc578820f17f6010480585111166090433b89a302a235ec3c08d91066602445e08ff91246147c06c402b82160a2c440832c802f004400ac02903ae027a008c02901960ba45de8093002e0dac1348bbf00222ddc105401180523edc01a8e9b00623e345df801706d63c8c5e28f79177a032c05d80071cba0ba41378e71125e38741ed831109f6028c00a800d0022070401582d505ae090c58c8871046e09745678c6f0072179c472820f1282402c46b80530b5226540218b650421010e01a8e9b000e397470e83111ce22b3c63780bb00a616a44ca8d39110a0f6c27d879116e63edc595835b014e2f541b98f9716260fea01ccf8d177e235c01480351d363c8c0038e5d125e38741ed84fb062239c45678c6f0f222dcc17480cb03820b5411b82471f6e02ec02985a9132a34e44428b2b06b600e402189b90f0201ec105802304f900e601480351d36001c72e8e1d062239c45678c6f1e4602ec02985a9132a34e444283db09f61e445b98fb716560d6c1748bb9012e02940538bd506e63e5c58981e0802b00a401a8e9b000e39745e2892f1c3a0c4400b836b177a032c1748e7100da00a401a8e9b1e46001c72e8bc5125e38741ed84fb1f6e00c47c68bbf002e0dac7bc8bbd01960ba40098e71000202245dc8e0705662fb412d85a918de1e4404b801501c223a440f84d5132a0af40f8888516560d6c01c833101a2364404d8bd50d36026406d809c807300a406580310112381c7918e71006a3a6c0038e5d1ef22f144978e1d002e0acc12d8c6f11d20af47c68bbf01c2207c44283db09f61e440098bed0b5226540f88fb716560d6c6bd827b00ae0dcc7cb8b130139005601480351d363c8c0038e5d178a24bc70e83db09f639c400b80cb0062022470382b304b631bc3c88bb91f6e3e345df8f79017609bc02d8029006a3a6c79180071cba2f144978e1d07b613ec7388017019600c40448e070566096c6378791177200547db8f8d177e0dac7bc8bbd00c601945e28031005200e400a8bbf0176235c11f820b052e01bc24b83ed01ca18fc0d682c917720ddc2ca40659af62b140a2827b1a720b8c0328029177a024c00b836b05d2032c077803101122ee4570859d011d01965e08ff90b262c7c02b83730d363e5c0d48b2b03c20cf47db80db1626031c7d18b05070e0ce4013405b9e6e00e423184d511ae28ac14b8071055e2fec171811300b6015c1a582d312462594032811706460d6c0f08187201501b6465823b1986103c12481ad1772025c18385a91a9631bc0548029006a3a6c79180071cba2f144978e1d07b613ec3c880171c0e3edc7c68bbf1ef239c407088e9103e13544ca82bd03e22214595835b01622ee40148bc5006a24bc5df817500d902c66bd827b00ae1a6c04c80db07f60d3480540a9815208bc570859d08b60e3448040a9805200d474d80071cba2f144978e1d0622103c5dc83071a9631bc03640a78176001c72e8e71013605cc13d40a5845e2b842098240814700a41748231037e0b5204ec3fb069a402a04ccfb7177e3cdc4b282c320160c8a04bc0c90051015e01a8e9b0176001c009826f17aa015c190408f91ae0832044cbc5177a02ec13781ab1296095407280ac80c7000400a81ad011601bc1d34039805200045df80bb04de235c11f820b14560a5c08983ed01ca0cac31f86770a262ee443384c3048900c6018820b177d00c60148bbd05d2001c04980311782018c17a8ff911c63e345df801706d63c8c5e28f79019602ec72e826f1ce22ddc01a81d702ae059c74d8e1d07b60c4427d8fb700a616a46a58c6f0f2201b43228f3708c628ac14b8bfb05c6044c01c8b1f069613744ca8c7505a63e5c59582df03c20d34061811b060a0fd4074894503a60ffc18f884d0c663272036c029000e2f145de8bc109de0bd47bc80cb05d208cc624810703ee00da02bc44d069500de01a8e9b1e46001c72e8e1d07b613ec3c88f8d1c0e02741718fb7177e02ec14b89770146016c40f82fe80632efc1058029002e0dac5df80351d363c8c0038e5d178a075c70e83db09f60c440b3815716ee01244718f8d177a024c7bc80cb135a02ec1748e711f6e014c2d48d4b18de1e440fc8b2305c6015c6bd80ef008e181426a8297054224e40188bbf145602ec137890d06de0db454a8a8480630b4c595835b006208dc0ad816b006e07dc5dc89770c9d015e5df8bc511c6015c0ba8bb880af00a45bb80cb03560954011c2a10045012601488e3177e2f1405d80071cba004c7388049006a075c74d8e1d00a616a41d789950696064444e8d91063e2024631404980522f1406580bb05d233540c482d9061a238c70e80bb04de02b40e58cd51d36001c72e801300a61b841d78d91192a0c7c7048115011d00e601480470c76) (ReplayFast.packedGroup 6 0xc4405d8bbf00a6352c63787910c1e3e345048fb7164600e410c8bd5014e252c0204005804606b437e8027114209e45708b01001e22342ee81df06d608dc002802a804f1bf45e18e71000e397405d8bbf00a616a401a8e9b14122f041eb802712d226540538d6711d2121c0b1870f0e1a02ac47f8b770682224c129813a804f2f0c5e083d7006a3a6c79180071cba38741ed84fb062202ec5df80531a9631bc3c8860f14123edc5918039008613bc10380a717aa359c52088e90432000c1bc86b0804700a45df800d0022282400480cb01760ba41378023046e009c450827903122b841178b011756051c2ee826b06d6179c00288e510f209144f785b0804f2f0c1198b61119600bc5bb8bc101762efc029897704e202ac70380a7004d00be5df8a090415008e0148bbf0022282406582e9004606ac0ef820a804700a401a80cb05d20b648058e9b000e39740068e1d062202ec5df80531a9631bc73885a91f1a3c8c1ed84fb002228247db89ad0026381c05389691646008c450827915c22c045d581471af617740078123058e2ddc26a8c45066e057c0d0831905120ae40d480f506b200ba011cbbf002228240118b770415008e01480cb006a028c05d800d177e014c0538e0700220024022802917862f0428f8ff9006a3a6c0038e5d001a387418880bb177e014c6a58c6f1e4639c42d480a712d22c8c70382e920160f6c27d87910022183c5048fb7002609bc12480870c5a008c5df8a0904de06d406840239b2232540118c0512ee09c401b80d3012a0de47bb869b000617b414a4045804e08ea021cf8d0081002e72e899500163a14520824f186901067bb832516e60b7a01ccbbf0c1e3e3434d82b9058a0112018c029001a21746c880cb05d207dc15680351d36001c72e8e1d062202ec5df80531a9631bc79183db09f600445048fb7135a004c73888a104f206e45708b01028e26046bd85dd1c0e05140af812309aa2c8c0d0869b0572311417b833716560a241ad80f507f500be1ad83fa804f2f0c5e083d71ce2001c72e85a9006a3a6c4b48f231c3a0f6c27d83111a9631bc3c88bbf0c1e3edc157813500460d7479b402396463e340038013039e023200bc02916ee00d45dc8cc70356121c07283e1064d005650480bb04de322c3368d911af6217414282770c162e34331819f042500360088015177d00260088009002a2efa004c029001a070400880cb006a002407e854516ee00ba004c01100122ddc0174009805200d474d80071cba3874188800d06d6001409084d50252048c0e08011019615141638d0d19160bf4637803100520044006836b024213540038e5d1c3a0f6c79180351d3613ec00283110382032c2a282c71a1a0bf463787911ce2322c2d482e905aa08dc16b82e50246091c05d826f0b0a31144ca8b23002e0d7c79b89230582355c0048023121e242c5df89c90085002601480351d3639c40038e5d191616a42c28c45132a3c8c79b89231f6e235c5048e1d135a004c5dc8e0700e22f544b2829103522cac1ad8009111a0d044508bc11ff207844418b13004e1da455e8d511af500c60188029000e397470e83db1e4600d474d84fb0f22070417480cb05aa08dc16b88d714120d7c79b8bfb007228240158bbe807309c401c888d00be224c12286d112ee022c5df4039806a3a6c70e8f23000e39c45dc8e0900460abc18589228063267400b821f177100be04f8bbe805724e4137820b02ce055c02087e515e21b44448402380523edc0e0803505d2032c16a823705ae235c5048247017609bc0158b4f001e115c16888a104f22704335900b111a262453588a502123fdc5df80d900460e644e2402b8052235c0e08247178226ec243888d06822af40158bbe801331847db80bb04de243c0c980091662055c02081ed15e20b7c0aa805a802f00a401a8e9b001a0dac00280071cba387418881c1019615141638d0d05fa31bc7918e71191616a44ca8b23002213547db83db09f61e4408188d7141226b4009899d00762ee4703804701be0c846148d7b0d360cbc7fc833705822c7c14881a9165603d40f0400d801a2efa007cb4f01762a74060813a801b00a40038e5d002e38741ed802f1e460c441af89cd1772381c15987531a961c6c73885a90382016401d8047019601440078247001a004405d826f1f6e00d406a8e9b18de1e4459180390062018c032849716b2015c0a48ab880af0704007800d00ae2f02032c02904de179c5788229006a3a6c06580bb05d2001c0098bc320122cbc36e87fb041e3fe408c832103aa0b5c42f84770d362ddc5bd866f03c607444e1898f0e9215e406c4063805200440e0835f139a2ee402c803b008e00c4123803901960ba402d8bc10482219c0318029002207041af89cd1772016401d8047048e00e402d8bc1001e003402b406397862b6c0a98b7705ae077419d4057813e2ddc5af40319412224c46d8030807328240e5818f0412116c4498031850e23fc05a8bc2805f00bc0c78056805f00a400880bb04de00bc00b81c1001a032c515823f0072015c05f8063055a21e40188a2b013e282446b8b770a25018e01a854516ee027a02bc029006a09bc01783dd0022070412380cb04820d4c2a28b77013d00be014801104e2005c0e082470196100c2f385e900ae00bc021822d115a22cc15682090482)) (q (ReplayFast.packedGroup 6 0x2d8416b8059088600ec0998027008e2854047402780520e3449e8cf101ba16145ee805e80372f1424b804b19f210e2006cbbf020207ec3954009805200d474d800700062e047388e5d178a008c5e080091c3a0c445678c6f0e220d3c6c38f3705d22ef40498a77017606245bb8ff700ee406c11b8f7901963c8c26a8bfb177e006c515802900462f0401a8bc5001208bc46b84d51e463a6c0038003170239c472e8e1d06222b3c6378711069e361c79b800113120ba45de809314ee02ec0c48b771fee08dc03b825f019609bc0b28305004e402c80d8bc503563edc006402785ae110c122838d0ade161402f8901025209a200dcbb91c1226047db82b7055e0ab401340018052000c00382e9177a024c03c802b1ce239745c08711006a2f140118bc1001238741888acf1d3631bc1a78a77017606245bb8ff700ee406c7bc80130036000414e826102ba381c1598bed0b522654391802f1722093463a81a9069200b2017c029177a000c1748007012629dc11b8231046601dc80d80231fee2f145e080bb03122ddc00d80790056000414e826102ba191401b8035178a00247bc8e9b1e463edc0038003170239c472e8e1d06222b3c63780131c0e0acc5f685a9132a2c8c8048bc30e220d3c391802e806f2f1424b806907da2932016c00700062e047388e5d1c3a0c445678c6f0026381c1598bed0b5226547918b231a723edc388834f0e462f1479b8c7509aa01c449181a917aa0b6c5958c33201601f4132402b80520a6c0cd401b85de00a2000c029000e000c01a8bc500462f0400482e9177a024c53b80bb03122ddc03b823300d6032c0158047003606ac0e08a4f177200040148bc50036070400182e9000e2ef40498a77046608c4322823f092e0132000c23f16c20004471847101022b8421c8c3903fe061a000c029006a2f14004822f0002000c12f80ed149a12542478ccb136a2b1407c81a502ca091200dc0290056000c1748007177a024c53b80bb00462f040c48b77006a2f140048233046208dc065826f05ae2c0c01b81270036191400f83c50d4222fc62c8bb9054e2f0c02a86dd0062083a00dc029006a2f140118bc10012032c00182e9000e2ef40498a77017606245bb82d71ce239745c087111c3a0c445678e9b18de0d3c7fb8077203608dc7bc80251e6e361c11f88bf005a3c8c7db88cb18722fec024801a806f2f1411f842d117e11ec0168b608063047425e402b805608fa017c11f177e2f543fd80bc805700a41748007177a024c065823d000600d45e280231782002453b80bb03122ddc7fb8233046e01e4035807704be09bc216802b035607045278bb916c2293403f8081010a10e41d1814b021a15ea015c02905d2001c5de8093019608f45e2842d1ce239740018b810e2200d40048e1d06222b3c74d8c6f069e406c7bc813f0a8a0b5c0f2847b117e2c0c5e88b6111c60d7c2578f231f6e3cdc6c3893b05562fec6a78753156a0c7c013c5a904b2006a011c0290006001c1748bbd012601e4035807714ee00d45e28025003a032c05d81610782269c14f819d0536009c0c48b77004600ac01780310052000c1748007177a024c53b80bb004e06245bb8bc5006a00bc06582d7027e0944117807700f201ac0b0819d0536007401289a7078208dc12f8481129a249c4da823d04d203ac04b808f01f20312018c5b708ea11ec465842d005a08f2017c029178a00d400182e9000e024c53b829f004e02ec0c48b7700460944117826f046e2bc403b807900d605840ce823304be293c00085b7130a11945df8af50bce116c1208569020214540418138805700a4003800305d22ef40498a77017608dc1378bc30dba06043358a730ab1008e0148233046e032c01140278052001c00182e9012601dc03c806b02c2067414d829f003a00944d38a77046608dc01a8bc50196009c5bb802300522f141e08093006a032c174841d0832336c4c484810682293c09f8927136a03c42ba80ea804f00a4003800305d2024c03b807900d605840ce829b003a00944d38bc5078229dc1198237006a032c05d826f057e196c20e81fd19b626242408a4f027e249c4da80f10aea03aa011c3d70b262f0c0e081ed0a89005e0438a768007000c5e24011969e2284657400d806a3a6c0038e5d1c0e0acc0668bb90ea6352c6378bfb1ce216a470e8bbf01a6248c06a89af1329002e0148b4f01760ba4137866b01e61c5a004c029019606dc1868142800b02ec13781e107f6254c80540038052004406580bb04de000c5dc80050012056c00b8953178100265df8a09041500160018011177e28240048bc3041600a45dc81ab177e282401a80cb05d22ddc0ad801719820b5c5e083ed11ae02bc450814d0056241a001c8d7177e000c0808003000a07ec2de400580522efc0018011000a002c36e80bb019609bc3328b77011607ec12086af0141002e0fa8800800b072c0c78209112609b2001c029177e00340088a090012032c17480050052402c5e180351d363c8c0038e5d001a38741ed84fb062202ec5df80531a9631bc3c88e710b523edc004801101960ba40fb885d0466232c6c88b610062008c0018d6500162c8c0d0803905be0c944a5812f014e2f52011ce71000e397405d8bbf00a616a401a8e9b1412008c10c8994804700d474d8f23000e397470e83db09f6) (ReplayFast.packedGroup 5 0x2c79b84d511ae2fec7db82ab17da16a44ca89230582355c00284ef17823fdc22b8181040605bc805800d05b62efc0d48f791762019c14489a31af6071c4b240058052000c00e8021000202ec279826f046e19ac7918e71000e39745c08711006a3a6c27d8bc50cb6075c70e8311159e31bc3c8800b09aa3cdc5fd8fb700260aac5f685a9132a248c00d8d570582235c5bd825f177a3ddc5048c7503522cac39f8005173625945ea895100e20abc7048217068222844b38abc80372f0c804818117823fe444184ef01b100667fb800da0160032005c029006a3a6c0038003170239c472e8bc504de02ec00084f3046e196c0eb8e1d06222b3c637866b07ca2dec11982311e46191400f8bb91c0e0acc3a985a9132a2c8c0058bc3006e012c52780191a723edc00480290002006c05d84f304de2f140018f231ce2001c72e8b810e2200d474d84fb0cb6075c70e8311159e31bc3c88021003a005a00dc4091fed00667bb8f7906060e5c19c40099ce2001c72e8bb91c0e0acc3a985a9132a002434d40179f1a402c17582cb001b0b7c595845700b9002e01480351d36001c0018b811ce23974119826f0176000427982370cb62f14118801f1772075c70382b30ea616a44ca8f230e2213ec70e8311159e31bc3c8866b16f6097c0c08bc11ff213bc5de8f771a7204b4005800d08ee0f247db82f712822c7c59580610009003601480bb000213cc13782370cd60f941198231178a19140c08bc1031613ac27281f50cb6075c36e801f17722dec01a80cb05d200340d687db10ce04fc16b8215124e00c4194400d8052001c0018b81006a3a6c5e2826f0176000427982370cb6075c1198231003e19ac0c08bc109de39c472e8f771772381c15987530b5226540068d9101362f540cb80290002001c05d84f304de08dc3358181178213bc5de8f231ce239740018b810e2200d474d84fb178a196c0eb8e1d06222b3c63787911eee08cc118801f1772381c15987530b52265469c8ff916f62efc7c6860f1f6e0fd2006c1811782085403a85bc801739c40038e5d1772381c15987530b52265434d8bd505e202f2004c07117a9000611f8029000600240008bc5019600341f283d716c2002c5e0400d80022f1400180170052008400382e90032282413c80790019005e000826f0006097c04a8a0911ae00cc49c88c517b100360148bb902ba06ac141400b8382002a004c029000e0ba41198016800300a40038003178a008c5e082e9177a024c53b8233017606241188009003e2ee40008b7700ee08dc035823f0052235c5e2822f0c8a2624001825f019602ec174826f177e28ac006801b08ce))) (q (q (ReplayFast.packedGroup 4 0x2f047fc803d11060b3c1468a992011003e00785bd007900360148bbd0442286431c804e801700a45e2803501960ba400282d9061a387474d800700062e0405d8e5d002639c400581cb031e116c00689950b5219b45f683171af60acc6c88a131c0e056c370400d8052032c0018bc50002001c00282e9012601cc00581cb031e116c0068f79003a00842778bc108ae00d416c8b031fee3c8c7388e5d17021c4474d84fb02e22b3c6378791061a13cc05d8b23002e00a401a8e9b000e000c5c08e71019600140b88acf18de3c8c5e2800105d2024c039800b0396063c22d800d1ef22c8c00e802109de2f0422b8ff71cba1c4427d879105b20c3470e84f3004a02ec009815d02b62e141d089a501ce402c101803f177e047c6bd82a9186e0a5200bcbb900120b6c80583a116ee2efc0ac872a801b00a42778bc101260ba4504839b001a2ee40ae81ab0376195c0f3400d805224f4614400b8052000c00e80210002001c2778bc1178a00d406582e9000a0b645818ff71e4639c472e8b810e223a6c27d8171159e31bc3c8830d09e602ec1378b7b0cd616cc0c08bb900120c1c2d489951646355c00b4005805239c40038e5d00062e0438880351d363c8c27d800109e62f14010801d135a02ec009826f046e196c33581d71c3a0c445678c6f0f22) (ReplayFast.packedGroup 3 0x67db88d700162ef4504800304be02ec0008bb9000a2b8400840058052032c174800500022f1401a82d9061a002c5de8f231ce2001c72e800317021c4474d84fb02e22b3c63787911eee004c70e8e0705662fb42d489951a7204b40048ff9163e2c0c62581a9165603d40f040018052002c5de8a091eee3c8c73880071cba000c5c08711006a3a6c27d80cb000a05c45678c6f0f222f1417482d9061a00042798021003a26b405d826f035616cc0ef8b7b134a06bc11080150396063c6c885a9132a34e4096800d1af61db45ea819703522cac00780fb020a03fc00b81bd0362006200bc73f061a0ab40018021003a)) (q (ReplayFast.packedGroup 2 0x446b8035178a29745db800305f208ac5df4003817200a40008035000e089c174800317822f1416c827514ba2edc1378267015a05bc10189a30412161c67a4003805200040038093044e0ba43168275178a0004014803505d2235c1138a5d05b22edc17c822b177d00060008bb7017609bc5df82b50279) (q (ReplayFast.packedGroup 1 0xd4174800305f60d54002812b177100160008029006a000c5e28b77044e16cc65d8bbe80072f140008029006a29745db8003177a235c0d740038052) (ReplayFast.packedGroup 0 0x10052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800a000008080000000000000040000044010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800a000008080000000000000040000044010000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800a000008080000000000000040000044010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 86, 90, 114, 175, 183, 205, 207, 219, 234] 0x4000800a000008080000000000000040000044010000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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

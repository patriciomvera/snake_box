import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ea1d439865) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xdc5b1360)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x20238440861)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10d613424)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x85)) (.fork (leaf 0x10d18f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf4de2258)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11d88a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13b846)) (leaf 0x2023846e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2022043f871) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c668cb)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x117e2826c)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x101dfc260)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcdd94242)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13666527e)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e638c69873)) (.fork (leaf 0x10a177) (leaf 0x146685508))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x12781e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1d22a453889) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x13583a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfbdf03de)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc658523e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f65727a)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xed5d3254)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0xb5d64234)) (leaf 0x1de2bc558a7)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11fe38270)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xee19c1b827)) (.fork (leaf 0x1c629451883) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x107607262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd55a3246)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13b66f280)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10d1ef)) (.fork (leaf 0x1ea1d432835) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdf5b724c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110619268)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x6a054)) (.fork (leaf 0x1a224446889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf8dea25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x13c8c8)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15224444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xe95cb252)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11be3026e)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x103e003fe)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1386694d0)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x17a2ec568ab)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x114e22442)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xfedf63ea)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc9d8c240)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13365f4bc)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x19e27c4888f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x101147) (leaf 0xf0dda256)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xb9d6c236)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13a844)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10a60d418)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13de744e6)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de39c678af)) (.fork (leaf 0xf21d432835) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xdd5b3364)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15787e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615428)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x4f01e)) (.fork (leaf 0x14224447889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x12d8aa)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12964b276)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1378be)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150870))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x102dfe3fa)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x122814)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1376674cc)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e434839) (leaf 0x148689510))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17e2dc578a7)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12620c09803)) (.fork (leaf 0x13225c4a889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12f82e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc7d8830e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13165b27a)) (leaf 0x1ea39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15a2744680d) (leaf 0x149862))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xeedd63aa)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb7d68236)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x121e3c272)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1622b41882d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10960b414)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x124818)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141852)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1dc39867) (leaf 0x145683504))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe05b924c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1111a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11161b268)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x79072)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c868))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xfadee25c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc4581300)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12d653278)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xeb5cf252)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11a804)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11de34270)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x105e04262)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x123816)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x13a66d280)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1288a0)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba354668c5)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1368bc)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xcbd9031e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12c828)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x125643484)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10c611266)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x142854)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ea1d439835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdcdb2362)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10de14426)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x87)) (.fork (leaf 0x11718f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf5de4258)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbfd782ee)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x128649276)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xe75c7250)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6b8d3)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x118e2a26c)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1025fd3f8)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xced96242)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x108a0f) (leaf 0x136e664ca)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e43b839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da394568a5)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xc758723e)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13065927a)) (leaf 0x1ea3b4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44888d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee5d5254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xb6d66234)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1398c2)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c629c51883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x108e0a264)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd5da4346)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13be70280)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 6 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21dc39837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xdfdb824c)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b5))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x110e1a268)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x73066)) (.fork (leaf 0x1a22c448889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x12e82c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc357f2fc)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12c651278)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15226444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xea5cd252)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb2d5e2ba)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x138840)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x7a0d416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd259d338)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1408d0)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe45c1380)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x115623444)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19222424809)) (.fork (leaf 0x1b22844c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xcad8e240)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x133e604be)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19e27c4788b) (leaf 0x14a864))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xf1ddc256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xbbd702de)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x124e42274)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4548a5) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10ae0e41a)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xd9dac248)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13ee76282)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 28 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe3bc678af)) (.fork (leaf 0xea1942a835) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x12689c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1348b8)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x5702e)) (.fork (leaf 0x1a224447889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xf7de825a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x11e80c)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x12a64d276)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18628c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x129822)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11ae2e26e)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1035ff3fc)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd0d9a244)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x137e684ce)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c5b8a7)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x114621440)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfe5f525e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x120810)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x132e5e27c)) (leaf 0x1ca31452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x19a2b44680d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x12b8a6)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xb8d6a236)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x122e3e272)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10815f) (leaf 0x109e0c416)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d673282)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3cc59873)) (.fork (leaf 0xee1cc33837) (leaf 0x145e84506))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622a453889) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219422825) (leaf 0x111e1c268)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x610a212422843084)) (.fork (leaf 0x10e195) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfb5ef3dc)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11f80e)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13d84a)) (leaf 0x1ea3b4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13623445883) (leaf 0x148860))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12a8a4)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb4d62234)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11ee36270)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227448821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd45a1246)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x13ae6e280)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c678c7)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11762726c)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x130830)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x121892)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x134e624c2)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023fc60881)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf3de0258)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x126645274)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b452825) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10ce12422)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xdbdb035e)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x140e7a284)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23bc678af)) (.fork (leaf 0xea1cc2a835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10de14266)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x7)) (.fork (leaf 0x11218f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf55e3258)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbf57723a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13b8c6)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe6dc638a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c668cb)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x11862926c)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1025fd260)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xce595242)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x136e6627e)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e43b859) (leaf 0x144858))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x12789e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x17a2d4568a5)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1358ba)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc6d8623e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x12fe5827a)) (leaf 0x1d239462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023e4748d9)) (.fork (leaf 0x19a2744888d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xeddd4254)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xb6565234)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x139842)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1328b4)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd5da4246)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13b66f4dc)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1181ef)) (.fork (leaf 0xf21dc39867) (leaf 0x144e82286))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xdf5b736c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2bc53827) (leaf 0x2b3))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110619430)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x72064)) (.fork (leaf 0x16228448889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xf95eb25a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc357f23c)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x12be50278)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xe9dcc252)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11c63126e)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4d897) (leaf 0x151872))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x131832)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xd1d9c336)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x140850)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x102a03) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xe45c124e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1722dc5a8b3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11562326a)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x15222414809)) (.fork (leaf 0x1722844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215429845) (leaf 0xff5f725e)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xca58d240)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x133e6027c)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x107147) (leaf 0xf15db256)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xba56d236)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13a8c4)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10ae0e264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xd95ab248)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e675282)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de39c6786f)) (.fork (leaf 0xf21d42a835) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12681c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x134838)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xf75e725a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc157b2f4)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x129e4c276)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x18624c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xe7dc838e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc728e3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11a62d26e)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1035ff260)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x122894)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021e42c839) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c578a7)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11462126a)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14620c11803)) (.fork (leaf 0x1722644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12f8ae)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xc8589310)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13e84c)) (leaf 0x1ea39452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x19a2744680d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12b826)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xb8569236)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12263d272)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x109e0c264)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x124898)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1418d2)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfe1dc39837) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe05b9370)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x15229c52889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x11161b434)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2102202402803004)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xfb5ef25c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc4d82302)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12de54278)) (leaf 0x1ca38c62865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x11e23445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12a824)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb4561234)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11e635270)) (leaf 0x1be3746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xea1941a825)) (.fork (leaf 0x1422744c821) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x123896)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13a66d4d8)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da394668c5)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x116e2626c)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1005f93f0)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x121812)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023fc78881)) (.fork (leaf 0x19e27c4780f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x125e44274)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10ce12266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1428d4)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 29 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf21d432855) (leaf 0x14267d284))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdd5b324a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10e615266)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x4e01c)) (.fork (leaf 0x12223c46889) (leaf 0x14b866))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12d82a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc05792f0)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x128e4a276)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x18622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xe75c738c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13783e)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x102dfe260)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xcf597242)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x13766727e)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e434859) (leaf 0x148689288))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3945a8a5)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x113e2026a)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfcdf23e2)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc758730c)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x130e5a27a)) (leaf 0x1da39452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x19a2b44e88d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x11b806)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12163b272)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c62cc51883) (leaf 0x153876))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10960b264)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13be704de)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21dc33837) (leaf 0x145683286))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdfdb836e)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3545a895)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x110e1a432)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x7506a)) (.fork (leaf 0x13625449883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12e8ac)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc3d802fe)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12ce52278)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xeadce252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb355f2bc)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1388c0)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xda19416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105603262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd2d9e33a)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x139e6c280)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 16 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3d877) (leaf 0x14585a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x128820)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x17e2ec5b8b3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13683c)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22e44c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba15429845) (leaf 0xffdf825e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xcb58f240)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x125643274)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x133836)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12581a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13f677282)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1ea1d432855) (leaf 0x143856))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xdedb624c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10fe18268)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5d03a)) (.fork (leaf 0x16224446889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf85e925a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11e88c)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13c848)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11b62f26e)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x103e00260)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xd159b244)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13866927e)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe3dc024e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1622bc568ab)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x114e2226a)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x12222408809)) (.fork (leaf 0x1722644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfedf625e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x120890)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e27c4888f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xf05d9256)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xb956b236)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12363f272)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x154878))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d264)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xd85a9248)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13de74282)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x146685286))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe0dba372)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722a453889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x111e1c436)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2402803004003004)) (.fork (leaf 0x16e27c4c897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfbdf025c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11f88e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13d8ca)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x112a23)) (.fork (leaf 0x15623c45883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xecdd2254)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xb5563234)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11f637270)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xde19c17827)) (.fork (leaf 0x14e29451883) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x106e06262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd4da2246)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13ae6e4da)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xe65c5388)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de39c678c7)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x11762744c)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xde13c1780f)) (.fork (leaf 0x1762744d81b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcd593242)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13f84e)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf45e1258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x126e46274)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10d613266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xdc5b124a)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x14167b284)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x214c2f24493826a0d32248c67b0e69123e404880b091b0644446448b90ce20d43fd887689131b5449f86d8890f1e443c9825088ff1b9436f825488eb119437286ba88e322342be892b0aed11ae07280e704a511a615782ad049d117e6888d20868b0d145b7445d868a2db222dc34516d511661a28b6888af0d145b3428b85162a1222ac28b1505114e1458a8088a30a2c53f444f851629f2146c28d14ed11361468a7488970a345394449851a29c2223c28d14dd0a3e1478a58888b0a3c52b4443851e2952220c28f14a510f61478a508877002c5244439867a27ca21bc33d13e110d619e89ee88570cf44f6442982d22742179c2f31381109e17989be85f70bec4d9436f85f626c2148c9a306de0a444ca442586de2642211c8850a2d0fee440849a87a7221423f426f910609ba136c88304d9022e441808a807b21fc01e43c7912a213c33f87c8875b22342be89150af50ea6283857a874b160427a8550871f0374444434596c600045b243058be617d42fb85f904aa1bdc37d88a485e3063444642bd80ea01b214ec9c91396020e24c808311210a3e5268277149d0a365358a6d026f144c44681370a2a2252145ca7904f629ea144c4bf111d034e51c8a371416234450640c79442031c511400b801628cc5108a2302d6002c15c833d1466034c4f189f31406002c19e81691466034c51a8a191436282c50689ff13e20e3c4f0416b919e27da069ca231442276446489da80170e94069833d13ea0ae44f3830513ae0bcc4e3816b05160a34147829d0512002c68f8d1d12ad002e005896485130a244b9429d857a25f2147c29d13150a36147899a85170a2c4d5416b85e226e2069c33d057205a417982fb140e28244fb89f313c627944ec89db13a627044d980d305220a344c98995131e260c0b5898081a7268c4ce899f01a60d121d2c33d057205a450e8a1f141628341bb8a0313e627941c7c9d1139223144e54377941a282c46689f686df0dbc4bf825713010dbe1468982868b1354444433d93d209e44f542b982d20c144ea4169867a0d1415c8291051a26944d3899f132626544c7898302d226021a2c2fb13690cf617989c2860b0c1417d82f1136d0c1617989c485f726b400189ae85e726ec13a89bc85e30a2c15c89a885170a3c1458998851f0a741478988853b0af414e897a857b0af41788d1d1a362552178c00b12c50af6144897085730a2c148899685170a3c1458986851f0a741478978853b0a7415c8d1b1a32254a15cc00b12c10a76144896e85230a2c146898485170a3c1458976851f0a3c1488d191a2e2542148c00b12bd0a3e144896c851b0a2c4ba828d051e3454689894c851f002c4ad428d851225a2145c28b051a345c68a894e851b002c4ae428b92d60a264418966801721fc4ac40098012243c00542838012243400542818012242c005427f80122424005427d801224040054007801223d40054005800a22d4003427b800a22cc0034279800a22c40034003800a22bc0034001800222b40014277800222ac0014275800222a400142578002229c0014255910a22044504253910621fc44f42519102221444e424f90fe220c44d424d801621f4004424b801621ec004424990ea002a123c863001508f6430800a846f205400542358f02002a119c695000d087e3498006843b1a44003420b8d1e001a103c68d000d0816345800684071a1c00342018d0a001a0f5c683000d076e32a800283af194c00141d18ca2000a0e3c52b000d06f629480068377149c00341b98a4a001a0dbc523000d06d628f80068347147400341a18a36001a0cfc4e70005067627280028337138c001418989c2000a0c3c4df0005061625b8006830712d40034181895e001a0bfc4ad000d05f6255800682f712a40034179892a001a0bbc493000d05d6247800682e7123400341718916001a0b7c489000d05b6243800682d71174001416988b6000a0b3c00708b200120b2c00708ae00120b1c00708aa00120abc00708a600120aac00708a200120a9c007089e00120a8c003089a00020a7c003089600020a5c003089200020a4c003088e00020a3c003088a00020a2c003088600020a1c0090882002a0a0c43d001104fe21c8008827b10dc004413b8856002209cc4290011049e2138008824b1094004411f8846002208ec2f3001104661788008822f0a0c002411385020012088c27d0009043e13d8004821709e4002410784ee0012082c2750009040e12980008203094400040ff849e000207cc24d001103de125800881eb052c00240f382920012077c147000903560a280048183050c00240a18282001204fc13f0009027609e8004813704ec00240998272001204bc10700010256082800081270404000409181fe0002047c0a1000901ae04f800480d30274002406781360012032c0970009018e04a800480c3024c002405f811e001202ec06b0001016e032800480b30184002403b80be001201cc05b000900de02c8004806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x222a0b5c44302d629045218a39146e034c21a816b1482034c51b8a39148613645118a2714220bec14489f6886b221c07688891442289c50882fb098e27da0b5c4d3086a288c510816b086a288439084d30e260bec50989f90856063414e842706de190c212898d1172263a390c4351442134c4438a0d14221c4c17d416b941628440b582fa8e2702a44fb47039846184461246ff850a0a1c12746fb911a056409782f08c8b2af42c48abe89ab135444944718602093a06fc0df11110ea644685810751068e44684710346161412a46438df6268221ac435145510062008ce48c03100467144d3886a28b214ec29d139906360c689dc899f079446d81e888f72c2c2fd8b0c8877308c3a48c24886f2c2c3008b0c88531afc3fb888a87772d241228b4686ef2c6458588f316190d465e986e717a902d644380b7119602d219ec80b0776225215cc13506a9015e02b847b11110aae36c84890d020d4a0cac19511190a3e12286390c76223444483c300aa0bc2146c1310c722232122c88f051a0914321888c851b1914444428b8242079a137c2d90e9222420b4c35111290486090888a818f22541aa834d02161a0413740c38a1217d42f440ab97a60aac5ea400b8dfe1c0c145828d05e629a414784370852002c0b482b9067a292451b8a4b13ee0ddc06189f7147228dc4e489cb0156133c44340c393a2279406389f7147228dc4ec89db0186134c44440c793e627844f88a051432031c5174429885227fc21d80d3142910de21d80d3086e2864518800b14951c0e29c8a928dff2a9454a44458a722a42179c4450dfe10d451882f3086e286a37fca47086a28ac5108a23148a28e44698a36886b0bcc50b8a1506ee0bee14889fa85e70a442148a00852310d437f870305e60bec37d82908e070a744e746ff831a277a37dc6fb1112267423d899e8df7267402b899e8def2d540038b568deb2e3c0028b908dd72e743538b9e8a47314c3bc8c50880b10144498cb70ff232d2202ccb5075632da200c40119c2101466f44019126148c670840119bd148e29188988dd334041418d02887334240048d0a886f10a45028439031a0ae44f14429886e1ba414e84288dd306344f0429d93920a74443807f139514e64458a87111e14e454446d397021a045c146cf91260bd424d422f8a2218e42f64191961608bc586418d93b2129c4ed409b911a063404d81908d87119c3b5851e8d6b09e412945758bee17d423f437999320de464d41a3911a15d40d185768d2b017c03081e28d27023c03381e288031004348c40511250fb61f688988a9b1534445468f8a72223a202c83b080a2262346c1bf0382093a345c8370f0a20aa344c62f1115134633f873e8817102c10c81e488fb134411d80ba80af11f402b888c8d0f0d7c1b082528d0b0c54189824e8d071bd437f82548ccf224433387670e0e20dc335c721112119863d8889284671cfc11987348cab085c129465399321f6c64d465192421d8a0f3c1e31182079a207c40f04c21ea419743ab8756225a2bac5751119193644b839d11f60e5a314c35711be0d42312c0e304aa0014235440791220b7420382610585166e2cf859b114916762ce85a3114912c638b84b08c271a7c128452399be3384291883f112118463ac875304a9183e46e81928c0f181c452460d89ce208a2f8cac315b1086e585821b1619038607088888b9f225c18383b70b79173633f880909b5158617b85608b97225c18383b90b79171639f89190e7913f628585e486ff0dfc45141bd837a222a0cdc19b09f9170e4458517037a17b22e0c535073313c42744395912e0e5448183988a8f225c1db85468b7b0e5444b4593912a213c24387cc8b23332413f8cca846705fc119458f85fa0fc22c6cc9919361f843f182548b1722242c1c24101c513e6071888881bb222446380dc806b00d427c44e589ca225a2bdcbf7181509f662e827d18bd159667585648adb23fc1f743c585fa0fa2139c3c504e5159e25e888e8a37146c67a45658a3633ca165c2cb1121158e17b84b68ac30ff41f8455f8f9e22522aac20b043e1ad22a2c2610a89151e17a83948a8b19ac44941b7911615340db854a837b06f40dc85488a2f145c44545438b5a13a225bc899083a12da289c8590a2514b6294889685970b2447b82ca8a57095423f86990cb21aea294c88d077e1232293c5830b0e22921d7c27f075d149664c836319350ebe1d1835b075e0f22291ccdf081e3382290c6db122a1b6228fc6b712821ad228ec7551149146e677828119e1145e0d081a30a9114562e085bf04a1144e28885e489cf1c4c27344ad8e16125442982030bd606d412a41ff826e07fc25645078d3612d227ec1870a9513e6255888e89cf1c441284197832e2232272c7f70ffa224c17e839689c71b8437188a489c3222c2a5892f0a91137e33b86d089bb0cc447b8332896f22640e184b6846708cc12a44db8da6250436844a98fee1ff4254889289ab199c41b87b0897f197c35b44b787fe0fba25ac70b0ee61d8a259c5b70c3912c638a8250895f16dc44c4121824213f444944ad8b6e12521f5c3eb113110b614082dd085912ae25e88868117129c04544a985ea0e6a24fc25508fe19c436c449b91260cb419a80d506be094a24cc88d026a0ee41784497911611942c2855284071cd4101873a892b) (ReplayFast.packedGroup 6 0x942307c65f0ef1016e02c805b0179020604080838106221a238c88d0c1e12321cbc39711ce0e7a17fc2ff08e1213642888948ac3158444c48499132100c0e483ec908f07340e5824e908b22641ff81c507d120fe12e8258861f0c44187824e907701f416246298c5222523b7c2e50ede224241ac911110e0bec3b68767016e1ebe03e88908f571e343c782508bfb138c2fe847e8f4b1e3433b87788cd722443b3866a8c63223c29986230c39122e265888e85071da4141863109151e7603d80ba8f1731e4645445198da31242284783984e30e23c0cbff18311bde5ff8c128deb2f645f746eb975e2f0a374cbaf1791115e22b86ea8da72c44593468b96222cb232bc51915f5192e5738afa8c872b9c58044f389e62b622e0ca9b156910f621e8aae8b4f2a6c55745918b221ebc614459188561eac60a442b88561e94600442b87761e745f843bb86de1bdc5ed436f86de1bd45e2436f8b220dbc21583bb16f116463698bb086df16441b7878b167d16462a187831651150e29c8781162514e628c86e915f9146628c868b15d11466279865715b513ce22785391589113e21e844f15610af613a801308d20af221ec405087a2a72254c4a9112d0bae3bf82ea893b14ec3c482770a1a13cc2a1448584ee1e3c2df85c083ff129c12281fe88ab192c242444790be1462219c8730b4d0bbe439849c811b0bbc046404185de010201fc433007d0a461488454853b0a44513829d0c8628fa202c291088e16445144401880a10023d8c7b108011ed620287b4905f1ec43da482b992e329a414cc95194d209e64b8ca4904b3254652482398e6321240ccc731905205e6208458902b308461a4801983e30d23fecc2118651fbe60f8c328fb32fdc60647d3979e2f923e8cbd117c91f3e5e88be68f9b112c5dd434596660d123e5cb3506891f265848b1c8f8b2c1c58e47bd96122c7a3dccae115e5002e0058ad088ab289c223429188aa0a444fe445593f2284a21cccf90871113667b8438888b33e467e430d99ee33f20b5c16b1571002e0b5800b15750bce1868a9e82d71ee42228455089a05ac1798a668f730c3455147b7861a2a8221cccfb0871146e676851a8803337420047b599b61002300ccd90c011ece66b8600880b32cc20247b19962101222eccaf08b9148e656845c88b732ac22d4459989e1162229cc4d08a509f6625827d0a46315a13ec27d18c51ebe60887ab97fa1e965f6879d97ae1bde5e086f58da62eb2225cb7f089511265be844888832dec22046eb96ee10aa369c3bb0dd61bd45ba86d317091bd637a8b928dd71bac5d04345968a0d12213cb43084d10965a0842488af2cf41b743bb8f16115c37b8b3b07762d2a37bc6f716b11e2e5928783961e1e0657c86e995ca1a2e56b8657958214e6556844f887a2a62223ca3d053910f63218539089e111c52f8a3b087914e629c8a8a8c8728942c8c9f9141d06364c7818c88bf26340c6443988be10e43748d06887310e4687445f88be16443748d048b2310e468644058b22331c2028cbc8b231644668445d88ba33142028cba88bb1644667445b88b6330c2028cb888b71644666445988b2148c62d445984fa319a229c4530a463162229c27d18c91146228852318a9114613e8c608897112c22886d31719114637a8b9a88971bac5d444498892112c3698b8a88971bd45cc44498dd62e9a220c44108921b4c5c444498dea2e5a220c6eb174910ae21584410da62e1a220c6f5172910ae3758ba2868b0d1421583bb16a510ae37b8b60884f117421383bb16a1109e37b8b5e884b116c21283bb169d109637b8b5c86df11641b783bb16990dbe37b8b5a861b0c34229816b14c6112a186c539151d0a7614e845108921104530429d8a722a320c6c42b031a0a74213836f084a190a181c30d112a0c0c3c588928c9f32fc19e8cc08c4b129444484a709421892084c27702b204bc084458f80021a8c33c865680db09d4039806c8aab1314447443584ea0294044806c874b22641fe858e873309dc1cc421f8d162262105c3a51115038e105821f086a155201cc88900b600e4071419b8336222a06ec0dd01c1137626e8892814709e405145778aee22322bec57d11190fbe1f7889887cf0f9c44c43f187e222621a6c34d1129001e003864e8af315e444645538aa6222a162c2c511211de600086568e9709fc40b47498f9622523a3c7d311291d163e6889485030a044324697800a1a5a3a1c7c9112902ee05d8886884704dc211425980020962196c32d11251cb613b810885870b0c44842c7858e2242164c2c911210b3616688908a5f09ec297472984ea01b205fc0bf110d02de05b8886817302e444340bd817a221a019c2570065064e0c9888c866b0cd444943318662224a197c32f11250cce1998892869f0d3c44a435786ae22521aac35511290d4e1a98894829b09ec0a643c984fe0f220c7c18f11190e761ce8896872f0e5c44b439b8736225a274c27709d10e7e1cf88968e4f1ed4449454f8a9e222a2a4c549111515462a8888a8a97152c44547258f72224a391c28310ed1c8641488988013002443c47139046226230ec61d111d135e3d7889289a720ac44c446d904e2262221c8251131036e06d888881b3036444443e987d2226221fc4d711110dae004843e86cb0d941b588a2886b250c35d42fb88da))) (q (q (ReplayFast.packedGroup 6 0x1dcc05e8037071e13e408c84a706ba2254427849093430454196499f8d3e183a33ec67b0cfa2254146834c933b19f41a6499b8d1e0e6a4ccc2a91145265611d81e089c30bec270498b92ea223c438842f08620f3c1ed83e107be0e2c4c5872d111e132c264827704a204544ca8892932f129c07049958e1626524c5c277111e02444cb888b1316263c283499783c6078409d809d01ee131c25e84cd098a132c2648887111209444ca88930746228c4b48119023a0b4405e8253006e03840ff838e89a31dcc26849958cbe1a7c3d249938cf619f41ab49918956223a4c7c76d0ece0b124c6c4cb0992184a4c5c5450e16223c2d8827712e222340988895099613244c4c251090e19ec34f8778930f12f4266805a92e325c444749858122094c0888117092a0cba4c1c88f024625c44464981897a133446480be909b04c44264495826e20e444785b10e16214c4168785112a0a3409984950946122c3d5497f809225f612082f092f7218c30e49798a6615424bbc4c5111125d6447887100fa221c3b5850692e7213c41648c9897a1314464888692e318e4318496f820e045c19a878506ad131e26584b0815302a4263888889cf213c273882c92db0d445ee496b83c203040f2496981d203ac4514849822e094a1e2c89907fa0f12342c89912d20c54424868492d3226420183ef07e20714234484988d22122172c2e50d3619424b3c0d3080a03b4510496588060b12477c76d0efe1d8a45cc9210c3921e63d5860e8d3b151434e87788c9f21e432788ee90f3224c3278c931056253c43c48b78c9e22e240bc64f10f11ec632787b08ee31dc440b4451916e1dc4228445b8c9e116a13ec77104f91ede45a87b688af22cc22b4441916611022a1c8b5031a150c5964449916611223e6c8b30f990bce45a82f282d722d40b5442b831a22cc45a842b18250dbe45a88b3031a0dba32bc8b5031a195a29cc8b5031a14e21ddc18d116a22cc1dd8bee887b063445a843c92c7063445a8543164d13ce45a818d09e5113e45a818d089d101645a818d0809034e45a818d01a5146645a818d0a322c023dcc00b0f7120be327882e8803193c20047b58c9e1ed222ec64f08b9148e3278522904722dc4114819916e2062229c77108a511663b88c4308b1258645b8c6e8cd322dc63845458cd21514448495f9126094c343895d84be0cba405c80b0b79231e33c88c692b70ee409882f092b3044412949259116154c492854c91cf063c473819692af225c1df815b0b792556585822d161909ae135873e92a7224403e840d0585254644c85b710a61c4a26cca3909b228da0f4c12109f607a24a7cca11946194c6448c8c929b32643f68c9a9287063445a844f0be213cc3228aaa8173221c05c88c10179250609a8194927f2f1c5d58bb29273193c64988e910561ed429189338a361ecc2b2892a925f179c49985e48d3b1a6434e825086e71f6c1b98894925318ac03e8886801722d454a8929001522de44b8c69060631aa45aca5b02422972327c64f112d22ce45988b711211dc66238c45116a1dc4443492b99fe10e2494c2f302d50e861db83a08e7b0edc1a642018402087439e4047808e00d401947ed8fda1fac12a466f85c20b8c45144c38cb219bc3bc40ed947203b451b44c18982130c12840ad815e02b416241eb840e07ac39f492390a621741f84917843a080439f491589de152a022c035008a00ca486c67f0fa91fe63fc890c921f222c3fb84fb09c124361d588929217097448442058d72081435b490984d20962481c11705be094a440c47f11020952282c88d0b0214141d6490188fe095433286be915722ac35f42a5854a094a47fc88b0b0213d410589130aa523ee1d188a291f3160412a48858e6a221439f817f04a923de42988f5894a1cd2477cc93105621e4474cca1194614946438c8c91cb323464e48e3957a06c455f48df96161814586445f8c8a2aac2d3429d82560d52148cc171855034e14880d30539063622f82fb031923765d98bc691b32af42cc8abe91af32643f68c9a807702ec01d80b691ab0d7444948d3912a05a447c835491a3222c27a85990aa1233e63d8c8c919b2b8c57548c981ce2222304cb0b0c122c320dac5eb036a1792463c65d0ef1231604380a28daf1b5449e86d6917f01240c748b9912a322429288251922328443c48b796e215145b948b5988a1dbc62348b396e219a45b9487789421cec0c285ea86bb0d7443b48b18e7e05fc39a48af8a0222b627584e88bf317cc2fc48ab92261af22fec5f50bf922a62748250914f06bc1e448a18d1e222a2fcc5f91149227e60d8c2e80df01bc394489d985e30f244dc4a304a12216338873f043a1b6a441c47f04aa19c436d48818cca1aea0bac54b02ea154243fcc7f10fb3244650487b84de094a43cc82f0a46146c3d9830d0aca113243bc35b114521d62fb8254876b0ed444a487395d62bfa1cbc397112d21a6354852090cf11e42e643b586b60ed41aa46918bee12842f5417988ca1ae40bc854c8823100c1f443b187620e8c1cf41f988221a420fac1f503f20bc2331c33d077e1b42301c6630b1d17f628485ec81fb11fc30185fc81f703f407d88a28a7b14f429d825090cb172c44648638a6e14d4128486182621cb2339c53507310fee12a847f0ce61b6a040c89101020fea42fc7870f12) (ReplayFast.packedGroup 6 0x272e3b3876d10a20444162426584ca0962249c895083a124a208c89908d210424e4c3630579019603280691026028a3a6c43b185514763a6851c938f222c2c084f70aa124565858229161923ce4b582528f93210414047bd8f921ef45858b0d160623cc57b4819912620e433046fd97a61bf45ea47719116095c019825105f62452144c289112519a63b8866888b31164334444188b22062212c4250881208e0b58acc8cd319a4411444b8cd23202224c4491166112c5de49c588922ee2319c449176d114e61f84528477222c11d8633110d15e600a85789387221c073836301790f6e38383da93832244206883a917322e4447495b82b2256a17cc2f91215180e3c3860290cb14cc34788648f4b1c443d242b9912a107415c42bd801a0af2484c285121126ae38a89aa81270e0c049486186162182473c8e7111926fe2d684ef0a6a13a22e0c7b70b811e763ce8886937b222404380de937709dc12749b9909e134a41ec83d08d926de429846c87b721bc1ed46bd88c61af24dac67f1129242618489088afb30f42294579861e24221d5c5850af105de0bb816f0af90a26197833502420eac2a540a981520a2444349b39112037c45d80e093631dc440c49af85f602fa4d6c6531129253e4a7843b112122f644480df117a13e2409c05f00c2079222ac45510252586615827d92c230ec13e49a9957a167455f49a7957a06cc55f406980ce023c0f2406580ca01a40f248f98b0a23e22dac5b50b6609420e3c1c704a92316010801f00321954462494f98460b7c612492b912631d463d8c93105620bc28d892b0aca1ecc4a78522932301944c8489d9836227422949a38a4a163444a46e797a61b9c5ea499d836e11fa47ecbd311fa2f523c1c78308a11a8644785330c721872309c6a10c25266e63b8c7a932301a40f1498b90e2223a48dc88f123618724c2c89506c204b4469498395ee11ec57f8b1492cf221c506896690ff148c334887e92ff3284291491d923a12d2462c46b1189195610a865492eb0d34085835492e71c243868250851b0a34147496f96162c3421b860b11491b3e449840d04be1b3a1b2c0e901d60d9423548fb874e23ea1bbcb1b06ee2bdc57f421f909e087a48bc8df0c120952465c4c5111d0dfe64c8c9b06f20dfa463c38b070a1232461c48712e51ebe25587670f5d0d8e05280a7049d024e1b18381112a094c3f08092904330bc65087f5987a324422987238cd231fa313c6270fea1c8a40dc7670f5e2142333c07d0ccd1f6e44a83b90699131e44a83b906a90dc61b887db1129024640d8091098d206e44784bd110d19ae26584c904a11336448825f097d076e48b85208123208440d809104ee223c1e783df03b6132444741db8996133412881db0cd621443b986508cd701f403f866a81b7036446580da90f3129c39a486182b22182428c76d0ece0b223a2c4cb111d1a263b98734898f0f7c048888f04ee131c26584c904a20f3c26684e68c5f16dc2c9c8531059139e35186770ef1133626582770992094425e88870a8a197425fc891059a230c16344b384be094a041c63b0bc901fe03f8082892b1fb4001825287b716c441e882c872325fc446433b8b6e214441641698096038208ec13106990246447809110e222443b385068127000c12a4091911e21c42178431079e0f6c1ea83e107be25d44c580930722223c2658277099209442628889098e04740b480910d3e0cec34f865f0f490cee19683330a8a0cec44a8487024d05a644784cb04ee1324128869f098e05a444784cb04ee1324128869f098a133425e84c711921254447888b0a66139a24ac981007600dc44588ef0a6612541c78245096505a64458169134616c44d3416984a60444083811702d20cd433d8878824f19ec3bc411d84ee094434f888d07660ee444a8679090e26ac463869d066a0b141968117024e047404880d51146094c0d584be89cf223c344867c8987030c12a44bf911a012411f819684c320e44164093931625d44478871085e10c41e783db07aa0f84049839304c1125626582770992094425e8887099a18bc24a89810076224c17d876d0fee12fa24ac623022a2652238c7730b99098644580930d4e09dc44782610e16222c4c186a7111e16c4238888f1116260c13b8091092a223c44585b112e112560ee85b1098a132c444896f134a26a412944718e5a266c4298985092a2224001832d0576264425e80e7099a132c2648987017a00dc4b8827704a2223424684710262091434888950bfa121c261426184c2024408a899d11250986447872d03c2214c34485b70d4e04dc3858277111e132c26482510b261874299888d02622254243867b09ce1de4130874493571e344cf499d8e16132c264825110f219ec4ce467d911e18e42db861c8b2709dc1288137051a19f444a8593090e139c3bc82618f3e224c130832c8987130c12a49a980b226024b7c111020e045c4b78335069a20e427349a7911e18e431849a5911a064c45d81949307223c4d185b11306043439649a3821a1cb404e81e29337131444740939116223c25e88870b6e266c311899501260e6a4cdc88f099609dc2648251097a1314266899b0e16187412289a3073605644b8888c9347268c3d5867d133d268e44488870e16224c08a81e303c20cb419980f70576044407a825308d6)) (q (ReplayFast.packedGroup 6 0x2bac3218a2c946730746174a278d0218a250fc6e906a2297222bcae30a721b4c517845693cf2c2c5868191144d272664c8495193520ae225892b19221494650882b143d1f2e0098015139116ee0a885bb13cd11263e58448868b0d1422447cd8f961f3228dc3450f99111628d8444861b146c18647d994661f6253aca33181128ee5198c0682d705ac51d44279662109a51acac9146929be53788988d9f131444744f789ee222a20ac415113115e600885788d3b008400e86ce829f053c0a8869c94e712e444749f593ea223a4adc95b111928962d987890a1e19ca136c68104d926860478a2486fb0dec1be846a92c722244b489a1114501ce03984348ddb1bb464d4083894a020a131c3ff07d109661318258916b11ac1c74071810a01c222bc96308ad17d62fa8c9890ab215445a4a71962a1a2a410cc0f182d150e6078820884b150c2124a6f87fa11a443a45ab8a1e16ac2f44a1d985e2872536c6e508e61b7243ec82510f929ae2f886428acb148c2b24a3d97be28f2534c2450c3928fe3918a3e8dab11ec58a46019446034a2b2c40108b6146c30084450aca10e22c6cc2318550e0e27186d48703326464d858d07060e0435a4a6784820362520cc91127220ac63d8c770ca62902532c57d0e4624e2377c44b19210f4e02b83d287eb2f4c5ea86ef07e925b64b68a3c94c72f1c52e4a2d945a086c58a4a61965e109a4fecc9913fa326a52fcac7146929765ee8a3c94b707140e4824e93ef1dfc32845f593ee326a297c5f50a5d28762be8a1c9043209460d882094b317c457646fd8be2192a37ccbd317aa1bf437c88a494af18042b24a55976a2f1a529cc1714a32f7451e8c02949f08b40028916945b2bb451648219042205a521c72319aa290a516caf713062bfc5164a4d980631ec525cc1712c1292641b882c948f2cac2124a458be22bb457f407180e21ca2521cc911483328450fc52312652876412872310fb21f440b49f787020e0c12949f388c61ae227bc58109ee153a2bbc5771119268611f838e9293225428487e30e9123c64b488bc91b711ac45e48b791260ffc4d04415882a0fe61fc83ee8deb1bac37a40db81b622223f0c8950cea1f8245ac641001122ce44785b70d41208e08a872c88df16ec1d4c50b09d10cc6198889283470ea4446825508de068a3f0c7e10e911f76097824e845b2c2c1168b0c829b09e412a412d825a05323d9c03511e11bb63ee87df11490fd6376825487e322641fa841307e1193e44a8c87191a27ca2c8c7b30ac9114650f844b0c9e22dc4a4418d943a27dc46d882308a222cc0c688b50b2230e2495ca1f125524e650f89389287236c4fb8942947f287c45b4817943e205a37aca1d0de9150e4fb88db0a851f6650e87d88af728742bd442b943a27dc46d88230855195e4fb88db0cad14e64fb88db0a7110f64fb843c92c727dc46d896289e727dc46d84f2889f27dc22740d393ee034a2f8c8db0be1146646d89f70a311ee646d87b88017236c0058ae115e9146e50f851a8acb287c2b24a3d943a2fca51dc8db15bd28d646d8adc946728745fa4a318cfe1d1a478c043006521d644c83f111e20fa21ddc5f510e90dbe46d8a1d13ee0dbc37a88fd077524ce50f87b5126528be10d8af68fdb27f413c87ec945b2c5c571864a93ff27fc515c83700fa2242514c8db13ee2a542794a27844a228a345c68b0849280608a8a00944b045c510c0f504a50c8e1918327058923f647e8bbe943f339c42e8ce8943b2fa43878bea86ef2c141bb422d845a08a412948db95a62b542dcc5b9111d0cc619a88db06610b3661582cc94371c8c64846a58d461a9412846d38da6115a50cc9f71112288c076844e928b1ce44a28736942f09444b9877892cf0454084440593ee10144b349f7815227da50ac633179521fe2be887e8b5f16b42d7825089b3046c0f14405880a034c26c8a22942723ec1cf4a119126094c12f849a941f109458a8b2a859b09f463d4067858a019c16644259046109222bc82308ad109e41184268f97208c3e5434590460d121b7c82306dd0eee41183ba8b271c2c2c94359826a0d62505c50f026e142c3ed888c840b1fe41028a0988ce222a503c89910de1c2c3894a059126046c1b08332919b2c641bb847b1199280e0018686940310340f049ff83f220e40f049fd86e20dcc12943038606225a1d5c88d08e60eaa4fdcabd0b422afa377cbd30dde2f524a4cc7518f512561b98494838f05d40e385508e8722543a189490e9127e63b3869b0ca127d62d4888f124225c24f9cc9d193e194c63b878a854b326464d87e3012502ae5e98bd501560a924f8c2ad11221c3c3b387730d36194444749ef8aa6244e48985508c43188431688a48aef11cc2c2857693db001412a449586e212524f5c09f06ad27a606a8334918b01e4462473d8e7a22524f3c147029614c4278850b13a127963c7839893c721bc19d49e1912a04d43ed42198432084c45149df826e1f6a4eec08711791a0e5e9868317a9276e4eb84e893b3143c27449d593aa22524ebc1370a16143c446889507860d324eac3c30925274e0fc83fd0e41208e59c823b166d05ae411816b11d62aca0b5c16b159523ae55e8abf155623ac55440939932024c64d49d18f5622a24e7c1f9106e0b2207bc1e101ee078a476c8ed03bd273635d88350d7d) (ReplayFast.packedGroup 6 0x8ec129806305be132427c85c5048a19dc4bd471f8cfa221c03e822307be0f3c4c582c90eda141a38ec035130119f625e888e8183223c29980c10cfa08ec31181e48d4711ac23e44d5897a223a1dac0990142239a1d4c4c5111d08ae44784c51111088e111888f0456132c28a4223844608ae33b870b13161a8c3bc871f0969088e445888f097a02a426284c90cd6218c27482230c460f6c2ee88b8844713a413b8889110e1984385888b079e0f541f0888f085e10c4483898b04461f2c42984a714161a0438e4223849e088c11d88b90c7222344ec8a9d009e22541dc85688447221c03e81e512d613a409b888909aa042c23580bf017600d417082530456088c1d489d911460ed4446410b89d204dc1d489d91416223408584c68cc3198453b888e8e3b20b438e87388cc3000444583d5120e198440e883b01fe223c264866b10c6282c274483b87be0f3c44784bd110e20ec4c58b3a907701f416246619116198438583df079e223c59e877305ca20ea59ec88f097a221a59dc76d0a0d19862a2825d0cc22ce63fb8892966f09741964b35813a2692599c38513492cc602b86d08b1f132c264848704a212c42c749898e162622597c2e106b901be042806e965b20e43d5882c9507132c5414b2b845e2252588c8510a0d193e28688a88acb321c63e8c8d0c9e328c2b24b0596222262379c98b10de21d2378c88d077e015456f43058de61bc41824ad195d62c144664a85912a2024542405f80be018c16346558b1206a4446412d8d0e094c32a812c881310245684b29912a04ac4d280f306a51b5620287b71566297c57685190daa109233cc5230cf1220e445853311fd0fa644c83ff05ee0fa235ec6e50d7914e629c88828ddb1bb464c4a6791120224533468d809e093a254c3b909510bfe17f868c8bff17fc07e4933912e0bd41dc839c92272eac54546798f6a24cc2c888710619154e44585270a66154c31089128aa7222c29985270aa50f2615483c88c1f19e43074ad7860e1f6a394c00d08d201dc3944a878eee2a1a471cabd157e222c322888d11c62b5a593c09901422692592c5b70e252c7e2db8afa963b22644278a06962b06c42a640f191121a1c1ae8049047e03c41c74a2f8ec628b6351866a905728344438889144603b422b468b991220ac44a45f18b721a82212c4050f6e2acc52f85a70be228b45718539084a28bc345492588ca2492379c5f90de60c12589c1150dfd2c4620e83ea961f1a1c584c26706ad027e54e809e86f7226441b837a8543279c150819086f71eac221437586ea0dec4b44b07911211ac1298085117927a64f4832c96032b243b848d191a2093a53bc70114ed027e079809f03310b3e16b82ce91a3296c1b180708417082c468848c95fb046c11481de95f7222402a8a69071d2be60368a9c95eb129c4a24569848a15a2579c0a700652ba60e18af695cf15ec3f742a78026005c1534ae592b60d8a4b1ca5b08210a7644a896305392666121836a854f0c5454f419196162c340c8822d044a0a9c4cc4ae18e0229da56fc2410df515fe47c857e91db08ec47645858b0a153a2a9c6210aa52b7652d826295b712e450649678a1e26fa058c0b30161019632a806504a506fe0df8966816302c40ef468d849e1a344b344d591261fdc278878f09a926de44c85b7136d2b6644a8135098d07f60fe81f303cd126654e824f00a6126256bc1a904a520f644c85b1107906960d288a295ab09f45298c2a91db23b44ca421f91321c1410f42199146086411881e495a703540ef40d994d20362568c22b03bd2b3e090858913dd2b36120849891cb2254644852511c92b2e47d8332873f1fe41cf4a9d82b62a72564c7f907352b1e04f80f3134915a609b856905e12b1631189949587188c45c422b8456089c129496386ce0db44b14ac188be2a5255dc6350c392ae66548522956f04ac2634ab5825606a447349378bce24dc2f4403d85f600f2036c1c900d92ac626584c91461019603c8064955f07140e486fe955b08ec31580b688bf170452f845f146922d6444809b11692a9e3b3861313ed2a96449811b03ce03d4199482382b207140988822821f0414087829e93bb222407289dc95472254095836111a52a0e2db87ab15052a6e10a8a9a915b140c4564aa18d1e16f254fc3bf12ae16f454ec159049d2a6e08d81e694e706940d58252937b222407289bc923f247c30e492d962a109a3a3c0d3080a288c5398a0c8abf1d1c496855e94ff18cc53f4a998c6a17b219ec33d112d2a4e4438a0d14312a465f087d8951f115c32b847b0da51e5e3cb86b6951b1a6c36086be95172efc1a886f48d07248430e40ab815609e43414a8989461d02543c4a50e7519263ba88570c9200224f1c9690175111648b8003045910e62228438927b1cec49e87388cc7015c3314919890e278a433c77d10cd220e23d868a886b27145e541cd839a10d236bc47f110611cc36b48a98a7a22a22f7c9190bdd28c642f899f04a1113644a884f14610c36186844c950b22542888742950721bc41b85929307260c5234a8181a6169a53fcbcb14fb2f8451d4a39981e1bda51bc40300fa079207dca3901f628da1fcc41307f129ee63e8c8d1946148c20084450872295c22d8c9d193e149463a878a94f32eac50f4a778ee627e23a1c89510b219fc3a14a2d95c6)))) (q (q (ReplayFast.packedGroup 6 0x40eb8651049e013c1c4807d0087225444988511396010c216806b00c626ca216c89504a61a1c55b41ff911e222c278866b0cee26aa06fc70b1116223c3bf80df13f2224433e888f0e161dfc4fc889101be12f444383df079e1e3c449807d085a093c027888f0e16262c3bf84c90996121c44a815b0022222c06f84bd110e16fc4fc889100fa0ee429a84c501520f7c1e7869b05ca27dc16489cb0e3e091406781ff11711c7e04d87388cfb078c278814e885b224412e82e5058907fe11d80ba81bf223c385898b0efe12f444384c9098a02a41ef83cf07aa10bc21889070cd6184c553800111de27dc448824f153a013c0ff881f0f1a1e440eb8893112a0ee4216804f112212f4443807d01be08fc07c848c81bf23bc05484bd0592023c08c813b01be23ec0678385073510b61c4871f0256206c08c835d06ae041c39f82df085a094c47d80350cfa0cd238fc895110e131c1ae8119103507fe447870b09922a9c0ff88908cfb0afc4e144e790f213e21c4c23f01d221e427c4385805202f20ffc14f03c6222c278888f03fe19aa19cc035017107fe33b89aa829f241c1e781e30242224c1c2888b07be0f84447842f086212f4443814f09de0a2c07b8339120e0f3c0f1812110760f84385898b111e12f4443888b029e13bc14581ff070a16fc1ef8011111e12f4262850710a2272c39c4339849e097453b8138829f1c2c4c5888f097a221c26283cf03c604841c2888b07be0f841c4867d0672053c00f80210d2616c439c414f911e0f3c1ef870b120e078c090883b097a221c0a7866a86730ce4273467d8cd6223a1c4c0010cd50e16447807d0955053e44683850cee0e240a7832c8cbb1a6c3b985070cee21a43bc44df8ee6137a32ac363049e013c45a438594ee02a433580010cee093c0a78045065a0cbc25f8385158e2122111cc2d04f9078e4478061098a2222030c67d110e01f44478a77079e262c1ef87f3120e0f541e783df11161c2c32e838503c6223c2d8867d110e088c34d87f907161324054810b07c201dc562806111262064446825d062e19542a2888f09921c2c44583d5120e262c12288bb0c3a1c7c431858f144e053a32ac7fb0092013c3e588630cd6154413b84e9049e04dc037865513491fee1c2838b0152223c1f083cf111601dc562888d0e160f7c1ea890713161c7c45a866b11de0b142a2831713261de23f9c2c50eda141a32ac65504a51f2e3858677029d1c7e447853509d215a445c466185f602f232ec3cf111e0f8444580770cfa221c5628061120e0cb4385871f07be0f3c32e875b0ece1db444783e1111601dc33e8887158a01844498907065a097412f83330152078c2d8810b1032223429a84e9117204dc12287cb04ee0124027824f00de259c33047cb91ce03cc02d846b04a613e404283a88e3f19ac33b814e8cc31a1c44a465d9316141a0ffc0f501de0274599833283c7223c26480a909960f3c03b83e101ee19f444381e711162b140308893103222343858431120e262c2db81e30122226c09d865d0cc2012438f832d0a8a0aec12e8987017a0bec01a824f0f96214c31784a703fe0cf41dc8895103a0f1a0ffc1ff0d1e1dcc45c854b0e7618f431a87fb0fe608f43a788a491370f3c1ef88511316141a09cc893065a0cbc16283a302720b84451483b91260e2c59b8a9c903b143c4c441ff934a07fc246471f911a012426280a907160e1447d82e10232261c4d9838f03fe2692330c89313420cbc199825f07160e1412980ef1669197609d889301ce03ac4d08aca8673151432e84be83c7223c26280a907c20f3c38583df01ca1a4c34a885113661a6c4fb4061911e1324447888b00c2218c33b89aa8217131444740df911a23bc4fb8851139604ec08c88a30766123404d898704a5018644785b70cfa221c44587f70a960bec03b870b079e0f84447898b123e22e405482450216039405e871f00c2198406f410b9172223c4c580a9103219f403b870b079e0f541f0842f0862241c0f184c911161fdc2a5846105f61544085888d0d3e26ac340883b01ea183c314410b848a1324446866b13a204dc512810b14162254263833901ea094c024881c83c7078c42982608e3f078c41c871e907726ac340869f110e20ec44a862906ca02f43b687730ca120ee32f8151131120760d8818e903319f4443807711160f3c1f0898b0f3d010e4498887049e00d402189c3165e0cca3cfc9f5132a22ca021c03500860e2c1c48af28e3f18bc44742618b62098233ec4bd111d088e11184bf020e0b6408b8357109e1342330c77f05c9113612089dc8753221c03d8021111e16c4385888b07be0f3c4c582e50592207439c422b877226d2111c54504be2ce440c40778cc21c2c44583cf07aa0f84483898b0456088c04c811b1126223c06a883b111a131c51285b70b26028408683a9111e132c08d88930132035413a807701822234263867f144a28c21d4c24f009e2a740c9833d0772163c3cf844c84470ea411582230cc21c2c44583df079e0f84447898b0cfa221c03e871f0ee6132c17282c5022216dc429881d06c61ce413a87cb00de129c129873b0e6a000c33b861104a2218c457483b911e22cc49480c0903b214c44784cb0ee61c2c13b809105be171439d867711351ce6443846b111e1dcc1728363049e02f405d8025006a) (q (ReplayFast.packedGroup 6 0x7e41fe89b6915f0ecc1de88a286f72264383837a9153097c13782c2902f22641fe82f716090a766018c1d102a26c4412829d102d20664278819126a1c4a44dc4cb111d1d06250851d0e8121ee13e8879947230b223bc4770b9921a631a851c90b7097417f44d380fa07844ff840309a5215644588630a95213644b828712ad212644b83b9060e0e7236ac24100aa06622f3c88d077225021f0c3e10d7d098e4a1888a830b098c44c417f830a05fc2f3464f88fe12222b8c16b05e62a520afc88b0d1e057a20fc89510b6107a1c1c571070514e629c84248933051c32740d189322232062c0c501a113ce27986d490772ca444640c989e603220bcc1791115208e56e8898903f2a7c44b45ff849a17fa40ecacd111911362268888901f2b5c44a472983921ca2307c7870c1d049e3c38126854f0a9c44b480795be2232390c4bd111d12e625c888e8bdf12f444743118622208a1fcc3f9113115b640388548acb29ec2b24443867a203a1f3c8990ada0f9a180c8990e42251c22141cd855e0732037c0a500dd07062f785ec837f0c040df4073838201ca2e4c5c91845117e22f888a903326e444c460d8292054444c884f0c191fee00e801911c51fce011801f11c51f6e4498c77147d1f2e17d80b68f3f09044bb477988a630ac616843b17f61bda39cca9d0b9505de0bb82548e3f2c9444c46a390b223d227fc27b0e050eb647c83ac89db13fc27688a88c6f22541ab88e106a50e0e31b856f0705195605082528c5316842a645c9984a253c43d44d58bb61cda259c89305ea0d7426e40d181ca033406880cf01960622255c0e50f3910ae2a288aa87c3244435d43df89421cda108c25d065d023e047806304210ea61d4889887b72b0444543d5911614cc4e343cf913221bc38583a9936e252c4a841cd80ea07321c4c773109e19fc38588b0843f334c345844b043e266c49c434390e2223a15ecc1d102a26c4412882f08721644291829d99423244391857d044b208461841ff83f2100c39041e58a7e223a0f1c6ff0b9d06364f5834c8313026c246803904a5061e3a787571149049e32f8126827311ac1b28b088087223c02184c511110406215810082170d0c19a41018f060634078c43b17f5037e44a8b0f04a501862788a308087037c448870b111e12f4443877305ca02a4021888d11160f7c1e783e1131601f416282c90222018428340df94ee223a064c6d5148d010e447804314ee2242048c7730b8901de41586d312aa238a021c3e10086223c25e888710a602a415e84a70e1601dc3bf87350d02032c03a888b07be0f3c1ea842f0862241c4c582e50cee19fc58880bb0cd6225431481190462024424288d4818308c411281e480ef223c02183df097a221c03a83e101520af4253885300de1314385888b079e0f542178431120e262c03b81370ee6141c39a873b10a21a0433b867f05aa19ac44a8629090a03c4449407780ee223c02183df097a221c03a81cd0b6e0f8405482bd094e214c03780c1012217a43b9888b111e024424288930a6a1c2c1ef83cf07aa0f842178431120e27e439a82030e761a040c287db0f2622b40f1825502420a2c00180f7027208a425940c187c2223c25e8887008602a415e84a710a6132c13a870b07aa241c1288773020102460ce818703c501de447804307be12f44438075039a16dc1f080a9057a129c429806f099609d4385888b079e0f542178431120e262c048898b111e132c1f08043097a221c42983df00ea0734385827501520af4253806f098a0f3c1ea842f0862241c0908077090e22541dc80c101d6032406580e7053a037c12940c18996121c44a85b7165a224c25e8887098a02a406085e903ba04dc0ce80bb098e184c17088ef01e1024608584cb0b6e2cb444984a7090e06243bf873501221a044ef85e88313132c2438895077216dc5968893094e12f444384c50152062444a80eb0192039c14e895e831303042f585e9048a04dc1c78975009210b2085c1e30c5e13bc2e482510bd204dc3b9810189221cd434087da81bf272c28340c18996121c2db8b2d11261dcc048c8950e6a080c34083bb140618a2021c88f0086024406080e5099612f405484c50992040406f888f0b62024400f8159002e1c2c1f08907021221843968895026e2134243891903c60f6c2e485e9094e26cc3bf83a8820309dc309888f012201ac38583df079e0f840804043911e010c03e84aa8203037c34a8693136621444fb40df824201dc08a87ab1125030644784bd110d01ae03d84aa8087010c4c5888b0e16223c26a888707be0f3c1f087730a0e0b944e580a900c322cc3cf80c10d45010e385888f00861dcc4fc4043911e1c7c0358061111e010c1dc88950f221e4c33540438e16262c44784bd120e0f541e783df00d601840c481ff1126010c3b9850709960b9426489cb01520b142438101049e00a44e180bd01ca10b2021c98b120e10c4217888f07aa0f3c1ef870b01be01ac030810b031207fc1c484bd11261dcc28384cb05ca13244e580a9058a121c12e839b0caa0c9411f80428e3f12f4443467d84ba017a1c4c893153a0974162877305c907fe447878f0f1a19aa0c4c07d0955053e03e84aa80d71dcc09080df0e160f7c1e783d5111e10bc2188907099612f405484c50992221c0ff814f103e0624243866b0c26) (ReplayFast.packedGroup 6 0xef2247c7bd091d12665308344891f26841a243bd877a2982207c0d30f6d101e5788aed06ed0fee57b847b13ed0f1e0058af10f790ef65788b0311990eae2b88ae300162bbc3de438995ee002c3e287bd08f62b8c577433b8a9e222a13ac871109a29ba130cbbf178e25b211ecc770ffa26c444e87da837b27bc4454189910e1dbc05d4031806212f44434151911a20241d5414b80261ca20a0ca090511033e27188a50ffe1b6a062c9f1121101860e18a9a8063213c030803110de1c2c3b984d10b1e28bc3b6814b0d6602a4030888b097a1c2c42784d1098a2224018858f0a8a21bc3b98a2f0eda1c64062889103d619ac0008a2d0712225c33f8275019e16c4130807d0281052e38c85451381051e45b818882831c6444883fd0a8a222417e88a9080e0b0c16a82df028227a41d383a30d522a7c4468a9d116e051c02b80550db1051e446888909ce026c1de896882832224129846b000602f412a80370d62220c2738517037a223412282410381033e1f280610e16213c26880310b1e21bc3b98a2f0e3222441fe876d0a8a1a2425384c5111213242658487097a225c17e867f04ea02a403e89531152101c16a82df019e046c0f3833b01ea103a067c25308d600ec05c8231006a00dc558874d01c2139c0a088fa818b22441fe823b0c4624a425588a9058a00ec1f288f28063225c030867f04ea213c054814b02a216fc3c984c50e161dcc24c886f0d3612d4445827710de1c2c3b984d10d12129c17e80430d361db42df81470296230c38d823504920f1c37f8891047a22243c983890cfe14d4456850308fe0fec3ff88050912188402b80d90a2a03140188a9d08d209744e040c5819e201419e8911018a123c002859d10f2095224cc88d101214f424c850d121a06ec11983ab1115145653484e6878f16fc3c988bf05fa19fc02183c70a2a224417e8043101627c412e89c08a2b140c4458535103e222402a889113e2097441f82c5053624a406c450382e622121e3c7930b7e0bf402185030a2a057450b85cb078d14563c988ad11150186445870b0996132444987850cfe1c540308ab110c614544ec480b9016202454e888c89cf0e3c3bf84e6917f07e44e98a0b112109d63b988bf11221c14437884f04ea132c34d865109a22a9c38c88c30b7e163a533c88900aa299a553c4d10e36194245fc773117d264648a8918917f19fc385800d002611a442780a90e6a129c036469581ea079a2f6c9910d2a26ca114c2290bd922de11f824311f51ae635d86b90a8a263a3a6c66b0b1e00042a288b7049d1cb63c0874c842308444494123911a06c44468241117d04360868123062a1cb254fc88b11f214cc31188ff04aa119424b854d02421fe4196457f82ae054c31c85110afd096e12d88989533248430e487988ca15323f5cbfb0f0221e20b9c1730da11b5e34d86d686e3326464d87eb06e2053444547158d361c543074a3d91320ffc17b81c316091bae20183f387da010c18383f28783297451e88fd0dd50dae17483c106d529ee3698a638ff627ec52749d5911a01541e187248c03225413489d488bf180422f487d9912306c40a8c31136215f4228872304fa21f461588d70e0522063fb88809263028426e48558c22000c481454f9262153a1fdc47f0912202423983fa8cc703f454c84e2832f016401b88e6832b22340cb8663032914a602a852888c312f44474145911605240a287f708c2215241ec8990e0a20f212dc30704b527ce4468aa90c8a28fa4d0cad114c1241e380870f1122100c1f6c3ed120e0faa27fc4ff0b9125f64d08c228d1319fc34442618f0a09821afc89504ce0d7c31b47d187fe0bdc1f747cf8f9e1f4447e8bca8c0f2c645748b028bff225c1df89428b4f10142d340fd8dc61b842ff860701f924ee3b5869b11be18243ebc47f13e62402392c88d026a25f235ec8930cca1f5c3924429927610a2231c6bd0dca118c49d4a3f9566297a51ccb2114c11c963928892945712ec50644ed828e052c0a885bf09d9289e262888e942f0cf4450485b8992132c51689348ccf224442d89c080ff01fc3334a0b909e1c144164a038ee619dc39a49ff8cda196c50b49f796062c62293c7550a4d27ae5df835114c515fe299857e829b27ec0a649b583f228ac1624993936a22323bbc993111505ce0b986da840712943bb820293bf1ddc35149d183e628da0dac63b094a06d24dcc88d00aa223409889b587860bc212dc899083a0f9a12cc25b04b12356128861311a926ae61182d51849249e44c85bf163915ce02b833d0ae60bc2392c725124e1c9a4d0c1871849266e19e839c932b1abc356854a835706ac451452b836e14aa40cc4871031264e233854a931315f413e84590d150d961b2836706da25a2450c8a10b7925ee25e888e927724ec35c4977808621224abcb1d112924c6498854892a322340ad804f103905f62f6817d0bc90cce44982f706ba0cca297c4f50a5d251e02b8051009e11c44464943912e1bfc2de4749912a216433f8748928316a45614479898a22220a6c8d9029a238a21fc88908f21df432384a5087d157e2af889486fb0df44b4493584a219dc50b491f8a1618e41dd81c092331c0c00185c892231fe419e839c86030c0444c48f58d2211fa470c85d10a60f9a46ac973024d22ee2438b1c86031eac41c8300916b))) (q (q (ReplayFast.packedGroup 6 0xbcc4f9874711f22984554800b0f7a112448f88cb0cf21f3c5028bfb0af6087c60786150c8a223c5718a09110e2834017888f098a00aa017caf70f5a335465484c51112288c38380ed176a1f6c63b8893186e2eac53c86e91806201460e8225182e2054220857d13fe1c8c1b7893911be24544548c7a8057223c49f888b029e224c10f83fd038613640f28027005600bc0ad888d15522c8454a82f313e61d1c47c8a6118ee185448f88cb0cf228145fd800b0f7a11243e7857b181e282415e83510e0e2ed43ed8a7d18362054444888705fa00c466a8ca9186e26c424b88c908d617d42e4825f185e15f439182f7071612dc64389d2892f31dc0e18c3719aa221c05e80dd0efe29e46018885190e107438a82e4857b223c445814f07fa070c26c88870032008413c89c5042e289c14588890e0e06f424b846b118a2ed42c08381017a1f6c1fa82b114fa30dc53c88791806321c0188cd519520af2504c4bd111d281653b888e927f24fc44748cb9502232c511493f94ee224248fc921111d23e656889f515c5202e49f880a8cf3191452c89248c2b30dc654891f17f62c8454a82f31116056c4f98747111a191455488f9141a169c52c837714c2002c3de8449124a1f3c2bd861519aa322444a8c0f11260d445908a9505e6222c4f98747111a19145548a0d0b4e29641bb8a610a4a31dc44786790fb62eac5d9467994fa306c40a89b1104a19e46508c910e4615f41128c03140a2eac5d94a05911a223c5548a79098a1c1a492c645164227d44924a038436283a4e3c1210379249657188be8e5b1cb413e491f94ee223a47cc4bd111d185644784bd0c291c1e445864516422a544fa882a8c2b222c0ad888d111e21bc01780270e1622cc30a888712521554556461594ee22422aac77305c9114e20c84131145087e447821f113221bc445815b116622321bdc88b0fee271c47c892504a9087e44786151116223c017802704ae087c44c886f0e161dcc229889109920dea229c62b140a221a10fc027005e222c447889910de2824445888f0c56221c44c802f004e1c1c3b9821f140a2fe210fc43b181e280c590888f1116188c571815b152a0bcc4f98aeb111a1914554862b141a169c45f874715a229842aa882b176a1f6c6018c17185623ac63b8b21152a0bcc445815b13e61d1c447862315c62b44530848f15d622343228aa90c5628342d388bf0f9e2264437855510562ed43ed891f0876303c3f7844108a6087c61b827c941322444948aad0eda141a502c92905ca2ab2501cb21111e222c3118ae302b62a5417989f315d622343228aa90c5628342d388bf0aaa20ac5da8a78843f224c654821e93ff31dc449872d0f0209f46188c7b14c9255e18182f512ad27be5028a1093b31314447496580fa25924e9cbab0dd2287c405829c938b008400f80190476188c3158065110d26d61fd8ae315a11f465d987d0933f09444b9867b133d268644588f904aa119419d43198262218418c84c692671fe44994977894e1672084c00f108e04224b6c77d0d4524165da86e88e5b1cb43f5434f912a0d3c4828352928304c423483ce926b03d4569435987720d623d2c65f0f4907960ae81e511191f963f2825492572c84530491f952218fc3ec490d880a27cc54b44d9842a136241bcaa9106d23ae6178c1b0e4b29f4405863f91fa2f1a2c1c8890112015423580a50b05068e446863f0a66068a2b4c5eb0ad224da365c88b0fee1dda362c5330d1e1c920c0c6cb0d8a1afa0bdc17b030224da202c40514be28d447585a68d1731d460d88151362224c6448c17044a0af42be8c991936235c345837386e622a2483cc1710f923ce2d48970919b1dcc281462988ca18a2461c6d311c61bf245fca6b141e1edc45dc21b1085221660d88151362089460b82bd0afa326464d88850fc622a613e89191855227654a80d2910b112c520892a8f132a54325475584a606a40de4309861209a439e421d8f0e223c3c4866a840f081c10e86ba8ea311a443c428185021d543a8825490f310740e186ea909f1c3434446d78ee61b5a421caf70df91eb6018888e85ef17d4413882f087216442918ca11922321c17b849a8f4f2bfc496451f8f4e1eb428f40d381a6297c51a88eb150120de2078ab3146a27cc54b8a809033170454a448f8f72123a24cc6430e8e1ef41fd8498827304e444a480b97c628ea402cbe314e91f665f187d88fff2f8453a47cf938a1f3a3edc9c5179918ce31987ce8fa318cc5e64427962e109a3dbcb17148d1e165818b1a8ae315c4577474d8ae22bc2005c571001505ae0b58aee8e8f05ac578464382d6002a131c2630c85192e131864a8b83098c5764405880a1702394c4050f6d034e06985c0870719041c1471b93fe0942341c15d0d051c6640c88988e2b241c44c46b391762262358c8a91121189e4a0888e8c431a9449a45398b5a247a0f1c1e3112d13ce2798538821b0564086460f898a223a294c529111916763848a028b1f12f4447454f8fa2226229ec977112d145641b89b48a1b210c31343ed87da2262276c78f09d9101e34c860e87b729dc44843c78cfe140a1decb21080a1edc0b58889144603b41ed83c7068a16a45308407077a098c4b88a96824f1a7c384812689572b6c51143bd9556222451180ed14510e26590857115ee0e243a3834507b6) (ReplayFast.packedGroup 6 0x110a0b6c6e502da1b62402ca7717f62efc1a88a9505e6248425e8a0d080a1d1c1fd86430f7a222c2b080ed1446170423184490fa615ec35e8cd50b5232a431184fb0fee101c61b81bd02ea274c1cb86270a8618f40b887ff8ffa2fec5d58bb313d6300c60e8225131230ac6078c16888708dc22147eb8cca1d9445547e5912a25443f247e79132225c44a830719aa32a44b18311181e31d448347e58de20734187451d912e256c4c980db128604dc253805d11c224ba208c69b0942104437184e30a3a212c4a24411913211a418386bf0a8a24244b141d380fa02d40e984108f4f22240768a2316422a3a3d2c8d9029a059424f430f912a0c3c300824e8f1f1fac60e8225102a26220d4c12b035226923c4c45312e917562a286208ba7174c2ea87348eab0e4456382528ac31314444446395ee11ec3d3429d86a22efc50a8a911912224c2928c7719aa2ecc4f58561053a10ec607823c87671a6c231439d87460ecc1ce468b8a8a0cba32bc4bd152518fe4f58a4c82130c54084461f951e287a2f9cbab177e0d4453f45cf911203b451187888b47260c5d989ea8b1b12f4549440790d6101a2b4caab01910cde47d8336854f23644fd82a68ac31ffc31f8804872f2efc21a83968a87187c55d44a3961a1814585445182a605541fa43e795ee11ec1f3439786a229f21b8c74b0fce1f92041c4c501050a9e4f688e284fb296459089828107020c0e1808304fa222c31184fb0fee156c0b684511556222c31184fb028a0a9c41c878f0f1a19aa153c56919aa221c4458623112e2b844488c37060e213454a88891446274c5068729113a1d1c1fd8a3917562ecc5fd86cb0c861ef422486330af611ec57b80ed195216e46448aaf054e173c1cb84690d0609146078c1b102a0dc4183888905f20e8c1d3856107e22a741b1841900ba23c21b8cc75136221f460b8c0314f20dc41f344519116188c27d81450ad222521b8c7fb06e213fc50e427d94ee222c3fb84fb0c462a540a2816d0ab61af461b8cd517f62efc5118a0d110e1ca444e874707f628e45d58a1506a229f432187bd089218cc54888891556274c5d98bc714ba300c60e8815044a1dcc23d8af701da32a42be8459181e305c2a1827d094611422b4c7730947289433f885912e61cd42518a308a8730ac3f584ff12261fec1f3450d8e0616544be443d93da1d52203c7690a190f9e32b8b210da50e163a3860714710d1e52c85c1087a2a5c4b88aaa863709542d188de8107020c44a888b0c4613ec51281450ee619fc203885912e609442518734856b16a425085f70ad106d642c84a3109d020e53b8082800f187c31a85f3000d020e44886bd112e096c443889111161fdc27d862302da051450280ed19520c1c4708a0d0e522a54202874707f62bdc3b9869b0c861ef42ad8aab17f630dc02b83e701060e142e5884917561f3415a8b2114c218cc2bd81b51446274c3658bb306360c1c1f3841908261dcc44383c5074e0ca41d182af055a1c3c430896906c6093c172802901710c6e63a854312ce25cc1a342b5941a1ca43218a95080a1d1c3de83fb1122222c31187f709f605b40a28351140a020c1c28bab0f9a21242e58af70ab62aac5fd84c9098a0874511892b13a618cc2bd8b2117f62eac36583071122303c60d881517660f9c20c841319aa221c0768ca90ee630dc506868b06360f141d3832907462efc15782ad0e1e02a44308969178e093c1728a5d0052300c05e8225182e0ad42c689888d7b1a6c3d286bd107106d62d4863b036a1a4448082550eba080a1c2c30702b227fa10ec967133d020e183889111c228343948a95080a1d1c1fd8af70ee6190c3de888b09f6188c2ad8aab02da2fec61b8083144624ac4e984490f9e15ec590821d02b2056c208421d843a0c1c44883e70832104c44380ed19522fec50685cb10922eac3658bb30a8631d41e283a706520e8c387807d055a21844b482e508d20d8c1c24543981e306c40a8c8919aa2fec4d8887d0a86305a18dc30711222834426831b02b2104218dc307109a32a41dc8bfb1122172c4248bab052a1b2c5d9868b078a0c6c4a083528d17303c60d8815191233545fd8c750d1626c42a1cc0314f22a3c3fd837109fe150a502c4c5111127fe0ad84108523303c27f82908d7b1e3c335454399aa150a1a3c5a90d7a19fc1dd88b1045e09541a382450bf920e62d4883910de164a041c5a90c7606d4041869104aa06744b9820293a72834202888701da17045908982938b29642e0843d152e2aac31188b292f30f0460145fd90b217f22b5c057026e15ac473493f867a0efc36d44078e12101a2adc88b0ab625e249cc3b509b920f641e8bfb0af6334c41e823d123f2fec53e48f994ba2012140c247050123ae5d58a1491bf14744a248cb86c62c1a442caa301bd202e51e89b482e305c4381477b8f922292392c43510151ba661182dd18491b2e5d98678868f0d1c1a582f08357308c61284ff05ba0b540d5469994b229aa2a4c5a30a3905c62cb897c82db05c40b685488cf31f6c392461589ea06f214ecbfb0539125e24b888a896f2ecc2be87db11d5125e27d86ca83ef07dc1f6445b94ae32a422d42f78e2e1eaa043c889010e039427c42bd8eda1d8a10fc08f118900be34c87a480131dec004402b82b6223444589f51642222c0ad888d152a)) (q (ReplayFast.packedGroup 6 0x300a0aec41904860daa0a2c76b0fad04e63d38a788107258c44c40818ee61a6c327406b9116188c27d8145124201ac040890f0a6611940de85890aae161c2ae855901061274093866a810704e444b8ae11122057404189d91111057620385a90c9207042fc830507761a6c3f541398992092a040c081079d020e44a83070c0204d41df81cd153a1b52040c88b01022894093866a8103225c0358ae1112202043f285608103222c44b8ae117f62a5417989210c4613ec0a280810a6a131451180d30e8e0fec09c8b2114c20e242b080ed0b1e28342e089830f9e15ec054804319aa25cc57b8aab112232a43fb8c370ee60b940ba888b0c46020429a88970b520594335865f0992184c0ae806b0ac2015444a83bf0fee15040d484750d76020c2ba8267038204dc28b8193110206c435a4175957e0cec3d382fb08ca2ed453c8679180630741128815131202e4464829082cb1864040413981022aac445889700d62b845fd847b152a0bcc3218af70f8a188c2628a2301a61d1c1fd8895060e2eac3e6856110ca1a9c25e8a0d125618cc2bd80ed0b820a1442685a911221fdc61b86bd052a132443186190cbe2c8423a898317661b2c0418541157e1e9c53c8c030fcd020e44587f708ea1aec2ba81c1026e145c407888110ba1a42040c89700d6222c2b086230fee13ec2a582fb04c22b845fd8a9505e6125c50684050e8e03b449084c5144617041bb8463155605d44e9847b0c862bdc3e284490f9e15ec2d480a9037a015444a830711220efc6548145080e30dc3b9869b0d7a132466a813901060f4c36686c7086210bc31384810a86091431e82ef02e22ad44ad846917562ecc36587fd084602043af8765181e17142e98c1b185e26246158c17180629e43d388d9135221044258280810318f4122889515c21fdc20386510d7e151433289090776020428085dd0bb60c6c2b5413992421a6c2648773112e01ac44585610c461fdc27d854b05f609842d480a902ea06f424b8055112a0c1c57083bf028a101c0b28431085e189c2a182450c7a2ad40bd86710cee0eec12881810ebe1d943b6819d10ba04e405c419d911613ec0ba83bb033a222c27d817507761284312872f038e165c3bd419d8bd204dc28088e704aa152439d41818d0222444ad846908621dcc1838651151a1ccc39885450bd2242409b89d7049e239c1e5841300ea06cc0d6830082f718f434d84c90ee6222c31185a909f606f424b8407030205ec3af824c82f71af434d87731116188c3fb84fb02ea06f424b8651043a18f444586230fee13ec2a584070dbe1aac2ba84e31082212c0bd819d0bb61eec123894482f7222c27d85a90c4621042e8884b0bd205ec39581c70f910876387863d0d361dcc44a88970fee101c36e82370886204417786bf0a8a199448483bb010214042ee85db11be09520c0c69b09921dcc445862309f606f424b85a9028a101c4b9824d145d0596490888b0c46087431e81651116188c27d89210fee225c0358895060e21342b0821d0d7a125c2a582fb08221db40c0441195c222442b08055112a09144ad84690d7a0c1c3fb8a8d0a8a24244b1416580d6225c44a8307109a1af434d87731116188c3fb84fb0a960bec49084970ac20514219888b112e01ac5708891112a0c1c426827712421a6c35e87730c461fdc27d854b05f616a40ba84970ac2101c2a181650dba1b7c357857509c61944208884b038e24043e485010e5617a2219c973057a0602211c4690d3613243b9897304a20af45178001049e01d405e846b02720f2c4e543018cde0b12130c05502b60a1c57940818b5213ec31189bf0f32174452d80810e2a21740bd424d8eca265436e8237088617e445288111082212c17785d10e82020210ec5a90c39074e14b851c830316a457088910c462a640e9824502b226e20b2c897112a0c1c4488165112211a418387f703021514484896282cb1db40e9406b9242225c445862309f605143fb87730d361324125806b121e220c299855b0b9a11940de849f112a15740b283b9060e1b4426f868104a2124c29c406b8992222c31184fb028a01ac42f821c849722642d8830080d71314445862309f61fdc3b9869b112e225418383b900d6124c340816d026a10744ba82b91242051444482410496057429a86c50bce1d541c8897300ae09e43f68a2f0db2127c35785990a2e14ba125c06b112a225c444888b0c4613ec3fb87730d360c1c1dc84930d0205b409a82b9124206f409187ed1116188c3fb84fb0a9606f43b9869b02da22540a284070b521af42a18a990c7a115427186af0d56210432884d70e1e28f2035c4c50ac203b435e8cd5152a0bcc49084bd141a10143a383fb15ee2aac32187bd14ee2fec1a88bbf195230dc51185c108c611243e9857b1642260c1cb82611116188c27d87f70ee61a6c49084c9100a218c33b816d112e29dc5fd8a9505e612f450684050e8e0fec2b080ed1446170423181450a6a25cc5908983072e18640ae8bbf06a2190c3de84490fa615ec35e8cd50b5222541dc8891080e30dc2a081a90a1a093412588570d22170c24f825507a60014240848308d610cc22385a5084606c40e085e504a617ec253806b01460b7c2e2450d8d361dcc654888b08aa1b8c28687fe84c32afc3d38bb512260984602878e88ab1b6436d83d308aa) (ReplayFast.packedGroup 6 0x1c3c3b98bbf00d6224c44a83b905fa0ae42498681083a2c842928c891446103c0768c370c462fec63b84bd0d360d4450685e90ca21d1c24f8bab0a361f4c2bd8ca90402253c3f78a9513620bbc412837708aa29842f9889f0afa286c650852308860c344388438840322541dc813512ea09042168755009214840cc86ad0d5e2c52071c06b1126004c51e889480272254009821d076a222402a80e5112209e444b8899055a0abc54e870f0b520ee4035889305fa188c1f8887101522bec4fa83090efe091414684c9117a14a423486ff094e098456482fb0ee21a7c10583c304aa19b410080e3040e196434b43f1953a22640f1828d06110ed66548bbf181e2bdc511840f08f6135c44a806b11261494644888901da30dc5fd8c77097a0d442f48a0d0e8e0fec5d587cd0fa615ec54a82ef008e118c04188710bc9087644b88991122004c15682af153a16a444a888900d6224c311821d047a0a34184423d855a0abc54e889505fa11a41b181e30dfe0f443d9824a843b288c207806b1126222407688950bd21d1c1fd84bd141a303c57b847b09ae14946448c3717f631dc6548a9505de118c22485610af6011c04188710bc9020e654821d1129011e5908982802716a444b88950772222444c806b11260bf431188910026006400f8021008e0154041876d047a151412e89f5061209144ad8363160e2a7437f824f1592098417d84c90d6e1a7c3b8423d9112015407285a9112e01ac449889111320ff4311805f121227d4184824515ca22f2041c0a900c5011e035889300262eac4a78ca915ee288c207847b09ae22542928c89111203b461b8bfb18ee2efc1a885e9047a1d1c40588710f9a1c843e98a0d0af6206460785e4802701ac44988910bf6011c12e83b500d6224c44a8897112222642d482fd0c4621c442686010026020a1dacbfb00d6224c511840f1122225454a80d30e8e202c57b847b09ae2eac3e6804704be238c32b8a5908c618cc2bd8ca90a4a322461b8c7716421c844fa8983141a2aac5d986cb0f4e287c6018c0f051313ec60b89b10a1a174a09cc8930d0e094c04d83b50716137206cc88900aa226444982fd078a0fc40ae860100ba036445e82e701d2039c23588fb0d0e24e2023c06b1126288c20788910c46226444b8889112a16a454a80d30e8e202c57b847b09ae0ff42fd8bab0f9a32a42928c8901da30dc5fd8c77097e011c03a82c5181e0b84052887116421c844fa8a61141a2aac31982ef0af6260c5d986cb09f626c441284550872110c2918ca1143615f444f84df184a305c16c8c0311c604e2023c9090b522264035889305fa0ff454e80a906120a3437f824f04c2011c17d8288814b2224052889911260bf41fe83c507e2057402e8309048a22f407480e711f6126a300ca9d1132078c14683088bf70d445df806b1126288c2078623112e222444a8a9501a61d1c4058ca915ee11ec26b8525191203b461b8bfb18ee2eac3e687d30af617ec44a889117f621ac43688710bf208f22fdc4bd141a206460785e48bf31504001829c847b2264607823c8b8f039403d8279017a171c17d899c8bd3034c54a45d18fde17a2031c889112201ec07282cb00c6174445e41b785f606da2f4c9b1113e174e412857d148517064448055112a22442e28735094e174c06c868705360d4c09585c08bcb2eac5fd84630be613ec4d8882508aa10e422185231942286c2be84df182e300c4f58bb31642260a2e1c8910e7e22c4273824d0b9a170a2eec45d0885174e12685d1848a0c222e6c89100f60b7c16545c780f6039433086b885131a1c14445c380ae1b6423f827b0b83094c2d2c2d90999166e43187708a9320a42a4459588aa0c3460785948b2f10e429184428b2b227c43f84428b2315f45d9863f0b1331dc449851711d2148c221830d080310040b7c8290a321494643400782de001a2b9cc170a462584650856b98f6145a2b0cbbf06a21f4a2aec8d113dd156e50d8abd0ff615f444f81a5984630942e482dd05aa06922abc67711ed150e27d8c171362137c412857d092e286c21c8ca10a85152624b8ca1061a150e29184808a83222c38181710c2914e65598a348a5f1e2c64f444b8896209a28ec44b1925146639188268a2f1c8c649450d983a30c227dcc1b1001137e60d8c3089af190c3e2449f8c861ef2005c00b0f7912763dc87bc892f334c417448399a61ed2240ccd30b21115666a882e888f33543da444399aa1642219c86f113109d643782748523277414844238e221972208c9631131101e39c889687d316a42a143d385fa255a1e5c96511210f0e314888a877b12f444743bb877a223a1b5c70b0e290c6e177851886132a6444743018612225217ac8f3111d04360e2810c84c7098c177c4050b810a7644584ff08ca222c44982f5184630944a784ff0b921d3c3438155038e153408d87f909b90a464de80870efe2cc2140c2a70191099e0398666847b335423d8af70c861f1444a88930e8e0fec3e687d30af608f453e8a15070a0fa2126c88901ce0124273424b912a0f0c4424247826e063a11bc8590b522bdc5908a8f155608bc31c85c71171089612e8846843b2eac14e41c79846309438187570b3506a62bd87fc82e31c0c2ca8170833b061c49e4181891215cc36d417b90b217f447a4175898a02a44ee416593d6))))) (q (q (q (ReplayFast.packedGroup 6 0x224444b83c5152a034c1c28bfb0be62eac00985a919522c8424c85610af6188c341863d03ca0bf434d888901da30dc1fe8c77153a097425f8c0f09f626c4081875d02161fe41c68179107e1504083889f03561642085c1d50659040e31a863d0ee619fc0488651046a1d5c067408f8026222444c88971122023c0e681030e1e0ab454e813504821dcc33f869b0302194435489f50ee619fc4a8881d049e015c13b81a509b5040e44c808f083a222444881cd112e01ac44982fd00260ff440b88750b72072c0818893153a0e4c1c5810a82071bcc3a2813504821dcc33f869b099206040a08951103a040c127805704f2000426d847f10c609443e088ac820704d412083b911260e444a885e70d0e093c1ac8211020609741328654828311c42b78630811f01ac4498525177e288c207888901da30dc5fd8c7715ee11ec26b8c0f1952023c4a78bab06a212f42f48a0d0e8e2a54177804707f6118c1cb843517661f342b0889f152227ac2be87ef180619a428c8c1708aa258463d85170b1223a4102408f802619fc3b9808f10b21c3c45882a700d6225c2d48ca9181e024457b8bbf1446103c44480ed186e2fec1a884bd0bd228343a383fb043a21c41a38b2113ea0e24231898315561f4c1cb857b17562ecc0b28140843b226444884bd141a32a4607847b1446103c57b84d7111203b4035889305fa0ff45fd8c7712562a545d584490ac217cc177857b09f6011c4d88bb313d6300c60b850d0afa162463d89610446308c37b82b30ea62a2c54f8aab0f4d0816438859683c7110c21c41a58f82216a047c47b1446103c57b84d700d6224c2928bbf111203b461b8bfb18ee023c0d28021129e2eac1a885e90e8e202c3e687d30af632a40f188710e422c845068a610be61ff440c89b113062ecc4f58c03146615f428c84550872110c2918ca10a2e31ec4b08c0f182d078e6548bfb177e0d445d5847b081e2bdc26b88930e8e202c3e687d30af61a6c44c8c77109228e46078a950be613ec44f89b10afa162463d8961182e300c4f581ab1765069657b806b11262efc511840f111203b461b8bfb19520d442f48747101606944388721164227d41c48a0d14c22aac3e988190af6011c1cb8bab176627ac6018c0f0281069603588931446103c44c88971122004c04785e90e8e202c1a88ca908f62bdc26b83b9177e0bf461b8bfb18ee0f141d28849073a28e41a58419181e2a545d585f3074e23ac2248561152213ec4d88a231112224c448889907fa2fec63b89f51556269454081a5113e15f42c48c7b12c2305c60189eb176609f43fd87f303aa257a0d5cb2113ea260c55582ef1502283413e876b040a05320a0c8930a4a2fec63b84fb182e26c4286857d0a32115421c84430a46328428b8c7b12c2088c6118c250dee1d6454582a70f4e2a52047c06b112614940098a23081e22240768897186e188c5fd8c7702b607945908a9501a61d1c405849914c215842bd8ca9011e253c5d585f30ffa26c40a0887108c2283440c8983176627ac6018a330afa146422a84390886148c650851718f625846078c16828331dc5fd840f0932224c2b0857b0ffa26c444c82fd11220ff41e283a50682303c44f857d0b1231ec4b08c17180627ac5d9898314b6206412e81411419023e5fd8897164201ac4498a23081e2a5406987471016298444480ed03ca30dc00984990ac215ec0478461141a20644c183971952149463b8bab176627ac6018c0f10e22fec44884fb182e26c4286857d0a32115421c84430a46328428b8c7b12c2088c6118c250dee0b6454588e3046d042e12e810b107d023e0ad889911260bf444883fd074a0d041a4808304ba20fc1c683348107208c4494013911222640358893112e0bf444883fd112a0ee400985350a6e1a3c29989730106090409a841d05720e444a886870ee60b9403d81ab055a11a44238109011e0c741614083802632a4347806b112622542928c891446103c44480ed1132225c61b8bfb112231dc0418bab043a0abc6078225129e078c438872107122c8450685e910321d1c1bb8463130618cc365857b0ba1078e44c831103c508964488899043a01ac4498897010622544448311047906ae448889907fa205c1128066834b06ac00181a4843b22640358893112e0bf40418bab15ee288c207847b09ae32a444a8525191222240768c3717f6224463b8207043a2c844a7851b051a21c43908a0d0bd220643a3880b08c6260c31986cb0af61ff44d8882508aa10e422185231942286c2be8c0f113d0a36449889111320bf4103884d10450876009806b1126225c0418bab11122bdc511840f08f6135c2998aab0a6e14d44b9889501da2fec590851b043a1c8450685e910321d1c4058463130618cc3658bb30af621c44498bab195222542928c89111203b45118c3718ee19ac33b8a9501c5087644c82fd109a208a103c2851215038e5fd8891181e024427d89b1104a115421c84430a46328450d857d113e137c6118c1705b2300c471861e81072bdc511840f08f6135c654889500d6224c2928c89111203b461b8c77097a28342f487471032011c1fd846308921584041887106a22bdc207847b09ae118c2248561177e10d45488c0f0bc9004e4448899112e224400980e313ea1f92071c897113222244488013039a038c1568a9d181e) (q (ReplayFast.packedGroup 6 0xdf40248102819f13ec4d882ef16422fec4488289104a300c22a89eb08722ecc2218a03124a148c5558ca10ab60c6a041c06b1122225c0038889112622641fe82fd0106097425f833513d2045c129846b0092040a041c06b1122225c04780071112224c44c83fd05fa1bcc43a84311952303c5fd8bbf06a212f450683bb0fa615ec51180ed0bd22c842178c87186e31dc05480cf111201ac449889111320ff444b82fd000e1bcc43a8013039a090404784310106132c05484bd0cfe05cc12f82bb057e05042dc85ad07da2174085869b0ee619fc13d80f308ee20240b6410b8216094a0a0c69b04821dcc33f806b028202a4079825308d6016c05e8195006a1f720b9c89900d6224c17e8889066a27a408b825308d6012408140cf984613343f788e31362051c53085f3113e15f450d882908aa10e42218523194232641bc85f506fa0124067858a82db25cc46640f3825206540798930828f103c3a383770b520d1a085c9730499040e054858b019f07ec10783ec81072224448889302b60e4c1c58a9d04ba20fc25f89e9020e09b4129846b04e60124176826705c20bac05480dc800f004c0418c0f08f6288c2078af709ae023c6438bbf111203b461b8bfb00d631dc4498351097a28342f4874707f62eac3e687d30af6001c4a787ef136220640238463072e2ecc44f89eb0afa300c50d8c171052258463d88e9088e32a41028588800f2efc1a88a23081e17a43a383fb08f62bdc26b8bab0f9a1f4c2bd8c3700d631dc449800710e22c840858178800f01ac449867f0ee6216438788b1054a2efc1a88a23081e17a43a383fb08f62bdc26b8bab0f9a1f4c2bd8c0f186e31dc49585f309f626c441281790ee61a6c32887690eca21642688c0f0cfe22c42d48c3710da32a422a830d0886148c6508a1b0afa227c61187570206033c2fe87030102071c003410b94c217ca041c08310e20e240478c87177e288c207888901da30dc035889317f631dc1a884bd0fa62834654857b0bd21d1c40c804707f6118c1cb810b129e1ff44d88bab176627ac6018a330afa286c41484550872110c29188e918f625846078c1682172fec511840f111203b40418871097a28342f4874707f620642318047072e2efc1c483510fa615ec009808f190e30dc0358c7711262eac0bc4083912e2264035889305fa020c65480130216006444883fd0cfe1dcc34d807b028e0e044a78351078a023c6438a23186e2fec63b8c0f175611ec2078af709ae2efc44c8b210a361f4c2bd87ef1362209422a830d0886148c6508a1b0afa227c2f9889d0709051e23286e502e6244435c410b810601ac4498899112e22441e2847b1446103c57b84d7011e321c0098c3707fa2fec63b8bab028e097425f817b175601ac4498899112e0bf434d847b0026023c64387731446103c44480ed186e22441fe8bfb10d621b4654810b152a034c1c285f3152a034c607835108f6103c57b84d710b21dcc33f8bbf17f6224463b8b2113ea146c55587d30af62a0427d89b102da300c4f58bb3035609f416c83df054d05ee25e8a0d0bd21d1c1c28607089215842f9857b02f1051e0358899112e004c3b9889311220f145d5835108f6288c2078af709ae023c643867f177e22240768c3717f631dc590851b19521f4c2bd81b100d6226444b889305fa211444b889900d6224c44883c5039222241b189f5155601ac44c8897112622441e2847b1446103c5fd824f028e05ec12f85f311c628fc1c2417b91122fec5df835108f6288c2078af709ae01ac44b8013112622445d58b210a361f4c2bd8ca913ea2aac041808f190e03b461b8c77181e13ec4d881470a8a097c471817b0ff20c5c54a86c31932274c506882517660f9c22a89eb12260c3460186f70f02110c111850d0a4631ec2be8517194105ee436886b1952226417e869b0b52321c3b9867f13361b6c0bd86e10dc618d4376897d104a16520d8c7450e4228342f48819070a260c2f98bb313d6300c0b241798ee619fc44480ed14462c843a28ca902ca300c40c85a282db31dc4498c170a1a15f42c48a1b18f620a44b08455184a0c343ac8443054a25fa085c5a90cfe266c0b688590cfe266c19a89e90216252442a84d482db05ec36d416590b2303c14482a5094217dc45885ab12e5051e444804f04ae27d4041806b1126226444b82fd0d3622441d2801310b216a404787730cfe0ff425f811f02ca14d430d89730bfa05ec04887350a0624fc16a82d9094e051c4cd416584ae21b443589f500d61a6c42c85a90ee619fc3118309048a040c386870912e613bc287810b0ff206f40b68771070e123415a820b036210f2085c8590cfe266c19a86db0e921f7c331408397f6288c207889716422a540698499113211ec035889311220f141c285610af6079417e869b011e321c0098c3707fa188c63b8ca9010600644a7807b0be61ff44d8816504ba042c4c787f902f20e04412859482cb056c52d88988107004c44b8ca917f6288c2078b21152a034c24c889908f601ac4498891078a0e142b0857b10b2023c643888901da30dc63b8bab0be6072c44c806b1126225c17e815b02ca005404141cb92f628341778983176627ac60181d5000219ac607828903960a920eac8991126056c17e8082839712840d2c5f70b55059643588991446103c23d806b1126) (ReplayFast.packedGroup 6 0x564537838b065a04840de89e9000e11a437f825908d6000402a83bf010616b4335408391121a0c05485590b16048c10481f680bf05d41294017848201541df82fd04ea005c0ac812f0de204240cc8533159d00e63b9801310b216a444488910c4600e403d80e500be091405483090b1e1d1429a84c90c2625cc33586510cf6062424885c5094e0b7c0ec80a280bf188c44c8897000e16a401c80831112039413c8021003e006402a83bf002601ac44982fd1122017c156808a80bf00e43118899112e001c2d480831112039413c8021003e006402a83bf002601ac44982fd11220ff4045825d00be02a445e408d8b9a1712045c88913ea14a43a2862301161c34384897310c609dc0548b07049e1bfc580408b90b216a431184c9015222f427384a70cea19ec061825510c619ac2d084ef0379020e44480e500d6224c44883fd02b6056434184690152091445e867d00bb0564010801f003222244658a9c8073004c42c85a915ee22240038055112e0efc511840f01da22640358893186e188c5fd889118ee017438782af055a303c54e82b5054e0a9449084c9097a28342f4874707f600e4122823f048617f4184863116420d1c1c48863155629844c18ca90cf61f3c5d5857b0d962ecc27d89b10106000c381808c810703b454a808a8073288c207888901da01743878bfb112e004c003889911220abc60782ad153a216402a83bf056a0a9c0358893054a248425e8a0d0bd21d1c1fd80a90b5230dc63b8b2113ea0d1c1c48a6113062aac04d85290f9e15ec6548bab0d962ecc27d89b10106000c12680390cea129c261408395ee03b45fd8c770b92227c2be8519152a1154547843914f2110c601857280bb004c42c85a915ee22240038897077e288c20780ed00d6224c61b862317f631dc02e8245047e090c34185fd0d220c2459089f5054e0a9429a8537155625cc6548a3f17561d1c24c83fb14c218cc2bd80830b1e19ac506867b068e260c3658bb3011e000c38187fd13620232047cbab1642216434882a701da103c4fa8aab147e163c506834713062ecc5fd874707f6298436584990c6615ec44982a5152a022a02ec05d1112039c0018007015222f425380130b522164061889900d6224c44883fd0cfe1a6c2ce8689128a19ac3af86110b5612fc2ba842a80bb225c44c805d13ea10c400988591112001c02a83bf00d6224c17e889107fa188c047806b1122224c44c83fd112e0bf400383bf1112015402e89f50716019c6438bab0bea2484009867f112e32a40f280a9152a1c845068a23111203b42f489f5155620640238bb317f6103c3a383fb08c61b2c1c487cf0af61d14590885915ee001c02a8c3700d631dc449816501c6300c4b98a1f0a1e08dc3f989fb11b20a9c31285f7126d023e04d852904a6097c26682d9022e0b5c1688335065e23ec3fc812109a206b4264870910c61542046c08d1806287c54a87a6811b28cc2be851908aa10e422185231942145c63d8961181e305a045cc77181e13ec4d8809117562aac57b889911260bf45fd8891151e038c53c8c8718061a1c60b850d0afa146422a84390886148c650851718f6258461185c905aa0b7459388fb09b9020e44c889305fa0efc4488871078a2abc45040818a2e23a42918443080210e2033c1390046284202ec9210b5222240038897113201ac449889107fa188c1e283a500ce039c0408889112205640f280a915f622f4174805d01162a7437f808d04ba0be421084bf023e107a040c88901ce01541df806b11260e5414b80a9071d019e0038891112e019c03588930bea2fec44b8b21111203b454a8a230b5224844bd8a0d05de260c4fa83891132103c23d806b112622441e280d3070a1f3c2bd8aab0c4607940548745000e015400982fd186e0ff463b8ca917560204643820701b2180412f84cd05a20292033c06b11260f144448055077e226417e806681030bbc4c18bb317f62264207847b01a60e14365867f10b22bdc071816512e6300c50f83e70fe627ec46c82a70c4a0692033c395052e036c4fa805d05e202542ff4007912e22644448891000e073403382ad153a1dcc38782e50482004c33f84bd0d361944041827900f603940548291010e02f419e880900ae013c17d8489010211a435684f5025e040c19d40839112004c33f800700ce1c3c12080a90106216412640838d362484009806b1126226444b8007111222440e6824100ce0ab454e8ca90cfe1dcc3878a2301da12f450685e906a2303c0478c87177e30dc5fd8c770bea020c59083bb0fa615ec3f789b1104a11540798438820716644d240f38886148c6508a1b0afa227c2f98a61028e216445882a6819f2c8417789250ad1020e33f85c909fe04a4372818080cf222404180e500d6224c448889907fa225c003869b048207343b980130cfe019c12e84cb0152021c027824f108e09dc1f6897310ba0b942e140679122020c13c8899000e01ac44983fd11121a6c26482410ee6004c33f8623097e019c16f82e50e12132c054866b10c616bc14880871172015c04088ad0f7e177c39b408397562fec5df8351112e2264003806b112622441fe82fd10ea1bcc25e8a0d07761f4c2bd8a23081e222407685e90e8e2c842178431011e321c61b8c77181e32a404183a3152a2a4c177837714c217cc0678c990bea))) (q (q (ReplayFast.packedGroup 6 0x222400b83bf07a6288c20780ed17f62eac0168897112a001c385889100d6224c43788b5002e2eac2d8803f008632a41e989f507122aac5908af70a4a32244448055077e288c20780ed0c462fec63b897b07161a0c54a8a0d048a034c17780670e8e0ddc23189830ff618cc3658bb3151e303c2bd8a1f18060112016c02d147e1d1c1fd8a610c6615ec2b38a0d138a260c3658bb3008621bc2b38a0d19522aac5908af7112a2eac4498525191222240768a2317f631dc61b8c0f0a86300c50f8a8f1529017618285ea80af0af404640478d06091402e4045986e150a01fc7730c462224003803f00d6224c44a8017112e16c412286830a8e1a9c1e9864d074e0e74121823f0e1621bc44882bd008a01ec16582db008d01163118007007e01ac4498895002e225c2d882450d06151c43789f507a6132430e886301520112023c2d311450116385889110de22d442983bf11120a5c14a86771076011446489b3094e1cd2022c89104a616942e2403f8ee6001c38588971112005c448806b112616c41e98895040e01544fa895b06c61c841df862305ca2134127803f0d1e18640e988a0807f018c448870b05ca21bc45a8075058a1514444850713961a6c1e98895040e0d8c42983bf007e232412689c3163e1b0417d8297073e1aea01fc895160e1a1c09583530d02170201cc0310e31005e003870b10de1d1400b803109921c6200bc03917f62efc1a88007097a283443783bb0fa615ec59085b10c46005c3cf8a23081e222407685e90e8e1dcc34d80a900d6224c44b83d318ee22546448525181e00fc61b8ca9008a00844a780870fde015c54a89b10b1a0bbc4128377092e298421c84810a46328450d857d113e0e5c02380ce808b001c4298b211446103c44480ed000e12f450685e90e8e225c44a801700d6224c31185b107a621bc3cf8039007e2a54177837714c216346548c370ee61c2c1dc8c0f0a4a32245fd8bbf06a20eec3e9857b18ee11b441880450d0e18dc34088b1054e033c1cb8543180627ac5d58bb2808f27ec3d2403f912a04d41dc877311121c2c437869b015212f444882e5039a27c41eb849305722a742838975018e1a041b0827108d600fc023801900f6021c05e804f0079011e44a83b9026a25d43aa8533040100e6003886f0e8a1c2c01c804709921c62022c3b90089011e4448007112e225403588931122005c3b9870b05ca27d44a88266808b04d42d886230f3e1dcc444870b0d3602a41418049049a1b1433b83090cd60e0c2778123037900e600380171122225c01888791129005e003886f002e16c44298a0700d6224c511840f111203b425e8a0d0bd21d1c1fd8351177e2fec63b8b2107761d1453087d3195215ec40c8983072e30dc2648487112a32242928c0f0a86300c4f58bab176500b644a80070e162244035889310de22d44298abd0ff60a9c4718687056a1334083818b06a5005e4488017000e0f5c4f8886f0072225c0188895111212f4021870b00d6224c45a877301520b942d883d30b9601f41888469005202e44e180b701ca1a1c21681dd12b9005e003870b112201ac449877305ca005c12e83ca802f001c264889110a602a400b88630b3a00b4253814a805b01ac4498773000e1c2c44882e50992005c4318677011a225c0188895008621bc28380390b9614f444484bd13ea22d42d883d30b8a206c01682d505ba22da00bcbfb112e001c25e8a0d13ea22240768a230bd22064023806b112600c444a804310de141c5d58bb313d6300c54a80390b9614f4654840f0e8e0fec4958397186e24cc3858891116a214c3b9869b01520b942d883d30506188c18483e90b8e091431e807d103600b44e5801700da06f425384ef0b3a19aa016c3b91122224c03e83110796093c192802d0052026c4e1895e8073001c44b870b112201ac449877305ca056c0ac8469007209741e54039800e21bc44b81e507d216c431186830c7a222438580a90a0e32a461b8bfb144612f4506840f01da17a43a383fb12562a541778047072e056c448815908d200c40358893116a214c1418a9d00ea272c4288bab176627ac6018039112211a446888888073005c0de84ef0cd625dc036401793ea2aac590806b112622542928c891446103c44480ed0bd21d1c1fd849f15ee24ac22485610af602a463b88e3181e2a3c27d8c17122626c428686f7104a15f403682231436129c2b2893d0f06061c2cf8170800f131400340138cfe25b2003c889000e00e412081750b52017c44c8889112200e444b800700d6224c17e8623008a004c29980170ab20c22022c06b1126224444c83fd112e001c1df888900aa00e4120805f13ea07d4178820d07d9005e15681cd077e06f4090810908d21bfc041401391322244156870f00be01ac4498623112e22240038039039a005c607824100aa0efc0098a23081e03b461b8bfb18ee2aac40e86fb0136321c23486ff06c61dcc0228a95175617242fa80d3097a1d1c506849f05de0ddc3e68ca916422984319857b0fde26c441284550872110c2918ca1143615f444f86cb01920a9c33f88591161020e564826105f6153202fc06b1126224444c88971112001c01c81cd04820bf41fe815b02b22a742348a6f0dfe09741c5825913d2017c44b81e50c4601ac44888931132222401c81cd153a097417e83fd02b6) (ReplayFast.packedGroup 6 0x4a4467426d8afa08f42404267993a04a42974265982e14342be845912c2112c37781e284c3283c5318224849b15f411eca1b008104a60948c76801715c400542378e9a002a11ac89d0e9908ce08a8468844b1a6450188430f6d05e66078178840b227c08b843b040905e60bc8117182e1de2080c1010dee1fec4fd84ff0f05088e3ba856c843b08cc3ea420f86a2061a103cbbf14aa081a106c90512f1082e2928c87119d082650d8829036210e4221804103ae326c46b8373119d078e02081d103c5081e1a888f8840b2fec5284201919e075a0fdcc9d03a90656607819483ef1ca42f4874703062984365889f022e308c612894f14a21d641538457120907d634c808e82cb16d40b241f38e5217a43a3849f03061f34530863315ce062c6118c25129e1b2c3ac828083bb328c24141d99946111a0ebcca315710756651845c83a7328424141d19942111a020cca1157100f6020803c839731f464641c7976a1f6a0d8cca908a906ae6548496834b32a43d84199952213ea0cac7d909f5062e2bd84fa830f2a443f7418385de0dda0c0ca5906ed05ee1e08c0482f32974602417783f21ea43454175898a223a06dcaa501b505ce247856082e32a54131416d912a254444686f1061d05960b28250802f22546448525104a286c6078016828b1a6c0a241658a160e620a0c89902821c4a0acc887097a223a0a3c1830a1605da0a0c94b08d903c64b080f1024504e62288702825f0fdc20983f28253020c63a41238f0221ea08bc8210a19042e0f98af6814b2554052410991c6040e222836e81e72b8c54a8af70c96222c53d845681c71df4388855681b7221c25e888e81b309442da850b0381033e0d783c8818f1c2c4298a8681872b8c54a840515d6222c131844f141e255457188bf141e029630482a6807f262c63b8ca9007e30dc16640a38afa1b4c03a889e8137158c44c409586a229f2047c92d1176109a046cc7d0a39022e22986ea8113146441486531911021e3cd8796810714944d640818d4a233203ac4a3132101ae394890c80cf222451180ed04c5018e54a840480bf1c2c3878816802f328460b844712c20c3463d801680bb225409a841d057225d45104057800e223a023c2d105ae228a022cbfb112225841118c23184a253c37b82d91186244a01fcc770102224a003ca77000d00e62ef85e10e6900b6122861c800f001c445401791ca1772003c4c5000e005c3a2870b10de132401c40179446225c0358893000e16c41e98017077e00b41af88951112015443786230f3e1b1405489dd152a034c4718c0f0a4a322414180ed17f6224463b8b21061217bc2c68a0d0776051c0678a610f9e15ec023806b1126188c44485b107a60efc02a88950d8a1e7c05489dd06be1d1418484c9008a2a742c1803f00360d8409c838b0ab2271c26e404793aa23fc3208047008632a45d586cb09f630dc4d88825092e10e424085231942286c2be889f00ae0a72023c86f112a04d41df88890c4616c4264806b11260f4c1af80550f3e1b1405489dd061227542ac81bd024223fc36a8745008a2c8451180ed11c62a5406985ef141a051c53083bb0b1a033c3e7857b181e14946448c77126600fc5d5854d07861b2c17d870309f6098444f824f0882042465480470a91015e00d8918808f30dc3fa4045912a04d4000826904a218dc2778687037a1564091403f8b62222444a83bf015201ac44983d306be1e7c533858301120ba4173898506c222f420b863701d20a4c509402d800e01ac44988950a4a322444b8a23081e2224076886f17f631dc5908389008e253c0168043186e1c8450685e9103232a43a3837708c6260c3e7857b17561b2c3fe89b1104a125c21c84810a46328450d857d181e227a016c047129e00b40038389164201ac44988950a4a322444b80170b620f4c511840f111203b45fd889118ee01140168007112e01ac44480ed144622445d5803e808b2eac2b38ca9109a19346078a0d186e17a440c874706ee118c4c186330d9615ec3fe889f136215f450d80450a91011e003886f13ea0e245558b210e1622440358893116a214c57b88950a4a3224444801700aa225c1df85b11446103c076862317f631dc5d58047008630dc3908a0d0bd22064654874706ee118c4c186330d962ecc2bd8057186e2aac44988950a4a32241e98bfb112231dc1c58683152a091460780670a861fec30f8c0280af0ad41538c0f0a86300c50f8a8f1529011e44b8895000e2244035889310de005c5d5802d13ea0e245558b2110a62bdc2928c89111201541df85b107a6288c20780ed17f631dc01f82b5054e28fc3a383fb14c218cc2bd8567195221343268c0f141a2a5461b80c9151e1b2c5d98a1f1806150c022c3e508d20f5c18c403f90de0e245908853112a0a0c20785b10e16188c0ad815903ca25ec3418469152a0fa4506863d08da303c06982ef186e20c43a3837708c6260c65486f90c662ecc3ed85f9107900b64fa800710a6225444b801700d6224c2d883d305062224385886f0c462244103803f0086281c0168019003e00840728047008a0914054861d099214d4431861303ae074402b877f0eea1d6c4d988ab094e0172022c88900aa1c2c311895b06c62c1c27384c90dfe093c0eb84a90b3500b600385b1112e00fc43789f507122aac590806b1126)) (q (ReplayFast.packedGroup 6 0x1bdc489870681e321bc0188c89044e0564262888901da288c48e8a0d057e2b8c61b8aa9111a2efc4498c770a4a2eac1a88a7717f6303c4458a9503ae1c1c0ef8b2103ee07cc2f98a5503f2110428c80f080ff089c0ac888d083a0c1c3b9803101521c2c328876d098a222415f81c314ee01fc01788910b7e14ec2018229026e27944454229869a0d544ba8681034a11ac445852108fa13c44ca4227883a0c1c00383b9026a070c113889302b2223c4378a77098a12f4017850711222224054803104ee1db42018241043e2b644ba8751034a11ac19c8252844f0564183869b000e06fc20e81c307fe1dcc38581350772223c030886f098a194448e88890eda02a4018824112ea11ac05c821f085a00d43a883da82d305a44444221911618ac3bb40818e86216404041518a0a0542108c3ad111907fe2eb85d90e6907e6489835102f1077e445888d0c8a2aa454a81df1646131425e88891446283407684f283bf222c4468645152a0bcc4f98aa9050608945118a2b0b4d05a60738168835f20a409f419f8996132442f8673156105863c68a4882bf288c2f4414187c205020aec9cf022214520a0c7cb0d7504f6385889881eb1d9c34d8762816f13144444081836a1424287808081431c3c009409988d2272a034c2c9007601a44ac40978d320292047c19f09f900264068857001100f601e808f004e2234445886f091627d44598929099208ec3d582cc807b023c181889710de009c4468639155216dc3f9801b013214fc04b80a912360c2424584c9110e283411d84870f5601f403588951912224c015836102361034445815f04220cbc4fa816114b62b8c01e80b7186e303c16082bb17f6308c0d74099811e026407a87910f2619aa04cc08f0606225c4378027111a16dc429815901321e443c9866a813322541db85bd155e122c05080d501320bd4445409980fa023c1818935013209f207ac8530b6e21bc04788970086009c446848b01ea224c08d80a10606007c00d889502b201f406a89ef07460e9c1b0888b13ea05d425e809903be222405488d30442089c09e866f13c503d63d587170281035611d82d6814307e4206846d05ee224a047c159004e223404785331115023e2db886f004e223424582bf00fa214c0ff8639061208ec4b589350132023c38f84b10a1611bc09081df11da08a2047c7ad011d026604e809903bd009e0038027112d023e1f183d911a5001e0038158804f05641df886f098a222402a85b700fa023c20180430152222c25e8031112a04ac183815d05ba08ec11c82310d42009c1ec80a105b5009e44a83070256100c1df8301098e035407a836d06ce0d9456381e70cde02e40138a5a85bb24d415188d28143028407781e685b72694473868f0059023e2db84c909961acc38588951912214c2db886f186e2b8c2628a23081e05ac44480ed097a28342f48ad1093e24543f9801f003609ec0a0871308da224c63b830303f217d408d888b06c22a5455189ef15c2303c0bb8a1900ce2eac0fe87f917f6023c3e68af70c66192c53886cb031626c441281ab052e12040208a1b0afa227c381869b08e90b36449840d12d50a8e1e683d912d50a8605082cc83230a8415181908507034c4468aa90c8a0a0a16bc6a111150b4e3b5818885a328342e742cd81de077a133c86f111d047644a83b9061604720fac8030fe20dc2052cae3125a029404741d795c6103c0b5883715a22aa4446888b152a191454081f4835f2eac59082370a361d34449852518ee2b44530863315ce26c441281ab052e12040208a1b0afa227c3658225152a06ba03cc07901ca02ea064c88901da288c06180c9000e2aa20d7c5a71502283425c8a22834f223c184823b1301069606a869480af015c17a888c827f072c0eb82670349047e0d781a6800f001c4474119823e04fc08c42b585fa0612153ca7d14a20ad2136c6cb0356227c136428d912631d446b82a6811331d44498bbf072e227c2be88dd14a2305c4b0856b011206c414682968417010410581d68597071c53e8905041a0ad60ca8117056900be017866a857f223c003888d13ea222a14ec72511fa29f214ccbab01e1078e414829d03c507ee0e881fb05310a9636588dd113e29442be8c1705490ae644a8c890a4a0a9a152c96105490a760d8812905390a564bc8a330afa116414a812904c9088e4368222854b1164377844b05490ad64d8857d054f209450d82a583620a720d2c1a5054909b61368296854b116c14b429d80820a662218297861a0d0c21c4295913e15f40f18c1706a22942149cc1706860994329803e8413303c63a8893022e305c2be81e38412286c64c808903c509f614a829906a5051e262888881c721dc25640c7911a222406380e30a621302063c70b10a62234444843f01c6191c063827d0406051c2604139913e04e410241198232228a03dc07b0f3a02f411d84e083b719c40ed4291981e1724525428d888601040eb86531912233a141ca8104490a06140888a81e3081437a857d02f6286c60b804101e20a0a144c7730d361d9c38087628507233c0d28c9d08b610e2140c4650b0909f644686470a0908765df88dc82a3223428888530ee6226c404867f036a0544243821c84eb04844d0404586a22fec5298044834f069c129420f977e10d4107427386a22942138c04103ae) (ReplayFast.packedGroup 6 0x41e00582a6820b002c16540ff8016099207ac00b03b1039600581b081c7002c0e840178016005a01fc00b007d026e005809a81bf002c20840d78016096a066c00b1479032e00583ec818f002c2a740c58016061205cc00b07f102d600588748133002c342408580160e92038c5071131015e00583ee80871e4444c403180160faa017c793113100b615a8898804f0bcc0b58ad10026117a005c89700160264447400b82b2223c0058ae11121002e005827700ae223c2658031112a0c4444984c90f561754017877300ae223c0058031112a02a4098870b0aaa05d4570831500fa009c201885307960b0c1eb811d0d0209ac14d88d30e6a240c25381688017222c017805704ce01f4447800b004e100c2db805502ea00b41438aaf050a1bfc2348363029601c425380430d4e00bc02b846102962abc44785b702ea1c2c133807d004e100c02a83bf0efe0b9c47780cb01ae1d8c01880bd0176272c44a82390462035458386eb0116261c0cb833f0a5a0e341e44043817211ac129838f000609143b980c6805b002c02b8043111e16dc01781750e16099c0138403077e214c05a877f015200c425e84cb099222541838865073e021400089f104b2031413482f904a211ac2a288930f5613c4242859313b61c9c09b883307b2104c1a787e906d203341748055000e00643f68465005a204c11d819a805b13e411f802d0cde08ec3ce40cd892a128443b873b0c7a21a2042c057005e010c4478ae1016a0efc0188895060e0e7c43280a9019a207c042814a819b015c021888f005e00c444a8307103e015c447802f04ce02a43bf870b00fa009c2018853055e052c25380cb0e6a1cec066807d0806037c36488ee81bf000c25e80a9059202ec4e18611047606da066c2531396141a063c70b10a6038a05cc9cb0a0d02d602b8043111e00bc01383bf00aa100c03e870b15c2027c23585b702ea099c05a831315421c840548afb0476062428340b580ae010c447802f004e0efc02a840300fa1c2c570809f08d616dc0ba826706c60e3c01884bd048a2254432830904760624283409f821e15541618113020e0a7a035c46b04a600d405e402f82b201ac03e802e80d7223c3b9870b13f22242017c0570806223c2628a2301be12f4054876d186e031c44a83b9060e1dcc385815904ce303c00585b71642010c04f89f107ca0f5c157840701ea2fec066802f000e2b8c506872902d603b42f489b514c22efc5d58a1502e60d4453e819919122254073846b0b9225d444f81310afa11a422c8029016a030c06a88dd155629440798c1712262584035402f817200a42348277062200bc449409f80ae001c20180df018e22541838c8902b2099c07680e5013e08e44e5846b02560a8c49a84c681cb015c0038403111e131451184bd141a17a45908ae30e5205ac00589b502e62984054876d186e05645df847d0172222c06188b305f610d455580f3040e29540ca813f112631dc29289b1104a303c5df83510531033644a800702560694263409f82b2031c44a80df00ae100c4c780eb01d20ee4183804301ca050c20c8243011626640e480cd020a22541dc812b031a131c07f809e820b272c23540e5911e0564063889501be132402b80070806039c072898f01521db41dc83070ee61c2c13385b710a60d94082815315060b24088846b023e04ac263834f05461a0407f80d50e6a26942538af882a7224c1d189ee820b22541b280eb01d2100c4b4845306aa0d5c095846b020a0b3a09fc88b111e13243b684cb0e1616dc4298a830f560b14164862f0a8a092442d8535090a13c430e854b0c7a18d42ed87f10339037e1338506818f00c4447405780ae223a04cc4c51111015e437888b02ba16dc446863902a6187411d80a912361eb4005888d0c72010c09f81590e1616dc429877310ee031c02b81530a0a224c1ff8895076e0bf4144869b0a0e0e7c23f88910eda1ebc41a86b9007a01e401d83d701bd015e09f889302b2015c1ff86a7050e2abc25a80c70ece1ebc0c4889112d6280404c846a82bb222c09f8893001616dc446863902a6187411d80a912361eb444a82fd0d3614140ac8893111a214c3858773018e21dc0ed8763042209543b68137000615dc2398079067a1a1c23f82aa82a72234299888a827f222c0ac813f112222342dd885300fe1c2c03e888f0b6e12f4437817501aa122c44480a90cd61e34416877302a602ec0ae889100fa12f42dd870b10de054c05487cb0b6e19ac26485330c7204843c6870b001616ec42987f70d3e0a0427b871b10ee09520aec4d307ca0574235803d0845054e4c682bc827f223c44685330c7216dc184888d0b761c1442985b70c2e0584335406992d601a2005c00b112a00c444740f1952a2aa421284bd141901ee46280e5042e0ac4145807a8017223c2628159001603c44488879055e27c444480d1076e10741838889007a16dc437807f038603543d680a9146e07bc0f681f112ea236a068c88d0de2090406840f194ee223a03fc2bf02b101ae37b86ef0f0606ba005c88f0d3603c403f833d044e056415f8ae3155215c4437891d141a01ac56880311912131444480ed1446002c61b888d177e2eac1a88a77005e1f343e98bfb09da1b5c607815316421c0c0618a61041e23741cb820514a215f460b845912c21bbc414813f0f06)))) (q (q (ReplayFast.packedGroup 6 0x2b8c179816b111203b451181831526019c0528b21093e146c06187cf0fa22fec14e818b1122225c2188343046208e411d8893186e32641bc837f06fa26ac1738c0f113e15f4005820d017616cc57d4075904a03940208a1b0afa014460781f680a3223c55585b301a9009e36981048027027c5fd815900fe224c1ff8b21152a0bcc571816b093e2eac28d888f112e0bf4062870f11220ab415780b915a229843198051112a009c03a8c99034a326c3f18c37181e31dc05581871362246453e889f0afa05bc0e8805710ba12f43b9867f0d1213442aa8a0d11622154049801300cd024e049895312aa0c5c507864d120a2a7425280ba804f1c3c5d5807f152a2c844478ae3097a19fc0138a0d14c21f444ef88891446074a05cc0d3080a288c25d8a0c80eb01fc4498159111e225c17e80c5013e224415782ad17f60144643889507fe015c42e870f181e2eac54a8b21118231dc5718c37017223f425e867f09a215540c38a7d141a1ac44d8882501ca010450d857d113e045c611894f00ea08343a988e313be111450c80bb0da621340d886fc8173027c5fd8051190e303c5d58c77186e02e403a8ae7136220940728041143615f404a889e80eb2c8407d8075141d03ee03f8893112e0bf4062809f11220abc1568a9516422b8c3078a2301a60614439884d036102e661b88dd06a2041a04fca77111d01464478a771126225c17e807f07fe015c04f885d018a1c3c5718a9505e605ac4458b2111220ab4157817f1446034c5688051097a223a028ca6118ee30dc5fd8159164201fc54a82f315c605ac24f8bab0a3618cc449889705fa303c44882310172031c06283ff00ae027c1a0819d11f626ac57389b111161c3c42e82ad055e05fc5118239074603ec50680c30d9622244498159112e0bf40628891055a2fec1ff8057013e02e4063885d0e1e303c1188239186e0e8c47d896905ce26ac44f857d00a22eac4498897186e0c4405d811480a3037c1b18051132e1a220bfc09b111e225c17e89df150e080c31d87c30f8e05fc0d18311153a17fa0cec2af11260bf426e8b1311260bf41d084dd005608ca08ac20d149605ba04fc89302b208c444b82fd0172031c062809f00fe224c04d8c0f16422a541798ae302d6127c5d5851b112e222c61b8287022a077c4488bfb135611a41888aa913e62b44530863315ce07bc61b8b2100fe2a541798ae302d6127c5d5851b0c662b9c57b8a0d0356078a08ac159112e0a14143889305fa08c411c83ff11f60ccc08a80df03be224204fc09f03e6224433782b707460d6c198409f912605641188239112e0bf405c80c7018a0ffc0f9889103f20564447807f1116219444b889305fa0edc1cf823b018a02a446084c5111203ac05e854b02420b9c63b8c37152a12f45068ae305e605ac0768a2303062a4c03380a51642127c5d5851b01861f3c37387d1030e26c404d8af70c961c3c60783ff11222fec15689ab053a227c2be8017041a02ec369831100aa067448a80df013e01aa0fcc2ad11f60ccc1d081150056037a0f9ca77111d07be0f184bb14460612063c4310832031a0f6ca95080a222c2d381ed000e11ec4468a0f0c8a29120f6cae3035507a606188dd04e503d641480f483c731dc4d88bab096e06ba087c57d021d06160c2888a817b0bec23380bc82df31dc449856b02de082c0724195901206520efca77111d055e0ab888b05020dec11d81e883bb03cc3908a0c83531b2c0d44187981e061a0cfc0e708f105ce512866a8103020444a41298d0219fc4f040bb911a2aa43834039990e225403f8b21111e10bc2188c3706862b8c5df8129110e2834394816b11162a54202817315a229840cf889318ee00e453b888e807322445fd8c0f0072077411886e7175617cc2628a150316222451180ed018623740cc81b714a215f41bf89ab001500e603f8891036a221c03e83ff03862a6c42c867f0ee6223c2aa80130e7e1cd401c81ff11121ac425381cd08d602a405d823b01aa18744468863037e162c000868c833f2254447888b144a067c384866a833f222c42c867f0ee61cd40ff85e3033d07760e1870106d627444484129897a223a087c8dd14a2305c4b086690dde043c4148129040203920edc57d0cd206ba0ccc8f90409061e0c381990876247a0d7cc77112622546448525035d062e5fd8c0f031507662d384ab1501075600382f5111906ae54a888b080a169c0d541d381da030a0e8c0ab12322b52084c94f0ea604220e5c63901b1063e1a1891b015200ea02dcb21141d0136446804d00b6063a08ec859151103d60e5811d01ea04a429781d4836f2fec08341af904a06ba0d8c2ff15ed06be11e80e4835721cc1304153849a0392053c44b00820392034c069058901ae44380a700d503d60a980f503b9038e0a980e303a503960a980e50355002e334800b052505962998164833b001c2f6419b8762225a03cc079110d00be01789268087010c30641978386002c20a419588e615fa0c6cc77112622546448525104a2eac136409795c6025a0c2ca950505054e0a9829682d321642484161911a001c1d5415d911a001c571857082a712040058442805b002c016403d807a22620a1c853113104fe00581e28263002c146412b80160a5208ec00b03f5044e00582b88223002c104408980160222087c00b0549) (q (ReplayFast.packedGroup 6 0x223c44b82fd04720ffc63b8c37012202540098a2708c21c1a04ac07f00162efc5908a9505e62b8c0b5849f1756146c1a887d30d36224c447889705fa0ffc63b8c37018a015c607870f10ba1dcc53b89190ca22fec3b58ae7141a26c42028ad114c217cc44f857d009a044a048c88d155601d40628057181e1c3c42e877314ee2464328889117f61dac15682af15ce28344d8840515a229842f9889f0afa02443b981af0cfe1a8a048c889144620ac07680f3134e026c0cb81bf05fe090444a896906c6251c33f84e680ef055444981631346056403f888b11b2002c5df8b21152a0bcc571816b093e2eac28d83510fa61a6c447889705fa08ec1ff8c77186e031402b870f10ba1dcc53b86510ed628342028ad114c2285403b8091111614cc2c08867037a22540dc81a10136129449b40919556169c11288dd014232240db4077941a2c8425186d31116236454a888f04762b8c4448a23105603b43258aab15ee14cc2c089c703f901d6030888d00a22834555800b02b2223c44b807f1642224c4448a2301da03cc01c81bf12a21d441ed4051897a223a026c809078d004e445823b0686223c299800b0d361dcc02886390cd600243848677145e14843b287690d5e1ab423f854d0a4e0242005c159164201fc54a82f315c605ac24f8bab0a36223c63b8c37001601345fd805f14c22854319807700ea01844448a23002603b457b80950316045c4d8857d097a283432580c311ba05bc37386f50da6128c48a8c0f03a100ce079803280c31314447401382b222240768a2300ee002c5d58b2100fe0d4444780750dea02a425e8a0d0176030c22688dd186e01dc026889117f6002c5d58159164201fc54a801300be298450a835114fa045c2be8c771126225c1798ae302d6127c28d8633030e26c46078c1707fe018421888c1046208e401f8c23184a26ac37485c904de0dfc10c81b7023e0aa41d78c8680ef01345fd800b1756056403f8a9511162c844478ae308c22834262840500ce286413088dd06a2294203ac04d186e2fec0918b2100fe2a541798ae302d6127c5d5851b00be2984319800b142a31dc04a818b022e26c42be816e80bf01fc57182f302d6223c56880d3098a288a026ca77111d00ce5d583510de9002e00588fd00260d0c0ac8b2100fe2a541798ae302d6127c5d5851b1126223c44b888b046208e411d8c77186e12f453b84c9141a22445fd840515a2303c5308633015213142658889144603b406187d1030e26c403a8c890cfe216401980af0aaa0b84387805f0e12022c57b88630b6a0e8c18480d50d3a091455588bd00ee2bd2019c0751912216433f888f0026002c2628889099602a453b8891068613243b984bd11fa00cc4488159111e225c1db80130686224c17e888b118208ec1ff870f06d61c244b989c10696218c2da827704ba0c2406a8245051e01341c5802b0ab900ce3448033094e2bdc0a58897112603340ff82ad01aa0342019c8590cfe31dc61b8159164201fc54a82f315c605ac24f8bab0a36223c44b84bd141a10145688a610c66131444480ed1446030c3e881871362132c0548c0f14ee2fec4488773076e0d0c44982fd1116230411d83ff01221a2445886b1094e052c03b8aab155214cc0ca80d5062201542da86ff00022a741278ac900660bec29540779446056403f8a95141a22240768ae30c962c84061888b186e07dc03b857d041a05bc60b8123007e042461140758016004c47e809f00260564590807f152a0bcc571816b093e2eac28d888f112e12f4506840515a229843198893001629dc4488c0f17f61dcc29288fd08620d0c4458231047231dc61b80a9098a132c4448a2300ea03b406189730fa20a7451781870eca1da44d8882501ca010450d857d113e07dc6118c2513561ba45558757114623ec259822304fe04842a9409f813e224c005852518ee30dc03f8159111e29dc4488b21152a0bcc571816b093e2eac28d8013097a28342028ad114c218cc47e84c5111203b451180c309962fec1a1805f12e616cc06a8aab01e6041204fc77302b2223c53b889118ee30dc590807f152a0bcc571816b093e2eac28d8897097a28342028ad114c218cc262888901da288c06187d1030e26c42658c0f17f60d0c04f86770146192c57b81cd03fe03540b640a3912614945d58b2100fe2a541798ae302d6127c28d86330125027e449815901da01fc59080c306862eac4478a95111631dc61b85b501aa2aac0fb857d0225024e3e8829d18ee30dc0d780a30209002e47e8159111e225c009843106862c8403f8a9505e62b8c0b5849f1756146c4458231047231dc4498c37112a321c05484bd098a132c506888914462a4c03380ed0306030c05287cf0fa21dcc53b889117f60a740c580750cd625cc51787650ed2303c0498c9906f20dfc1be89ab05ce227c2be800b041a02ec4d984a702d1024e61b8a77152a0bcc03f8ae302d6127c5d5851b01861f3c3e88bfb053a062c4d88891112a19fc3b98c870d3623f4445882501ca010450d857d113e07dc6118c2513561ba455587571146088c4048a6d04fe154c308851103761d2203acc77186e056403f8a95141a2b8c179816b111203b451181831526222c03380a51642127c5d5851b01861f3c3e88bfb053a062c4d88013068601d40ac888f00fe222c29a8a95141a) (ReplayFast.packedGroup 6 0x2eac3198bfb15ce26c40768a231642030c365889f0afa05ba002cb21098a222444984bd02b201fc03e82af00162eac50084690e3a225c0158a9507fe0784090896b099e03b45118a0d01520bf45fd8ae3018608340028431085e0f4405d804f002e255401b80c3041a086c0798a4f032a2aaa01bc24b177e07a200bc6d30c962bdc109840b03e201942c5825f01d60dd447d8334800b01fc061820d152a2b8c02b810b0c9607a43698bbf0946182410d822d0dfe03cc00284e513422aaa000c4bd141a1ca40ac84c502be1d1c24f807f15c62b4444480ed1446224c44b82fd17f601f40058c77186e071451c8b21068a2a5406180010f9e0f742348c0f0e3a2eac365818b136200fc60783dd00fe070c57b815901da2b8c3258b210b72224c44b82fd17f601f400583ff18ee30dc13d8915023624d457e86d3065e241410682b30272308c2be8017006e2164117403f8b92227c2be803f041a07a405d884d177d00fe61b8c1712c205ba000c4bd141a1314511807f03862bdc0ac888901da2b8c44b80a9152a192c59080c30e52057c3a3849f15a228e41a285b911260bf45fd807d00160ffc63b8c37175618cc00086cb0ede272c0c4818b007603ac074846b136208b408d893515fa1b4c20484dd041a23ec1d383a3022e10c42be8085124600dc2298b2a800331dc61b8159097a2834262815f00fe2b8c394874715a228e40008b21093e0d145d5863303862bdc4398aab0b9e1edc03a89b117f61b2c44480ed14462a540798905041a045c2be803702de1cb4489803f003a0a4201fc07f1756070c57b8b2102b203b45068bfb186e00fc0b38c0f03a100fe571814d020500de555807f03862bdc590815901da2fec5718c370fe624541b7872d02dd000659084bd141a1ca40ac84c502be1d1c24f807f15c62b4451c834511262eac31981c315ee16e444480ed14462fec03e800b07fe31dc61b8639152a030c32586cb031626c4000891515fa1b4c0e0820d0a22045c2be81ae800331dc61b8b21097a28343948159098a057c3a3849f00fe2b8c5688a39068a224c5d5863317f622240768a23112e02a44908533038618e406186cb031626c43e8869b0b7201f4005803f0796024400183510e3a23240d3803714b60004335850b012a2164289817d094e268c07088ef181e1cac612889f0afa05bc28c896101ca305c02081e914362efc03b8c86812b224c5d5889717f631dc61b889519121494484821d020d024663b8c37164212f4506872902b213140af8747093e01fc5718ad114720d145d5863317f622240768a230386030c365818b13622bdc54a864b0b92303c44f857d164230dc0b781af12c2305c10686d3032a293a03bcaaf05f100fe63b8c37164212f4506872902b213140af8747093e01fc5718ad114720d144498bab0c662fec44480ed1446030c365818b1362070c57b8a950c961a6c054889700fa002c2a2825f04ba11ac52d80bf005600d401482fb0b9208b435b86d309ca083408b857d007e303c60b406180661cb2026c159112632641bc831d0cde0f2a005c88f1242002a009cbab041a2b845fd400b98ee30dc0ac888f00fe222c5908ae3152a0bcc0b5800b039e2c2c0e18af713ee298411d85f1093e11245d5863302ea195c51180d310e6098403a89b1111203b455580130afa01345708bfa809b01fc5718a9505e605ac57b89f714c2222c069887304c21f4414e8061022d004e00581c302b2222c4478a95047605d432b8b21144622240768bab0be22aac0b7801300c20a245fd401382b2222c00585b9038605d444480ed144608ec2f88aab111a004c0e281c91126223c44b82fd16422304118823907fe30dc026872d051222440288aaf0bfe213440f819b03ca11a404c825d01520b1c056811915f501d65d587d114ee2fec14e818a80c301fc571888b152a034c57b887304c20774106405180fe2efc25e8a0d0065013653b8bfa8027004c53b888e80270564590807f15c62a54179816b0016073c58581c315ee27dc530888b111e08ec1a181750cae288c069887304c217c4555888901da004c50680f3038e127c22487cf18ee30dc5fd829d1756062c10689b1022e15f4028807f02b2223c0058c3715c6070c4458a9504760d0c0ba86571642288c0698af710e60984179816b039e2c2c4fb8a610be22aac44480ed0026283407981c717f60a745d5820d022e15f463b849f08921f3c0c589b1120a05bc091836f0fe6236402640519226048c0b7404d981e0742009c4bd111d002e0ac8b2100fe01844448a2301da002c06180511419002e0058bbf17562c8403f8ae3152a0bcc0b580611446034c5688a61142a004c489849f0a360d443e9888f186e2374103817b14ee05e45fd818b0cd2048c0b7401380161a6c4498159111e225c17e8b2100fe0ffc0098431018e031402b8077112a1c3c42e841b0cfe1dcc328804d13be1dac55581471446283407680f28027224c0ac889705fa01fc54a888b16420ffc57180130fe6036c48a8a9b023606943fc86d315ee0cbc37e85450d861b3c5494013802601dc03a805102b201fc445823b00ee0d0c513888901da223c2998581037a13ac5118b2109461b4c54a8ae3141a192c57b80d50cd617642eb859c8027002c5df8159164201fc54a82f315c605ac24f8bab0a360d443e9869b1126))) (q (q (ReplayFast.packedGroup 6 0xfc0258329064e079c07b82c30d2604ec12588fb000a0b543b9867f0239012e44b8003111a056c01482fd077e0e6a01fc3dd000622340138897077e0564448807f00fa0bf41ff800101660784194839a806f009c44b802b0862000c446815b00fe22440ac83bf004a00a41ff800102ea222401b82e1007e225c17e8001064e0e6a01fc4bf007e0ca4058813b11f622dc07c88c6807f000c4468897077e0bf41cd4037804e225c001888d02b600a417e889102b20efc03e800106460e6a016c0ef013a064a015c003111a225c1df82fd02b6003c0068942804f2b8444740198002023407a8c890ca6029a001c003111d00263968016800724840014005807e0002001c88b0006131454a801915ee01fc5718a2301a621cc31c85330d361dcc00487630ed21d94013805b1642222c29980030c72002400c87730d361d8c3b48765004e29dc5fd8a9515ee0564262888901da288c03f8ae3097a28343258bab0da608346078004804f000444587f716162c34304843712de182c07e8587100600ac0fa874b0f420a0200cc07f15c62a54179816b093e2eac4458003098a288c0698ad10f9a056444480ed0c722bdc26480010fee14cc44b8c370e021c245fd802d06d616e451c85f101aa2c8400c83bd091618cc05487610cd618b450680d902ca13c4512864b050232241a8800901fa27343cd86650f2a31d448b8c9b004d00b6265885d0e022fec384807f15c62a54179816b093e2eac4458003098a288c0698ad10f9a056444480ed0c722bdc26480010fee14cc3228c3712e605942da84f10a1628940478221050205f4644872b141a2a4c4a68b210032303c612864b012e1b2c3af87610c66062c07f820d0da6128c48040038096131444b8159005a0064001804d097a0004445807f15c62a54179816b093e2eac51180d315a21f345908a610c6629dc5fd86cb03162efc20181c30fee2a1420e83070dd6035c1db80a900f6013c05d8905006d012e262888880332c8454a8a2301a6222c322807f15c608942308a928007015c0ac80e7003a006c00c802d039a01f40e18897112a107418386eb06d60ab40018bbf097a155402580a900d60374127829b02661cf2001c89700fe070c44a841d06d632240ac80e706a2000c5718a9505e605ac24f8bab1446034c56887cd005a2c845308633181e01f4000888b0fee14cc3228c37142a061c53b84bd0aaa2fec0548a0d017a29f406484f711ba04e4381810e80af00b40e1889702b2073402b841d0dd60ab41b5801d003600640ac807d0992000426584bd0aaa235403589ba80af2a14000404d9756237453b8bfb186e01fc6078ae3152a0bcc0b58a2301a62b445908a610d96015c2be804c80af0d44102404d809a118405d888b0992000402b8241112e056401681c31116107418380d7077204d410f804e80af225451284cb11a9013603f8bab14ee2fec1068ae3152a0bcc0b5849f1446034c56887cd1642298431986cb031630dc334888b099200045d583510dea1cb4265804c809f225c03f81c306d618e40ac807d0a6600043b98555025207fc06a818f146e01740938172809b005c644803f944a235201bcc0f02b201f40e1800111161fdc2998037184630942e484ff0eb208540ab4037986e2eac000812b1912049c512866a805b29dc448402b80021fdc34d84e308ea07d200bc6ef105209c40724005802e2c84644807f15c612f4506872902d6127c5d58159098a057c56887cd14c218cc44480ed1446248426484cb0152305c53b889100fa000461b888b018614cc3fb86cb0316045c2be84590d3604fc08886ef000a258423a84ff0e06067c1ea84f7047626ba00bc4c90996000446a8a251115002e5df8bab06a223740cc40058cbe1e6c0b240019116223c0008a77112100060008a77111d000644784bd141a1ca40ac84c502be1d1c24f807f15c62b4444480ed1446224c44b807d00160ffc00084cf152a2a4c03380a5089200140658b211756042c06186330c9600ac63b8c37097a28343948159098a057c3a3849f00fe2b8c568889300022a545498067014a11240028bab0c662fec44480ed14460ffc44b8b2101861b2c0c589b1001601f426780cb021625ac01b80170996000403f889307fe002c054815900fa12f40028069141a13140af8a95152622240768a23112e2c840618ae3099e032c085864b0e521d1c5688067014a2fec5d586cb18ee30dc24f84490c66062c4d8877305ca25cc287870905c22174016842f086225ac264803f16420564262888901da288c25e8a0d0016224c03f80f301761b4c55583bf094618244f38191032a20241d18a4f04aa260402c88a7075e1f8201fc905041a045c2be816f181e1cb40e884a311b218141b781cb155500de5df88dd03d2045c2be816f181e011460b84a3115100ae4498895181e14946448c77186e2fec5d586cb031626c459083510125005e25e8a0d098a288c449815900fe000454a888901da2b8c005807d099e225c1ff80050196042c325872902be1d1c24f8ad11526019c0528449175618cc59080c3024a00b421881e117f631dc61b821b04260334369804d0dce321c08240058016056403f807d11260ffc000896b140211a438e85c9186e303c0028c1712c231dc25e8a0d0e5213140af8747093e2b8c5688a951526019c05284491112) (ReplayFast.packedGroup 6 0x30dc002894f001a2fec5d5800f02b2223c001888d002222245908a0f00fe2b8c0ae8a23113a2b4449686cb113e15f40048c7502c2146c31981a9136209e444580010fee322444a8131002e0fd44b08089182e01540098015028a1b4c57b82d0802313144474005911e00142628888800b00144718bab19122254007800d17f6223c44b800918ea000c0b0815d15562234000807f15c630dc5908a0f0a36006413d801b021a27f454a82f3147e2b4449686330d9601d44d8882500222bdc00e8a0d02a600043b58c0f113e0ecc381401d9912002463a8c37111e003c03f8ae30006057455582f3147e2b444968b21141e05845d5851b0c6601d44d88825001a2fec36585a70dfa1b4c00981170afa286c02080e28033000c0b08bab111a2c8428d800f141e0014471889519120574555807f15c6094c1a88049002a2bdc00c8785125a18cc00e86d30dfa12ec5118a81152900760048c75186e223c03a89b1001a2fec5d586cb0002004c082811711ae15f448c801712c2303c60b4019912a000c446800504a6012400a8af702c22eac4478b210a36003c50788e3001a01fc5fd800918ea05745558ae3186e28340318ad1125a18cc365807513622a542d386fd0da6004c48281170afa2c84644800f00fe00345fd800915c630dc00b8131181e0062008c00d1122225c0018010803307440224015912e000c44683b9001a2244403801192a21d42007c88b0006128c006800f02c2057410d8af70f0a112400880151642303c6448955000218244e4891512322fec0048c75186e2eac3198ae7136220940008bab001a086c57b89550c12272448a84a312322fec0048c7500062aac61b893b141a07b4365889f0afa286c02080e2802b06d4000888f144a0014222801502921e1c32d8620802b00044478a250cd5004600087f71115003e001815d04362bdc3c28b2114c100165908005098a223a002c159001e001444480ed144601fc571800302ba2aac44e8ad114c2123c4458af710e62a5454082610f9e0004010801d13fa0d440068bfb111e002463a8c37175612f450680f302090016644888b036a223c2658004801f0034448807d1112100c4478897000600040078c87191221e44a888590e1e1d4413b855509a20b6433586030585003e006888f00fe303c444821b01da2b8c001815d144622745688a61091e008c00e85c9000200844fe8bfb001231d461b8bab0c662b9c4d8882501ca010450d857d113e1b2c5078171097a2832006ca77111d00260ac800906a22efc001816116422eac28d87d3111e003454a802717f622445558c37002211a40158af7097a017c5068a6103da17cc03a88dd14a2045c2be8459001e32240ba8889144603b4028872d002d003e447888b0002289400740118006225c446827706222254007c88f0002049c3354009801224844474009911e222c001888d02c22eac590851b152a2aac0ec807f15c60574179853915a2131425e8a0d00ce02943198a23111203b40618075186e009c5fd86cb112e0034448800f08d2132c264801100e603cc00981170afa11640028c89112a0bf400a80df086210bc054806d094e2bdc60781c900de0efc03e83ff00020064193825f06560c7c47180f7004a033c116836f001100960138891112e222c0028895191200040418c37011626ac07f4019804e224444b812f05fa01fc1ff803110ba000c4468055077e01f400083cb05c2006408d83210652009400e80cf01160304539823f048e24da012cc0f0002020c61b85c901fd006607b835d066d00460068027112211a44458897049e1bfc12e8579000a2252007c88f112e0004001888d04ee0c4433581271129003644b8003111a0034007815b004a004437f805302b22bcc0ba88888023095c44b8003111e004400c8951016d0066445802d112900461a88bbf000605840008b211756146c3e9888b0fee05644478257152a009c5fd815d155601fc5718c3715ee00a44448a2301da22745408ad110e6298413085f300ea237452881170afa116400887090e1a25cc431800509e232241108019002d00b60da80048057225c17e83ff019a00e405a4019941a0182008c88f1116000c1a88bbf02c22c845d5851b0fa601fc5718aab152a00a45118a81113a2bdc439826102ba2b445308075186e009c5fd85f311ba294408b857d08b2056444480ed1122053c0128011001e12f46078a0d0aaa00cc4e1872d0dee00643c18101122a1722014c4c5111d0096013889705fa01fc4488159111e0bec03e888b00021fdc0128035000622340ad825707fe1a6c014876d05c60b84059855508521adc043851f0e121c344b987a30676218c01588970006223419e83b90456157a015c5b3000a13a444a81370a02064c23f82a1035a06cc13c878904a500a644b888f0006223412b888b00520ee444a84c9000900a644b8003111a056c0148035004a056417e802b0736009c448807d112e0ffc000832706460b0c387802d07ba00dc1ca402d804e225c1d183a700020ca4448807f00fa0ffc001888d03ce03dc349813b005a0ee4457889505aa2164268402d804e225c4488003005a094c0238431072900de001888d00020cf41dc822b010100ae013889705fa01fc4488159111e01f401a8029000622340ad825711160ffc000802b086200dc38783dd07a2)) (q (ReplayFast.packedGroup 4 0x4c00783d3001622543b9850510ee056400485550ee6103403e8007111a1a6c0548079007611fc4f786870ff205040f5827502ed002e0048007111a18e42998020800300540ac8891081a01f400180010016006403f84d90b720044335400b82b22244003888d112a1034445807d0002046c00f801b0006008c096800503aa0354150400182b2001c55484c5144608d4446888b0c8a227454a8a81030208dc44480ed17f6000c0ea81d701e211243e7800103162eac365400182b230dc0058003000e22344458645098a22240768a2303aa03c40eb8c771362001c4468639181e14cc5fd850512320002005c007111a222c00486390a660082003cb2102b22eac0038ae3098a288c207816b093a12f4506815f15a21f344458a7711222224001800d0f5e132c00284c9002e00540548a95152603b413180a50c662fec1a88c37181e030c3e886cb00ea009c0ed8c23184a002c0fb82d9004a2aac23580d505a5009e44f81db15c2062a000c00103190096000803c804300040a88898803b00040a14019800200ba00bc0010d65005600083ce802700041d440118002010a007c001136d003600080708013000409e4005800212ba001c43300030564000888f00fe2b8c25e84c5141a222451180ed02e10006000888f1116132c0164001981e) (ReplayFast.packedGroup 1 0x88f00020054449400194ee001c446888b0a66131444488910006225c0048001003a001431c80d5097a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880a000008000000800000000000000044010000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880a000008000000800000000000000044010000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880a000008000000800000000000000044010000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 76, 86, 90, 155, 183, 205, 207, 215, 219, 234] 0x4000880a000008000000800000000000000044010000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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

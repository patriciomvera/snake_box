import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13783e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea3cc728e3)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ea1d439835) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe7dc8250)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1b43584d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x122814)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19a2b44688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x102dfe3fa)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1d21a433829) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x72064)) (.fork (leaf 0x10317b) (leaf 0x14b866))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12d8aa)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e61d439863) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdd5b3364)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10e615266)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c6785f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb7d68236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x10a177) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba14426845) (leaf 0xeedd63aa)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x124818)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x720dc1a833)) (.fork (leaf 0x12223c46889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10960b414)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61bc3582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc7d8830e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x15222414809)) (.fork (leaf 0x14622c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12f82e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148689288))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17e2ec4f89b)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x113e2026a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee1a433847) (leaf 0x1388c0))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x11a804)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c5b877)) (.fork (leaf 0xf21dc33837) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d239c64869)) (.fork (leaf 0x1da1b42682d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x123816)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xde19c17827)) (.fork (leaf 0x19e27c4788b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ea394628a5)) (.fork (leaf 0x102169) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc4581300)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c868))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xfadee25c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61dc39833) (leaf 0x145683286))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xe05b924c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023f44087d)) (.fork (leaf 0x13225c4a889) (leaf 0x2b5))) (.fork (.fork (leaf 0xce19431823) (leaf 0x110e1a432)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d21a433865) (leaf 0x125643274))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbcd722e2)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x87)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12c828)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021c434831) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xdb5af24a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xba15426845)) (.fork (leaf 0x16625c49883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1338b6)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee39c71867)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcbd9031e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xba1540e815)) (.fork (leaf 0x15226444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xffdf83ee)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf21d439855) (leaf 0x14585a))) (.fork (.fork (leaf 0x109147) (leaf 0x1288a0)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec5b8b3)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13683c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720d412815) (leaf 0xb1d5c2b6)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ea1d432855) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe95cb252)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23a4738e5)) (.fork (leaf 0xe21b43282d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd1d9c244)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xda19416825)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x103e003fe)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239462865)) (.fork (leaf 0x1d21e434865) (leaf 0x13c848))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc2d7e23c)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2102202402803004)) (.fork (leaf 0x1021fc3d86f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf8dea25a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x143856))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdf5b724c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xee1cc33863)) (.fork (leaf 0x1ae27c4b817) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e639c728e3)) (.fork (leaf 0xe21a433865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb9d6c236)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023e470881)) (.fork (leaf 0x1021e43a869) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf0dda256)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3945686d)) (.fork (leaf 0x108a0f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd8daa248)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xf61cc1d833)) (.fork (leaf 0x16224446889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10a60d418)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc9d8c240)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x18628c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfedf63ea)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14968b288))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xe3dc037e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee39c5b8a7)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x114e2226a)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ce19c31827) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb5d64234)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x10ea1b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213425845) (leaf 0xed5d3254)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xde1ac3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd55a3246)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x11018f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x107607262)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61b43582b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc658523e)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14620c11803)) (.fork (leaf 0x2022043c841) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfbdf03de)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e61ec39833) (leaf 0x146685286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12781e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17627c4e89b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x111e1c436)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 17 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21a433849) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11d88a)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5702e)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf4de2258)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1181ef)) (.fork (leaf 0xee1d439853) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdc5b1360)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x10d613266)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1b435865) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xcdd94242)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13e25c0f817)) (.fork (leaf 0x13623445883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x101153) (leaf 0x101dfc260)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0xea1cc32855) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe6dc6250)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1de39c678c7)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11762744c)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xb0d5a2b2)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1d432855) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x129822)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1da1b43584d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd0d9a244)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x14227c1081f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x150870))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1035ff3fc)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21a432849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11e80c)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7506a)) (.fork (leaf 0x1021f43d83d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf7de825a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61dc39853) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12689c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xda1ac32863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x134838)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023846e8d1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb8d6a236)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023fc78881)) (.fork (leaf 0x1021e43b869) (leaf 0x1498e2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12b8a6)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd7da8248)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x16224447889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x109e0c416)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3a473867)) (.fork (leaf 0xf61ac2582b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x120810)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14624c41803) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xfe5f525e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xe35bf37c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da394568a5)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11462126a)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1bc33863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xb4d62234)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x112a23)) (.fork (leaf 0xfe1dc39837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12a8a4)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e23a4728a9)) (.fork (leaf 0xe21bc3582f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd45a1246)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x620bc1682b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x106605262)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61b435863) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11f80e)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11620c05803)) (.fork (leaf 0x2022043e861) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xfb5ef3dc)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf61cc29833) (leaf 0x145e84286))) (.fork (.fork (leaf 0x103145) (leaf 0xe0dba24c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3345688d)) (.fork (leaf 0x1722644a889) (leaf 0x2b9))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c718c3)) (.fork (leaf 0xe21a433829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x4f01e)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf3de0258)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de39c6786f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdbdb035e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10ce12266)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xe21b435865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x121892)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xea1541a815)) (.fork (leaf 0x1922a444809) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x130830)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1d439865) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe65c5250)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3946a8c5)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x116e2626c)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xde1a433827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xb2d5e2ba)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf21dc39867) (leaf 0x1478de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239c728a9)) (.fork (leaf 0xda1942682d) (leaf 0x140850))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd259d338)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xea1941a825)) (.fork (leaf 0x19e2444788b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1318b2)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1d21a432829) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc357f2fc)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2402803004003004)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12e82c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1e61dc39863) (leaf 0x144e82286))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdfdb824c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c440871)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x110619430)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce394718a3)) (.fork (leaf 0xd219c32849) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbbd702de)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x85)) (.fork (leaf 0x1021e434839) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf1ddc256)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1021c437851) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd9dac248)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1a228448889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10ae0e41a)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c53867)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcad8e240)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15224444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xff5f73ec)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x104147) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1722dc5a8b3)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11562326a)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be36c6789f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x139842))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb6d66234)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xee5d5254)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239464869)) (.fork (leaf 0x1de1bc35867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd5da4346)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x11518f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x108e0a264)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xde1ac3182b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc758723e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12222408809)) (.fork (leaf 0x20220430841) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfcdf225c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x144858))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe25bd24e)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x13e2744d81b) (leaf 0x63e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1358ba)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da39471865)) (.fork (leaf 0x1d21e434867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xbfd782ee)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5d03a)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf5de4258)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023c4778b1)) (.fork (leaf 0xf61d439833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15687c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10de14266)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xda1ac3282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xced96242)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15623c45883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1025fd3f8)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ea1d439865) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe75c7250)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1be36c678cb)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3cc738e3)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21d42a835) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe7dc838e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x122894)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1422741081d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1035ff260)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3a472865)) (.fork (leaf 0x1d21c434865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xc157b2f4)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x73066)) (.fork (leaf 0x104a07) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf75e725a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1e61d439853) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12681c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xd219c32863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10e615428)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x116a2b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb8569236)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021e43b875) (leaf 0x149862))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12b826)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x124898)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14224447889) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x109e0c264)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0xde1ac2582b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc8589310)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19222424809)) (.fork (leaf 0x18622c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12f8ae)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148689510))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe35bf24e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be36c4f89b)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x113e2043e)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1a433827) (leaf 0x11de34270))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb4561234)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfe1dc39867) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12a824)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d239c54869)) (.fork (leaf 0xe21bc35867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x123896)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xee19c1b827)) (.fork (leaf 0x19e27c4780f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea39462865)) (.fork (leaf 0xf61bc3686b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc4d82302)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2022043f871) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xfb5ef25c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61ec39863) (leaf 0x145683504))) (.fork (.fork (leaf 0x102145) (leaf 0xe05b9370)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b22644b889) (leaf 0x2b7))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11161b268)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21a433849) (leaf 0x125643484))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbd5732e4)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x4e01c)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12c8a8)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021c428831) (leaf 0x142854))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdbdb024a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xda19426845)) (.fork (leaf 0x16626c49883) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10c611266)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x121812)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13a2540e815)) (.fork (leaf 0x19226444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1005f93f0)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xf21d439835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x10c147) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc5b8b3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1368bc)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1bc34867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb255d2b8)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ea1d432835) (leaf 0x14785e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe9dcc252)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1b43282d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd1d9c336)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x15a29416825)) (.fork (leaf 0x10f18d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x131832)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1d21a432849) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc357f23c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x610a212422843084)) (.fork (leaf 0x1021fc3d85f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf95eb25a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1cc31853) (leaf 0x144681286))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdf5b736c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xf61cc35863)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x110619268)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21a433865) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba56d236)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x5)) (.fork (leaf 0x1021e434859) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf15db256)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021c437869) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd95ab248)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1722d41c835)) (.fork (leaf 0x1a224446889) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10ae0e264)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c63867)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xca58d240)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13224444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xff5f725e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14968b514))) (.fork (.fork (leaf 0x101147) (leaf 0xe45c124e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17a2ec568ab)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x114e22442)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb6565234)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x110a1f)) (.fork (leaf 0xfe1dc33837) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xeddd4254)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23a472869)) (.fork (leaf 0xde1ac3382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd5da4246)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xde1ac1782b)) (.fork (leaf 0x11218f) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1328b4)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61bc35863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x18620c21803)) (.fork (leaf 0x20220438841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfc5f13e0)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1e61cc31853) (leaf 0x146685508))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12789e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2bf))) (.fork (.fork (leaf 0xe619431843) (leaf 0x13583a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 1 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239471865)) (.fork (leaf 0xf21a433829) (leaf 0x13b846))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbf57723a)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5b036)) (.fork (leaf 0xf61cc3583b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf55e3258)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xde1ac2784b)) (.fork (leaf 0x1aa2744a815) (leaf 0x185703604))) (.fork (.fork (leaf 0x10815f) (leaf 0x10d613424)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xda1ac3284d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xce595242)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x13623c45883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x108153) (leaf 0x1025fd260)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xea1cc32835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe6dc638a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee39c6b8c7)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x117e2826c)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 4 3 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb155b2b4)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xea1942a835) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1298a2)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a4738e5)) (.fork (leaf 0xe21b43284d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd159b244)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7a0d416825)) (.fork (leaf 0x15a2744680d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x103e00260)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3a472865)) (.fork (leaf 0xf21a432829) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11e88c)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x79072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf85e925a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf61dc39833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdedb624c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde1ac33863)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1578fe))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1348b8)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb956b236)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023fc60881)) (.fork (leaf 0x1021e43b859) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xf05d9256)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da394668ad)) (.fork (leaf 0xde19c2782f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd85a9248)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1a224447889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10a60d264)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3a473867)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x120890)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xba1340e80d)) (.fork (leaf 0x18624c41803) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfedf625e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe3dc024e)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3945a8a5)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x114621440)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 18 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb5563234)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xee1cc33837) (leaf 0x148860))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xecdd2254)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23a472869)) (.fork (leaf 0xe21bc3382f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd4da2246)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xda1ac1682b)) (.fork (leaf 0x10d18f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61b43584b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11f88e)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12620c09803)) (.fork (leaf 0x2022043c861) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfbdf025c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e61ec39853) (leaf 0x145e84506))) (.fork (.fork (leaf 0x107145) (leaf 0xe0dba372)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1b22e44c889) (leaf 0x2bb))) (.fork (.fork (leaf 0xd619431823) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d21c434867) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11d80a)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x5602c)) (.fork (leaf 0xfe1ec3986b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xf45e1258)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0xf61dc3a873) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44c895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10ce12422)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de39c53867)) (.fork (leaf 0xe21b43584d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcd593242)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x11e23445883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1308b0)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfa1d439835) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe65c5388)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be35c678c7)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11762726c)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 3 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ce1bc34867) (leaf 0x138840))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb355f2bc)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c6b877)) (.fork (leaf 0xf21dc39837) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xeadce252)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1b42682d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd2d9e33a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7e0dc17827)) (.fork (leaf 0x19e27c4888f) (leaf 0x151872))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x105603262)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da39462865)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc3d802fe)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x12e8ac)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61dc39853) (leaf 0x144e82502))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdfdb836e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e440879)) (.fork (leaf 0x10d197) (leaf 0x2b3))) (.fork (.fork (leaf 0xce19431843) (leaf 0x110e1a268)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce39471863)) (.fork (leaf 0xd219c32829) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbc5712e0)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x7)) (.fork (leaf 0x1021e42c839) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xf25dd256)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10e1ed)) (.fork (leaf 0x1021c434851) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12581a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x20230440841)) (.fork (leaf 0x13625c49883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x133836)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1de39c71867)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x19224444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xffdf825e)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0xf21d439865) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x107147) (leaf 0x128820)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x115623444)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c6789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11b806)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xee5d53a8)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d239454869)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1622b41882d)) (.fork (leaf 0x11718f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10960b264)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61bc3584b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1322240c809)) (.fork (leaf 0x12622c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfcdf23e2)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61cc29833) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c4e89b)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11361f26a)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 21 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1d21a433849) (leaf 0x128649276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc05792f0)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x6a054)) (.fork (leaf 0x102a03) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12d82a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023c4768b1)) (.fork (leaf 0x1e61ec3a873) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdd5b324a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10de14426)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1da1b435865) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xcf597242)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15626c45883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x102dfe260)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x14685c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe75c738c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1d239c728e3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x118e2a26c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f42203c1470835101647388ca880724ec09d82348803073c13643ff8e961f321fec7d313f61f421fdc9010f990fe60d3893887ef002445988fd12450fd636883dc87e71e4c4fc879487e323344a343ef906a20dc11243dd8f3e1e6412b43db9202251a1ecc3df0a2e13821ebc80f102a254a1eac519122624ea1e8c7db07a10f4e40287ff12a50f463ef8256879f0c4411143cd9276145c1e5c08f04550f1e07c80fb04990f164d5869e87871cd44458858878324ec11a899304610efe047890512750ef61ba837304450eee1ac835f04990ee66e68ddc85830b0461443b18582309a1d5c2c118490e9e1608c22874b0b0461042a385462cf21cfc2a316750e5e1518b38872b0a8c59b438385462cd20a5c14b165d0df60a58b2c86a7052c595434f82962ca21a6c14b164d0aa61548b1086670aa4587432d85522c32194c2a916150c661548b08860f002c5804305858e2aaa181c2c715510c061638aa685ff0b1c55242fd855e2a2215ac2b514f10bee15a8a76857f0afc53542cd857e29a2155ca5b059a0aac52642f9859a292217bc9310c750bd6498859485e724b42c442e9925e0ba2173c92f05cd0b4649582d085e31cec4a042ef928624043a7887a85cb0c3423842c98e66222c3af40f181e224d2160cc1d0002307a159c1a312710ac603d807080530cec0148342855b2a0454180898b76022449f42a9960a0984583414b96462c940a4c9390292052c49d863912850a9e589898b16290a9659f8b4102f305e449c42a3966209e459940bd8bca02f449e40e795e22bbc56189831589037656c80dd15b5002e0058aeb15b22b6c0a6800b058a0b1c57580e715362aac55d800b058e0abc57580e715da2b445698ac3158a2adc55482e5153105364c08aae81cf2b6c56c8a9112f22a4a005c2ef01ce0b1c55682c5153e0b0454782b514fe053415282a705520ab4151800b1bb63764507400b80162872151c2a314550ab61588a3485530ab452142a78552294a152c2a514c505361598a7081cf0b1c16282af056a0afc55f8ac1155e2aac54d8a9d15222a4c5458a7914d6039c15582a7149629345238a3b029a28e2073ca5b14aa295c07382c885df0b1c16282af15aa2b5c5618ac5059e2aec5558a9d05cb2a24540897315050b3e5628ac312fe2aba166c2cd146e096451c42cd854e28ea164c60112690b1e550827115450b1615782c115190abe16282c7055e0aac1538a5d14be295c5258a4d148e28ec09b8a38858f0afc53642c5856a29ea160c2c1057e0acc53742c1856a29f215fca650006299a15aca7304b629d2159c2a5055e2982152c2a9054a2942154c2ad05522902156c2b1055a28ca158c2b1056637646eb8a0c8567002c50d42b1854628a2157c2a50556293a152c2a9054a28fa154c2ad055228c2156c2ad055e375c6ea8a0a855f002c50c42ad8546289a155c2a5054e28f2152c2a9054a28ba154c2a9055637546e98a088557002c50b42a985462892153c2a5145a0a9c1548dd11b9e2812154c00b14250a9e1518a20854b0a941538dd31ba2281a153c00b14290a9651182a3925e287a005c92b1421002600489d300150a8600489d100150a7e00489cf00150a7600489cd00150a1600489c10015001e00489af001500160028963000d09e60028961000d09c6002895f000d000e002895d000d0006000895b0005098600089590005096e00089570005096600089550005095e498892d129d0936497892b1299089649689311295088e495892f1291085e00589290011081e0058927001107fe0058925001107ee490800a83ef247400541f5917a002a0f9c8bb00150796412800a83b71d7400341d98eb6001a0e6c757000d072e392800283931c8c00141c38e42000a0e0c71b001506ee3268006833f192c003419d8c92001a0ccc647000d06563208006831f18fc00341858c32000a0c0c611000505fe2eb800682e7175400341678ba6001a0b0c5d1000d057e2d7800282bb16ac003415b8b52001a0acc5a7000d055e2d2800682ab168c00341538b42001a0a8c57d0005053e2bd8002829b15e400141378aee000a099c0070aea0012098c0070ae60012097c0070ae20012095c0070ade0012094c0070ada0012092c0070ad6001208fc0030ad2000208ec0030aca000208dc0030ac60002089c0030ac20002088c0030abe0002086c0090aa6002a085c54f001104262948008820f12cc00440e5860e001206fc3010009032e17f800481930bf400240c785f60012062c2f90009030e17b800481830bd400240b7856a0002053c2b300010296157800081470aac00040a18552000204fc2a5000102760af800481370574002409982b6001204bc159000902560ab800481270554002406f82a60012036c151000901ae0a7800480d305340024067823a0002031c11b00010186053800480bf028c002405d8142001202dc09f0009016604e800480af026c002405581320012029c097000901360368000808f01ac000404580d20002018c063000900ae02f800480530174002402780b60012012c0550009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x24da2d0c663126d165632e89368b27217c4a045898542247a2bfc009124515f646489468af71bb449e457990aa25022b4c8d1128d1546467894689c7232c4a340ef81de24d2076c0ed126910e62718946886709a449e426b84d624f2196c0090aa10afe219843912a10536196814d15f22bec5788aef01ce15a40a68af901ce2bbc5788afb0c0a24d456d8adf15920afc05e8aae8ad324cc080893515b22b7c56482bf060317cc557414d8ad20c0456d8ad9029a0c0456c857b0ad215e415f8acb15620bfc2a982a505f60b342af82f9148a25a4523457b86022b642b48933158a2b242bc82be829b2b0c564814d057d15e60588aae8aef073c146826e8aeb33742728cde8313062449b4315862a0c5c11145738ce60f422b8c74f07f515be49c817502820aca2b6c939027606c40d6443188622502079c0f31269157e2af8a5886030c0457145018a0236822b5c5011b3d15a61808ae4854b0a9454245538aa62a52018c03b00620cf22b3cc8d06c2323a2b2cbc50d922f1a2b1ccdd0fc2337a2b0c33b01920cf224ec005049911ce60181f11801119e5e98bd5178a2f1c5dc89ad1761118e64687a1191d10ae35a893a883f24cc067897b01990cfe45a849d12850c1e0a3842280cf0d0c4b3833e80c7019c03182b280a301442c9893485fb25141f182cf89360aba0d5c1ab12710b1e0f8870b127224d4253804f05650b160a18938855f11bc4dc8466855b1f743ec8952855316e42de829b9266035c4b380d2852724ec11c8232851f128c0b4847283e307c4147829b12710a3e387893483e324f4147829312761c4c49a41ef83e207bc11142a788c6251a151c0db0435052e1ce87e1127d04d620f894281b704d42158936817f24ec31a86c30d71002e15385610546052c15a8b2105520bf4156800b055e0b141638b0115de2c0c55782cf01b62abc5788aef15022a0c05f85fb1265036e5448a9d060e2abc5788aef15222a4c06d85ff12690c1e5558a9915522af456880dd15cd0ab61568ab7060e039c56642fd860e039c17e8ad115d2002c581456182e22d2a153cb5f16ba15845a682a7169d158615a8b1d06fa0e7c199c17116910ad6199856106022ba415a82fd15a5158657f830115c62b6456d8afd15e226145774301856a2b3c56682cf057f0aac55942b585560ab455c42ab860215842b182b5057e157c1554563854a2a1a2b0c553152d157e2af893514aa164c52b455f94aa014452b455d981e001c608455b98920014625455998ae1dbc62c45579a1a20646854491892225046b888a91ae5124649b8d71092235ca280c9411b3a14046cd43059b7a0a846df43039b8a00246e342fd855a2af41828553058a2a6a156c303055a0a9417e42ad8aa62a62152ca81055a24cc0438a8282e32cfc0b88b3f054a24f432a8b4082e324dc5a081711289155661d8751187908ae115893a8aa72a440488a928a9f2bbc578860d0c16095a0d3cc87193632746468c8f190226f463c41a39272068c03581a68a9b095c138824c8a97052404886b3045510de6a884371aa515264a0885b13ea21722a2c3dd0da6110a1eec6d50db20f722a0c37106ce093211ac23512750b964a2849905c914f6280894089cf139c4a345398cbe24da0bcc1790caa24f2280c8e50a02251a29ac1d103a6088a298c8e110522342061c0c3049914be23b848112a114b63a787d4843f25d410f4221847604b4110452b81a6036437c803d126d14a61e3824d00720362293c5fd0506034a028c0511271149605980b50445148e1f683eb0445147e49f87371006238428f4521927e1f144fa87c68a3f1f0449f451590ae25020edc7d503b61f32288c23b046501b6115823100da142e11e824c8a13021406745079aa2223c6a9421b843625bc10f4505884a264420f45039022206c4a940f781ee095c00283c689fb24ec26f84cf0455091e5e28247178d13ee65987b1196913e6338866d12a513d648089051286102449d44ef8ece0892272c7f10fd6095a269cb7b172113465e28241178d12ae4a18637095503d607a8934898725141ef8499091d13063e4893e896725141ef84b18936123a257c7d513b21f4a132c265127912b649c81ad13220fe2255c94312060fbc252c87f13f2220a0ccc93b126e063c0cc86bc893f194424bc6230c35123e2338944891b361414e8d8683b7059c0ed448b926a0a5407b448981ee24d2048c0910b9224d2243ccaf198911fe68b82851a3111e66d3847888fb26fc274447b8d7e24ea0cac1951b6111e60ca8dae88eb2224443895288c713ac4d284e084cf22044a1419f927a099c4d18262833b067449b4199833e066432d418f831e24da22bc90108ad06760dd819d0cb5117e314825688bb1d043e9445b9272128c1fc44578e9e1f3222ac7ed12a506566d5829f1b59063e0c781950cb5114e34c8697044911361f788c888971a54349822488931d8c217444790261f4a222c93d03d2098a0d6c1ad1271110e3cd879d12a50b9e17387531285076e0ed825684872f141218bc688631cdc470885684c7098c49e442f90261ff2216c68f128d10ae3178940812302442e5893a84db24f4148826c885309b449e441589ca251a207c29f074214c2206c5e312650c3e187830b0445102e12b83dd0e821e52204c939028e126c15943cf86260f3a0e6c7cd039a) (ReplayFast.packedGroup 6 0x58c2da44978ca2125a380c82b105a089237fc72d0bad1b9e23d89e90bf900ae41586e6804f009c01580d48dfb088c29a81208ddb222c44682568dd70f941ef894111c6138a044c08912651b9e397860e8db311a44cd84708a1324cc13e8508852f0a1c14b89508dab0af42de46d3928e13fc0f184e68da324fc27f807d07111b2e0f681eb04451afe499827d00f2033a35ec3e907ce088a35dc1b1036a093235cc08507111ade145827702ca09ba282c50512851ad649b827d024e062234ec03302f616ba34dc8311066089233cc8310c7b1d1c2eb43af90120ebc49f461b9012200c4038933090600f419e46179972334a30accb91999184e6498ca68c230bec63e459f98d231f22accc69190511ce23985588b3b2f2c5f0459997962f9a2afc34d176915765cf8bb48ab72e7c5dd430f861e2e42025c04b16d915565a98b6c8aa7012c5b3454d96a62d9a1d2c34f0aba32521a7c2fb0ab631fa17dc54d05f60d3c1d28c328a9b155463542fb8a9a0bec30b8bf88a9b150c30a8be28a870e0c3098bcc87070d343088bb6869b0d342af8ba0869b0c3c2a98b92861f0ac41c18b7c8563012c1a68b6882e3096c00983bd0561012e18c817116a900b6007800d04b2012c187802c86e30dc43d187a906ce1532255c11d022612aa24fc26110661a5c24f453f8e32167a280c8230b3912a648a863c8923246c2cc4451923219e216bc4a905ad0bb62a182ec877314fc22842d38a7e0b4a155c2ab0c350b361558adf059a124457b431985560c641dc8ae0891b123428045578aae1402338cd4f1ac119b66a68d608cd3353c6af46679a9a357a332cd2d1a7d198e6968d3c8cc333ec1d5465f99b633ba32eccd919dd196e66d8cec8cab3364676464f995e331a326ccb11989192e6448c9e8c93322c64f464799163282322c39718e90b065f682c08c872fbc160464197862f5a31fcbc117ad18ee5e18bd88c732e645d5400b80162e22317c00b170d186e56f83188557186c1558ab48c372ac456543039b6a0c0a1cfcdb306050df66da8db8866736cc6dc414d829a2dc217cc14d16dd002e0a6800b16e50ad617c8b56829b186c199839f06fa053415a8b1e8c370be45ad461985f22d62181cdb7060506566d481948a03365c280456b9b2615aa246cd6f0919155e6b6848c876335a41d843ab9a120eaa1d3cd07074d11fe682847f0aae344223fc47f1a39157663d855b8aaa319a1cbcc39072d0e5661b839486a730d41a9455998620d3a2aac3a50ab2156c6178555187d156e2ad8c4c8ab3156462d42c197fe0b02194cbfd06510bfe5fd82fe88e72fdc17d43a58c2e0e942ae8bf508e630122aec55d1825185e5ef86159792184e5d98611973a157e5c7855396f20e0e5b2834d82e22d4218ccaf5059905c6248817107060d3458b8af3063105c60b88b4289232b741dccab1158d0a9652382a4860b2914152430387720c0c1828dc286070c0c6e543b9877212441828dc089230c0c6e4448d891a360c2488d78891b12346c643b1876236042488d76876312346c543ab8756155c68a43ab88fe34821d3c3a70aae344a1d3c47f1a3d0e5e1cb83a70aaa311a1d3c55b18a90e5e2ac8c62872b0e541cb855518890e5e2ad8c52872b1564630435386a60e542aa8c42872b156c62843538ab2317a1a7c34f06a6155462043538ab6313a1a7c55918b90b06160834f08e630321a7c55d18350ca61d8832908e6302a194c55d18310bfe1d582ff08e6302217fc55d182d0bee1d382fb08e6301a17dc55d18290be617c8397029a2c6c1a942f982e22d1a166c2cd072a0d3c1948b18859b05c45a242a585fe154c15282fb059a0be42af45878b0e00fc49943e587ca250c4178940856f35ec19f8d7c8187340467f80c319fe0ebc68040c3901224fa014c001068600a406182b681ef171c49a80910b8203da28cc5170a3214b44a1406d80da24ea090c26102ea0504090460f80021dac3a4872680e3096c03c80708443096c055808f00e1087e11d812d043e088224bc261092d14c629889468a2324ec09d85108c0724044a18905120e101c49d440183e21c521ecc93d04ea1002164c00505910abe4a388e31062232a134c3d9128d09961578944831b24f4132899904d1062e49b818b130e0632054c271015113a6274894689c313844a344eb89d6251a20dc41b1285180635e893a8bff1ae449d45fd8d7624ea2fdc6b71275001e003871c8bcb199449b4389871224fa2ebc0010e4d175642c89408ba721f44a145d1910a250a2e7c87f1285173614f89168b9700143af45c990f6250a2a3c88312850a86150854681a7034c49943f790360fda17bc14905ed16f600082b68b771f1449f4285850a209a2dac26102410e1e1c3893e87170e2c49f438d871a24fa1c8c391127d0f2614283c8871f0e3c49f45b384f2193a2d8c25b00e10336066893281af035c49940cf819e24ca068c0d11265035606a89328b5f096401641a9835224e2184c0050611107620e8942884b10944a144238846250a210c421128512d614e84b4834b069449c45ad831624da032c00300c9061e0c3893688df11bc4a2446988d22512236c46d128911ae23589448b57098430d422f845e24ea118c231127508b6116893a846708cc49d447188e225122d4c85b1281169e42e89408b4b198449b45a38cb6))) (q (ReplayFast.packedGroup 6 0x22f2496c0ab015a088a495c3a912a100c62b08031049924a66748d5b19ee35241d3892790fa34e20c4c93702d6062237bc4a30565162637b88a30b112496042851e924711dc297888907520ed41e4492193620e3248fc9430936106a48ec9430936108a447c43f111e250a077c5f70bea0892076c0ed12f603ba48dc0910f991c2e0ba870a92330ebc401838c922317dc49e48bb917614ec49e85f70bea1a6c4a0490790261f3245dc4d7117614ec49e82610bee17d411284bf120e244248bc68f122b241446949118ed61d1c2eb49078bee09842fa82250bc624cc16588ff0e5e250247fc93f072225c41c545d58baa2502044c94111c220a42ea4087810e02220c4c9370906062247ec7cb00060932473c68511ce234a463c8c7127117562ea89e50b2523de347890311a5062601e818891e7048c11d821a91b300e406848bb8a7622ec49e85f704c217d4112893f0fc22504470893f0e5e13043fc86789177098429d893d097e135c45d85e30bee17d44998225075a23644a0876b0cf123ae3a585d691d3238c46945f98bc617e42dd88cc91cb20c4467474d8e961d32117c93b046625dc11748df927206a44b581aa91bb049c13e821891b3250446bc2cb0e5e0e22467c7670dfd23364998039075a03523a6c74d0835232e0bc846c8a5b204c29648c980720932013c5e30bf2009a06bc5e30bf216ec06b48c78086230e14a82b2918317bc49a48bf905222f648088d28b77178c2f785bb126522ee29d88bb010a24ca45dc5e3127902c605885f3126922d663c8c971932118c632859e915f251c3c88550915b240c2be48ab8312024c2d648938432025410e489185860d0a444c0fd01fe2542442c937128218b44548594889b251c481844c8da7251c44283ed0da6148a442c94709fe13a427581e107791b4e1de86d29107039c18c87c915b1220619c89b90681198627f83888c330ebc41087fc866709e412b42b792820adc6a58671107a0cca23fc2b70665030e061866088e7030c23f4305860a186217dc78908e50a961828789054a0bec64143538f120d4a2a1c305054a150c5f343958f120e52322c7890c890be618282f8856b0c1415a404b854a0c14025414d860a05321a7c3050f120a941a74611854a0c143c486108abf0c14152855e87070c141528382874b0a941828789074a329a2a9c2a5060a154a3fac2a5060a150c5f0430f860a0a9418742b1860a0a941584319860a0a9418c40e7860a0a94073434d860a0a941a68bba8c73002c31c4557856e155a246c2b709190ec615b83b08ccb1fd433246638fea198a1d3c0c3074d0eae0618cfd075521fe3fa8d2890fb1fd46954145828a16d243dc93d051a0f62430c94310bf051c119485d88da267423846db89a22f4a36bc6db0dae095a42dc0d512ca034a42cc49b02860aca29cc9370bca279429c4857834a266c0d64371991a0dc46474855928a128c0bd848e90a72f1412a8bc685c70b8c3ea484f86be00e41a04849928e1a3c482857c908f17043e74843927a09d40c6460595e21814577483f927a05dc145826a907b356c6ae85071a86351a41dcd510f96354a41ac93d051a02bc219482f854a0c145b1830e819f09f4067482786b60d744a840d1926603444b780d4904b2514241816908d91426499803d075a1422411c9390516206e0a381aa90330a2c214466f96ea1e943378936902b06542b584790fe51fb62fd89ed085511d64a184a50e9e11d445985c88df3223c22089428c5f1be4042893280170c14317881516c2203c3f6800a902b0be4005480f8f4a2d323fac9451a460f9469243059626036c58a42b7856e2512152c7f5054a161c18247f5926e0c1402082a48fe736ec18147ed856a05323f5c49908351f2e44f889d04ad1f26578810115dd1f1e2f485ed04491cf639e893a833f24f40bb8291033d1f1616f85bc806b00d42d74765852224d20ecc93d05161d920b3c7cd03b21f540b382568f8724143e0c5c70f991ef65ba81c716ed0b365e286cd178d0aae5b1854c81cf0aac07382cc8f6f31b464047b396ea19ac5bb47a79aa2227c6a947a596ea06e45bb4135928604d44db84228f4324dc313866b0b411e7669a8d468f37024403846cf97362e8a2ddc0fb126905fe5e286cf178d05ce0bf81730b751e6604680a88f27010c0d24791920214744a146c78faa059c3e6461d8c6218742d544b18d821b1a08ac93b0d8612c2087caf115de043c08a824c8f1b16ac11246c78d8e254a3c5ccd519d101ce03985b08f1330ac1658c2c8ecb05dc13142e185c216f20ecc7410faa07643cb475f8ebe0f443e84445851a11123afc9d90b821cea0adc59502b616823aecd390eb735246ad439f82960932199c557076206542b5833308f20e7a3acc6c504ad1d5e5d18bb88eab19cc2d146d98db225123a9c94509361cc2282c0e50a091cf636285c10bf91cee1e882570e821f5239cc4ff08711cc64a28177091d1cae0a485c88e4f1e9c3d289528e4b250424189370c5a22a42d342f1867e11aa165c2f1059624fa391c33f09461e3a390c7310c1d1c7e241803d06751c76117898f046112c631a8600823305a425841178232045c4a8471b8db224e238cc16b04451c56394873d0bad129625289428e270a2c1374711896624e2329c6530ca20892387c1270e17050c2da4709824e) (q (ReplayFast.packedGroup 6 0x892020c041067525261d6894893a7250444585928e3305bc38c49d18b3a0bea020c587008224da122cbc5048a2f1a4e7cb9b09a22e8c4a749cd851a05b413b80af0a7609ba4e3c0b1126a2b6c3e482b0938b121423548838bae089218cc50b04690c060588319110502c65578301016224d24d6cba5177226b24e1c5f3190925364b3894c8c0b1a04341822486330c64073860515b5130649f880309812706241846a8a8f05dc389426784ce27ec2a34541991a1504647439185fe2f3c5f24333991a0ccc64743298132093202ec38900ba0e4217fc98105fd0b064c0863b177e0b045e9864517d2192c19484870be61954642895f1936199c656897b08fd0bee4c082fa937f260419446439302190a4dec98105810d3e4c0834e8c23260430843a593020e924ddcd4112860e5c6a482b70ce234d423f8d310a0e356a4dbc93d0a760762114c94507be11b2113c229044e0aca4dac147084d1d7631b8149123e24e2326cc6d190e069c3238cad0c9a330432a8cd512be33a433389670eba11fa202c405128d1b3e5e984670aca1b3a4d9c88f0df209321f2c3e5128925f6242854883b324f441f897d03b126c65ba867316ed26be3a087db095d1ea664687a9191d26b62688bce935734bc69a4799890a15e227bc6f90f3106ee0ad81bb0b4105863ef81610fa50a8627b82a09347250c2e489ff0ba5266640187630ff9265647088be931b17944ea85a0814f029c49c49598de21bec4a948fd875e200c38f47eb800a095a3ccc88f11f9076e4a181db09321cc603784248ae3114c45f42ef80fe1e620edc7eb128502de0468958814f251426784d706e624fc05280a7016e00040ed84d7016e029c26784df06e624fc05280011319076e177893b09ae076c414894083b7076c470894083b7076c47b893c85df250c48f87530232052449e89371282127c07741db920a25143a98731067e204c3a7857105de17442e286370c6a076c112876d0b1a1c8a4c8c943028e247a4c6c6d9128a0a0c0ec80ef0bea17dc2298483128224dc470849f117a26324c7c23f047225424c6c149123d262e04680f28d1305243c6413f927608ec09f822e8d0f1a1c3448224917324cc07c88b892570ecc4954987930e16aa4c4c6370b5526164c28942930f052431b89391286129c20d4985894e101a4c1c939051605dc204498197e609fc5f8414d829a2d8c5b5478d8d361e324bfc5790c1327fc28a46078c0e182412b414583a20f8c0a24919818203141c7473981ca037c1c745eb90060ebc48c80cb0711179e16d85bc880f250c28b8406836f251c1de8738836724cc1d6803d083d05c6496817080bf179c2f5822480b306dc0d9895080a70934285808300b2017c02980a892f733046ad8cd51a9233a44b3892692f32d3c2aa893716fe2e043d28b610a991116222893c8e27073c389491388e61f962b18ce488ab1f9422a4219810a0862457c3d104ae1d143ea487d978a09445e3481991c21992320c8ef0b9918ee320863b178a2f1c5de8bb1135a2eba3c4c27503ba09ba332c94709c627cc2b44663927a05dc40c40c3818619921d5c3ab0cc90d4e1d5866285ff0bfc1a942f985f22e0a0a6c14d1709199643e8664872f21f469d4395872a1e241cb8c768e070e5463945f3872a31c21d3ccf9074d177605885dd12691476489851d12750a0e05885f3126909fe13f893705061c0c49945f1816217c449a47c5802a1f12442c93301f624b406a4861928e077c45648598a2e22ba390c48311091c6e482893b12021e44430471182ea2162387c82b0e411a760bc8710823304644a2443d8e3625120b1c1630e1d0f9e189869c860f250c28b830687870f0c4a04171801a05c2185c3e706150cce3d185410f520cca21bcd511aa610dc21e426b84d624f2385c3e30e15215e42b893890bb21744a246218d02188432885aa85a30b2c168466f8cde2dda2aac3050aa91fb63f6893a92ef24042b44975920a15424b9c3e112e30f8c111496f8d0a138a4b6c5230b7925ae3a7894292d30f7c4a1496799ee0e9a4b2c933006603523e2c6bd0f89258e48287d08c4b18942d549619286222c3a285ce817b02e405d8222816302c405e893292bf030c331495d86d60dbc4a8483d907a158c49f40f3926a03cc4b6848880a7014c02a821c917324cc03f829a8a7f14fc45c487f99ca11ce43f8cf508e51c7601080191276142c046871c912f225c6a9495b8e3a24ea02fc05d00c2087202cc05900be08724acc021003224ec146806c8ae72dd45bb87b30ae51a36346868b044906ee0dd82568f33008400f80190a161e6241eccdd0746337a081c021003e2bc4577810f020624cc30289348fe725046978d351a9619c42ab81950fe611e42b5883d07610dbe646836f191d0dae647836b19191da664689bd191d13be3b484ee92af209449c46f7927205dc37b460b8202182c499485b90b624ca4aac93b175e15944a7cbb9179d220e4998ac5110525361d8875d90fa1d724a5c9df085d091e4ef87fc8487091c12189508f330f1c3cc450b8476142a491c82712450b1e20d80c708450b1616282c686170dcc15e830b0f892526019833a926303f407f82bf078d119e5ea8467175e2ee2135c26b12fa098a298c9010a610b36166817f04ad10f621e8950925f049c0c846d7978a1b5c5e348bd87de) (ReplayFast.packedGroup 6 0x294c17f4a57937e0e521d3cce5074d27660578a56863f1c0c64241ed83da088218ec31f063a107a23dc9d908f52a5638088cf044929ee4708a7a828b05ac0a24a938bee15c2548c5f70bea1a6c31e8224951f17dc2fa80ef0e021cbc47548b9850617bc45c8934951b19ec1d2869e8c3f187c2d54545928624042a24a8b8ed603ba544c76d0ed625ea543c8e1122929f66748ce512ce29f2542c9551441017e02f8934908f27dc4234a83939210e252bc27702ca295a540c0e70a99286664d89fc8c2b332430a421d89fe021410e411795e2045c57747a98a1a286236bca45140a1ea42cf86d713a129fe1d383aa94fb11cc15b4a7b905223da53cc813133129de4a1890d0e9e268a53acb9b1746156c5284a7399ae33a2520cb9b070627444fa87f4931f07b41e647d38fbe1f4a1b4c98f06d229021e6c93b052a0f322a1c543076129c63388557032a0c0c23c83b11ab629be6a884f71aa5291e65e8a46946f0e5c36d49f994a22882321c3bd146d05c6009801502e10e563218394937b26f41ca46458c8619121bec9bd0c8906560ca837c8c9f27e43274a6d93f2330a4fec9f919810be617c89fc829b05344fe49bf97d626fa4fdcb8113f529a6534893a92471204491452b84fe14aa50dca1b128d11161418444939b07a44e647c580221f1240cc819128d29ae2ec893c8b1720b42c5402d815a00b2388c71112712976345882d0c6e125a174c75105d1277e52e89ec935b01844ef459d935a27b217dc59d05f5253666a894c87eb24d444483f512a129a65d881df135a28e65f48be5137e28e2303c0790441043e5788aef0c0e043a133c943111a18cc1334a6799d2332466a42d985b216f203ac08b00e91fd63fa82fa948f33a46688a46946f332451b468792be33a43434a6587aa283a531cbcf0b31297652e89ac948329042854a61999233422e5c3d10dda172c12b497b88a626522a1c9f912f50bfe2a182fe843f1bb42e84053843e13fc0294a5f82a2089250fc5c10fad1fce6a08943128234bc2838a1e8eb7199c3ad474589a6156a39accd119d21fca290c809075a14822cec55f09a216722e5c7450e6a172a4bcc97913f5281664c8a0494bb294c5e74a5b95b6039a52cc36904990416578810515dd20463ff88110ff9295e148826e94ab02041264a538aca2ec233ec67d05f5181e00286068c23153c30847439286222c3a185d0947f0e5c6a442f580a20bd233eca310b39162e33e858a905f323464787a9105d22d65a7893712722d8c3d28a3e8ed328143b488b494a327b42688bce949f2224068429392760a1c1494a4d97d226fa525cd511366354a524cb7f13f522461ac8890948f259c672892708e61b6a522cc971409290e042839294830d8c4c74a3f8a9a134a51ec1e103c6088a51dc8210ff928e62f982ff0c9921ee49e80af10f528de659864c8fe7259c67287f28d8718d4446862b0b671b0c2d94929993619544fc895f1982199c66a8928946b07745ed4a3389a62e923f9c4730fe528c6269855c8c27167c1998612945f31bc6404a2d99a228ae64b8a05197928a61288005059927b65d289ec925324a423f4a27800a153a512c2ff174a2f944f6cbaf12aa2ee44f64a2399a221fa510cbe505fd01d603a85b08d0f259c33389271a92356c1d88814880b251c3438404943f199c493875b8eb611fa50ecd5113e6354a2c5c6370c49124602480ad07cd0fd614480f087bb0f741fa43b38922162a150c00101dd00b6019802c85030a041d982a08aef02bc13a85768c2318442b386129437143c50cc4f309d1285e2cf861281db03b449a4a158a7a13aa509c08d049921860ee81cf10c224ea508c28b1275283e04887cc908f1f7c4234a0d91f2254a222c5e30bb6111449a463d8e5e18f241fc93d039e20fa505c2390469274e4a0873513a50516093814494131cbc33c4a078f22145c2b44251978a09445e349db92861bb42e884a50e8618d412b49bb824e16d24d5c27104ad26063088612905f1e8c12b456b8e9e207c2e3890d0f9911e62b584788c9b328c4ed864c8fe7276c4dd42b793b60e5c15b89aa8583328c4ed82c08db7276c3f940b18db602c4417447f93b611fa309cca30c250a9636d80b113020a922a1c0b10db6150a327cca30c9d121e6518486809702c4025461181621b6c308455f81621b6c2af438381621b6c1c145538162154a3fac0b10db61fd2187c0b10db60c3a158c0b10561039e05880e689a71b6c269434d8db602c41a646398db618e2005c6db00162e645d6419593b6065223cc9db08f128166518caa93fb1b6c5cb49fb8db62e524fccca31959269e40f85918b221e3a2a2c74f0ba10fd62a283f5088513ae4a384eb134e10e23acc90f0f990e963618758869f1b6c65180b1069e184c4ee83a4902b276c246881493eb13445d749f3936609c43e5491393b634bc30b8ceb12ce249c48987f293db2f445cd855c93d32384042893e93cb1b6c058855309a6203c18745998b320bfa4f1c0db0e1525be4a388e312dd277e0728737813a0932260c737098127763b48c7893b7276c4a18da3121e36924edcda30a3a369212acbbf08cd094612a825104991b6e5c581d717191a464a284830db1077e49d8bb1177a1b6a0ebc1df127a1a440eb893a86c332341b08c8e929b33a44a649d5924e352219dc76b0eda)))) (q (q (ReplayFast.packedGroup 6 0x259c4e889270aba19a45cd8557032a11e41d88d5b1a92350428b885f04221052031c6fd00c6088a070c50d027a10ec2134071928217d40388a5d06762a9a038c10b0bea0a0c2f78935126612443e48ac50ace158c664853b17b633c429989cb0a6e34bc4a08adb01ce0c140a6800b009e02246c884a31286350c07087fb14f20cec3c18c6504c2358c41284af169a1f7c15580b117522e9431d8bbf08ce0df452685f30c9207f41c282bd0446078c0388a65082907f665984870caa257c15c80c906420d5c04f822303fa078c03a8a2118da069c4fe8cd519d2259c4938d4914e10ae66a189431a5e25041aa83b5130a03ac4f686671442155c6368195034e150c23c40eb886e24ca070c943021617d42fb82830bde24d449984910f922b142b38563199214ec5ed8cf10a66272c29b8d2f12822b6c0738305029a002c02780891b22128c53c8813102231943fe8805075e15e408588130ffa0ebc4028a7918ca20444a185f50bee0a0c2f78935126612443e48ac50ace158c664853b17b633c429989cb0a6e34bc4a08adb01ce0c140a6800b011236442518355076a0d2c4c2861b175e2d3415580b117522e944f6863b177a119c510837d149a31b42f981a70c92193c32a895f0dbe03bc346865304c2188c07580df057210942108223098e0f54286814900f201c4558809101c20cf43e8842b0a4e161c3ee87050e1a2af42ca40eb821602246c885370a6633c440987fd0bde24d41da8a7918ca14ec5ed89cb06aa26145d78adb01ce0c140a6834b0c362d341558ba9177a2b1449987c901622e942338a4d0be627b45108c6d034e34bc2b18cc9001618ec1be85670c92193c32a895f0dbe03bc13085f50ca60ebc4a182830922250402780eb10261ff430d83af14f2350c4a185f51266158c6648cf10a6614dc697894100020af407786531966188c4fe8cd519d2259c4938d490ce2293c454833d1ac600e44344a4f90261ff41d7828312820c9400d801f1496356c36e881481d7293c11188a903c601e403a8071067a03ac07085870072149c1268a150a71293e1aa893304c219443118223064a078c03c807104f2076c07083d50a4e293a2bcc0c906420d5c30d8751013e2d3425782ab01621f7c3ee87e10f5a2ea45d281fd0c762efc2338a2106fa293463685f3034e1924327865512be2afc36f80ef0d1a194c1308579158e2ae22bcc09f128624cc24889410596098432886231572088c192857907aa078c03a813d09ee2472563c8a11216254c4ac8ac18e0a15ea55fc0ff07912af645089528dbf204c6a189431266158c6648d2f12821d1c2578d630fbe13ec4fe8cd519d2259c4938d490ce2155c0ca84790762356c21bcd511aa610dc36f84f6949f056c3af48698aae065423c83b11ab610dc52586df84f622e236ecd6307610c9649983c701a2161c01c8595049a01fc29541fd93da29d40ea86070a2e07f437e4321928624cc29989cb0a6e0c841928a4f01a214341e3813d087624722bfc8870de21b7436f849710d2218c3ea857f0559285609e89f1837e215a2ffca5d0449042e2f185ef126a042c05183ed07be250c4998491125a148c0f1860700e224ec048890d10261d3c3e6410b8bc60c3408545fb8bf617fc4f8893a912f225c6a8410b81120a9c1ea84a3128224cc2f78935009e0a0c2fb85f50502124450a8abd075e1fdc55d848f08e205d41918ab11572042c1ab4abd90261ff255dc50f0a1a24ec553894295731d4404f87cd0446024455bc1e300e1293e499832506ba293a558c933065e11dc5274aa794ba2a3a50ac5ef126a24cc2518941156a022415382cb08e20cac19780d101fe03f419d8623152a250c52e87011276285428a4a958a2614342974a7b8bee17d454a49ff921a1f5a4e0cd63091e19340b489c11441273e2e187cc9383273c5a682aa936b05a44e049b39276145c4c5c1470455253e28b89b490bf24ec28b885e91cf037c06084268a432e8c240c94f14410a3e241828e8503120414044bb865e0342155c555055627ea044c089014617bc25d83df1286250453d893b126a013c26e83ed09b624b430383e70a4512ee2f1893282c314ec0578aa681132ac42f182830bee17d40448ab31281022618689330bde24d416584a312760a54151808910262504470816105960fbc307857082c31a6c18389850baa037c3a889b309ee0f1c01c81610fbe148406840c9818203241ab42a3926a03e44c5408992760754165823b0a221c6c28b84bb128602244a089ff11c2239c1518515156b22a42384ab18bee17d4558894115671a3c34d8a869563178c49985f709b2135c2f789351276181c45d8491155e088c000897b12812abe4c28607013e088a556c179091d2aae25188551552123a097c941025e04cc31481bb0af12aa60ba8222954f05dc1488788954b1a1437989e09407154450184e293c327842bd4215979e26fa0fec21503fa1052535c0e706022b6c5358ac487670ecc17a462b825218ac54646e78dce24ea19fc33f1289271e4998ac5138d2a8e64d864e94fb334453e4aa193a215945204a9d9482157c54e4a9f88c6319254ec56513a1291e69789fd19aa19744af8a46953723844a04a998bc21a6a181c9470d362062166c2cd000609420cac195060528e64f68a3893ef1f444fb87ce952f01443914a538b32) (q (ReplayFast.packedGroup 6 0x17bc49a85f5128217dc5598d911286178c6788adb01ce0c140a6800b0f922b1402581fd175218ec1ef8d4302c22f6c2488563199234bc02684a305022ad4556828f169a02c45d28bbf08ce29341ca85430fbe1f6c3ee87d90fc218c413086230d1612e46b1848f06062884381876318ca14c42f18d43128634bc4a083ad075232cc1918d53112e03ac0dd800912b114c642784f70c9a190c29846318bea0cea2a1c783095d14c62a18cb289ef178c525853104fe22e2181c94307be27b453a83030de60b4a27ac3ad077a0e4a25cc7db0fbe17d44a085f71566178c2f8894304c2188c3458549092e06ec0a4863104fe1bcc1e888b9000613dc21084230ea20b7416f824d147a088c03c84f50972224a36fc3d50a1a1f4404880628d1b24244ac46879282251c470832109461a1c3a888e501dd1a1e1bc893b1286251c4c88603140e154434c869a8ce326cc433886b141d18a60b486bb035d18862688305029a2e6c5d38bbd17a629342f98d91001618ec1be84a310aa123c4e08175036e32ca30dc81307f91686379862d0b4118264a08629111a15222e5c90d07a2287c2e545d5812208da2bcc5b70d3d130647687dd098115be14a856e86071ac44c286af06050cd619a8337083d150e27f8a428a63354c50e883902b513d61538a65156d12d62ec8ac488bf18dc310443192821bb42d389d308bd0d0e413852f06850f2e4a088a70c4620cc218437b920a13d414a893a86f3251c347897486ef250c0a3891c86071d443e6404d809a178c49942ed837e093206fc0df06ed028e14a83ca809b0134051832112810b5e3d989b1115d028e16b804d128e250c0a385ef126a0a5424882ed07ca028c1bd88491282023c4708535140e08aa176c4a30596013416b85ef05da251c49a8491128223841bc8135928e25044708935052a013c4a18147050617dc2fa82a306061a6c2ea84e3140e114c09a84370e9a204c27b80910fa50dfe2fb869a86f7028c4b84287850e282a1bcc94703ae14d42a8809f0c050dde060841c865711cc5168ce4864f2884191cc6d034e321c4fe864719aa193c32f8686864314c44a342ed81be0304173c943028e108216bc04d128e24ec482868f0aa223844a042d58c121e62169c1770af50b464a08ab511ea18b44bf4253852a1022127c17b155103d6037809b11bd03260a482b281131bcc2bd407184a6093c1264063926a22244a8828901e5013618685e30ac6018c1bf80a11a5e25042f78935009e0224251893305ae032416882d505a60bb41bc8321098a13541bb804d008e10dc03884a30bde24d402782d7019224cc031837f01420b44169837901122504697856305aa0bb41908377009a011c07a83c701fe131426a84370a66272c29b813d0646247452e802b01dd01c64a182e706ae00ac0384323886a12d2190c4a3126a013c0648adb01ce0c140a6800b12661f24562804b03fa2ea431d816117b612446648cb3014236441918933050224d402784a306ee078c02680470a8603b407a8299051203fc1e383f5104e14bc190432392863504173850706ae0c9c1918d63136a31942388b4d06fa148c058804719e22e940768bbf08ce0a5451c4321886a0c8216bc5ef15b6039c182814d001624d449987c9158a012c0fe8ba90c7605845ed84910ace158c664806306fe32cc6978941011236442518cf10656272c16b89431a82141c6b18825169a02c45d28bbf08ce29341ca837b04b629e40158c650ca617cc32484870caa257c3338557032a11e41d88d5b1a92249c4b38ce919aa27f40d38c6d1442167453a8bb10b1603ba1bdc0a11282088c130802b01dd0d5609d823685af018c19584d5098a14cc4e585ef126a24cc0b08bdb09221f24562837f1966250456d80891b22128c6b18825169a02c41bd82d704b6013402383550af2037c4a784251276297419d8a8e8af30d54697893519e2158c6648adb01ce0c140a689330f922b1402581fd17522e945df8467001618ec0b08bdb149a0e542b3880318ca17cc32484870caa257c1d783b71282013c21b87f9154e076c15c83c704e22324068437b95b6039c182814d126a24cc3e48ac5009607f45d48b4d01622e945df8467001618ec526839509aa33c42b3856319920dfc65980a11a5e28ec2fa8a790f060cec63282610be6088c3248047090e19544af838514f2319467883b71042158c6648941095e29743ef82b885af02841bb822306f6050c16b88e705a10cae2f7893519e22b6c0738305029a002c49987c9158a012c0fe8ba90c7605845ed85631992018c1bf8cb31a5e25040448d91094615e42f78935076e018c04483df01422aac02683df12660a041728aab06562ac40f185428af3250c6a0850714f200ac6328d63136a0df45a680b114d22974077454387be1ea225ac43b07e910de49a893b12b6122c07d850a870b24ec14a89b2869707840b14063861a018a190c1bd096907f6155810b901e2922038c28301de297419040638bc6042c2b18cc90a762f6c67889cb0bde2b6c49a804f0112128c4998ac5092201c449d81d5052a181c53c8c6500c624ec26880e7060a05340058bb10c7e0df414a81d50f92159c69789411b22005c15e8aaf1966141c6b18825169a0aac0588ba903be16745268a210be631b432481a7090e27f432a8a4719aa257c5228ce90ab2) (ReplayFast.packedGroup 6 0xd6c1dd82a1127607541dd834703b61442150c5110a1e0fd20e4c651128220940e48485114e019a104c0ef000215bc11141db898a16f206dc06d0a66272c29b80090bde24d42fa89410bee1c040e187fb0be203ac49d8295009e013425180ed0916069c1da80fd104e14bc3a780671196229c53d8825039101b600485ef126a17d44a085f70e02070c3fc87fb0be203ac49d829503aa1244027804d09460a04036809101da122c1da83b701fa04040d38063104e14bc0ed829d0e9e019c29188a714f61dc43b98171136a194431181c9050a1654260868d0fa901b625185ef126a124400480eb03861fec03685f5128217dc380893b052a07541ef8147079a19c455a854901b6188c15086fc80db35042fa89410bee1c042f8893b052a07545d8816117b62b6c073804f009a186c3f082090a46023c30380ed0916132c1db85bb01fa01b41188359047e1d3c4918067114e29ec4da86510391082667885f5128217dc38087fb0a0e158c6648d2f09462ab455a828f039203bc277872f0e96319416883fb0c41069e49d81d50a1e069a0edc52f08e1072630483d10fb21f744a086230a92056c44386fb0d1a15fa0e1c0eb127613442f78adb01ce0c140a6800b176218fc49a829512820024283816117b61f242488563199201342f885e30bee2a3c1518ac5023e0984311804b12f607f46c88ba903be29341ca81c312760a540ea804d0a2e26cc09f809110261ff41dd83fd0ce2200c03387ab0f5a1e620e1cd4103b614cc67881c30122186c3f084f51966072440987fc83b725042f7893500122a3c31186510bea17dc38080eb12761244251828103860244047861b0a461f7c3ed87dd0fb22ad41478549110e06ec37d86f112b20f5c484857e839334bc40188fd18ca2d342f980b10b3a358c19341c38be224d449d829503aa013c02680ed0916208430c83b5076e03f43fe880306862aec0d3c23f046103ae4a0800914ba17d419d8aa68013250c1ef85ef15b6039c182814d001624d40b08bdb0f9233244a0804d0bc617dc2fa8ac5009607f45d4863b19e2070c55980091b22200c1d787f711fa31944278b4d06fa02c45d28bbf08ce29342f982090a6e14cc1818d6301d6194c5b181c9095e15cc0d3834d13f103ae2f789350bee17d44a083031ac608242998537038600244018c6502c22f6c56d80e7060a05343e485e3158a012c0fe8ba9009a23f45a680b1174a2efc2338a4d0be6002c31d837d075e213c3fb8ab31b22250c67883df19920c942f789350bee17d44a08d63041214cc29b81c30012200c632816117b62b6c0738305029a1f242f18ac5009607f45d4804d11fa2d340588ba5177e119c52685f3001618ec1be83af109e1fdc5598d91128633c41ef856319920984311868b057228840d384af0ea2319449a816117b62b6c0738305029a1f242f18ac5009607f45d48b4d01622e945df8467149a17cc005863b06fa213c6c88941128633c42f883df1a8612440278cc91a5e128c0ed8d910be23324697894106ba0d6c07586df064632cc27f830b077a28f420a41db86ae019c44083b5090a11dc2c380eb0dbe1654191842503b632cc49880850a550c9607781c9095e069c5108a750cf60ae20d3c80318ca158c0d343038bde24d40e180090ff217d44a083030c7a194a181c5ef126a070c00487f912820c0c10485330a6e17bc49a81c30012200c632816117b62b6c0738305029a1f242f18ac5009607f45d4804d11fa2d340588ba5177e119c52685f3001618ec1be83af109e1fdc2fa89410bee2acc6c8894319e217c41ef84910ac63324311868b057228846b181a704c212bc3a88987098e13141ea87c50fa21e6c11143038c7a03ba075c5e3143a049407541a78fbe1f8427d81a6841317bc49a81c30012200c632816117b62b6c0738305029a1f242f18ac5009607f45d4804d11fa2d340588ba5177e119c52685f3001618ec1be83af109e1fdc2fa89410bee2acc4a18cf107be350c2488563199234bc2518ab5155a0c9427b8d63091e05d41048a2114ea19ec18143258946250c1ef8aad12822ad42f789350386002402683af11fa1fdc3fc84910792178c2f889431282188c34584b90a92125c25781490ea2108421f844106490f2631e80ee8413364432183230f8a32cc0e5ca3d036d070e4a183df0922128c49d81d5080e0a540a383cd05ba0b7c42f86fd0a16080c104803901ad002640985ef126a17d44a085f7156636444a185e319e22b6c0738305029a002c3e48ac5009607f45d4863b07be05845ed84910ac6332402684a30ffa002429b8533081219444ab86531196358c5b184ef169a00040e5872f038612144f28c65147a12bc5d2837d0fbe1f842b98bbf08ce0d345268a5114420f2465987b909ea278c28a4409801214cc29b85ef126a17d44a085f7156636444a185e319e22b6c0738305029a002c3e48ac5009607f45d4863b07be05845ed84910ac6332402684a30a621f7c3f0840904c21a2c27a8cb31ac620945a680b1174a2efc2338a4d072a0ae451083c914f23192204c5f506750cb614c832c8793350c69789410be60c8c0d3800310750ae64a1804f13da0c0c14a8408834f159c32485e31a86250c697894118da069c327865512be0c8c52580eb057203e41ad83a9079113d627f808509e914c63c184ae8013))) (q (q (ReplayFast.packedGroup 6 0xbc29d893d097e0da449b80291282188c26b85e30bea03bc499833b075a235c33c402f8a7624f404285e3126500a629d893d005217bc49a4029854624cc26c8029010a00bc482893906db24ec14a871a805f1364151893300520efc26b853b127a14cc29b89cb11760f3c482893b047208ec11f8365005e004415e85bd09ea03142fc850a806724cc15e82c3125a09341e388cc805f0f3c49983ad125a088c4b2803301fe0f1c29782c3068900a61518933075a12fc014894106d224dc26b84c909b214ec49e89cb06aa086c042802f11a623841c482bd117624e424882230bee204c12d817101221f343a8874f0e8e247c3298688805f24cc04284d7097e14ec49e86990d2e1a3c19d893b047608f445d8a91005d0d5634288e8805f24cc1d68389057a00ba151c53b0bc624f2101c23b06a900be0f6838d0712088c065824d005e221204ac2950545024e24d896a805300a41b4893709ae12fc26484d90a76272c1b6820300d202541178941127a025c49c891d14ba1a3c48a809302460f2c49e85f7102625040348095045e025c12d807d1272247452e828109ee08941d788d68797088c024824f03520cfc24d850f108a1512101c36d040600a41b4893709ae12fc26c853b127a0f2c49980850812204c2fb83ad0712032c28a868f120a22ec496846704b605c40398091049a1f443e680030e8e139411286530c39145649983c7075a021426b84c909b224ec45d8607125a088c06a802f049a1c7449c446792660f1c1d6892d12ca088a204c3cb1266021410184d7097e0e2a1e5c53b0bc624f21b6c53b127a17bc49a429b902e0ffa101c2030a7624f414d85f708a5080e101829b8e8e1dac2eb87bb085d080e1b489370a7624f42f182830bde17d407786530b5605241308935126600a426b84c909b214ec4e58203010a181c0b88467127602443ae87510795080e111829b04fe080c2bd822f1272262412780491286126c064429b9266021449a8933075a00cc20f402986d224dc26b84bf09b214ec49e89cb002a000400b836d057a00a44a088e10536000429d893d0d2e03ba14dc8d30bc60a0c2f785f5126624d4329857b04fe1bcc3178901079e0a6c44989430bce0f1a1e5c8d30f721f3a014c1f106d224dc1b682bd002e000400a84d70992136429d893d1396178c4998409128217dc2f785f501de1b8437189350f1a0f2c46981490d5608ac117893b075a0f3c048808d012a16f40148751090a111c3da8514881323844a0436d857a135c25f853b06da0eb435c436d927a178c4994369928214ec49e85e308110d9611d823d06d20d941b6824c881322ec26c89330a620a1449f840909ae14ec49e8543126614c424889388a87088c12d8607127617dc55945318a7624f42f78934843309f410c452b92721aec126813d11bd146e0a38295046d143e2fb85f509ef0fbc307822489df128c186882480e7022c03944c791c61a6c46944c1927612e62fb8ab2877f0efc0b8448b8a7624f42fa8261067610ba233c3bf0b6110fe47188be87ef1c341fb44098a7624f4204893f087e02142f18932887f102449f84d7097e14ec21f82bd127d10fe1c4893d075a178c49940cf8bc60a0c0678932881314ec49e840900022a6c54989408813250c00b8015079e272c49c83fb893620921fac9390946013c2b7438b927e24841c541fd860a24e45b18b6b03f90f8e5d181df177e1b3a1eac1bf12710f2629d85508777250c09e88df013610821a6c301060a2dac5248ba5069a277c0ed43b79ab60e6e1d8881486bb1254235435b8706294a1a3ca4d137e2f6c2bb89ec86872ec43fa4327926a2b6c3e48552864b1d2437f432387be247a181c00d077a01f42d842ed96ea2ddc49c87bd05d90bfe4a3868f11590b9e04988de85a31a3c2be42b9928e24042be42a18e9e1d6214ec93d04ea073c41a42859266021413e81b285031ff4104c76b01dd076e180830516d629242a684d314ea2e6c1c182ff13ea1662004c30d0011072616e842480df093c03741af928e238434d84e281e724d41e3824d011603ca09dc13b044501be04d806f035d070e1cd8392827728f44968074826b1e841fc40eb956e093a064c1f1019102b605685ae81b704ec4f840098bc60022026c94709c615a40eb871a801324cc2f7893509222504004894711c20c841bc89431276051c14a804d07ca0f8c1f08569140e14d40808222809b2504004894711c20de449d83211286051c49985ef126a124402684a301b6070c4a0894711c20de449d8321003a17dc09a85f50e5e03aa0e1c1c3128e0f2c2fb86868387070c11c823d047e08ec28583bb058e0b74033851b05ce26b449141c39282251c470837912760a5438d85690aa2061441880ee82030efc11540eb8d36114c27140db928e075c29a855105be180a036c4870ca9002600485e31265018e29982808013070c2f7893501d624ec14a8009009e250402684a30be21fec3fc806d0a6e272c29981c9012203b424581a701b60ed407e810100c614bc413829d11961d3c03387d5104a229c53d87710ee6242447c8623050a25642ca41c9801217bc49a80eb1276124402784a30c36036c04782090bde24d4075893b01b6023c0368533139614dc00485f5128217dc38082950be20a8c0e187fb03aa1244027804d0946098411181c906ba) (ReplayFast.packedGroup 6 0x277464246f58dea2b6c0738979116a211a37ac6f5158a0c044bc88b5108d1bd62ec88588a9b0c042a6462b8dea16e447a862a90f72514241846c90d724e40a388c290d317cc3258c85090e24a2399c9410e66222c2c9485983ba24f242acb6b1491212652681dd17b5164e2c98940908f07740ea8bdb14492116073830115b6176c56242b990520ae241cc313129120d638684b0904f17d42fb82090eb1021e0438924903725fc4a0473f81ce0c0456d85db15891b5e2ac86d68e531cfc3948882902f2ef45e9479b912a22644a946d78f361b5a40ac94703d21f5a3aec9b10eb9174615e871e821f15340874577928a128c1868642882f0f9419f84170ba110661f281490832173a194c2570e02258202ac93b028e15dc42f89b300aa0ca201dc03b036a16b205bc0b712751fde3fb89388b0b161449b481182b21e5a3fdc939009e24e40a187f7894e0aca3fac33f0936128c4a1882d10261d3c4e787010676269a3ebc9470a2e11f2384c1410e110aee15d82d88c3f18cc30f47c5837219ac49b479986b21e623e0c93f010a13fc2bf47bd928e1a5c15c47bb80a20cfc15945a9867e0aca2c9c59313ce16a2375c3e5128e0ae437545698ad21892201c23b08051ee619f846e8e93040c3d98a2705d91c761f7871c8b0b16142ca428f861a24e4251828f155a24da21dc74f121222cc2e844359992158c6688ce919ca259c23983ab146d092e498843508762222124c11102260cec409878e80e301c4125807104921d22125c749049609323d4c1770bc624f23d0c62d0d151e6e4ee8a448dd71bac4a146ff948a1bfc64743b79a9219a41db479985860d023c8c9eb0b4507ce3c781f30f291e361d7828084a724e40bd804904a5140e29d85ef127905be2818936806b05bc18980348f07251c414896e85ab12fc16a45b38c4e16ca3b9c5c10fbe1f5a3b8c945062a123a2e9c74f0ba50a6e2e3890d0535022633d80888ebb1ecc4d582ec8eb308943a38882800715d4001839e86530ca409e824c8e830f443a080668b6316c44a3474d8a3a241423e45b18d36238c271407780ee022c2d84749892a12844a845c98d0e11bc19f85c88e73120c01e85608e63142c28d46fb82960e1a378c71b0f99132630d837088ff32f466b865f12be199c264847e8dcf046c08985e10bee1f1c49a86f1127a251429d899d1266240437d86e70afa20a44a046f1928a1bc449c471d920218844f7857c8dff291436b87a319191bee14889388de3044c08d87c7126a17dc141819e8dcf075c13a86de8dc311cc30ac61519cd1b7e14186e908510a7649e829d133a21ea35cc5c10fbe241442389628d1b251c54184e68d1724dc32985948d13251418b88548d0f251424d83df08dd19c64a28643001224da1adc51706b516ee49c849b1035147628e890f128505fe268817f1275010618680408547024415142f985f22dd40a682b5169e2d344cf8b7685e724cc01f82f286b716ec4a3434d86b6076a187c30f06990eee1dd893885b70c3c16d437b86f624e2097c12f126d18ae099862a87f70fec4a2425384a624e204ac09512690c8e19189428607078c181432590560c92204c82b08111936552893c8adf15bc49c4287850e24ea06dc0db1271190e4da8944851f0c34147463d8bc622e2318c33f116d11f64a3847d09c11806468894683db0dd40f64073815601ca277c4ef128911ee49d847b0c0118be4f0893c8c0f074c303439f873e3372310c977128d187600e801905d9186e011801f05d9140e01e86b488870a5446043f38886140c1f94619928a123c4cb84708aff15fc49f460f905225da168c2d1128d179e48687c08b7b09e42ba45bb8f2221642d7ca010af90bfe51e853505fd0ca60d585770651167650189468b331dbc34844d38302297a1eac2cb07110e7e66f883d073d043e562893315b224d426980b116ea2ddc3d983d5021d161e0b489368aff0af41c442938e722464210423792760754149405780c2015c11b457783560094159456982920aca284c2830bc6142218cc3191275150e4a3837914022122298c8e109c5147e4a2817507da099228ac96d044507b603d81ec85ff0bfc49d44f7902624043a786c689b324ec258867b0dcd135e66b865f12be199c2ab819508f20ec4264cd5b1a92249c4b384c194c233aa25fc8a91281122e29e88e309d5119e398841a88af12240788091104224143e6440d8fce1fbc4a944098e5a23aa0e4c3c712620722014c53b127a00a42f7893486db158c65a40699276142c126821b00d208ba014c02912710da619d8a9085b70d345104067902612ba014c53b00ce00a449f893d0bea17dc559894080cf14ec49e836d010e00a449f89cb06d224dc2f189330922135c26484d90a6614dc49d81ed1176088c00082db128229e4033436d8a7624f4204800105b62504014893f0a3e14ec1b48937081224f44e585e31266132426c85330a6e019a16dc69701dd019e4708311000217dc2fa80ef0d36127c31188d3029224044a1891d123e1d4416d809f150e24ec38e836d027e0a542a5824d06ca111c00180670fbe1f2c4be4409805224fc4a0853b127a178c499849109ae1364204822304c2122c3fc8a908813096c30384c0805314ec49e80290bee17d434d894087971d4448f43bf81021032151c81308ad00be48d84888053)) (q (ReplayFast.packedGroup 6 0x2f4451042f985f22e9a295c2f91751002e17c800a829b05345d34525829a2ea2287c14d001502c6058855a89fb02c42ae44dd81622e92180c3010aa90c16180830481cf039c2aa44cd8e520892063c0c71275015602a893885ab0b544a042d382fa0b4a25ac8a9128d12ae38e89468113022449e434d86761d62187c30f069904e60ba813882d705ac457443b912a24f221bc60f128d10262f1893c85730ae44a344038a62251a1f8c40312750d1e4788588866b04cc3a0432583ae1b7a18ec52b127109de416861e83fb10ec4a141d183a21c220b2c7610649043e0488648810f17bc087831d0bc62b141808305029a021c4a3893503fa2ea40b284cf139a25120b2c087128e24e418e810f126a178c5628301060a05340fe84ab052202bc0b28277072a2124137853b12890aae3bf877d0b29043e2f18ac506022d345b18305029a0aac2558937063a24e40438947021e0c7449c8087128e05844a2410f821e13f45d28a5712aa251413a853b0be2151a18ec5e3158a17bc5ed8301060a05340fe84ab137a293428784fc84bb1d9c204418d896a2b6a043c25d17ba2d8c17c831d128209744a28939010e0f94471818d0cfe24141f8431d899a26f452684370e7e07f20c6c93d00520fb41f584dd0a4a09d40c6425d810e2514342825d07be250421f894284bb021c34286eb1289021e2e4893516c60be41bc8939128a15c442281fd0956250463285e3158a143c27e8395149a2f6c0bb83470052097404385e30f060cd418e8943093621722e4c5ef0ae1161e49b86f30f4115c62b8873f03f915c64a28939127a05dc5ee8b6305f212ac5d489bd149a133c145828307b1143e5b18939126a2b6c3e489e4821f2b14180810e89ef18ec27b44f9949a26f227bc887137910de5d481de86f30de45b182f886f3002c2e4858709f2191421b8b9b09ee13e41be8bdd128a24e42878379128e238c4a04437975e15c421b4587899a0df43228bdd09b6161c5d445c9974e18ec1be864507c62f742e485ef15b5172607381fc8b4b039c182458783fa039c56d83010bb22b122b8c84503f9143e0bb82750a7617c438944fd97522e9412a44f9895621140fe44f797b60df42558a6b03f9137e56d80e703f9136e49d8bb109a2205a267c93b175e159440b44cd976224ec00584d10c7d12ae0058ba90c7510de5d48bbd0d9d0fde49a8adb0f92012a1c1c2f91736002c5d3863a86d3169449b43558012161a02cc0590b5901c66468c8f06d60d9c0384303948a167c1b8861b05f508661c1821884ff31e4640876882cf263449b400d801a178c499415d80260c0a078c3c7005d01a64088166801b2504414874f128a003448085f100d212142f788130a5a19241aa809101e220a448084850e9e00a40eb84dd03aa22fc49d884b109a143c4c48637127205f42e440f181e224d42fb8029023e09844bd8571127e14f44f48841075a24e40ae83df09b6133429184ab071a01240a5843682bb12141e786d881e31eb407782090a1e29ec140893f00021c3c2eb872f075e02141c38839127617e40a583a3044623cc1264069928201a44ca86990d2e0da2034c94110521d3c4a28029001a240449f80f1010a17bc2fa85f709ee204c2968649126a0d541d6809109fe17e427e80ef0412143c394870f11ae0e1c26d84cf09be052c3f783a30fce01a412688f707ee09e444988db10a2095c13f84f90a12056c2d1828f02ba054c3ca47ad95122a3a27ec261093e29740a4893b12720a5424884fd0f571f0411140f181e224fa1a1c08509fe0d0a078c509126d00be0788821005d0d0e0f088dc84332a841a1400d9026003449f890104b617dc3d687fd0a5a08643d588bd0d2e143a3d6c00d127e2a244a042198a5a1eb43fe400d90261d3c0068013077a24042f887cd01222ada01bc21904fa04b412683c7006d22ee1e983d70ff912760818105093a153a10dc09d0435175e2eb884b11ed1f9630b87e48e5f13fc49f872f128122e61e987fc8f270e8c1c345b59272071c49c82950f2504e6091813907da16d245bc03f007a1652118c231128d185665a86170c292046408878e913b05e4235488f9aa2354c44e888f0eba24dc45ac7a512711da63b48a4484c70a0c2f1826289db13fc20ac41500520f7c276459f948a28144ee859e81b3036449f479193a21d6e30e89b114511a3649f80d91479129e49c804f094e21aa16fc94305be26122baca5b05550ade6a18cd50cbe33ac4af8967056e249c239875b19ca1e9c2ba45a58f221692343c8e30d1906b64a281690d0d06ae49c81ad152e06aa295c1690046007c00d849b0a5522be1f689ba915b178c49e48a9920a2266225857c912f07b429146f78946002428f83bd127d160649b811b0222229c2c0868a8d9b1474480847c8c172bc457781030c160cca120c6cd048224ea1dbc5df15310e3e49c804f0ded08c61ef87d680c3249c1db405b80ba016c25b823080b7018402d838e81b30eb43e04037806e0362080c51d120a040244ac16504d9221e1f18a4c89cf12fc172441589ce272c20a44ef928a15dc4e584ee888f024422348858d2e112c508893c90b30f9428e84cd0c0100ee01d8936908f27144a246d18e96220a2dec5bd073d031e49c8943060e101c06380548c931d3c48343e9927e0dd4368434b87d20d2a323c6470c92) (ReplayFast.packedGroup 6 0x24ec013894302ca29dc31b80ee80bf24ec013894304fe24ec2b28baf196a009c562830512661e9402f81550b1e2bc45b1893515b60fdc19389d9149228cc5ed852504aa2a1427c88110b12121c49d8cf11286141c6a08ac5112a05946c88d2f03fa2d3c52e80ee84ff24dc379862d14ba160449d88130e9e059448682250b8a1f320fecd630f4a2ebc49d8cb5153a31bc392847f0aee09fa02fc169127619ec013894300a21d3c48685fd0dda18a41f289db094a07f43c088b1019218d412b87330592228c3f187e912a6136437785c500bd18a60b482648bfb24ec33d85c10d8a17f221fc33f0fea087a217c90d0b8a1922013c9450d8224cc44b893b04621d8c34283df093624ec0a3851700a210bc2f7843f0cf203bc1d7893506ee0b1c1c2822f052a023404e824d0c5224dc042849f004e19c244bc93f10262662360ca79112d001e37787050d82001a44bc895128a24fc47382ce912b1d8c33c88971129239e1ef817511cd217622f885c91cf05ec0db436186c2291244bc83301dd225633d88e3122921a6562830112661f2426e8a8502c22f6a3f7c937169a1ecc3f746d793a21b5a42bc59f19791e165b587288e8724ec48681148ce301440a4885683030cfc251879680bf250c48686ed04ae12940c0863700be15ea2a5cbb1112a24ea1fec3fd0a32152a323c4dd101e28ca307c127024117ee2d287130bf61e945a684dd0c8d1336389860f149a21a220bc41708d5106633889448237039c1808ad903da2b0a02fc33b121a1d3c19f826507ca106426687bb02360a4402f44d38f0a1dac2698a76830305444a1890d12821c043a189610f0a060426647a38922225a313c685087d17ee51986468ba7168c3d141fb83f628322d1cbb9110d12b62e085fa87f329142eb419d926e189c0c7819d0b461f1425683f912860cfc2e943d58b2614f41ea48e58f66153a46ec93b176213446598c6519921f041c88cd518da1cd4469cc8106cd234663687248f8324ec63289c30f82221c636489594662252467ca330e891aae35486ab0f99087e4a186c7043d23365d186449193055c0a985a28ce3128c33847a3996a31b4640872508fe1da418187b305f51c962b887c08dff25144b983fa88ff32d423f4065838e0192245c94509161c9436c45858b0a24da1b3cc6515b624d45a68937148a1bfc6468c8f0c16157c1b387a30eb91ab635686a91345230e6328adb01ce24d43e08a1918da182c26e8a84859f25141ef82ce8b0b18b42c24229893608a245fc711079d22f61e7869085e30bc44e5846c8c4b20b43124579926a023407c848882e724fc0b985788d6b24dc49986b50d7e088a45ac3af0ff922be02b82ee8e3724ec285871a899313f44e88c65142e13241a748a992760a544c5489d9992158c6688ce919ca29fa39ac93f1966158c65e873487a30f44223467d92762ec4268867c8e7f1cfc69a489989a2148244acbb9110f13441c8406199aa196c674895f12ce0182439cb9b0eb1185630a847290e3144c28689508cc3021433040a3814624ea437c10305d9156e636855a90bb08943a588ce90a307b41114591927224ec1298590909b207c3e1484b8a9a28c44e88c79142e182c1a7400f801e1b2c0904845903e179a3f2cc6f0ab118563f286149083250c20e89c908411cb60a3814312760ef42a144f38a1a13cc20a4687928a232c4e5889c886714f43434429927a10a44ce84328cf31cb433c48399276284c18c481582fa24e2408c7c900961ca4526821510922f6c5dc89d9169a13723d6caa30f5a17223f7ca8114611f9e5a684fc8fa71d7451847c1943217cc3d6c9dd19011e86285831901221bc2012c93902ee208c01289828bfb17f406485fa8b0b24dc45385848f0705e44354301860227ec5b1854c898334bc66a865f12be25046a18cd10982135c4b38d511aa61e9c51b86f98df21cfa3beccb3127e32f466b865f08691d9e40980688ec3240c44c47598e8a0e44298874189a21b3a39fc47300063392394ca49101e039a36dc3970db51b7e518880f09f918662df87d28233251436c81190ea612142c3893c829f21bc43986df04b2053a2c8c93b0d960e12124c86f10e61b7c12c814e82bf251424d851e829f057c380814f0491096612c830d1289096612c893f0b22251424c83e50c3224dc394859107ca1d4c49c4729927a002449c42598e7e09621c7c93905220e3a12cc8290b22251c1f286df0e5224ec2e2870104b206dc4a284990a3e24e239fc6df0e5224ec41489470b8a1c0412c830b14791ca62c889451052251c39481d504611ca61f28591127e251424c873f091e24e44a283550e511cfe18689448b2320ac4168829128e251429d80ef12790446088833b0b211ca649e8945061a1d4a38ec3bd0dd516862d089368e2714940ef4709928e14ec40a47039a5e257a375c51703aa13b236fc8710c911b3e5d78a308c9f1dbc1868813102118a624d86288c8f24ec5d884d10c8b2ee410a448198ca28642f983711902186c1228c6d14661202073c0e713f62d8c540461f89ba28cc45a8b4c89ef18e427b44f98a1e149431d84cf09f1183e28785250c76077c27c4569905a15a20e4c1c91285012e2d2804a8be732744fe45d7993a29b22e4cc9d0c9d162638186468ae31c0c643455d8be6191a2adc5f3190d15565e889be8a63))))) (q (q (q (ReplayFast.packedGroup 6 0x227453e400780d2163c034815702a602fc4998935013a054404e8ac5060a24cc1fb8adb0e52149449a806902ae2ddc0928129105e02fc013808718ca27645ed89451ac60adc248848318f206b43258b63064e28cc12a8a4d13862a8c0c080690b1a02fc04e802b128a120c0d6815702aa001c2fa82250b1618dc486881314ee134c45988b10a5a1f7445c41819276152c6368c81148a175c0c081ed196632f466b8cf10cbe332444e86271b221cd20c0c94502d2120c29186910f7207f20a8c9370de618b44648539128a12140a881790ca21244015822504b6148c36c87b903f90276034815302ae250c04e8165926e1bcc29c8179059d02764a28483035901a62f78069127602fc04e802702b200ac63c8d63128a24cc0438c65158a0c14028893515b60fdc3e48491052a1ca466485630c4e36440b28937169a1bcc31689c70bf615744e1818107be0fac1f687a30a4634bc4968cb304b615e424386530caa017c2f280db0a82286466a8ce906a61fcc67889668303009c63280bf02b231e40348adb126624d43e48ac5060a0fdc3948165169a271c2fd89c3010e15745d884dd177224dc31686f3013a189c6c88563199224ec6b18945030205d440a899b02ee2f6c4438c6d0f5a320432a8b6300be0d9c2ca85d7156a33541e78ce919e207b40478967070a0eac46e41819266009c0438c6500d22b6c49a87c9158a0c141fb872902ca2d344e385fb0aba2ec426e8bb9013a189c6c880bf02b2158c49d829518f2358c1678b6319e206045ed85f10f11060663289c319922ec449d888718da1eb4640865506ce175c66a8ce912ce0eac3f94165813a189c6c88027017e05642b18cc9158a24cc18283f715b61ca4034893b126a0a544a28c790a0e358c6328051090605a40da81ad17b635040b283eb07da1e8c697892d196615e42b6854119e213320b2c069102624ec4a286910b321ff41d7860f062224cc01e8935079e24b435f4069813a02fc0158069126e29740774159928a0c3420c4069817e02740ac89450aee120c0b4890d0e9e204c3b986ed03021dbc08483e50f7229dc31a806882131d3c48687730dda276c25287810c6a172a04ecd63128a02fc0138c65158a0c144a18d43059e057c24d83df06aa20540b4817b02ee31e449b8b4d17b60c040ac893b0a2e051c0b28407060e0b1c6598751013a1d444a283df1276051c0af82cf070a0f3404883d1049e0f3c40987cd113e029424588c504d1027649a89d70c9a364413484e919e2332430c80a50212158c41d87cb04460ba4697804705d613344ad83b906de02742274159928a009c1678169126e18b437980bf02ee20541ef849b11ea19ec2f7857b00be1c3438285951142229455a876f066a204c15688bb074a2a3447d85b70e76173410b879a817f02fc0ab815302b224fc499827f128a163c49a87a3059225143d1816909061a443dc81fc859324dc379862d119214e42428815087a1ee40fe42b7928a054c0ab857709460c3449b86f30c5a232429c8815108d09fe4a2893b017e055c0a98159127e24cc13f80bf127e163c142893484ff24dc379862d119214e424288150b1e24d4248827f0a4605c448688130e9e246a13fc4690f7207f63a7864e817f05644a2893f1266189c409874f017e08c42f7893509220a540f687a30d9a07f41b983bd049e09840a087bb043e20ac07741fd926624d449f89450f4613fc275419d969a0c0449b8c6509ba174a05fc1590e9e2514499893f075a24ec33d890d0bde24d4248819d07da148c1de807b02e2024405f87cf09ca13fc1c6419d9266009c0ce8159126e24ec52e85ef126a2514248893f03fa24ec486867b0e9e204c313894504fe0dd41b983bd049e192417e851f0b8a0cfc19d80690d5a1d0a13fc4ff087107f64a289370c5a1bcc251830d051e2ad402f8594833b24fc2f782851269060620b86d882b3250c4a282cf102a05a449b86f3030225144a182cf02be24fc0b28cb51266009c0438c65128a250c167817717b62b141828169169a0c04292893f0bde24d43e48adb09ba0954526855d090e24dc379881507be358c028893b175e2a1433d874d18da23441698b6303e234bc02f872105ca1b6463c88bf1902096c6788367199232f466882b702b236420c0c15702a614e20b2c5ef126a05a449b817b07be126c013893303da088c1e78001156a17d402f858682b317dc263405f826e0ecc1794027928a29e40ac89330bde24d402f893f03da009c02881650922148a0b2c933126a0a540f689370de6250c313874f10261d8c45386cd02ca06741b9824f0ffa0604132419d89fe13aa0c0c33f030201a43ba819c82cb0fd431384a302ca05ec0db416587ea07b43b8415980be24fc0138943126601443b188130e9e05940ac858f030224d40f6856f03fa0fac291892d07cd07f60b4826482cb24cc02f893f00a205941f583ed0bde24d40f6892d07ce148a0dac5f10d6d059601389431ac61d3c23186271b2205a43d2805f19e232d449f8ac5060a143c49980510d9a33240b289430e9e204c21f816904c9059649a83f7052a27645248bdb0a4a18ec0fe833f0946268c63c867116c615b40da8327073e28cc12a8a4d137a192c243865502ca152c18f8a1919aa33a44b383ab0fe507f60b4826482cb250c3a789a30d66192202fc05f067e) (q (ReplayFast.packedGroup 6 0x20b42d5863316c605cc4178181143231b432d8c81148a32f466b8ce912ce030c36d847319ca3324668419d9a8206720f7c10f121a297419d85c50c91043e49f8627128e07bc49d81ed000e110c24889cb03aa08240a08121041a08bc11a851d021d082649f83ad077a1eaa0f7c5ef126907ae1b9893b03aa0ef437e8141041a08ca0f2c2cb103506d60f5860e833b31941bc8627128e001c29d8bdb068e178c56283050bde2b6c1fb87290a4a077c526855d18f2270c49d89350f922ec426e8bb9110e31b43d68c811ac618b40ce86510411067631389471276178c5628bb10ac61dac29d8bdb1b22141c6328cf101de20b42d5863316c60c0c2eb865b1992335467489670186199c1cd8d5b1a92249c69740078c4e067400381d70d021a0c33d833b127608c4547893e800f189c4a3819d059e05e40bd83df0936057c0a786f30e9e204c16981b503ca001c0da81e50c4e251c1ef815f029e18b43a788130ffa201c05f878f10ca25f436c8311079e0b5449d808f0b21001e49f83ad000e1e543c782f31166219449d870503de0c440e541fb8f6613220f7c62d156a22dc2d3859311de23c416587270681001e2f1800683cb189c4a382cf02d205e40bd83df0936057c3a788130ede2ad40f286f30c5a056c0a7874f102623d4218854910ce1b1a0f2c93f0e3a24ec4868a5d067617143e641b58de6189c4a382cf02ee05e43178934833b1d3c4098627128e0b240ce8169036a1a04341867b067624ec391826503ca1e8c547893e83cb17bc49a41b5833a0bac0ce816905921d3c4098627128e07bc0ce803d02d20b24379874f1026189c4a3802b036a18b431389470b3207942488295045507962f78934836b1c8c3ca878f03e611143fe851f0c86099445983af03ca20141888313079e1b2c12d81b50ca615ec0fd892d0d7d07ee0f883e51026189c4a389350e0e07ec15683fc83df24fc0f7872304ca1e8c2f7893485d724ec2f182d5127e0a14174c5ef12690b5652e8347151d07be31389470b321e8c2f78934833b0b243a788130c4e251c1758491033a075c34086830cf60cec49d87230a3e07bc0ce86810d060cec54741ef927e1e8c0db419d8bee178c2f78adb05d62b141648d410e9e204c3138d91128e141c0f7874f10260ba431389471a5e2d3415a85e3158a0c0429282eb0f9217bc56d84dd04aa35046b18d910a0e31941bc8cf10766189c4a385e3158a0bac3e485ef15b6124463283790f460584313876f0db20b5465a8d2f0ed62d3415a83010a4a137412a8d411ac631e46c8850718ca33c45ed8a4d0aba121c1dc865316c606745d8890d0b8a19221dccb4d056a0c0429284dd04aa2f6c52686271a5e358c3798c791b22141c678857b16c606745d8890d0d5e19221d9c93f1966158c1a38bb117720ecc0b08bda85d324ec4868a5d067617143e641ef8e462d8c0f78b4d0c4e0bcc49f8cb300560ba452e83e685d3158c31389471b22141c67883b91a5d07be49d890d14ba105c49f8c6506f22d3418087c915b6137415a852504aa0ba42ae8cb5090e12446b18cf11a5e10645ed817704ca0fac29181ef021e05c220cccb518f231945a682b50602149412a82e913862ebc54288c318da234c23f441780560f9e2fa822487730c043e484dd17622ee415a852504aa358c6328379076605845ed43b3949a221c6648060868f2974545422b8ed60f94291825b0676194c2d58637029208aa16ac62d1026251c47a82d50f6a1464369422b87d6148c365808f00f208ac265822085e712444a3851f077a1e8c27f84ea85d717bc49a41fb83f611d2174c93b175e15943224035809200d2172cadb16c62a02164c5e3017d003e1f6800e856f093c16742af947a1c2c111427f958a0c9a134c02b14ba03ba120c9350f922b6c19386de842f1f4c4e841fd83da0eb41e785d1044506e6291826482cb2b6c49a815302ca29120c0c30516d601a42a986470b45059630582fa80771ecc4d8803a82b32bc43068aee80c316240aa848700c1055e5d7893b18f2054c522860b1539055663c831f0211054e6378c810ed1054654f8980826f1bbc5604133978e09045e24129804600842a04125824a04a4417412f826204cc417401b8032006c2a04119814a180a085c94711c61a1427182af106603ba084ca19153e234205fc007128e238c34284e3055e20cc077409d86222ad2034c10b0601001e2f7800680771fac1764007800e07544a2803b1266001c49a849102b2017a01dc03b1266001c49a89450922017e49f81e1077a1a3201dc93b0bea204c01d86f3126a25140038933092202fc4998007126a24ec01d8069128a12442fa88f5102618b437982cf02be0f7c24d8815135e027454681e3147a16dc1e7800104ae046455a805f025d02fe4a18a5d0056089432981370b1a1c8408483e50db20c4451e405f8ef6017a04ec15702a60592034c945092225140f081e30a4622f201dc03b127e24dc14289348077001c53c81f918f22b6c5628933060a0fdc3948525099e212437a831f0a1e18ec1ca8589128a24dc0b487a5169e24ec2b28baf126a1f24632803d09060b3c01d8c6d0b5a22ac4a18c810f5a06e43618371148a175c1cf862716c6196c6c88069142e33c465f8cd719d2358c4b383ab0fe5021e405834680d3157c51a89d0804f33243928cbd19aa) (ReplayFast.packedGroup 6 0x14cc28184770be2178c077874b005e0a24387808106b20b74296835702960ed415f83088103002449f83ad061a213c077874b0a6e243418584910946204c2578099127e13c41ff84af01220e840d8838711fe088c04084d50e5a1c2c173824c8133043c297402f86160eb402787f70ff6068c017872d044603e41e3888900f600cc27881c280bb096449b80c91276117c4868009127e0eb431686f3009e0c342518627128e03c412c8937019224ec22f890d0cf6189c4a38009127e0c2c1d686f3009e12441ef830d094605d42f7824f05a60ef4496807b03e21c1402e84bf09ce229445088910a6e14cc07785f90e9603cc017813d01fe03f412581a5037a02644448871053e13c4070840f07ae0b8a02ec93b121a24dc31686f302b60174445886d03760e9425640f1898608a429d8503011217c425f81f1116e03bc0d187990e9603c2087c399124503263138947126e002449f830b03da093c253405b8bde24d2020c0070c4e251c2778937000e043c020805b14ba243433d8565009e1f24004893f196a2d3415a8d41061a128c3138d91128e141c632837919e2358c0d589cb0a76140c48882e508da2f6c26f8adb16c612fc69785250192013c248830d09460a540f6822707ea088c07683bd00020af41708821029e0892064cbaf0bfa133c526855d090e03242fa8701044a178c3718ac5022a191c5428c6d11a2135c65e819d0e2a1b5c0b28256819324dc488890d0c5a1bcc0ad808903e203242fa8135065106ae49b800700b624340278491001224fc1d6862d0de60c342518627128e099442386f707ca1e8c29185fd04b601ec02e888b0376194c49f83ad0e1e19820b2c9b10abd053e2e287cc80bb0f542d3405b8c4e251c49b8009127e24ec0f682950f46013c24883ad061a128c24783f503460ef411182bd05b2213c126808d00ba12f402d4041800e010449b8a5d021e1244004893f0c4e251c0ba83bd075a03bc38786608083043c2488007126e002449f8627128e05d41de8179075a18b4379830d12761e8c0f6824f057a1b540a78937001224fc1d6830d0c4e251c49d81ed049e0af4427849102ea0ef43d182d9052a05e402786f308b2010429c80db127624fc1d6824d03aa023402d414f861a24dc2518ab5116e0d24440410f8bde24d2034c76f07f5001e0348007126e142449f4069805603bc4098007126e01a424d8627128e0f7c01e826112ae1dbc1e787fd00f20ebc0674069800e24dc241803d02d2204c313894700d217d42f1814f021e124431b8a77067e0bc43b783110ffa17c41d786b480d324ec0348cb318ca0de40038b4f056a178c56283010a4a077c49b8627128e053c4e68bdb149a15742438bb10ac61e9463c8d9119e22d8c2a6854b18da2344640865b0bde059465e8cd719d2259c06181ab08e6358c36d41ab99ca3324668414f8bde24d2034c007126e189c4a380690bde24d2034c4910f4606d40fe40078bee189c4a3800700d21a04341810f127e19ec49d814f03da0a5424883ad0c0a1c3c0d541819a5e01820a7c5ef1269043e19d8a8e80d301a43138947000e14ec0c085031026244452e810f127e0eb40ce89350bea08940a7874f11060b2c2f8890d095e1f3404881b103c907ae09285bc83cb12440008223059624fc1d682ff0e5e021409c82af070e084c1d1839d0a5106c649f807b02e20dd425e8388833b243419d85c50c910606034810f0c4e251c0038181139624fc49d8443092207b40b941818bde24d20b9c93b0a2e07ac3754069821e053c3138947000e14ec488862d0e9e00ac2fa82250ca616ac319819d18ca0de43138947000e272c29d810f0bde24d43e48bdb04d22b6c2d285e3158a0fdc034852503be29343b783fb169a24ec5d884dd1772221c0b98627128e043c2f7893509221bcc134893b0886051c47a862d0e9e204c0f2828104c21c720b9cc7919661f042b1855d138631b43d6865b19021bcc47a814f1ac618b46c88cf10ca216ac3198b6306061fe465e817319ae20bc674896701860f0c48982570302285a0cec87710f21d9a0c0c9b105f5043e3138947000e14ec5ed8d63102636442838c6506f233c46a0819d030224fc65a85ef126a2b6c3e485a516c62dac1238729158a1494193864704aa29342ae8487041a06043138947000e14ec48885ef021e297449a85f5044a1c3c000890d092224fc4e581ed0d96088c0a081b1024108365d78a8518da23440f78cbd09ae34ba0f7cc7919022b1449a828506cd06c64a38443127e0eb4330820d0c9213142ea410f8302043a0d5c93f1396198426281ea8303189c4a380070a7624440ce85f50e022f6c6b1862d0de61d3c4098c791b2231941bc8cf111ea158c01582690bc617bc3fe82250ca624ec5d88ac5126a2b6c2d5863316c6110c18283f7064e1f240a480690bf606042ae89c318da32043d681e51966120432d8cc919aa33a44b380c30db611cc6728cd1197a0d9c522816906e206c40d541e59276204c3d887bf088e14641e2822c833b07bc3b78627128e001c29d89cb0c5a204c47a8347127617bc49a8491033a2d340da81fd0456194432c878d03ca1c7a115cc6506f22f6c1a386270bc62b14182876b0bde2b6c1fb87290a4a077c526855d1966121c63c89c3126a1f24379893b1762158c47a8d630c5a364467880ef0ff2))) (q (ReplayFast.packedGroup 6 0x133c526855d1386008c00a85630bc62b1426e8a8518da1eb464083670bae196c18880171b22250c1ef8d63008d005600b80150411008e63c8c65004e14ec5ed8057169a0ad449d89370a062b6c0738525099e29344e183790aba2d8c0148d91102600745d78007005e1f2467880230ac617d42f18ac509ba2a1463687ad19020d9c2eb865b0082194432982811ac61d1c032877c808317d433d89370a7624440148d911026250c248849b011217c409b81f10e1a0104130871115160a041128051100a1d1c0f982ad00cd010651e85e3102633c41118079199233540308d630081008e017893f18ca0de4013853b17b6015c5a682b50a062b6c0738525099e29342ae8cb5090e31e44e18b63175e1f240038cf1115a2b1426e88c3150a31b40f78d630045020665e8cc9098101de25f846c80b719ec49b86f30af607c402d40658f62019a030c94307be13fc1de815d00ee1054048851d0f9a1f443a887e1077600cc27a4027803a001c1678942803b015c49d867b175e2d3415a89370de6001c4a183df005e1f246a18c6506f233c40bc817702ea17bc1698bdb15b607c45b180e70a4a133c526855d003a0c34004893f196a0eb41858487049e24b403d8d2f00b612fc27388910052358c3d48d910bf22b1407984dd003e186c5428a4b153a31b446884d70ab2018200ecc6506f205dc5ed8057169a0ad449d85ef15b6039c29284cf149a15745b18175175e001c4a183df005e12443e48cf118f2270c00e802908ca1ea46b18d91158a13745428c6d0f5a32041b385d7004e01942b1865b008d019665a8cbd19921302013c17717b6015c5a682b5127617bc56d80e70a4a133c5268c6518f2270c01787c9003a1ea456284dd150a31b4640893716c62ebc1b385d706f215743d680291b22358c2f8881302ea1244003894319e2093c01185630cb628f46648cd5008210d41de815d00ee32fc27680910a3a1f442b987df004d01861b08cbc80b724dc004893f075a013c186862d0de622dc2d08799142a03cc1e3835f00c9011e6788cc919aa01041de86d5057a1d4427a87e100cd009e54e8612804700a46c88cb5197a3324260401d82ee2f6c02b8b4d056a24ec2f78adb01ce14942678a4d18ca31e44e183790aba24dc5b186f30cf605d40bc862d000e250c1ef802f0922126c678801d0046027445b815b008e23d42b185f500b607e41008d9119920cd454685b90b6e2b14434841f04ae31b41d687b30f5a3204659865502ae358c0134047802a0822011c01d005e124451e401d926e015c0ba800712860f7c0178491093631941bc801d002a027410489370de605e4316815b02ee2f6c5a682b5127617bc56d80e70a4a133c526867b02ea250c1ef88f50ac617d402d8d91036e0cd46598a8d0b7216dc434883b1ac6008a00ec17717b6015c5a682b5127617bc56d80e70a4a133c5268c6518f2270c1bc855d16c62a040ba867b000e250c1ef802f0922350c678824f04b6007409e819316ea28cc5428c6d0f5a32040308c6506f205dc5ed8057169a0ad449d85ef15b6039c29284cf149a31e449b8b63150200740c98b7514662a140d08007128604f4127825b02ea00bc49686f30cf60b4c0f885650a1e0f7c2488cf111ea158c02d8d911992072c6598047082635446b18022808f36446a18c6509c2011c697848901f203ec2a08a4b1ac60b02030c93f196a05c41de808102aa022c21984130a82016c6978d51148a36446b1847e804733246a18cf100c234ba00ec24f02ea001c4a183df005e124424d809901c2001c4a1849b07be02641638cc90a3a008400e8a4b00460e7c127825b02ea00bc496881302ee2f6c02b8b4d056a24ec2f78adb01ce14942678a4d126e2d8c54086f30cf60b4c0bc84911a8631941bc8cf111ea029402d84211b2206dc3a88cb30faa15cc06440e1927e0eb41de807b05250266127825b02ea00bc4968c6506f205dc5ed8057169a24ec2f78adb01ce24dc5b18a810de619ec1698179000e250c1ef84910936350c070825b169a0ad40738525099e293449d867b175e24dc4a183df01e2096c4098c7918ca0de42ae867b0c5a1bcc3e4894319e21d442088081127e32cc47a85630132121c34f8cc900ce1aac2dc86550ae61ebc5628a9d0ffa0b6c0a98d63151631b4013849f1b2103c620d80a5127e0ef4219805b036d03866a880e11992204c5ed8b4d056a14942678a4d127619ec49b8cf111ea158c02d89af1b2206dc3ae8cb30191038649f83bd0866016c0db40c994662a146b18180814b144c28e88130e1a1c1449b862d0de601e4031824b014a1dbc3fe8807075e1ffc40280d1116e228441a83d3055a226c32040a5902626bc47a851d126e18b437983df156a22dc0ad875f151a18ac15480d504f60ea454a847081331a8435187cc810319ec1de847d0866016e1bf891480af001c4a1849b07be145c0a382c7060e00bc02b8813000e24dc37980810cf6016c1694081800e250c24d83df080e00bc0ea8517028e0f34117824f014a084420a405780ba075414a89430a2e051c02b82ee80bb231c07a824c80b71ac4357894307be126c20387510f99010649f8cb3197a10d2017c5ef1269001e3138947000e13bc003804104b224dc02d80c91276117c4868627128e002449f804f09220f7c18684a300ba05e434e88cb0a6e) (q (ReplayFast.packedGroup 6 0x4da09cc93d03d226da09bc007127a251429d8177059e250a09ac9450a762514095c177059d047e3ed845c822b250c0a38517060e0b1c39b41118e9e204c3b9410f800e24f44a281611269042e6a189431ab635746a88d530f4e351c220873e8193257c06440f78d5e1ac43e640f58e9e2112003c007128103ce407885481e301c40ca40ed879612ba011c0e7101e008a064c78b019103864a6807a815334d405440db98f2192c54f855c81ab1d1c3e14099813a33444af80990193199c4b3808713aa06546ad80bf876201ea058c3970cd102b649386688153249c6a540a599ae33aa04eccd50cb9026666a8cea812b18e431f408b8a1e18ea005c00b0c75022631c863a810f363c2ab40819b1e123203dcd8f08f101de6c8855680eb364424640719b2211e2034c6d10449019619f82f080c31d844a3405d803601c202dc2291289015e330893e80a3044c088404b83c204e2023c02f016101160f0816a808304ac19a402f86021372013c11f02262212011c04b14910056243865a802710344fb4007800e17bc49a4007800e004c53c893e8027004c2f182848027042c0138937000e004c12e80150ca203ba00ac937128a0104004893f002a24ec0f683f5062a1bcc003862d0b02004c12e86050886229c0b38595007e011c29183bd04460aec01180ee804f17bc49a4023809e036c2f884a30c4a15a40a481770b6a18bc04a824c802b001c49b801314ba09740774013926e25140208009127e004c00a85ef1269004e49b80070c5a008c32888a710260a0402b8007126e1bcc316858100461944409828110022514013853b127619ec02280ef0e8e17c4204817d00820ba402789430946229c0438013005e0a2402d84a3128605f400985330a6e194402783df001224fc33981a909220c340a18051066e1a1a02dc4a3128605f40098009127e19441d685330a6e013c1ef8491061a1a1c198833700a2019c0a181a9038e19ac272892309e214341c382c714a9015e3bf8368805f24ec49b845b056600bc33a866b029203dc23d87ed121612c2022c6e30045009e01189450082250c1ef828e8047001c4a28041126e24ec17486f3114e18b42ca803f008e17c42f781670b0a013c4a18009127e128c01185370a6614ec04481f1142a1c440224023808225144a183df0d12001c49d88950ec6204c49b86f3114e18b42ca803f0bde1614174804f001224fc25188b5004605dc14887530dca009a028c3bd0ec617d44098225116a0a04000822300f603541e381c9096e17aa023c04f02f60c5c056404592860f7c1d6830d0616088c03d85f901aa03cc07f80fd03920d641618a950689009e1a88026804719ec004893f0de615ec01181f102ea1fea020c007126e1bcc31685810bea014400385f50bc6251449b86f30c5a1604453804104ba1814329868b008a14ec31789370de618b400387630bea010412e865302ce16043028945114e178c380868b044a189442e80450a7615ec0e088130e9e011c13b808700ae22cc3bc879680af1d3c3b1881308021c5c28082f50f2a07cc3c7840b07e60f74431887508aa1902028c9470d0a16c2022c74f0ec6204c05f87950eea1ff2020c5ef000e24dc379862d114e204c3b1894512860f7c24d8045080e1d4402381470a2e0b1c18385f5126a0a54020817d0ca21e0c32985bb00ba231c028800104e202344f982810f2a102c2c887750cd6063c2d94041808a250c4a2893504a6001c53c893f03da0a541ef849b080e1d440b989370de6229c316859502ce204c3b18047128629e449f89450b0219ec44a87090af61c3402087750ff901162f78937000e204c31688a7008a19441408057000e24dc379862d114e204c3b185f5008a194c3a38047128a29e449d82e90b021944371828102fa19ec4a1849b127e195c009805b040e07fc485873d0332102c12b82f5000a165c2cd83c708a212a433b82f7038e11ec215824d0d9202441df80a9074612ba02dc76310261ddc02040578efe0da2020c7950f2e0bd429f8040808f1e7c4648794808b001c49b876310261bcc31682ab0ff901060fa8630802b250c1298014805f24dc2c18754802b0fd40f68014804f251438887f701da1dc40a48091008a1d343f64023810a107c0fc81b6800f001c4a2401d9276051c4c7401592861af416f8222802704f40df88de800f042c003894300260f7c0348813048e001c4a18013005e126c1ef88250622124400a8013000e250c1ef806910261ff41d785f1007a1afa00ac34b0445004e0038943005e12443e48c6506f233c449b8b4d056a015c49d8baf003a00542b38009127e32d41d6830b059e00a429d85031b222f6c26f8adb16c614942678a4d0aba121c01186511ac6009c0098cc9081217c40778ac509ba2a1463688d1098232f452287470ab2019c54e861b0f6626c427282af010a13fc10983870c7a0b0c2944027927e250c185822300f6096c1de892d196a31941bc853b17b60ad449d84df0a4a133c526855d090e2b6c0148d91075a159c5d787c919e2204c19d8247158a13745428c6d11a202045228559153a186c02f83e900ea00ca011c49b07be24dc18680770a0614ec004893f0616124404485f1058a016c111401580ae24ec5d78b4d056a001c01784910f9231941bc8c79004e00a429d850317b62b6c5b180e70a4a) (ReplayFast.packedGroup 6 0xa3e14e893484e3178c562410f821e24ec145894502ee001c14183d882bb257c0ae410f821e09c44a0428992ce09e62b18a7284ef1b9c1f7414f8fca068209ccb4d056a24dc3c5822519ba337c41e87b70fe200ec09c412f969a0ad449b815514320e44094812f029e1d5a138c9470cfe059a0dec1bd0499096663c8153145e07040ff895f04b105764ea80ad02b909b663c831f03dd09a66a081f8842f04a40978243042d098e515824313a10966333808712ce09640ca425d81620576103808102b90426526810884b70824697879c84b307e403d40a599a202944b383ab10fe02c451f80f084af0e443ad824483f32754103410982aa07e4084400b85f2002a12ac7c90049094e1b8832a848b233c44386cf0a61090e094801b04a108963c581c10ac6089211acac316c603cc49980470e92233a0f7cc7903de07c4114ca9f0f6d06a663c8a2f045100be18280230a4a06a4407802e846307bc0f887b706d60dbc1218390845b1f9442b41cd8ac607320a9cc7902a508ae4ea866d00ee065403882070412354c3d386f90f3903c6103807501e108a61fc8a9f0341089e0c78a9f033d089665a8a2a84271e7410441ff999207fa108c93916c61e9452041f594de07d43ce419d861e086463782a48227251c089819c81e70c140798938841b24e42d287848413357436e40819ab6020203acd5b00e9081e6ad86dc840331bc2b840779ac601da043cd63010d0276551809c83ff172404e41fb890e02720f8caa30ca907be2e4865483cf2a8c32d41cd8b92196a017c02f04a906a651982548343167c2eb419f8b3e32fa0c7ca45197d00160028938830306040f84137826e251a0c1c6df1271003e00b800e8303008c30f404780462d8c2a9861f008e24e20b9c39501b505ae52684f701b5011e3a2880f008d05260a485a8804b24e44a2816b128600941678177115a24ca0b5c945004a24cc29d85e3127905460f4893c804b00942f18932823f2b0c5a6854d17622e6c0cf40059276073c14581470009007e63c801e800b001418c871b0122073205fc9471062180205dc939127a05dc24d826507c202ea00fc1fb02a1006600c801e804b250449980250bb624d449e8183030224ec5d8894712961dac2ef85dd0eda358c0fe8c65102631e456d8cf10ac62f746a1894315860c14470869b035e281c20281d7173624e40c784d1034205ac0d488a906fa29346648b4d0122192c4e18105023e2a8c6368655190229142eb878b017e334465f8a1713a22d8c0b94181926606044a04183928624f44a289330bb624d40c180991275060e0128941030224ca064c76b1411026649c8147071d009649c80c9128624cc4a589450ede07fc1008cb517ba2b0c182893916c603cc292808b126607f4632837d1282252c3b6876b03de1c4c5268943127a25140bb80c903fe129c06d848704a6126c41180250ede358c6978cf11a8602644a2893d0dfe060c05c81e681332d342a68099003e292a100c93707f60f840ac41e783ce198a0ffc1ff126907be0f789468193251c49d8905126625040f586930d2a02f619d894a813331e44e180990192152a011c023127102ee05e8938806b02ec01a41818302251a05ec93d128a05dc17e80bc83ff176c49941fd901a11220fcc245072107d641e887e83e72d841a741f190e61e940d541eb928e07ac2be4167928e24142d7816683df241425a844b03d728042a841e98bb61d9413141e58f4a24da0efc87f06da071a0e5c4f10a1a10520e4c1c112cd071e30b86e08383298405241bf8be2151a0bfc85302fd06ee166834e836b2e6c5a68baf09fa24ec49b87911481067e4e88131000a05ca05ec93d017a067a06ac81f01a904de34c857c82632e6c49d8bb109a204da081cac30356040c5cd8ac3169a0c045d189370eb206d4098803a82e72d3456189330fde05ca0dacb9b15862d341808ba3126e24cc0d588e50eb104de09b89d082d72b6c49a8ac3060a2e6c0a6893307c6205c0b580230266289a0d8c7a1127506a60d4893c83572e6c5a68301174624dc02382b10722214c5cd8759072205fe0bf803a834b006c0f5416b860a2e6c0a683e3102e05ac011410597362b6c0738ba3177224d456181a5072214c40028251020a13f20d4c273087506960738ba3158624cc5dc83910a6204cc0b941a3927a14ec0cf41a1829a022a0cec11d0d26113205bcb9b158624cc50b80b7025e09e443e8610816f2e6c50b8129003615041288103069d007e49d828d039e007c01080b7132620e20c7c13f031d042663c8a4d1386042450c839102660dc20ccc2150e8215520c7c0b70a81054e0a98cbc83030edc40c4159927a09cc0e7828d028a02f4214410b820a05642de40bf92ce0eac43f8a3f0cda021c6978195017e356c283810a82fb21c4276415198f205441a74179815a19b42838d4282e7153c27e417186761d9a0b5c10504a1059e4a389050aa1059629581de82bb01ec0ca40c99992186c3d983710006032204ccc7919920262070c93515b61f2402340c99432032204ccc6d02aa320404e809912be32f43338a45010e006c09281950b7a0382064c65501910146028822482b7066c1324157928a11dc1ae4111921a04420a7c75d10a9052e057826c81e703cc180413990aa148209bca3110de1b7a087c10f000e251409c893b01ea)))) (q (q (ReplayFast.packedGroup 6 0x1d441638377008614f427f893f019200e448b883301dd00e611981b1040a00e406b40438ea20f7c0148813052a001c20a80a7012e0f1c08c884d120a115c3e6804301221cc2051c943028e126c2488295009a150c051851112e60b1c41c85f9127e03242fb84530bea06ba0adc415014e04660a3849b0146093c132404d83ae07544d081d3128e0ae44a1802503d6126c105829502b617dc34d81af009a24fc29e89e9075a124429a8973023215fa105c5ef126902fe05f87d50a7a1bea0f2cb4d056a1d5c5b18854838f22c44ac41bd849218220dcc3810fc214543a8806682e329dc48681708337251c49d81d5041613a20cbc129003620e20c2c56319920ad40038b9b029a022c26d8a4d02e601b449d84d1176231e44a3893515b2170c07382a10eae08dc1c8810912ba0aea0bfc6a50d4e1f320aec973058d056e2fa85e9051d05462f185db051d03ee07d88d8820717dc2fa8701092e29ea06cc1d70d1e04fa059c93f077a0362002c0051271002e0ee894703ae073c00581ea804f032c02b4005800a2512005c905127500160058b75000a0f9401389350166040c0eb81dd0af9040e005800516ea009c49a810312760f942f682d10a76251c06a84b48207073c02440b3816624ec0e78048816724144868969128d012613a828b02b9009e0bb81610522251c013851d120a24041bd893b1286065c02481cf014625ca013c3e5020615f2002c00b16ea00140b088c1016500164098941128e002c002810305160a44013893b126a03543e340058f4a24dc00581511286126c4a3861d02ce07ac49d80050a3a051c163875c82a3251c41489010afa040c1458291004e24ec49a829b0f8d040e13a8177064900860eb81cf02ce24ea005c9330bb62d8c4a0888f0c3a186c1cf87a5004a24cc0108cb516ea2ddc49b86750f8a19bc49a8adb093a054429d8947086e236c46a83d7048e25040128947120207ac414800717360be456180f307c6002c5a6854d126e08d40bf839519e224cc0bb874f0dce07f43b5806108a6319449d8bb117ba15742688103023e156c0cc822d002a29cc4b383ab0296071c00f838f0f0e129c39541519266204c123876d0ed607944a08025126605dc4a38901105207ac430845302a1052e12e80a91a5d02d6499876f1026091a010c177004224cc0128941064214ec0ee81e880432dd405a8947004223844a040218042056c5ba80b5128e066c4828665079206140a5419b804209d449d81cf051605720a5c94705bd00865ba87a5126e02d44a3893502960a7449d819b00421ae401d419b8f4a24dc020875c8297056c5ba87a5126e02d45bb89b10f8a097c0a58b75016a251c47089408297251c16d814a82b72dd405a894704ea05dc0cd8b75016a09d40ad83e50372251c16e81bd037e24ea0dcc83f127620644a0415b96ea02d44a3827502ee06e416e815a83731e9449b89b104ea20fc49d8b7716ea1f1405a8947120a20743af419b926a0a4405782dd04dd02d605981610bde24d2059c1dd0a7605dc1358843033602d405981b885bf1f1c4188940829724ec0bb814b0dd21544271859d0a3a0f944a188a913221d441e842dd83ae073c49d890503d625020adc5f102b609ba16dc68f120a15420a5c27502950b6613a826f05a21d9216ac94b12650aee3c587b7057505c621786350c6e05c2169c33f04c90b364a2853b059a24e40ee817703d224ca166c945059a058449c42d1850617bc42141bf84ea06fc0ec42cd859a24e40ee8945126a14ec16882d303b215ac49d42d3926a176c49942d18bde24d2166c939128a250c29d812a8453204c3fe421b91a2086c50c418b9736062a10dc24314c507964a2817703ba07a449941c59276145c09f41bd928e24141684187927613445d88b9b0b4a053426d818682bb0a0c2f78428829f053c0ae4199943217cc4ee822882d70f8c0b54007800e068a0c5c17f03ca06620c3c0e7119905fe5cd821502fe06620b7c937090600f40c340d380fe03e40694031926e09f401e848302de22ac018818a812f025c10d410f838a06f2003c10f000e24f2105c20b045d0afe2f189328347068c49c421f824a0dc410f851d0a21068e49985e30bb624d42ef85e10bba251401281a3095507fe50c8a2b03fd0aee51582ba852734bc4a08c7902aa1e2c4b387b71456334443f80a902f201dc14981948413043c49e8007127107fe0ff81c1057d07d613c8cd112ce27543368077032a01c410381f504110b26517856707f107c62b381f0858b043c49e800712710b0646887b70f1628ac4b38cd105810abe63c8c650f6e0554129c78b12ce350c12989d51aa205e4157416585f22ec449d8c6502ca1d5c0b5810905890b0643f82c0858b00543c582be85770d4c6688667074e0aea129cd4312861e2c4b389d50cda01dc0ca8071040e08246a987a70f3a110412942c1875628fc05882ae857f257c4b3866705772754157c077055d0ace40987fc855f081c0388194855b1e2c4b389d501e219b466880771456065400d812500e2287410342ab8be2178c42d42a9814a141c4a0422b999234bc4a081c119a2259c078c22b13aa35440bc80f0854b28bc2b38a2a853f251423b849308e1043e0878938852701c410382090a0e350c3ce4031879e00c20e4c8130ec6200c3fe415d8fca08b40ff81c902b9) (q (ReplayFast.packedGroup 6 0x202435f41938a7624f45ed81ff0bc62b145cd81930302065465981ff173613445d88095005229340b98c7914f231943db89c3126e01fc13e8053039a158c6a08cf1128234bc4af8cc903b1065649b853b0a1224f2029c1d50be60fe465981290036014a0c9cb4f127a0c042f18ac483231edc5158cd110fe030c51f866d1a5e084c03b418d99a2077a0c5cc79035228bc1124189996a33240fd418192762ec444c417d8a9a06345404037927e0d0c1de8037044505be49f808509fe017c4494163926a2b6c3e481da824f24dc13e81270311048e2a9812282b733c4664856300fe0de42ae826d0f16259c0618c790f6e058c6788cc90ac601fc1bc855d04da030c49d80cb00c6056a0b1c9411a5e074a0adc93b03aa250469781b70a0e0dac1b78129003602b414b850b00ee217c1344143927a2d3418085e31589001e0038b9b169a0ad40a680cf07c504d60038b9b169a0ad40a680cf02d503b66978941102629e42b18cc9128632cc678800717362d3415a814d12be03b428b893b175e033c1f18757149a05f412b854d15022b142ec8ada81db001c5cd89451286126c1328169169a0ad40a6813517b6050c1f18a4d128604d449e893f128a0d540b48b4d17b6001c5cd80ed0a9a178c56240ed928a24fc2b18cb31992350c4a08d2f12be05f41228b75111e15cc0c980ed02b5050e4a289430936099409a893d02d2033a096c2b71289033e5a683010bc62b12055c0290bc62b1203fc941004a0c8403ec07f127a0774499894500fa24e40bb81e880ff178c499407d8a76178c49e40738a7624f403983a90bc624ca039c4830a7624f44e5807300fa14ec2f1893c80fb24cc13e8079010a01fc49f81c900fa0d8c4a0856106720f3c2fa82cb04c207840b185f7104e1c044a1407d890605a435d892f03220f3c0968a59067901ce29d80cf127900de0f18073015601f427f8013006d04c665a81648103199c04040b3812217042df83851269021e2ff893a810307e403b4059926e09f40b4803d0906016203ac3f903321edc65a800918f1005e0d482588023004400b80b280e301c403a808080ef01c403b80868257003415440b7834602da08fc1a3023d048e0038130824307d409540219352008207dc0fb126504760de8940820f073c0df410583e207ba07fc181127103f60d1810481a70f7c006870880af015c3de40cb83aa003450d40bf800e062a050c2c90351027e15281528137001c091812111e614f408e406b927e0b0c05f4045875e065449f8a79007a034435f831d078e1ce41e78045028624e2018c3df075e24dc13e80d3032a24fc53c8063007a120c07d80d10d7e03fc07e80310e320c4419e871f0e72027c050824d025a05bc035809b020e21c40658461084d065613e8085036501c6038819484132d8c49c8007070508165b18939000e2e6c17c41ff858a068a0fbc1a317362b0c182814c80f70094283894080e301ec006807081b303644a3419b801a066a0fac905128d076600682ac83a7003412941d1801a07d20e1c00d045506de006829283630034160417d801a0aba0b2c00d03fd056e0068164827b09dc4a340a5801a029203bc00d00ed01d6006807481e3003407840d581aa251a095c71b128d04060808946823b21644a34119801a1f5a08ac6e7128d043e006847c821b0a8c4a340eb8a8a251a071c9e9128d035e00681b68197003415340c18896251a053c695128d028e34c894680df20a44a34057906e251a01fc697128d00e61f681d080670ad40a684db07c603d42ba4029860a136c49c814d000e2e6a006c00d1289009e66485631445003600680a3001a24d401c893b0b8e24143248939127a00a409589428027009c1c6400d859a035c00980850019004e166893d007217d449d893f09722502006c939001a250c0148013014e0dd412782ce8027045416680d70026018c019401389fe24f42f180390be20ebc06b893b0556149c068803f00262502019c2cd127a035c0068943022a17d449c80f900ae03fc07e85e309360f7c01480c1021a144c14c817d065a078c0f080e30066250c24d813d08ce247404f806e81830b3449e80d7001a250c08a85f5127213fc07c80570be20ebc24d83df102600e449d8905049603044a084b9071a032c1e3810f027a21043a8809f0f9a237c04880ea80af0ebc01c893b00ae12e44a040c19286092c07f80fd09fe22244388423084a04f41e380c10385004e49b893d0bea0ebc2fb868f120a12e434d8389071a245c16581f7104e194424f86230af6165438687050d5222840094115859a24f42fb800d12860f7c40980d7127200e449d80290ffa0a042f1876f023a09842f886d912821a6c559849100c60a7c48b893f00be14f44f483ad077a105427983890a26222425d400d859a003449e40d7915a24ca051c5ef1269025e49c83f50922214201cc03912860b34006893c808708240d14039927200a40ea809703b2250440981470936145c1ef8151008600a40ea809703b2250424d876f0966147c0bd871d127e17bc2fa8935097200e2021c5ef0ffa24d41d78283001a0a5445780fb022a010c048851a812f00a449987a9059d010e4a1804d052a126c48f82c70ea2142c3784039801a24ec14a802903aa250c28b83df10be056c10782831026250c0a3849b052a0134051832307be) (ReplayFast.packedGroup 6 0x1b40764059810a0eb40f181e1079e075449d89a5092228f41de82bd03720e4a029c56314cd009e14185e301a1008e1d78807083d003e2f781c918ca31e44a28941059a2f6c0ff8b9b15b616940a6800f00fa1f242f18ac500460f8c52689c302d61d3c40985630056141c2688cf1199200e40298bb103021edc13680270a3a145c36382d71a82005419981b107f232cc052828503da063c5a6802903e5009e2b181ff17362b6c2d2814d128a25041668bdb001e01f43e485e3158a008c0b583e3149a33240158053030209b463c81c918ca1edc5d880391386141c2688cf100b208ec2a083f90f16259c0618d2f036e009c65989d1050a1f9a02cc93903aa08bc03e895b028e023c00a802880a7297407740398e9e204c0ea807d047a023417787e10a3212bc4ad893880531244291800c804f31e450b822704f2259c0568077040e009c054400f8bde24d2006c563199207fc03e881313323194678802917b62e6c63c89430e9e014c4a1874f03aa01f44098029136e2504015800d01ee12bc217817f00a21f643ee86530af622cc0e3400d80fa07544db8563001a3324409899900c631940658cf1015600e413e8483007a05a42cc869108de0acc22283cf094212540078809158a01e408b80cd0d7e0374011403983fe075403e89b7102626646328c7900522f6c0558a4d138600345cd8b4d0072075403e89b71026266463280ab0ac633240658cf1001e0c040738ac50bb62b6a01cc26502f6050c06b8181196600e2029c937169e09f44a08169056a00cc69782d3088a05345268051158a022c0b989c3060206043db826d00a6257c3c58967010100e60cc815a801f128463c802917b629344e181ff173613445d8809502e634bc03181d503021d5c3db826d12be02044b3878b07f204244ae805d196609ec10e400d80fa07544db8813133231940148bdb19e231e41308039024e05040078175026a001c4a08a4d13860bf4132833f0942024c02889411286141c0158d411a5e2d342b18cc903fe01f403181d5019600a45ed8813136e13445cd8c79176200341508519012215cc14381e512ba0e441188075007501460b889428077257c3c5896701010036087819b196624d4028800d030900a629d81068037272c29d801500e6204c49e85e31266145c0ea849b028e0a54457807100b224dc00d89b10f6615cc01d82ed07a202cc16389ff0709006e29d893d0bc6272c00a8059003600a202cc49b028a05a40ca40298a762f6c0ff8b9b127a178c5628305029a24cc4e5801500e61f2456d802307c629340b5851700e2051c0ea8295115e12442688b4d00b2271c0148a7918ca158c4098d2f19e23324257826d0fbe257c19981b7196613ec38e8261050101c63a8874f132100a663c8a7918ca1edc4e185631a5e250428b81ff03aa33c45cd813f0cfa33242a081a900e2285c1368967044e257c0138cd1015203c40bc8d430a0e00a2039c93d0bde24d2038ccc90f15016649e85e3158a2d344998bdb03fe2e6c1c8801b01c100a669780a9040e01c200dc5ef127900564a08015126e02745628933128600a46a0853b17b624f452e801b005603ba00dc1ff199224dc2838b9b060a05345a6830107c629340b5890d0e9e204c67880f50f9a05fc49a8adb0d66040c3e481ab18ca34bc00d4015820a14ec49e8943002a00a44a08a5d005603ba00ac1ff0a76075404e8933158a2d3c2688bdb173624f42f780e10722005411f89390a6614dc01e807300b1005649e85ef126a1f2456d8bdb03fe2e6c182814d06020f8c526816b04fa33c410e893f196634bc2b18155002a08444af81530512020204ec53b0bc624f2014c029126614ec2f1893c8053028429d8cf1023624fc0ff8943199232d45cd84d1176202545ed893d19e2178c5628029149a05cc4a08507013a14245a6411b98ca04144a089430a0e07fc5cd84d1176202545a682b5029a136c29d8bdb149a05cc008893f199213fc6a081d51a5e006c0c0811b01ce04ac56c401b98f2270c65a81550f6e0624098895f003604942de81d8825734bc63c81ff17362d3415a814d09b629344e184d1176202540b98cb512722d8c14a8491025e088c0c4814111e6257c0cb80810272259a082c93f0a76142449e409d9a5e07fc5628029149a118c6a08b9b18f20c040c0831f02aa02740b2895f145e02044b3878b19ba337c41e839d05da19f45b1854c8143250c050802b1281028629d893d14f2319463c8bdb03fe178c5628029149a270c5cd84d1176202540b9856319e2064c0958cb3199214245a68301030204142848b4d127207fc53c8c6518f22b140148a4d13862ec45cd83010302028403a82170bde271a082c1050f16259c06180808257064c095853b127a29e46328c7917b607fc2f18ac5005229344e18b9b09a22ec404a817300fe250c3a788130ac635040ea89cb19e224e44a081690072141c0ca833f0bde17d42fb80ef126a2b6c38082670f920a54011821f1992060450c81e7036104ae5a681ff173613445d880950a7624f42f18ac500522f6c5268173060206040aa8a7918ca31e44e187b7039a158c6648bdb03fe00a45268b9b060206040aa8c790f6e2ec46a0894319e21e2c4b3812b0322215c10b8b630a9902066a08943128234bc2838080832b120c03f803d08da1dbc1e785f10452))) (q (q (ReplayFast.packedGroup 6 0x3e003893f008600940428093128a24e44a183df1a86004c0068cb51a5e08145b18941173633c4031801105da0a0c2f185ef0bf214240078ac5126a2b6c050824d14962d345ed80f302c609542488219005e02fc025816f09ee017c10080d7077a1c7413d85890a6e072c5d7895d033a0592008c025000e00444a28939003a124407c801f04c205d4003893f004a0eb40428943001213fc049893901de009c3a3806707460e1c197831b00b5007e003893f077a04ea00ec9350bde024a00dc007127e024c28489368027024c00682510026001c49f80850bf1005625180868027024c2f18932801f24e4049894502ee14ec0ee82d9057d0036003893f001e021427f8013001a003c003893f010a002407a83ad128a250c1ef8007127e0dcc49c8375049e13fc16182cf070e1314062850480270eb4009400f801a002407a8024801b003404985e31265003600789350012251449c8491010e0032007c935128a24e4251800d02f600b2006c007127e021400484ff012624e44a0800d075a0b0c1c3839d018a0394033874f12861cb4420400d800e24fc04284ff075a004a004c007127e024c4a2893b03aa24e400a8007127e024c4a28043127607545b189391736002424d86eb0a2e034c1ba837317b6093c007820d0302003425385ef12690036003893f128a24ec004801b001a034c5ed801d0bc6024a00ecac51a5e33c400382090086081426d8a4d072a036c65a81550312257c4a08507012624ec66484d117622d8c49c8b9b0f16259c0568077040e02a443f8cd102a627442f782408037024c2f18932802b250c1ef849b0dd60dd41b9824f018e0a542f78934801f24ec49c8adb15b222a4074886a801b024c4a28007127e24ec375837512720dcc12781d50936337466f839d00aa0a542f789348013001c021893b09a2081426d8bb1196a34bc1048b63173633c4004893515b608343ab8215072a003c16680db17b606040aa818912be00546978cf1000e0824021820509b624ec2688bb117362d8c0048adb041a1d5c10a8395001e036c65a8935059a2f6c0c081550312257c63c831f0126332449c8081001a259c231818b13a209c4120401592662b0c00a8043040a136c49d84d117622e6c5b1820d0eae08540038cb5059a2f6c0c08155127e332449c878b0382337466f810b02a60e74091401592ce0202007c93b001224d400780930bc624ca007c007127e25140088096801b24ec003893f03da0b345ed8945008633240ea84ff127233c463283ad0022124401b812a801317bc04940078126001c2f78934800f024c004807d128a08145b1893900862e6c0b08bdb000e26e418885e3158a03cc0b5800d002a33240068093001229e46328c7900fa251449c816117b6010c5cd820516c6001c3b785e3158a03cc1f18a4d138605ac15987c90ac634bc678801b0bde17c42fb893b175e2b6c05080450062003c02080ff036a2d346a187b704da06a44af805312ce070c048819f00ea032a00ac1ad025a24dc028801d012625040158a5d01dd0036003876f0012251403e89390922007c00a8033001a09f401e80230a45007e664800912861d3c6a0809314f2319463c807d128a24e40b08bdb00862e6c1028b63000e1dbc2f18ac501e60f8c52689c302d60acc3e488130ac634bc4a08cf112762ebc08885e700ce09043ab8adb014213ec10d806d00e2257c0e84007805224dc004807d0126251449c816117b629e463285631a5e2504678803907be126c00f81d5003604646648007026a2ad40288cb3149a0474015806d0076257c0a1808c803f00e40148b4d126e002403e8093128a24e40b08bdb0f9229e46328c790ac634bc1028b631282010c5cd8cf112762ebc06783e302d629344e1801f00561dac3a38051056605f405987b700e602ac4af8cc900ce13ec0e940519272057c028401f8126002453c894500fa24e40148937127600ec6a18c6518f205845ed80431736081406783e3149a270c5d7875702d62d343e48d2f16c633c42f185ef02fa2b1456d8257036a1edc0d480ab12be332402989670122032c04a8243003d0146049894507be24dc004807d127205845ed856316c6332402c894500fa24e4248805080b332cc02e405180b2035a01dc093128229740774039805224dc0498941128600ac019893b14ba03ba019c00912862d3403e8945127205845ed8a79092231941bc8c790ac634bc0218b9b19e2075400a8295199200340198523149a01e40f6808f044215744e18cb3099600e403682030a8200ea014c945001201f453c8063127205a4241803d00b600a44a2893902d20024241805b128601944a0874f00a100a649d81d5002a00a414a86070db211ac0ab808f099612844ad81a704720d940454009812624e44a2800909de24da065ca17012902ce04989450a762f6c02180b315b606ac2f18ac4816717bc049403b943200ea049c2cd1279021e49c8941067e126c0498050801f2504015800e80eb04a403a400f9272251400489410bea003c043409d99920272055c1cd0311029651581c112cd028613f8932813b08940d2878a812b067c0c64091947e19b412d8076811b010c5cd8cf1030207141b881b6811724ac19e407597361d740dd407397360fe410b81a080e32e6c0c180ff0f6e098c04f402380fa01e401182b280bb) (ReplayFast.packedGroup 5 0x10c49a80251276136c00c828d039e00b452683c10aba234411d81890a820294061401d8006019c0d18b9b03ee02241be8cf100862b6c035803d00fe2d340c38cb50aba23440c487028007010c49a8945000631e401b893d007a026449d4003800624e40d18b9b004a25040fb8ac3006a2d3418083e3149a00a465a80090f6e234404e4003800601fc65a400399e2259c0218adb126a068c5618933003a04cc43e84d1000612745d78939006a2d34158807119e201ec02c887f1992334200ec021176225040128933008e010400e80bc80432d8c6788967008624d44a0894500ca2d340108938807b00940188941002a00f2035c037127a251463c8499061a00940188043126a250400a806102da21ec1f0801305aa05643b580231275019e0048b4d006a24e201ec2d50ed600f2004c04300120e444fa80fc806b010c49a8941128a008601b893d017609cc0108035087602d405c86fe80cb01ec03280b100ee081c0548d2e80cb33c40328005006e24f2032cac30a9a00241c8804315b624d40d18b9b1462274404f8615016e212a021c5db126500de0128941002a01840218933006e02f2031c93f01061e4a030c00707b5017e003809a80bb001c035405b800e036202cc0070295015e00381f480ab001c0a74053800e03244a34051800e04f200bc007002d012e00381ea808f001c0b34045800e0352021c007026d01060038112807f001c090403d800e018201dc007057100e60038402806f001c02b4033800e150a018c007022900be0038620805b001c086402b800e06ba014c0070641009e00380e28047001c060401f800e10b200ec007014d006e00380a2802b001c0374013800e15f2008c00709c5003e003803e801b001c012874f128201bc1ed80eb0292173a004c1a3173600240038025128224cc03783db0afa2ec408980a7017900263ab8ac316c603ca003c007001e0092003c093001203d42f18adb126a001c0218b9b12662b14006400f800e024c0218b9b0bc617bc562893515b600363e48046800f0024003893501ea003a003c00d000e24fc041801109fe0e2c1d18009001e243429640118022024c003893f06e6005400682bf128a24e4248851f003d00460498945000e24fc1ba893906e6093c00a800d0106204c4a0801b0012003c52e890d09fe272c14185e301de24cc3a580f9075a1f5406883a3070e0c6c197846c801b024c0068007127e251449c8013010a007400883bd009617e4126401d802625142488938802b00244a280151271004e04985e3126500460078009085e2504049801b14ba001c49f84ff0bc617dc07789330e020d3404283ad11ad)) (q (ReplayFast.packedGroup 4 0x51c4a2849b001a24fc1d6808509220a5400781d71026004407780010e8e00244a0805d0a3a057400381008027000c006893f075a021414a8005001e006c00f81d7067601840188051005e01a4016853d05960fc41c3852d00c60e7412680118006003449f80850bf10036002800f1282014c07740098006051c14a801f03ae20e418c805b011e017c1114005928a00140268940800b000c2f78935052a17d42fb894502a217c40028941009600ac01f893f075a03ea002c009128a126c0a389410076000c1ad82c7000a0f941d68039127d00264a1803b1281001600182c701be0f9401c80110a7a009c1c380e5018a1072001c939128200940148cb503462e6c0fb803717ba2b0c0098b4d060213dc00483e3149a162449e800500063504678804315b601ec499800d111622342a78d2f056207f401e8c650cfa156c02a400d808624d400a804f128a00dc49e829102ee000c0064015928200940148cb503462e6c0fb803717ba2b0c0098b4d060213dc00483e3149a16240018d4119e2010c56d807b18f200f418f893b09a22d8c08f8d2f002d004e01b893d04e6010c49a8291128a05dc0128941002a01841928012800724cc00181fd18c9000e001803717b9000e033801d0f6e000c01e8037127a01fc65a81a3173607dc044837d19e2) (ReplayFast.packedGroup 2 0x128a24e4001800500020a7449a893d039e0122002c005126a17b44a0893b00ae012c0228022800b25144a08003000a02bc13a8001001610a41488938800b24f4000c939000224ec0198940800300042f789348003000c00280131286))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000000040000800000000000010044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000000040000800000000000010044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000000040000800000000000010044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 100, 155, 174, 207, 210, 215, 219, 234, 250] 0x400040008848000000040000800000000000010044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
